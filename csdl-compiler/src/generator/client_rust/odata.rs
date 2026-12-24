// SPDX-License-Identifier: Apache-2.0
//! Rust bindings for the resources of an OData entity container.

use crate::compiler::service::{ODataService, Resource, ServiceType};
use crate::compiler::QualifiedName;
use crate::edmx::property::PropertyAttrs;
use crate::edmx::{Annotation, AnnotationRecord, EntitySet, Property, Type, TypeDefinition, TypeName};
use crate::generator::casemungler::{to_camel, to_snake};
use crate::generator::common_rust::{ident::escaped, StructFieldName};
use crate::{IsNullable, OneOrCollection};
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};
use serde::Deserialize;
use crate::generator::server_scala::refuse_inheritance;
use super::predicates::{RecordPredicates, required_filters};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Error, Result};

/// Build-system placement and application vocabulary names.
#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
pub struct Libraries {
    pub code_labels: String,
    pub enum_value: String,
    #[serde(default)]
    pub filters: BTreeMap<String, String>,
    pub roots: BTreeMap<String, String>,
    /// The libraries whose operations SAP serves through generated code, each with the package SAP scans for them.
    #[serde(default)]
    pub served_actions: BTreeMap<String, String>,
    pub types: BTreeMap<String, String>,
    pub permission_type: String,
    /// The term whose record on the container is the service's permission catalog.
    pub permission_mapping: String,
    /// The Scala package every generated package sits in.
    pub scala_package: String,
    /// The Scala package of the runtime the generated declarations use.
    pub scala_runtime: String,
    pub optional_collection: String,
    pub sparse: String,
    /// The library that states what a domain type holds and how it presents.
    pub domain_values: String,
    pub sensitive: String,
    /// The term marking an enumeration whose source may add values the contract does not name yet.
    pub open_enum: String,
    pub unit_price: String,
}

#[derive(Deserialize)]
struct CodeLabels {
    labels: Vec<CodeLabel>,
}

#[derive(Deserialize)]
struct CodeLabel {
    code: String,
    label: String,
}

#[derive(Deserialize)]
struct DomainRelationship {
    references: Vec<DomainReference>,
}

#[derive(Deserialize)]
struct DomainReference {
    target: String,
    members: Vec<String>,
}

struct Module<'a> {
    library: &'a str,
    libraries: &'a Libraries,
}

pub(crate) fn annotation<'a>(annotations: &'a [Annotation], term: &str) -> Option<&'a Annotation> {
    annotations.iter().find(|value| value.term.to_string() == term)
}

pub(crate) fn flag(annotations: &[Annotation], term: &str) -> bool {
    annotation(annotations, term).and_then(|value| value.bool_value) == Some(true)
}

fn rust_name(name: &str) -> Ident {
    escaped(&to_camel(name))
}

fn primitive(name: &str) -> Result<TokenStream> {
    Ok(match name {
        "Edm.String" => quote!(String),
        "Edm.Int16" => quote!(i16),
        "Edm.Int32" => quote!(i32),
        "Edm.Int64" => quote!(i64),
        "Edm.Boolean" => quote!(bool),
        "Edm.Double" => quote!(f64),
        "Edm.Decimal" => quote!(::bigdecimal::BigDecimal),
        "Edm.Date" => quote!(::jiff::civil::Date),
        "Edm.DateTimeOffset" => quote!(::jiff::Timestamp),
        "Edm.Binary" => quote!(Vec<u8>),
        _ => return Err(Error::other(format!("unsupported EDM primitive {name}"))),
    })
}

pub(crate) fn records<'a>(record: &'a AnnotationRecord, name: &str) -> &'a [AnnotationRecord] {
    record.property_value(name).and_then(|value| value.collection.as_ref())
        .map_or(&[], |items| items.record.as_slice())
}

pub(crate) fn string<'a>(record: &'a AnnotationRecord, name: &str) -> Result<&'a str> {
    record.property_value(name).and_then(|value| value.string_value.as_deref())
        .ok_or_else(|| Error::other(format!("missing {name} in annotation record")))
}

/// A permission and the properties it restricts.
pub(crate) type PermissionScope<'a> = (&'a str, Option<&'a str>);

/// The scopes each security scheme requires under a restriction.
pub(crate) fn declared_permissions(restriction: &AnnotationRecord) -> Result<Vec<(&str, Vec<PermissionScope<'_>>)>> {
    let alternatives = records(restriction, "Permissions").iter().map(|record| {
        let scopes = records(record, "Scopes").iter().map(|scope| Ok((string(scope, "Scope")?,
            scope.property_value("RestrictedProperties").and_then(|field| field.string_value.as_deref()),
        ))).collect::<Result<Vec<_>>>()?;
        if scopes.is_empty() { return Err(Error::other("empty permission scope list")); }
        Ok((string(record, "SchemeName")?, scopes))
    }).collect::<Result<Vec<_>>>()?;
    if alternatives.is_empty() { return Err(Error::other("resource has no permissions")); }
    Ok(alternatives)
}

/// The HTTP status, qualified type, and optional instance annotation of each declared failure.
pub(crate) fn declared_failures<'a>(service: &ODataService<'_>, owner: &str, restriction: &'a AnnotationRecord)
    -> Result<Vec<(&'a str, &'a str, Option<&'a str>)>> {
    let mut failures = Vec::new();
    for response in records(restriction, "ErrorResponses") {
        let status = string(response, "StatusCode")?;
        let described = failures.len();
        let payload_term = annotation(&response.annotations, "ERP.ErrorPayloadTerm")
            .map(|term| term.string.as_deref().ok_or_else(|| Error::other(format!("{owner} has a non-string error payload term"))))
            .transpose()?;
        let links = annotation(&response.annotations, "Core.Links").and_then(|links| links.collection.as_ref());
        for link in links.into_iter().flat_map(|links| &links.record) {
            if string(link, "rel")? == "describedby" {
                let qualified = string(link, "href")?.trim_start_matches('#');
                if let Some(payload_term) = payload_term {
                    let declared = service.terms.iter().find(|(name, _)| name.to_string() == payload_term)
                        .and_then(|(_, term)| term.ttype.as_ref());
                    if !declared.is_some_and(|ty| matches!(ty, OneOrCollection::One(_)) && ty.inner().to_string() == qualified) {
                        return Err(Error::other(format!("{owner} error annotation {payload_term} must declare {qualified}")));
                    }
                }
                failures.push((status, qualified, payload_term));
            }
        }
        if failures.len() == described {
            return Err(Error::other(format!("{owner} has no error type for {status}")));
        }
    }
    Ok(failures)
}

/// One of the values a domain type can hold.
pub(super) struct ListedValue {
    /// The name the generated variant takes.
    member: String,
    /// The text a request or response carries.
    wire: String,
    code: String,
    label: Option<String>,
}

/// The values a text type definition allows, each with the name and description the contract gives it.
pub(super) fn allowed_values(scalar: &TypeDefinition) -> Result<Vec<ListedValue>> {
    let values = annotation(&scalar.annotations, "Validation.AllowedValues").and_then(|term| term.collection.as_ref());
    values.into_iter().flat_map(|values| &values.record).map(|value| {
        let code = string(value, "Value")?.to_owned();
        let described = |term| annotation(&value.annotations, term).and_then(|entry| entry.string.clone());
        Ok(ListedValue {
            member: described("Core.SymbolicName").unwrap_or_else(|| code.clone()),
            label: described("Core.Description"),
            wire: code.clone(),
            code,
        })
    }).collect()
}

/// The message for a text property that cannot be left blank.
fn required_message<'a>(annotations: &'a [Annotation], field: &str) -> Option<&'a str> {
    let constraint = annotation(annotations, "Validation.Constraint")?.record.as_ref()?;
    let condition = constraint.property_value("Condition")?.apply.as_ref()?;
    let refuses_blank = condition.function == "odata.matchesPattern" && condition.path.as_deref() == Some(field)
        && condition.string.as_deref() == Some(r"\S");
    refuses_blank.then(|| constraint.property_value("FailureMessage")?.string_value.as_deref()).flatten()
}

/// The longest text a property can hold, unless it is unlimited.
fn length_limit(length: Option<&str>) -> Result<Option<usize>> {
    length.filter(|length| *length != "max").map(str::parse).transpose().map_err(Error::other)
}

#[derive(Default, PartialEq, Eq)]
struct DomainRules {
    pattern: Option<String>,
    limit: Option<usize>,
    minimum: Option<i64>,
    maximum: Option<i64>,
    /// A property of this type states its currency.
    currency: bool,
}

/// The traits each generated domain type implements, and the kinds of value it can hold.
fn domain_value_traits() -> TokenStream {
    let primitives: Vec<_> = [
        (quote!(String), quote!(Text), quote!(C::text(self))),
        (quote!(i16), quote!(Count), quote!(C::count(i64::from(*self)))),
        (quote!(i32), quote!(Count), quote!(C::count(i64::from(*self)))),
        (quote!(i64), quote!(Count), quote!(C::count(*self))),
        (quote!(bool), quote!(Flag), quote!(C::flag(*self))),
        (quote!(f64), quote!(Measure), quote!(C::measure(self))),
        (quote!(::bigdecimal::BigDecimal), quote!(Measure), quote!(C::measure(self))),
        (quote!(::jiff::civil::Date), quote!(Day), quote!(C::day(*self))),
        (quote!(::jiff::Timestamp), quote!(Moment), quote!(C::moment(*self))),
    ].into_iter().map(|(ty, kind, cell)| quote! {
        impl DomainValue for #ty {
            const VALUE_KIND: DomainValueKind = DomainValueKind::#kind;
            fn present_domain_value<C: DomainScalarCell>(&self) -> Option<C> { Some(#cell) }
        }
    }).collect();
    quote! {
        /// What a domain type holds. A grid chooses a column's filter and aggregations from it.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum DomainValueKind {
            Text,
            Count,
            Money,
            Measure,
            Flag,
            /// A calendar date.
            Day,
            /// An instant.
            Moment,
        }

        /// The frontend supplies the presentation shared by every domain scalar of a kind.
        pub trait DomainScalarCell: Sized {
            fn text(value: &dyn ::std::fmt::Display) -> Self;
            fn count(value: i64) -> Self;
            /// A number the contract labels, else the number itself.
            fn coded_count(value: i64, label: Option<&'static str>) -> Self;
            /// A code and the contract's label for it.
            fn coded(code: &'static str, label: &'static str) -> Self;
            fn money(value: &::bigdecimal::BigDecimal) -> Self;
            /// A unit price, with fractional cents retained.
            fn unit_price(value: &::bigdecimal::BigDecimal) -> Self;
            fn measure(value: &dyn ::std::fmt::Display) -> Self;
            fn flag(value: bool) -> Self;
            fn day(value: ::jiff::civil::Date) -> Self;
            fn moment(value: ::jiff::Timestamp) -> Self;
        }

        /// A value the frontend can show. A type the contract marks sensitive does not implement it.
        pub trait DomainValue {
            const VALUE_KIND: DomainValueKind = DomainValueKind::Text;
            /// The CSDL name of this type. A plain EDM value has none.
            const TYPE_NAME: Option<&'static str> = None;

            /// The ordinary presentation of this type. A complex type or an unlabelled enumeration
            /// has none, so the frontend has to supply it.
            fn present_domain_value<C: DomainScalarCell>(&self) -> Option<C> { None }
        }

        /// Normalizing a text key preserves its declared type. Validated keys require their own constructor.
        pub trait DomainText: DomainValue + AsRef<str> + From<String> {
            #[must_use]
            fn trimmed(&self) -> Self { Self::from(self.as_ref().trim().to_owned()) }

            #[must_use]
            fn trimmed_uppercase(&self) -> Self { Self::from(self.as_ref().trim().to_uppercase()) }
        }

        impl<T: DomainValue + AsRef<str> + From<String>> DomainText for T {}

        #(#primitives)*
    }
}

/// A reference number can name different records. The application selects its
/// branch and requests the corresponding target type explicitly.
// [impl -> dsn~preserve-erp-client-domain-types~1]
fn integer_references(service: &ODataService<'_>) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let mut members = BTreeMap::new();
    let mut references = Vec::new();
    for (owner, declaration) in &service.types {
        let properties = match declaration {
            ServiceType::Entity(entity) => &entity.properties,
            ServiceType::Value(Type::ComplexType(record)) => &record.properties,
            _ => continue,
        };
        for field in properties {
            let PropertyAttrs::StructuralProperty(property) = &field.attrs else { continue };
            let OneOrCollection::One(name) = &property.ptype else { continue };
            members.insert(format!("{owner}.{}", property.name.inner().inner()), name);
            if let Some(term) = annotation(&property.annotations, "ERP.DomainRelationship") {
                let json = term.string.as_deref().ok_or_else(|| Error::other("Missing domain relationship"))?;
                references.push((name, serde_json::from_str::<DomainRelationship>(json)?));
            }
        }
    }
    let mut targets = BTreeMap::<String, BTreeSet<String>>::new();
    for (source, relationship) in references {
        let Some(ServiceType::Value(Type::TypeDefinition(number))) = service.types.get(&QualifiedName::from(source)) else { continue };
        let underlying = number.underlying_type.to_string();
        if !matches!(underlying.as_str(), "Edm.Int16" | "Edm.Int32" | "Edm.Int64") { continue; }
        for reference in relationship.references {
            let [member] = reference.members.as_slice() else { continue };
            let path = format!("{}.{member}", reference.target);
            let target = *members.get(&path).ok_or_else(|| Error::other(format!("Unknown reference {path}")))?;
            let Some(ServiceType::Value(Type::TypeDefinition(key))) = service.types.get(&QualifiedName::from(target)) else { continue };
            if target != source && key.underlying_type.to_string() == underlying {
                targets.entry(source.to_string()).or_default().insert(target.to_string());
            }
        }
    }
    Ok(targets)
}

fn domain_rules(service: &ODataService<'_>) -> Result<BTreeMap<String, DomainRules>> {
    let mut rules = BTreeMap::new();
    let mut observe = |ty: &TypeName, field: &str, annotations: &[Annotation], length: Option<&str>| -> Result<()> {
        if matches!(ty, OneOrCollection::Collection(_)) ||
            !matches!(service.types.get(&QualifiedName::from(ty.inner())), Some(ServiceType::Value(Type::TypeDefinition(_)))) {
            return Ok(());
        }
        let name = ty.inner().to_string();
        let integer_bound = |term| annotation(annotations, term).map(|bound|
            bound.int_value.ok_or_else(|| Error::other(format!("expected an integer for {term} on {name}.{field}")))
        ).transpose();
        let usage = DomainRules {
            pattern: annotation(annotations, "Validation.Pattern").and_then(|a| a.string.clone()),
            limit: length_limit(length)?,
            currency: annotation(annotations, "Measures.ISOCurrency").is_some(),
            minimum: integer_bound("Validation.Minimum")?,
            maximum: integer_bound("Validation.Maximum")?,
        };
        if matches!((usage.minimum, usage.maximum), (Some(min), Some(max)) if min > max) {
            return Err(Error::other(format!("minimum exceeds maximum for {name}.{field}")));
        }
        // Required text messages belong to the edit, while stored values can be absent.
        if annotation(annotations, "Validation.Constraint").is_some() && required_message(annotations, field).is_none() {
            return Err(Error::other(format!("unsupported constraint for {name}.{field}")));
        }
        let previous = rules.entry(name.clone()).or_insert_with(|| DomainRules {
            pattern: usage.pattern.clone(), limit: usage.limit, minimum: usage.minimum, maximum: usage.maximum,
            currency: usage.currency,
        });
        if previous.pattern != usage.pattern || previous.minimum != usage.minimum || previous.maximum != usage.maximum {
            return Err(Error::other(format!("inconsistent constraints on {name} at {field}")));
        }
        if previous.limit != usage.limit { previous.limit = None; }
        previous.currency |= usage.currency;
        Ok(())
    };
    for declaration in service.types.values() {
        let properties = match declaration {
            ServiceType::Entity(e) => &e.properties,
            ServiceType::Value(Type::ComplexType(c)) => &c.properties,
            _ => continue,
        };
        for property in properties {
            if let PropertyAttrs::StructuralProperty(p) = &property.attrs {
                observe(&p.ptype, p.name.inner().inner(), &p.annotations, p.max_length.as_deref())?;
            }
        }
    }
    for resource in &service.resources {
        let parameters = match resource {
            Resource::Function(_, op) | Resource::Action(_, op) => op.parameters.as_slice(),
            // The binding is the record's key, which its entity type already constrains.
            Resource::BoundAction(_, _, op) => op.parameters.get(1..).unwrap_or_default(),
            Resource::Collection(_) => &[],
        };
        for p in parameters {
            observe(&p.ptype, p.name.inner().inner(), &p.annotations, None)?;
        }
    }
    for (_, function) in &service.bound_functions {
        for p in &function.parameters {
            observe(&p.ptype, p.name.inner().inner(), &p.annotations, None)?;
        }
    }
    Ok(rules)
}

impl Module<'_> {
    fn reference_methods(
        &self, source: &str, targets: &BTreeSet<String>, rules: &BTreeMap<String, DomainRules>, number: &TypeDefinition,
    ) -> Result<TokenStream> {
        let value = primitive(&number.underlying_type.to_string())?;
        let source_type = self.type_path(source)?;
        let checked = |name: &str| rules.get(name).is_some_and(|rule| rule.minimum.is_some() || rule.maximum.is_some());
        let mut methods = TokenStream::new();
        for target in targets {
            let target_type = self.type_path(target)?;
            let (_, name) = target.rsplit_once('.').ok_or_else(|| Error::other(format!("Unqualified type {target}")))?;
            let name = to_snake(name);
            if checked(source) {
                let from = format_ident!("try_from_{name}");
                methods.extend(quote! {
                    pub fn #from(key: #target_type) -> Result<Self, <Self as TryFrom<#value>>::Error> {
                        Self::try_from(key.into_inner())
                    }
                });
            } else {
                let from = format_ident!("from_{name}");
                methods.extend(quote! {
                    pub fn #from(key: #target_type) -> Self { Self::from(key.into_inner()) }
                });
            }
            if checked(target) {
                let to = format_ident!("try_to_{name}");
                methods.extend(quote! {
                    pub fn #to(self) -> Result<#target_type, <#target_type as TryFrom<#value>>::Error> {
                        #target_type::try_from(self.into_inner())
                    }
                });
            } else {
                let to = format_ident!("to_{name}");
                methods.extend(quote! {
                    pub fn #to(self) -> #target_type { #target_type::from(self.into_inner()) }
                });
            }
        }
        Ok(quote!(impl #source_type { #methods }))
    }

    fn code_labels(&self, annotations: &[Annotation]) -> Result<BTreeMap<String, String>> {
        let mut labels = BTreeMap::new();
        if let Some(term) = annotation(annotations, &self.libraries.code_labels) {
            let source = term.string.as_deref().ok_or_else(|| Error::other("Missing code labels"))?;
            for entry in serde_json::from_str::<CodeLabels>(source)?.labels {
                if labels.insert(entry.code.clone(), entry.label).is_some() {
                    return Err(Error::other(format!("Duplicate code label {}", entry.code)));
                }
            }
        }
        Ok(labels)
    }

    fn type_path(&self, qualified: &str) -> Result<TokenStream> {
        if qualified.starts_with("Edm.") {
            return primitive(qualified);
        }
        self.companion_path(qualified, "")
    }

    fn companion_path(&self, qualified: &str, suffix: &str) -> Result<TokenStream> {
        let owner = self.libraries.types.get(qualified)
            .ok_or_else(|| Error::other(format!("unassigned type {qualified}")))?;
        let (namespace, local) = qualified.rsplit_once('.')
            .ok_or_else(|| Error::other(format!("unqualified type {qualified}")))?;
        let module = escaped(&to_snake(namespace));
        let name = if suffix.is_empty() { rust_name(local) } else { format_ident!("{}{}", rust_name(local), suffix) };
        if owner == self.library {
            Ok(quote!(crate::#module::#name))
        } else {
            let dependency = format_ident!("odata_rust_{}", owner);
            Ok(quote!(::#dependency::#module::#name))
        }
    }

    fn field_type(
        &self, ty: &TypeName, nullable: Option<IsNullable>, navigation: bool,
        annotations: &[Annotation],
    ) -> Result<(TokenStream, bool)> {
        let element = self.type_path(&ty.inner().to_string())?;
        Ok(self.wrap_field(element, ty, nullable, navigation, annotations))
    }

    fn wrap_field(
        &self, element: TokenStream, ty: &TypeName, nullable: Option<IsNullable>, navigation: bool,
        annotations: &[Annotation],
    ) -> (TokenStream, bool) {
        let (value, optional) = match ty {
            OneOrCollection::Collection(_) => {
                let item = if flag(annotations, &self.libraries.sparse) {
                    quote!(Option<#element>)
                } else {
                    element
                };
                (quote!(Vec<#item>), navigation || flag(annotations, &self.libraries.optional_collection))
            }
            OneOrCollection::One(_) if navigation => (quote!(Box<#element>), true),
            OneOrCollection::One(_) => (element, nullable.is_none_or(|value| value.into_inner())),
        };
        (if optional { quote!(Option<#value>) } else { value }, optional)
    }

    fn field(
        &self, name: StructFieldName<'_>, ty: &TypeName, nullable: Option<IsNullable>,
        navigation: bool, annotations: &[Annotation],
    ) -> Result<TokenStream> {
        let (field, optional) = self.field_type(ty, nullable, navigation, annotations)?;
        Ok(Self::declare_field(name, ty, field, optional))
    }

    fn binary_codec() -> TokenStream {
        quote!(#[serde(serialize_with = "serde_with::As::<serde_with::base64::Base64<serde_with::base64::UrlSafe>>::serialize",
            deserialize_with = "::odata_protocol::read_binary")])
    }

    fn declare_field(name: StructFieldName<'_>, ty: &TypeName, field: TokenStream, optional: bool) -> TokenStream {
        let wire_name = name.rename();
        let omit = optional.then(|| quote!(#[serde(skip_serializing_if = "Option::is_none")]));
        let binary = (ty.inner().to_string() == "Edm.Binary").then(Self::binary_codec);
        quote!(#[serde(rename = #wire_name)] #omit #binary pub #name: #field,)
    }

    fn record(&self, service: &ODataService<'_>, qualified: QualifiedName<'_>, name: &Ident, properties: &[(QualifiedName<'_>, &Property)]) -> Result<TokenStream> {
        let fields = properties.iter().map(|(_, property)| {
            let field = StructFieldName::new_property(&property.name);
            match &property.attrs {
                PropertyAttrs::StructuralProperty(p) =>
                    self.field(field, &p.ptype, p.nullable, false, &p.annotations),
                PropertyAttrs::NavigationProperty(p) =>
                    self.field(field, &p.ptype, p.nullable, true, &p.annotations),
            }
        }).collect::<Result<Vec<_>>>()?;
        let types = properties.iter().map(|(declaring, _)| *declaring).chain([qualified]).collect();
        let allowed = RecordPredicates::read(service, &types)?;
        let projection = format_ident!("{}Projection", name);
        let mut projected_fields = TokenStream::new();
        let mut field_errors = TokenStream::new();
        let mut visitors = TokenStream::new();
        let selectors = properties.iter().map(|(declaring, property)| {
            let wire = property.name.inner().inner();
            let constant = format_ident!("{}", to_snake(wire).to_ascii_uppercase());
            let (ty, marker, inline) = match &property.attrs {
                PropertyAttrs::StructuralProperty(p) => (&p.ptype, quote!(Property), &p.annotations),
                PropertyAttrs::NavigationProperty(p) => (&p.ptype, quote!(Navigation), &p.annotations),
            };
            let target = format!("{declaring}/{wire}");
            let tagged = |term: &str| {
                inline.iter().chain(service.annotations.get(target.as_str()).into_iter().flatten().copied())
                    .any(|tag| tag.term.to_string() == term && tag.bool_value.unwrap_or(true))
            };
            let groupable = tagged("Aggregation.Groupable");
            let aggregatable = tagged("Aggregation.Aggregatable");
            let literal = Self::literal(service, ty);
            let value = self.type_path(&ty.inner().to_string())?;
            let record_type = match service.types.get(&QualifiedName::from(ty.inner())) {
                Some(ServiceType::Entity(_)) => true,
                Some(ServiceType::Value(Type::ComplexType(_))) => true,
                _ => false,
            };
            let projected = if record_type {
                quote!(<#value as ::odata_protocol::Projectable>::Projection)
            } else { value.clone() };
            let field = StructFieldName::new_property(&property.name);
            field_errors.extend(quote! {
                if let ::odata_protocol::Projected::Invalid(reason) = &row.#field {
                    return Some((#wire, reason));
                }
            });
            if record_type {
                let inspect = quote!(<#value as ::odata_protocol::Projectable>::first_invalid_field);
                let nested = match ty {
                    OneOrCollection::One(_) => quote!(#inspect(related)),
                    OneOrCollection::Collection(_) if flag(inline, &self.libraries.sparse) =>
                        quote!(related.iter().flatten().find_map(#inspect)),
                    OneOrCollection::Collection(_) => quote!(related.iter().find_map(#inspect)),
                };
                field_errors.extend(quote! {
                    if let ::odata_protocol::Projected::Value(related) = &row.#field {
                        if let Some(error) = #nested { return Some(error); }
                    }
                });
            }
            let (value, projected) = match ty {
                OneOrCollection::Collection(_) if flag(inline, &self.libraries.sparse) =>
                    (quote!(Vec<Option<#value>>), quote!(Vec<Option<#projected>>)),
                OneOrCollection::Collection(_) => (quote!(Vec<#value>), quote!(Vec<#projected>)),
                OneOrCollection::One(_) if record_type => (value, quote!(Box<#projected>)),
                OneOrCollection::One(_) => (value, projected),
            };
            let is_required = match &property.attrs {
                PropertyAttrs::StructuralProperty(p) => p.nullable.is_some_and(|v| !v.into_inner()),
                PropertyAttrs::NavigationProperty(p) => p.nullable.is_some_and(|v| !v.into_inner()),
            };
            let required = is_required.then(|| quote!(#[serde(deserialize_with = "::odata_protocol::read_required_field")]));
            let predicates = if matches!(property.attrs, PropertyAttrs::StructuralProperty(_)) {
                allowed.of_property(service, wire, ty, is_required)?.marker()
            } else { None };
            let selector = if predicates.is_some() { quote!(#name::#constant.property) } else { quote!(#name::#constant) };
            projected_fields.extend(quote! {
                #required
                #[serde(default, rename = #wire)]
                pub #field: ::odata_protocol::Projected<#projected>,
            });
            if !record_type && matches!(ty, OneOrCollection::One(_)) {
                let visit = format_ident!("visit_{}", to_snake(wire));
                visitors.extend(quote! {
                    pub const #constant: ::odata_protocol::ProjectedProperty<#name, #value, #groupable, #aggregatable> =
                        ::odata_protocol::ProjectedProperty::new(&#selector, |row| &row.#field);

                    pub fn #visit<V: ::odata_protocol::DomainValueVisitor<#value>>(
                        &self, visitor: &V,
                    ) -> ::odata_protocol::Projected<V::Cell> {
                        Self::#constant.read(self).visit(visitor)
                    }
                });
            } else if matches!(ty, OneOrCollection::One(_)) {
                let holder = match &property.attrs {
                    PropertyAttrs::StructuralProperty(_) => quote!(ProjectedComplexProperty),
                    PropertyAttrs::NavigationProperty(_) => quote!(ProjectedNavigation),
                };
                visitors.extend(quote! {
                    pub const #constant: ::odata_protocol::#holder<#name, #value, #groupable, #aggregatable> =
                        ::odata_protocol::#holder::new(&#name::#constant, |row| &row.#field);
                });
            }
            let mut rules = TokenStream::new();
            if let PropertyAttrs::StructuralProperty(p) = &property.attrs {
                if let Some(limit) = length_limit(p.max_length.as_deref())? {
                    let limit = proc_macro2::Literal::usize_unsuffixed(limit);
                    rules.extend(quote!(.with_max_length(#limit)));
                }
                if let Some(message) = required_message(&p.annotations, wire) {
                    rules.extend(quote!(.with_required_message(#message)));
                }
            }
            let property = quote!(::odata_protocol::#marker::new(#wire, #literal) #rules);
            Ok(match predicates {
                Some(predicates) => quote! {
                    pub const #constant: ::odata_protocol::FilterableProperty<Self, #value, #groupable, #aggregatable, #predicates> =
                        ::odata_protocol::FilterableProperty::new(#property);
                },
                None => quote!(pub const #constant: ::odata_protocol::#marker<Self, #value, #groupable, #aggregatable> = #property;),
            })
        }).collect::<Result<Vec<_>>>()?;
        let projection_argument = if properties.is_empty() { quote!(_) } else { quote!(row) };
        Ok(quote! {
            pub struct #name { #(#fields)* }
            impl #name { #(#selectors)* }
            impl ::odata_protocol::Projectable for #name {
                type Projection = #projection;
                fn aggregate_values(row: &Self::Projection) -> &::odata_protocol::AggregateValues { &row.aggregate_values }
                fn first_invalid_field(#projection_argument: &Self::Projection) -> Option<(&'static str, &str)> {
                    #field_errors
                    None
                }
            }
            #[derive(Clone, Debug, PartialEq, ::serde::Deserialize)]
            pub struct #projection {
                #projected_fields
                #[serde(flatten)]
                pub aggregate_values: ::odata_protocol::AggregateValues,
            }
            impl #projection { #visitors }
        })
    }

    /// State what a value type holds and how it ordinarily presents.
    ///
    /// A sensitive type has no implementation, so a consumer cannot show it.
    fn domain_value(&self, name: &Ident, ty: &ServiceType<'_>, rules: Option<&DomainRules>) -> Result<TokenStream> {
        let (kind, presentation) = match ty {
            ServiceType::Entity(_) => return Ok(TokenStream::new()),
            ServiceType::Value(Type::ComplexType(_)) => (quote!(Text), None),
            ServiceType::Value(Type::EnumType(codes)) => {
                if flag(&codes.annotations, &self.libraries.sensitive) { return Ok(TokenStream::new()); }
                let labelled = !self.code_labels(&codes.annotations)?.is_empty();
                (quote!(Text), labelled.then(|| quote!(Some(C::coded(self.code(), self.label())))))
            }
            ServiceType::Value(Type::TypeDefinition(scalar)) => {
                if flag(&scalar.annotations, &self.libraries.sensitive) { return Ok(TokenStream::new()); }
                let underlying = scalar.underlying_type.to_string();
                let currency = rules.is_some_and(|rules| rules.currency);
                let listed = allowed_values(scalar)?;
                if currency && underlying != "Edm.Decimal" {
                    return Err(Error::other(format!("{name} has a currency but holds {underlying}")));
                }
                let (kind, presentation) = match underlying.as_str() {
                    "Edm.String" if listed.iter().any(|value| value.label.is_some()) =>
                        (quote!(Text), quote!(Some(C::coded(self.code(), self.label())))),
                    "Edm.String" if !listed.is_empty() => (quote!(Text), quote!(None)),
                    "Edm.String" => (quote!(Text), quote!(Some(C::text(self)))),
                    "Edm.Int16" | "Edm.Int32" | "Edm.Int64" => {
                        let number = if underlying == "Edm.Int64" { quote!(self.into_inner()) }
                            else { quote!(i64::from(self.into_inner())) };
                        (quote!(Count), if self.code_labels(&scalar.annotations)?.is_empty() {
                            quote!(Some(C::count(#number)))
                        } else {
                            quote!(Some(C::coded_count(#number, self.label())))
                        })
                    }
                    "Edm.Boolean" => (quote!(Flag), quote!(Some(C::flag(self.into_inner())))),
                    "Edm.Double" => (quote!(Measure), quote!(Some(C::measure(self)))),
                    "Edm.Decimal" if flag(&scalar.annotations, &self.libraries.unit_price) =>
                        (quote!(Money), quote!(Some(C::unit_price(&self.0)))),
                    "Edm.Decimal" if currency => (quote!(Money), quote!(Some(C::money(&self.0)))),
                    "Edm.Decimal" => (quote!(Measure), quote!(Some(C::measure(&self.0)))),
                    "Edm.Date" => (quote!(Day), quote!(Some(C::day(self.0)))),
                    "Edm.DateTimeOffset" => (quote!(Moment), quote!(Some(C::moment(self.0)))),
                    _ => return Ok(TokenStream::new()),
                };
                (kind, Some(presentation))
            }
        };
        let library = format_ident!("odata_rust_{}", self.libraries.domain_values);
        let present = presentation.map(|cell| quote! {
            fn present_domain_value<C: ::#library::DomainScalarCell>(&self) -> Option<C> { #cell }
        });
        let type_name = name.to_string();
        Ok(quote! {
            impl ::#library::DomainValue for #name {
                const VALUE_KIND: ::#library::DomainValueKind = ::#library::DomainValueKind::#kind;
                const TYPE_NAME: Option<&'static str> = Some(#type_name);
                #present
            }
        })
    }

    fn model(
        &self, service: &ODataService<'_>, qualified: QualifiedName<'_>, ty: &ServiceType<'_>, rules: Option<&DomainRules>,
    ) -> Result<TokenStream> {
        let name = rust_name(qualified.name.as_ref());
        let domain_value = self.domain_value(&name, ty, rules)?;
        let definition = match ty {
            ServiceType::Entity(entity) => {
                let mut properties: Vec<_> = entity.properties.iter().map(|p| (qualified, p)).collect();
                let mut key = entity.key.as_ref();
                let mut parent = entity.base_type.as_ref();
                while let Some(base) = parent {
                    let Some(ServiceType::Entity(inherited)) = service.types.get(&QualifiedName::from(base))
                        else { return Err(Error::other(format!("unknown base entity {base}"))); };
                    key = key.or(inherited.key.as_ref());
                    properties.extend(inherited.properties.iter().map(|p| (QualifiedName::from(base), p)));
                    parent = inherited.base_type.as_ref();
                }
                let record = self.record(service, qualified, &name, &properties)?;
                let mut key_fields = TokenStream::new();
                let mut key_properties = TokenStream::new();
                let mut key_values = TokenStream::new();
                if let Some(key) = key {
                    for reference in &key.property_ref {
                        let path = reference.name.inner().inner();
                        let mut parts = path.split('/');
                        let first = parts.next().unwrap_or_default();
                        let mut property = properties.iter().map(|(_, property)| *property)
                            .find(|property| property.name.inner().inner() == first)
                            .ok_or_else(|| Error::other(format!("unknown key field {qualified}/{path}")))?;
                        let holder = StructFieldName::new_property(&property.name);
                        let mut read = quote!(let ::odata_protocol::Projected::Value(value) = &row.#holder else { return None };);
                        for part in parts {
                            let related = match &property.attrs {
                                PropertyAttrs::StructuralProperty(property) => property.ptype.inner(),
                                PropertyAttrs::NavigationProperty(property) => property.ptype.inner(),
                            };
                            let fields = match service.types.get(&QualifiedName::from(related)) {
                                Some(ServiceType::Entity(entity)) => entity.properties.as_slice(),
                                Some(ServiceType::Value(Type::ComplexType(record))) => record.properties.as_slice(),
                                _ => &[],
                            };
                            property = fields.iter().find(|property| property.name.inner().inner() == part)
                                .ok_or_else(|| Error::other(format!("unknown key field {qualified}/{path}")))?;
                            let nested = StructFieldName::new_property(&property.name);
                            read.extend(quote!(let ::odata_protocol::Projected::Value(value) = &value.#nested else { return None };));
                        }
                        let PropertyAttrs::StructuralProperty(property) = &property.attrs else {
                            return Err(Error::other(format!("key must end at a structural field: {qualified}/{path}")));
                        };
                        let key_name = reference.alias.as_ref().unwrap_or(&reference.name);
                        let field = StructFieldName::new_property(key_name);
                        let wire = field.rename();
                        let value = self.type_path(&property.ptype.inner().to_string())?;
                        let literal = Self::literal(service, &property.ptype);
                        let aliased = reference.alias.is_some();
                        key_fields.extend(quote!(#[serde(rename = #wire)] pub #field: #value,));
                        key_properties.extend(quote!((#wire, #literal, #aliased),));
                        key_values.extend(quote!(#field: { #read value.clone() },));
                    }
                }
                if key_fields.is_empty() {
                    record
                } else {
                    let key = format_ident!("{}Key", name);
                    let insert = self.entity_insert_struct(service, qualified, &name)?;
                    let update = self.entity_update_struct(service, qualified, &name)?;
                    quote! {
                        #record
                        #insert
                        #update
                        #[derive(Clone, Debug, PartialEq, ::serde::Serialize, ::serde::Deserialize)]
                        pub struct #key { #key_fields }
                        impl ::odata_protocol::KeyedEntity for #name {
                            type Key = #key;
                            const KEY_PROPERTIES: &'static [(&'static str, ::odata_protocol::Literal, bool)] = &[#key_properties];
                            fn read_key(row: &Self::Projection) -> Option<Self::Key> {
                                Some(#key { #key_values })
                            }
                        }
                    }
                }
            }
            ServiceType::Value(Type::TypeDefinition(scalar)) if !allowed_values(scalar)?.is_empty() => {
                let underlying = scalar.underlying_type.to_string();
                if underlying != "Edm.String" {
                    return Err(Error::other(format!("{qualified} lists values but holds {underlying}")));
                }
                Self::value_list(&name, &allowed_values(scalar)?)?
            }
            ServiceType::Value(Type::TypeDefinition(scalar)) => {
                let underlying = scalar.underlying_type.to_string();
                let value = primitive(&underlying)?;
                if matches!(underlying.as_str(), "Edm.String" | "Edm.Boolean" | "Edm.Int16" | "Edm.Int32" | "Edm.Int64" | "Edm.Double") {
                    let mut checks = TokenStream::new();
                    if let Some(rules) = rules {
                        if let Some(pattern) = &rules.pattern { checks.extend(quote!(regex = #pattern,)); }
                        if let Some(limit) = rules.limit {
                            let n = proc_macro2::Literal::usize_unsuffixed(limit);
                            checks.extend(quote!(len_char_max = #n,));
                        }
                        if let Some(minimum) = rules.minimum {
                            let n = proc_macro2::Literal::i64_unsuffixed(minimum);
                            checks.extend(quote!(greater_or_equal = #n,));
                        }
                        if let Some(maximum) = rules.maximum {
                            let n = proc_macro2::Literal::i64_unsuffixed(maximum);
                            checks.extend(quote!(less_or_equal = #n,));
                        }
                    }
                    if underlying == "Edm.Double" && flag(&scalar.annotations, "ERP.FiniteEdiQuantity") {
                        checks.extend(quote!(finite,));
                    }
                    let (validate, construct) = if checks.is_empty() {
                        (quote!(), quote!(From))
                    } else { (quote!(validate(#checks),), quote!(TryFrom)) };
                    let traits = match underlying.as_str() {
                        "Edm.String" => quote!(Borrow, Deref, FromStr, Eq, Ord, Hash,),
                        "Edm.Double" => quote!(Copy,),
                        "Edm.Boolean" => quote!(Copy, Eq, Ord, Hash,),
                        _ => quote!(Copy, Eq, Ord, Hash, FromStr,),
                    };
                    let labels = self.code_labels(&scalar.annotations)?;
                    let mut presentation = TokenStream::new();
                    if !labels.is_empty() {
                        let cases = labels.iter().map(|(code, label)| {
                            if underlying == "Edm.String" { return Ok(quote!(#code => Some(#label),)); }
                            let number = code.parse::<i64>().map_err(Error::other)?;
                            let number = proc_macro2::Literal::i64_unsuffixed(number);
                            Ok(quote!(#number => Some(#label),))
                        }).collect::<Result<Vec<_>>>()?;
                        let code = if underlying == "Edm.String" { quote!(AsRef::<str>::as_ref(self)) } else { quote!(*self.as_ref()) };
                        presentation.extend(quote! {
                            impl #name {
                                pub fn label(&self) -> Option<&'static str> {
                                    match #code { #(#cases)* _ => None }
                                }
                            }
                        });
                    }
                    return Ok(quote! {
                        #[::nutype::nutype(#validate derive(#traits #construct, Into, Clone, Debug, Display,
                            PartialEq, PartialOrd, AsRef, Serialize, Deserialize))]
                        pub struct #name(#value);
                        #presentation
                        #domain_value
                    });
                }
                let codec = match underlying.as_str() {
                    "Edm.Decimal" => quote!(#[serde(serialize_with = "bigdecimal::serde::json_num::serialize",
                        deserialize_with = "::odata_protocol::read_decimal")]),
                    "Edm.Binary" => Self::binary_codec(),
                    _ => TokenStream::new(),
                };
                let calendar_date = (underlying == "Edm.Date").then(|| quote! {
                    impl ::std::fmt::Display for #name {
                        fn fmt(&self, formatter: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
                            ::std::fmt::Display::fmt(&self.0, formatter)
                        }
                    }
                    impl ::std::str::FromStr for #name {
                        type Err = <#value as ::std::str::FromStr>::Err;
                        fn from_str(text: &str) -> ::std::result::Result<Self, Self::Err> {
                            text.parse::<#value>().map(Self)
                        }
                    }
                });
                quote!(#[serde(transparent)] pub struct #name(#codec pub #value); #calendar_date)
            }
            ServiceType::Value(Type::EnumType(codes)) => {
                let labels = self.code_labels(&codes.annotations)?;
                let values = codes.members.iter().map(|member| {
                    let original = member.name.to_string();
                    let code = annotation(&member.annotations, &self.libraries.enum_value)
                        .and_then(|entry| entry.string.clone()).unwrap_or_else(|| original.clone());
                    if !labels.is_empty() && !labels.contains_key(&code) {
                        return Err(Error::other(format!("Missing label for {name}.{code}")));
                    }
                    Ok(ListedValue { label: labels.get(&code).cloned(), member: original.clone(), wire: original, code })
                }).collect::<Result<Vec<_>>>()?;
                Self::value_list(&name, &values)?
            }
            ServiceType::Value(Type::ComplexType(record)) => {
                refuse_inheritance(&qualified.to_string(), record)?;
                self.record(service, qualified, &name, &record.properties.iter().map(|p| (qualified, p)).collect::<Vec<_>>())?
            }
        };
        Ok(quote!(#[derive(Clone, Debug, PartialEq, ::serde::Serialize, ::serde::Deserialize)] #definition #domain_value))
    }

    /// An enumeration of the values a type can hold.
    fn value_list(name: &Ident, values: &[ListedValue]) -> Result<TokenStream> {
        let labelled = values.iter().any(|value| value.label.is_some());
        let mut members = TokenStream::new();
        let mut variants = TokenStream::new();
        let mut keys = TokenStream::new();
        let mut parsing = TokenStream::new();
        let mut descriptions = TokenStream::new();
        let mut seen = BTreeSet::new();
        for ListedValue { member, wire, code, label } in values {
            if !seen.insert(code) {
                return Err(Error::other(format!("Duplicate code {code} on {name}")));
            }
            let variant = escaped(&to_camel(member));
            members.extend(quote!(#[serde(rename = #wire)] #variant,));
            variants.extend(quote!(Self::#variant,));
            keys.extend(quote!(Self::#variant => #code,));
            parsing.extend(quote!(#code => Some(Self::#variant),));
            if labelled {
                let label = label.as_ref().ok_or_else(|| Error::other(format!("Missing label for {name}.{code}")))?;
                descriptions.extend(quote!(Self::#variant => #label,));
            }
        }
        let label = labelled.then(|| quote! {
            pub const fn label(&self) -> &'static str { match self { #descriptions } }
        });
        Ok(quote! {
            #[derive(Copy, Eq, Hash)] pub enum #name { #members }
            impl #name {
                /// Every value, in the order the contract lists them.
                pub const VALUES: &'static [Self] = &[#variants];
                pub const fn code(&self) -> &'static str { match self { #keys } }
                pub fn from_code(code: &str) -> Option<Self> { match code { #parsing _ => None } }
                #label
            }
        })
    }

    /// The payload struct for creating a new record in an insertable entity set, generated in the entity's crate.
    fn entity_insert_struct(&self, service: &ODataService<'_>, qualified: QualifiedName<'_>, name: &Ident) -> Result<TokenStream> {
        let Some(restriction) = service.resources.iter().find_map(|resource| match resource {
            Resource::Collection(set) if QualifiedName::from(&set.entity_type) == qualified =>
                annotation(&set.annotations, "Capabilities.InsertRestrictions")
                    .and_then(|term| term.record.as_ref())
                    .filter(|record| record.property_value("Insertable").and_then(|value| value.bool_value) == Some(true)),
            _ => None,
        }) else { return Ok(TokenStream::new()) };
        let excluded: BTreeSet<&str> = restriction.property_value("NonInsertableProperties")
            .and_then(|value| value.collection.as_ref())
            .map(|collection| collection.property_paths.iter().map(String::as_str).collect())
            .unwrap_or_default();
        self.insert_payload(service, qualified, name, &excluded, &BTreeSet::new())
    }

    /// Only a server-supplied key on the containing record can replace a required child field.
    /// The partner's constraint identifies that field even when the key names differ.
    fn supplied_by_parent<'a>(
        parent: QualifiedName<'_>, generated_keys: &BTreeSet<&str>, child: &'a crate::edmx::EntityType,
        partner: &str,
    ) -> BTreeSet<&'a str> {
        child.properties.iter().filter_map(|property| match &property.attrs {
            PropertyAttrs::NavigationProperty(back) if property.name.inner().inner() == partner
                && QualifiedName::from(back.ptype.inner()) == parent => Some(back),
            _ => None,
        }).flat_map(|back| &back.referential_constraints)
            .filter(|link| generated_keys.contains(link.referenced_property.as_str()))
            .map(|link| link.property.as_str()).collect()
    }

    fn insert_payload(
        &self, service: &ODataService<'_>, qualified: QualifiedName<'_>, name: &Ident,
        excluded: &BTreeSet<&str>, inherited: &BTreeSet<&str>,
    ) -> Result<TokenStream> {
        let mut fields = TokenStream::new();
        let mut nested = TokenStream::new();
        let mut declared = service.types.get(&qualified);
        while let Some(ServiceType::Entity(entity)) = declared {
            let generated_keys: BTreeSet<_> = entity.key.iter().flat_map(|key| &key.property_ref)
                .map(|key| key.name.inner().inner().as_str())
                .filter(|key| excluded.contains(key) || (inherited.is_empty() && entity.properties.iter().any(|property|
                    property.name.inner().inner() == *key && matches!(&property.attrs,
                        PropertyAttrs::StructuralProperty(column) if flag(&column.annotations, "Core.Computed"))
                ))).collect();
            for property in &entity.properties {
                let wire = property.name.inner().inner();
                if excluded.contains(wire.as_str()) || inherited.contains(wire.as_str()) { continue; }
                let field = StructFieldName::new_property(&property.name);
                match &property.attrs {
                    PropertyAttrs::StructuralProperty(column) => {
                        if flag(&column.annotations, "Core.Computed") { continue; }
                        fields.extend(self.field(field, &column.ptype, column.nullable, false, &column.annotations)?);
                    }
                    PropertyAttrs::NavigationProperty(nav) if nav.contains_target == Some(true) => {
                        let child_type = QualifiedName::from(nav.ptype.inner());
                        let supplied = match (&nav.partner, service.types.get(&child_type)) {
                            (Some(partner), Some(ServiceType::Entity(child))) =>
                                Self::supplied_by_parent(qualified, &generated_keys, child, partner),
                            _ => BTreeSet::new(),
                        };
                        if supplied.is_empty() {
                            fields.extend(self.field(field, &nav.ptype, nav.nullable, true, &nav.annotations)?);
                        } else {
                            let member = format_ident!("{}{}", name, to_camel(wire));
                            nested.extend(self.insert_payload(service, child_type, &member, &BTreeSet::new(), &supplied)?);
                            let insert = format_ident!("{}Insert", member);
                            let (value, optional) = self.wrap_field(quote!(#insert), &nav.ptype, nav.nullable, true, &nav.annotations);
                            fields.extend(Self::declare_field(field, &nav.ptype, value, optional));
                        }
                    }
                    PropertyAttrs::NavigationProperty(_) => {}
                }
            }
            declared = entity.base_type.as_ref().and_then(|base| service.types.get(&QualifiedName::from(base)));
        }
        let insert = format_ident!("{}Insert", name);
        Ok(quote! {
            #[derive(Clone, Debug, PartialEq, ::serde::Serialize)]
            pub struct #insert { #fields }
            #nested
        })
    }

    /// The `InsertableEntitySet` implementation for an insertable collection, referencing the entity's generated insert type.
    fn record_insert(&self, set: &EntitySet, name: &Ident) -> Result<TokenStream> {
        let insertable = annotation(&set.annotations, "Capabilities.InsertRestrictions")
            .and_then(|term| term.record.as_ref())
            .and_then(|record| record.property_value("Insertable"))
            .and_then(|value| value.bool_value) == Some(true);
        if !insertable { return Ok(TokenStream::new()); }
        let insert = self.companion_path(&set.entity_type.to_string(), "Insert")?;
        Ok(quote!(impl ::odata_protocol::InsertableEntitySet for #name { type Insert = #insert; }))
    }

    /// Keyed deletion capability when the collection declares `Capabilities.DeleteRestrictions/Deletable = true`.
    fn record_delete(&self, set: &EntitySet, name: &Ident) -> TokenStream {
        let deletable = annotation(&set.annotations, "Capabilities.DeleteRestrictions")
            .and_then(|term| term.record.as_ref())
            .and_then(|record| record.property_value("Deletable"))
            .and_then(|value| value.bool_value) == Some(true);
        if deletable {
            quote!(impl ::odata_protocol::DeletableEntitySet for #name {})
        } else {
            TokenStream::new()
        }
    }

    /// The declared restriction of a collection that accepts edits.
    fn edits(set: &EntitySet) -> Option<&AnnotationRecord> {
        annotation(&set.annotations, "Capabilities.UpdateRestrictions")
            .and_then(|term| term.record.as_ref())
            .filter(|record| record.property_value("Updatable").and_then(|value| value.bool_value) == Some(true))
    }

    /// The `EditableEntitySet` implementation for an editable collection, referencing the entity's generated update type.
    fn record_update(&self, set: &EntitySet, name: &Ident) -> Result<TokenStream> {
        if Self::edits(set).is_none() { return Ok(TokenStream::new()); }
        let update = self.companion_path(&set.entity_type.to_string(), "Update")?;
        Ok(quote!(impl ::odata_protocol::EditableEntitySet for #name { type Update = #update; }))
    }

    /// The columns a request may change on a stored record of an editable collection, generated in the entity's crate.
    fn entity_update_struct(&self, service: &ODataService<'_>, qualified: QualifiedName<'_>, name: &Ident) -> Result<TokenStream> {
        let Some(restriction) = service.resources.iter().find_map(|resource| match resource {
            Resource::Collection(set) if QualifiedName::from(&set.entity_type) == qualified => Self::edits(set),
            _ => None,
        }) else { return Ok(TokenStream::new()) };
        let mut columns = BTreeSet::new();
        for (_, scopes) in declared_permissions(restriction)? {
            for (_, properties) in scopes {
                columns.extend(properties.into_iter().flat_map(|properties| properties.split(',')));
            }
        }
        let mut fields = TokenStream::new();
        let mut declared = service.types.get(&qualified);
        while let Some(ServiceType::Entity(entity)) = declared {
            for property in &entity.properties {
                let PropertyAttrs::StructuralProperty(column) = &property.attrs else { continue };
                let wire = property.name.inner().inner();
                if !columns.remove(wire.as_str()) { continue; }
                let field = StructFieldName::new_property(&property.name);
                let (value, _) = self.field_type(&column.ptype, Some(IsNullable::new(false)), false, &column.annotations)?;
                fields.extend(quote! {
                    #[serde(rename = #wire, skip_serializing_if = "::odata_protocol::FieldChange::is_unchanged")]
                    pub #field: ::odata_protocol::FieldChange<#value>,
                });
            }
            declared = entity.base_type.as_ref().and_then(|base| service.types.get(&QualifiedName::from(base)));
        }
        if let Some(column) = columns.first() {
            return Err(Error::other(format!("{name} can edit {column}, which {qualified} does not declare")));
        }
        let update = format_ident!("{}Update", name);
        Ok(quote! {
            #[derive(Clone, Debug, Default, PartialEq, ::serde::Serialize)]
            pub struct #update { #fields }
        })
    }

    fn permissions(&self, restriction: &AnnotationRecord, member: &Ident) -> Result<TokenStream> {
        let permission = self.type_path(&self.libraries.permission_type)?;
        let alternatives = declared_permissions(restriction)?.into_iter().map(|(scheme, scopes)| {
            let scopes = scopes.into_iter().map(|(scope, fields)| {
                let value = escaped(&to_camel(scope));
                let fields = fields.map_or_else(|| quote!(None), |fields| quote!(Some(#fields)));
                quote!((#permission::#value, #fields))
            });
            quote!((#scheme, &[#(#scopes),*]))
        });
        Ok(quote! {
            pub const #member: &'static [(&'static str, &'static [(#permission, Option<&'static str>)])] =
                &[#(#alternatives),*];
        })
    }

    fn failures(&self, service: &ODataService<'_>, name: &Ident, restriction: &AnnotationRecord) -> Result<TokenStream> {
        let error = format_ident!("{}Error", name);
        let mut cases = TokenStream::new();
        let mut decode = TokenStream::new();
        for (status, qualified, payload_term) in declared_failures(service, &name.to_string(), restriction)? {
            let ty = self.type_path(qualified)?;
            let local = qualified.rsplit('.').next().unwrap_or(qualified);
            let case = format_ident!("Http{}{}", status, rust_name(local));
            cases.extend(quote!(#case(#ty),));
            let number = status.parse::<u16>().map_err(Error::other)?;
            let payload = payload_term.map(|term| {
                let name = format!("@{term}");
                quote!(error.get(#name)?.clone())
            }).unwrap_or_else(|| quote!(error.clone()));
            decode.extend(quote! {
                (#number, #qualified | #local) =>
                    ::serde_json::from_value(#payload).ok().map(Self::#case),
            });
        }
        Ok(quote! {
            #[derive(Debug)] pub enum #error { #cases }
            impl #error {
                fn decode(status: u16, code: &str, error: &::serde_json::Value) -> Option<Self> {
                    match (status, code) { #decode _ => None }
                }
            }
        })
    }

    fn literal(service: &ODataService<'_>, ty: &TypeName) -> TokenStream {
        let qualified = ty.inner().to_string();
        let kind = if matches!(ty, OneOrCollection::Collection(_)) {
            quote!(Json)
        } else {
            match service.types.get(&QualifiedName::from(ty.inner())) {
                Some(ServiceType::Value(Type::ComplexType(_)) | ServiceType::Entity(_)) => quote!(Json),
                Some(ServiceType::Value(Type::EnumType(_))) => quote!(Enum(#qualified)),
                declaration => {
                    let primitive = match declaration {
                        Some(ServiceType::Value(Type::TypeDefinition(scalar))) => scalar.underlying_type.to_string(),
                        _ => qualified,
                    };
                    match primitive.as_str() {
                        "Edm.String" => quote!(String),
                        "Edm.Binary" => quote!(Binary),
                        _ => quote!(Scalar),
                    }
                }
            }
        };
        quote!(::odata_protocol::Literal::#kind)
    }

    fn filter_function(&self, service: &ODataService<'_>, qualified: QualifiedName<'_>,
        function: &crate::edmx::Action) -> Result<TokenStream> {
        let wire = qualified.to_string();
        let name = rust_name(qualified.name.as_ref());
        let (binding, arguments) = function.parameters.split_first()
            .ok_or_else(|| Error::other(format!("Missing binding parameter for {wire}")))?;
        let row = self.type_path(&binding.ptype.inner().to_string())?;
        let mut fields = TokenStream::new();
        let mut parameters = TokenStream::new();
        for parameter in arguments {
            let field = StructFieldName::new_parameter(&parameter.name);
            let key = field.rename();
            let literal = Self::literal(service, &parameter.ptype);
            parameters.extend(quote!((#key, #literal),));
            fields.extend(self.field(field, &parameter.ptype, parameter.nullable, false, &parameter.annotations)?);
        }
        let permissions = annotation(&function.annotations, "Capabilities.OperationRestrictions")
            .and_then(|term| term.record.as_ref())
            .map(|restriction| self.permissions(restriction, &format_ident!("PERMISSIONS"))).transpose()?;
        Ok(quote! {
            #[derive(::serde::Serialize, ::serde::Deserialize)]
            pub struct #name { #fields }
            impl #name { #permissions }
            impl ::odata_protocol::FilterFunction<#row> for #name {
                const NAME: &'static str = #wire;
                const ARGUMENTS: &'static [(&'static str, ::odata_protocol::Literal)] = &[#parameters];
            }
        })
    }

    fn resource(&self, service: &ODataService<'_>, resource: &Resource<'_>) -> Result<TokenStream> {
        let wire = resource.name().as_ref();
        let name = rust_name(wire);
        let output = format_ident!("{}Output", name);
        let mut fields = TokenStream::new();
        let (annotations, term, response) = match resource {
            Resource::Collection(set) => {
                let entity = self.type_path(&set.entity_type.to_string())?;
                (&set.annotations, "Capabilities.ReadRestrictions", quote!(Vec<#entity>))
            }
            Resource::Action(_, operation) | Resource::Function(_, operation) => {
                for parameter in &operation.parameters {
                    fields.extend(self.field(StructFieldName::new_parameter(&parameter.name),
                        &parameter.ptype, parameter.nullable, false, &parameter.annotations)?);
                }
                let result = match &operation.return_type {
                    Some(result) => self.field_type(&result.rtype, result.nullable, false, &[])?.0,
                    None => quote!(()),
                };
                (&operation.annotations, "Capabilities.OperationRestrictions", result)
            }
            // A record binding carries the record's key, which addresses it. A collection binding carries nothing.
            Resource::BoundAction(_, _, operation) => {
                let (binding, parameters) = operation.parameters.split_first()
                    .ok_or_else(|| Error::other(format!("{wire} has no binding parameter")))?;
                if let OneOrCollection::One(entity) = &binding.ptype {
                    let field = StructFieldName::new_parameter(&binding.name);
                    let wire_name = field.rename();
                    let entity = self.type_path(&entity.to_string())?;
                    fields.extend(quote!(#[serde(rename = #wire_name)] pub #field: <#entity as ::odata_protocol::KeyedEntity>::Key,));
                }
                for parameter in parameters {
                    fields.extend(self.field(StructFieldName::new_parameter(&parameter.name),
                        &parameter.ptype, parameter.nullable, false, &parameter.annotations)?);
                }
                let result = match &operation.return_type {
                    Some(result) => self.field_type(&result.rtype, result.nullable, false, &[])?.0,
                    None => quote!(()),
                };
                (&operation.annotations, "Capabilities.OperationRestrictions", result)
            }
        };
        let item = match resource {
            Resource::Collection(set) => Some(&set.entity_type),
            Resource::Function(_, op) => op.return_type.as_ref().and_then(|ret| match &ret.rtype {
                OneOrCollection::Collection(item) => match service.types.get(&QualifiedName::from(item)) {
                    Some(ServiceType::Entity(_)) => Some(item),
                    Some(ServiceType::Value(Type::ComplexType(_))) => Some(item),
                    _ => None,
                },
                OneOrCollection::One(_) => None,
            }),
            Resource::Action(..) | Resource::BoundAction(..) => None,
        };
        let collection = if let Some(item) = item {
            let row = self.type_path(&item.to_string())?;
            let mut filters = TokenStream::new();
            let entity_set = if let Resource::Collection(set) = resource {
                let insert = self.record_insert(set, &name)?;
                let update = self.record_update(set, &name)?;
                let delete = self.record_delete(set, &name);
                let (requires_filter, required) = required_filters(service, set);
                filters = quote! {
                    const REQUIRES_FILTER: bool = #requires_filter;
                    const REQUIRED_FILTERS: &'static [&'static str] = &[#(#required),*];
                };
                quote!(impl ::odata_protocol::EntitySet for #name {} #insert #update #delete)
            } else { TokenStream::new() };
            quote! {
                impl ::odata_protocol::CollectionOperation for #name { type Row = #row; #filters }
                #entity_set
            }
        } else { TokenStream::new() };
        let kind = match resource {
            Resource::Collection(_) => quote!(EntitySet),
            Resource::Action(..) => quote!(Action),
            Resource::Function(_, operation) => {
                let params = operation.parameters.iter().map(|p| {
                    let key = StructFieldName::new_parameter(&p.name).rename();
                    let literal = Self::literal(service, &p.ptype);
                    quote!((#key, #literal))
                });
                quote!(Function(&[#(#params),*]))
            }
            Resource::BoundAction(set, qualified, operation) => {
                let collection = set.name.to_string();
                let action = qualified.to_string();
                let binding = match operation.parameters.first().map(|binding| (binding, &binding.ptype)) {
                    Some((binding, OneOrCollection::One(entity))) => {
                        let field = StructFieldName::new_parameter(&binding.name).rename();
                        let entity = self.type_path(&entity.to_string())?;
                        quote!(Some((#field, <#entity as ::odata_protocol::KeyedEntity>::KEY_PROPERTIES)))
                    }
                    _ => quote!(None),
                };
                quote!(BoundAction(::odata_protocol::BoundAction { collection: #collection, action: #action, binding: #binding }))
            }
        };
        let shape = match resource {
            Resource::Collection(_) => quote!(Value),
            Resource::Action(_, op) | Resource::Function(_, op) | Resource::BoundAction(_, _, op) => match &op.return_type {
                None => quote!(Empty),
                Some(ret) if matches!(&ret.rtype, OneOrCollection::One(_)) &&
                    matches!(service.types.get(&QualifiedName::from(ret.rtype.inner())),
                        Some(ServiceType::Entity(_) | ServiceType::Value(Type::ComplexType(_)))) => quote!(Record),
                Some(_) => quote!(Value),
            }
        };
        let error = format_ident!("{}Error", name);
        let method = if matches!(resource, Resource::Action(..) | Resource::BoundAction(..)) { "POST" } else { "GET" };
        let restriction = annotation(annotations, term).and_then(|a| a.record.as_ref())
            .ok_or_else(|| Error::other(format!("{wire} has no {term}")))?;
        let permissions = self.permissions(restriction, &format_ident!("PERMISSIONS"))?;
        let by_key = restriction.property_value("ReadByKeyRestrictions").and_then(|p| p.record.as_ref())
            .filter(|key| key.property_value("Permissions").is_some())
            .map(|key| self.permissions(key, &format_ident!("KEY_PERMISSIONS"))).transpose()?;
        let failures = self.failures(service, &name, restriction)?;
        Ok(quote! {
            #[derive(::serde::Serialize, ::serde::Deserialize)]
            pub struct #name { #fields }
            pub type #output = #response;
            impl #name {
                pub const METHOD: &'static str = #method;
                pub const RESOURCE: &'static str = #wire;
                #permissions
                #by_key
            }
            #failures
            #collection
            impl ::odata_protocol::Operation for #name {
                type Output = #output;
                type Error = #error;
                const NAME: &'static str = #wire;
                const RESOURCE: ::odata_protocol::Resource = ::odata_protocol::Resource::#kind;
                const RESPONSE: ::odata_protocol::ResponseShape = ::odata_protocol::ResponseShape::#shape;
                fn decode_error(status: u16, code: &str, error: &::serde_json::Value) -> Option<Self::Error> {
                    #error::decode(status, code, error)
                }
            }
        })
    }
}

/// Generate independently compilable Rust libraries in deterministic schema order.
///
/// # Errors
/// Returns an error if the selected roots, types or permission records cannot be resolved.
pub fn generate_libraries(
    service: &ODataService<'_>, libraries: &Libraries,
) -> Result<BTreeMap<String, TokenStream>> {
    let rules = domain_rules(service)?;
    let references = integer_references(service)?;
    let mut sources = BTreeMap::from([(libraries.domain_values.clone(), domain_value_traits())]);
    let mut namespaces = BTreeMap::<(&String, String), TokenStream>::new();
    for (qualified, ty) in &service.types {
        if let Some(library) = libraries.types.get(&qualified.to_string()) {
            let module = Module { library, libraries };
            let fields = namespaces.entry((library, qualified.namespace.to_string())).or_default();
            fields.extend(module.model(service, *qualified, ty, rules.get(&qualified.to_string()))?);
            if let (Some(targets), ServiceType::Value(Type::TypeDefinition(number))) =
                (references.get(&qualified.to_string()), ty) {
                fields.extend(module.reference_methods(&qualified.to_string(), targets, &rules, number)?);
            }
        }
    }
    for ((library, namespace), items) in namespaces {
        let module = escaped(&to_snake(namespace));
        sources.entry(library.clone()).or_default().extend(quote!(pub mod #module { #items }));
    }
    for resource in &service.resources {
        let library = libraries.roots.get(resource.name().as_ref())
            .ok_or_else(|| Error::other(format!("unassigned resource {}", resource.name())))?;
        let module = Module { library, libraries };
        sources.entry(library.clone()).or_default().extend(module.resource(service, resource)?);
    }
    for (qualified, function) in &service.bound_functions {
        if let Some(library) = libraries.filters.get(&qualified.to_string()) {
            if !matches!(function.return_type.as_ref().map(|ret| &ret.rtype),
                Some(OneOrCollection::One(ty)) if ty.to_string() == "Edm.Boolean")
                || !matches!(function.parameters.first().map(|p| &p.ptype), Some(OneOrCollection::One(_))) {
                return Err(Error::other(format!("Expected a Boolean row predicate for {qualified}")));
            }
            let module = Module { library, libraries };
            sources.entry(library.clone()).or_default().extend(module.filter_function(service, *qualified, function)?);
        }
    }
    Ok(sources)
}

#[cfg(test)]
mod failure_tests {
    use super::*;
    use crate::compiler::SchemaBundle;
    use crate::edmx::Edmx;

    // [utest -> dsn~preserve-erp-client-domain-types~1]
    #[test]
    fn reference_numbers_convert_only_to_declared_keys_and_preserve_validation() {
        let csdl = r#"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Sales">
            <TypeDefinition Name="EntryNumber" UnderlyingType="Edm.Int32"/>
            <TypeDefinition Name="ItemNumber" UnderlyingType="Edm.Int32"/>
            <TypeDefinition Name="VendorNo" UnderlyingType="Edm.Int32"/>
            <TypeDefinition Name="BranchNo" UnderlyingType="Edm.Int32"/>
            <EntityType Name="Entry">
              <Key><PropertyRef Name="number"/></Key>
              <Property Name="number" Type="Sales.EntryNumber" Nullable="false">
                <Annotation Term="ERP.DomainRelationship" String='{"references":[
                  {"target":"Sales.Entry","members":["item"]},
                  {"target":"Sales.Entry","members":["vendor"]}]}'/>
              </Property>
              <Property Name="item" Type="Sales.ItemNumber"><Annotation Term="Validation.Minimum" Int="1"/></Property>
              <Property Name="vendor" Type="Sales.VendorNo"/>
              <Property Name="branch" Type="Sales.BranchNo"/>
            </EntityType>
            <EntityContainer Name="Service"><EntitySet Name="Entries" EntityType="Sales.Entry"/></EntityContainer>
          </Schema></edmx:DataServices></edmx:Edmx>"#;
        let bundle = SchemaBundle::new(vec![Edmx::parse(csdl).expect("CSDL parses")], vec![]);
        let service = bundle.compile_odata().expect("service compiles");
        let targets = integer_references(&service).expect("declared members resolve");
        assert_eq!(targets["Sales.EntryNumber"], BTreeSet::from(["Sales.ItemNumber".into(), "Sales.VendorNo".into()]));
        let libraries: Libraries = serde_json::from_value(serde_json::json!({
            "CodeLabels": "ERP.CodeLabels", "DomainValues": "domain_values", "EnumValue": "ERP.EnumValue",
            "OpenEnum": "ERP.openEnum", "OptionalCollection": "ERP.OptionalCollection",
            "PermissionMapping": "ERP.Security.PermissionMapping", "PermissionType": "ERP.Security.ApplicationPermission",
            "Roots": {"Entries": "sales"}, "ScalaPackage": "erp", "ScalaRuntime": "example.odata",
            "Sensitive": "ERP.sensitive", "Sparse": "ERP.sparse", "UnitPrice": "ERP.UsdUnitPrice",
            "Types": {"Sales.EntryNumber": "sales", "Sales.ItemNumber": "sales", "Sales.VendorNo": "vendors"}
        })).expect("library assignments");
        let numbers = service.types.iter().find_map(|(name, ty)| match ty {
            ServiceType::Value(Type::TypeDefinition(value)) if name.to_string() == "Sales.EntryNumber" => Some(value),
            _ => None,
        }).expect("reference type");
        let methods = Module { library: "sales", libraries: &libraries }
            .reference_methods("Sales.EntryNumber", &targets["Sales.EntryNumber"], &domain_rules(&service).expect("rules"), numbers)
            .expect("reference methods").to_string();
        assert!(methods.contains("fn try_to_item_number"));
        assert!(methods.contains("ItemNumber :: try_from"));
        assert!(methods.contains("fn to_vendor_no"));
        assert!(methods.contains("odata_rust_vendors"));
        assert!(!methods.contains("fn to_item_number"));
        assert!(!methods.contains("branch_no"));
    }

    #[test]
    fn only_the_matching_partner_supplies_the_generated_part_of_a_composite_key() {
        let csdl = r#"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Sales">
            <EntityType Name="Group">
              <Key><PropertyRef Name="account"/><PropertyRef Name="number"/></Key>
              <Property Name="account" Type="Edm.Int32" Nullable="false"/>
              <Property Name="number" Type="Edm.Int32" Nullable="false"/>
              <NavigationProperty Name="entries" Type="Collection(Sales.Entry)" ContainsTarget="true" Partner="group"/>
            </EntityType>
            <EntityType Name="Entry">
              <Key><PropertyRef Name="account"/><PropertyRef Name="groupNumber"/><PropertyRef Name="item"/></Key>
              <Property Name="account" Type="Edm.Int32" Nullable="false"/>
              <Property Name="groupNumber" Type="Edm.Int32" Nullable="false"/>
              <Property Name="item" Type="Edm.Int32" Nullable="false"/>
              <NavigationProperty Name="group" Type="Sales.Group" Partner="entries">
                <ReferentialConstraint Property="account" ReferencedProperty="account"/>
                <ReferentialConstraint Property="groupNumber" ReferencedProperty="number"/>
              </NavigationProperty>
            </EntityType>
            <EntityContainer Name="Service"><EntitySet Name="Groups" EntityType="Sales.Group"/></EntityContainer>
          </Schema></edmx:DataServices></edmx:Edmx>"#;
        let bundle = SchemaBundle::new(vec![Edmx::parse(csdl).expect("CSDL parses")], vec![]);
        let service = bundle.compile_odata().expect("service compiles");
        let parent = *service.types.keys().find(|ty| ty.to_string() == "Sales.Group").expect("group type");
        let child = service.types.iter().find_map(|(name, ty)| match ty {
            ServiceType::Entity(entity) if name.to_string() == "Sales.Entry" => Some(*entity),
            _ => None,
        }).expect("entry type");
        let generated = BTreeSet::from(["number"]);
        assert_eq!(Module::supplied_by_parent(parent, &generated, child, "group"), BTreeSet::from(["groupNumber"]));
        assert!(Module::supplied_by_parent(parent, &generated, child, "unrelated").is_empty());
        assert!(Module::supplied_by_parent(parent, &BTreeSet::new(), child, "group").is_empty());
    }

    #[test]
    fn typed_error_annotation_must_match_the_declared_failure_type() {
        let csdl = r##"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="ERP">
            <Term Name="ErrorPayloadTerm" Type="Edm.String"/>
            <Term Name="RefusalPayload" Type="ERP.Refusal"/>
            <Term Name="WrongPayload" Type="Edm.String"/>
            <ComplexType Name="Refusal"><Property Name="reason" Type="Edm.String" Nullable="false"/></ComplexType>
            <Action Name="Submit"><Annotation Term="Capabilities.OperationRestrictions"><Record>
              <PropertyValue Property="ErrorResponses"><Collection><Record>
                <PropertyValue Property="StatusCode" String="409"/>
                <Annotation Term="ERP.ErrorPayloadTerm" String="ERP.RefusalPayload"/>
                <Annotation Term="Core.Links"><Collection><Record>
                  <PropertyValue Property="rel" String="describedby"/>
                  <PropertyValue Property="href" String="#ERP.Refusal"/>
                </Record></Collection></Annotation>
              </Record></Collection></PropertyValue>
            </Record></Annotation></Action>
            <EntityContainer Name="Service"><ActionImport Name="Submit" Action="ERP.Submit"/></EntityContainer>
          </Schema></edmx:DataServices></edmx:Edmx>"##;
        let document = Edmx::parse(csdl).expect("CSDL parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("service compiles");
        let Resource::Action(_, action) = &service.resources[0] else { panic!("expected an action") };
        let restriction = annotation(&action.annotations, "Capabilities.OperationRestrictions")
            .and_then(|term| term.record.as_ref()).expect("declared restrictions");
        assert_eq!(declared_failures(&service, "Submit", restriction).unwrap(),
          vec![("409", "ERP.Refusal", Some("ERP.RefusalPayload"))]);
        let invalid = Edmx::parse(&csdl.replace("String=\"ERP.RefusalPayload\"", "String=\"ERP.WrongPayload\""))
            .expect("invalid contract has valid XML");
        let invalid_bundle = SchemaBundle::new(vec![invalid], vec![]);
        let invalid_service = invalid_bundle.compile_odata().expect("invalid annotation resolves");
        let Resource::Action(_, action) = &invalid_service.resources[0] else { panic!("expected an action") };
        let restriction = annotation(&action.annotations, "Capabilities.OperationRestrictions")
            .and_then(|term| term.record.as_ref()).expect("declared restrictions");
        assert!(declared_failures(&invalid_service, "Submit", restriction).is_err());
    }
}
