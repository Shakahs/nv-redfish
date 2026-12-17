// SPDX-License-Identifier: Apache-2.0
//! Rust bindings for the resources of an OData entity container.

use crate::compiler::service::{ODataService, Resource, ServiceType};
use crate::compiler::QualifiedName;
use crate::edmx::property::PropertyAttrs;
use crate::edmx::{Annotation, AnnotationRecord, Property, Type, TypeName};
use crate::generator::casemungler::{to_camel, to_snake};
use crate::generator::common_rust::{ident::escaped, StructFieldName};
use crate::{IsNullable, OneOrCollection};
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::io::{Error, Result};

/// Build-system placement and application vocabulary names.
#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
pub struct Libraries {
    pub roots: BTreeMap<String, String>,
    pub types: BTreeMap<String, String>,
    pub permission_type: String,
    pub optional_collection: String,
    pub sparse: String,
    pub local_date_time: String,
}

struct Module<'a> {
    library: &'a str,
    libraries: &'a Libraries,
}

fn annotation<'a>(annotations: &'a [Annotation], term: &str) -> Option<&'a Annotation> {
    annotations.iter().find(|value| value.term.to_string() == term)
}

fn flag(annotations: &[Annotation], term: &str) -> bool {
    annotation(annotations, term).and_then(|value| value.bool_value) == Some(true)
}

fn rust_name(name: &str) -> Ident {
    // Derived types and their payloads can differ by an underscore.
    escaped(&to_camel(name.replace('_', "Branch")))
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

fn records<'a>(record: &'a AnnotationRecord, name: &str) -> &'a [AnnotationRecord] {
    record.property_value(name).and_then(|value| value.collection.as_ref())
        .map_or(&[], |items| items.record.as_slice())
}

fn string<'a>(record: &'a AnnotationRecord, name: &str) -> Result<&'a str> {
    record.property_value(name).and_then(|value| value.string_value.as_deref())
        .ok_or_else(|| Error::other(format!("missing {name} in annotation record")))
}

impl Module<'_> {
    fn type_path(&self, qualified: &str) -> Result<TokenStream> {
        if qualified.starts_with("Edm.") {
            return primitive(qualified);
        }
        let owner = self.libraries.types.get(qualified)
            .ok_or_else(|| Error::other(format!("unassigned type {qualified}")))?;
        let (namespace, local) = qualified.rsplit_once('.')
            .ok_or_else(|| Error::other(format!("unqualified type {qualified}")))?;
        let module = escaped(&to_snake(namespace));
        let name = rust_name(local);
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
        Ok((if optional { quote!(Option<#value>) } else { value }, optional))
    }

    fn field(
        &self, name: StructFieldName<'_>, ty: &TypeName, nullable: Option<IsNullable>,
        navigation: bool, annotations: &[Annotation],
    ) -> Result<TokenStream> {
        let wire_name = name.rename();
        let (field, optional) = self.field_type(ty, nullable, navigation, annotations)?;
        let omit = optional.then(|| quote!(#[serde(skip_serializing_if = "Option::is_none")]));
        let binary = (ty.inner().to_string() == "Edm.Binary").then(|| {
            quote!(#[serde(with = "serde_with::As::<serde_with::base64::Base64<serde_with::base64::UrlSafe>>")])
        });
        Ok(quote!(#[serde(rename = #wire_name)] #omit #binary pub #name: #field,))
    }

    fn record(&self, name: &Ident, properties: &[Property]) -> Result<TokenStream> {
        let fields = properties.iter().map(|property| {
            let field = StructFieldName::new_property(&property.name);
            match &property.attrs {
                PropertyAttrs::StructuralProperty(p) =>
                    self.field(field, &p.ptype, p.nullable, false, &p.annotations),
                PropertyAttrs::NavigationProperty(p) =>
                    self.field(field, &p.ptype, p.nullable, true, &p.annotations),
            }
        }).collect::<Result<Vec<_>>>()?;
        Ok(quote!(pub struct #name { #(#fields)* }))
    }

    fn model(
        &self, service: &ODataService<'_>, qualified: QualifiedName<'_>, ty: &ServiceType<'_>,
    ) -> Result<TokenStream> {
        let name = rust_name(qualified.name.as_ref());
        let definition = match ty {
            ServiceType::Entity(entity) => self.record(&name, &entity.properties)?,
            ServiceType::Value(Type::TypeDefinition(scalar)) => {
                let underlying = scalar.underlying_type.to_string();
                let value = if flag(&scalar.annotations, &self.libraries.local_date_time) {
                    quote!(::jiff::civil::DateTime)
                } else {
                    primitive(&underlying)?
                };
                let decimal = (underlying == "Edm.Decimal")
                    .then(|| quote!(#[serde(with = "bigdecimal::serde::json_num")]));
                quote!(#[serde(transparent)] pub struct #name(#decimal pub #value);)
            }
            ServiceType::Value(Type::EnumType(codes)) => {
                let members = codes.members.iter().map(|member| {
                    let original = member.name.to_string();
                    let variant = escaped(&to_camel(&original));
                    quote!(#[serde(rename = #original)] #variant,)
                });
                quote!(#[derive(Copy, Eq, Hash)] pub enum #name { #(#members)* })
            }
            ServiceType::Value(Type::ComplexType(record)) if record.is_abstract.into_inner() => {
                let cases = service.types.iter().filter_map(|(child, declaration)| {
                    let ServiceType::Value(Type::ComplexType(derived)) = declaration else { return None };
                    if QualifiedName::from(derived.base_type.as_ref()?) != qualified { return None; }
                    let wire = format!("#{child}");
                    let alias = child.to_string();
                    let case = rust_name(child.name.as_ref());
                    Some(quote!(#[serde(rename = #wire, alias = #alias)] #case(Box<#case>),))
                });
                quote!(#[serde(tag = "@odata.type")] pub enum #name { #(#cases)* })
            }
            ServiceType::Value(Type::ComplexType(record)) => self.record(&name, &record.properties)?,
        };
        Ok(quote!(#[derive(Clone, Debug, PartialEq, ::serde::Serialize, ::serde::Deserialize)] #definition))
    }

    fn permissions(&self, restriction: &AnnotationRecord, member: &Ident) -> Result<TokenStream> {
        let permission = self.type_path(&self.libraries.permission_type)?;
        let alternatives = records(restriction, "Permissions").iter().map(|record| {
            let scheme = string(record, "SchemeName")?;
            let scopes = records(record, "Scopes").iter().map(|scope| {
                let value = escaped(&to_camel(string(scope, "Scope")?));
                let fields = scope.property_value("RestrictedProperties")
                    .and_then(|field| field.string_value.as_ref())
                    .map_or_else(|| quote!(None), |fields| quote!(Some(#fields)));
                Ok(quote!((#permission::#value, #fields)))
            }).collect::<Result<Vec<_>>>()?;
            if scopes.is_empty() { return Err(Error::other("empty permission scope list")); }
            Ok(quote!((#scheme, &[#(#scopes),*])))
        }).collect::<Result<Vec<_>>>()?;
        if alternatives.is_empty() { return Err(Error::other("resource has no permissions")); }
        Ok(quote! {
            pub const #member: &'static [(&'static str, &'static [(#permission, Option<&'static str>)])] =
                &[#(#alternatives),*];
        })
    }

    fn failures(&self, name: &Ident, restriction: &AnnotationRecord) -> Result<TokenStream> {
        let error = format_ident!("{}Error", name);
        let mut cases = TokenStream::new();
        for response in records(restriction, "ErrorResponses") {
            let status = string(response, "StatusCode")?;
            let links = annotation(&response.annotations, "Core.Links")
                .and_then(|a| a.collection.as_ref())
                .ok_or_else(|| Error::other(format!("{name} has no error links for {status}")))?;
            for link in &links.record {
                if string(link, "rel")? == "describedby" {
                    let qualified = string(link, "href")?.trim_start_matches('#');
                    let ty = self.type_path(qualified)?;
                    let local = qualified.rsplit('.').next().unwrap_or(qualified);
                    let case = format_ident!("Http{}{}", status, rust_name(local));
                    cases.extend(quote!(#case(#ty),));
                }
            }
        }
        Ok(quote!(#[derive(Debug)] pub enum #error { #cases }))
    }

    fn resource(&self, resource: &Resource<'_>) -> Result<TokenStream> {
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
        };
        let method = if matches!(resource, Resource::Action(..)) { "POST" } else { "GET" };
        let restriction = annotation(annotations, term).and_then(|a| a.record.as_ref())
            .ok_or_else(|| Error::other(format!("{wire} has no {term}")))?;
        let permissions = self.permissions(restriction, &format_ident!("PERMISSIONS"))?;
        let by_key = restriction.property_value("ReadByKeyRestrictions").and_then(|p| p.record.as_ref())
            .filter(|key| key.property_value("Permissions").is_some())
            .map(|key| self.permissions(key, &format_ident!("KEY_PERMISSIONS"))).transpose()?;
        let failures = self.failures(&name, restriction)?;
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
    let mut sources = BTreeMap::<String, TokenStream>::new();
    let mut namespaces = BTreeMap::<(&String, String), TokenStream>::new();
    for (qualified, ty) in &service.types {
        if let Some(library) = libraries.types.get(&qualified.to_string()) {
            let module = Module { library, libraries };
            namespaces.entry((library, qualified.namespace.to_string())).or_default()
                .extend(module.model(service, *qualified, ty)?);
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
        sources.entry(library.clone()).or_default().extend(module.resource(resource)?);
    }
    Ok(sources)
}
