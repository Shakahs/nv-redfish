//! The filter predicates the contract allows on each property.
//!
//! A property's type says what a filter can compare it by. `Capabilities.FilterRestrictions` and
//! `Capabilities.FilterFunctions` on the entity sets of its record, or on their container, take predicates away. The
//! generated constant serves every set of the record, so it allows only what all of them do.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Error;

use proc_macro2::TokenStream;
use quote::quote;

use super::odata::{allowed_values, annotation, flag, records, string};
use crate::compiler::QualifiedName;
use crate::compiler::service::{ODataService, Resource, ServiceType};
use crate::edmx::{Annotation, AnnotationRecord, EntitySet, Type, TypeName};
use crate::OneOrCollection;

const CONTAINS: &str = "contains";
const STARTS_WITH: &str = "startswith";
const ENDS_WITH: &str = "endswith";
/// Generated text searches compare both sides in lower case.
const TO_LOWER: &str = "tolower";
const FILTER_RESTRICTIONS: &str = "Capabilities.FilterRestrictions";
const FILTER_FUNCTIONS: &str = "Capabilities.FilterFunctions";

/// The predicates a filter may apply to one property.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub(super) struct Predicates {
    null: bool,
    equals: bool,
    not_equals: bool,
    one_of: bool,
    ordered: bool,
    contains: bool,
    starts_with: bool,
    ends_with: bool,
}

impl Predicates {
    const EQUALITY: Self = Self {
        null: true, equals: true, not_equals: true, one_of: true,
        ordered: false, contains: false, starts_with: false, ends_with: false,
    };
    const ORDERED: Self = Self { ordered: true, ..Self::EQUALITY };
    const TEXT: Self = Self { contains: true, starts_with: true, ends_with: true, ..Self::ORDERED };
    const NONE: Self = Self { null: false, equals: false, not_equals: false, one_of: false, ..Self::EQUALITY };

    const fn both(self, other: Self) -> Self {
        Self {
            null: self.null && other.null,
            equals: self.equals && other.equals,
            not_equals: self.not_equals && other.not_equals,
            one_of: self.one_of && other.one_of,
            ordered: self.ordered && other.ordered,
            contains: self.contains && other.contains,
            starts_with: self.starts_with && other.starts_with,
            ends_with: self.ends_with && other.ends_with,
        }
    }

    /// The predicates a value of the type can be compared by, or none for a record, a collection or a stream.
    fn of_type(service: &ODataService<'_>, ty: &TypeName, local_date_time: &str) -> Result<Self, Error> {
        let OneOrCollection::One(name) = ty else { return Ok(Self::NONE) };
        let qualified = QualifiedName::from(name);
        let primitive = match service.types.get(&qualified) {
            Some(ServiceType::Entity(_) | ServiceType::Value(Type::ComplexType(_))) => return Ok(Self::NONE),
            Some(ServiceType::Value(Type::EnumType(_))) => return Ok(Self::EQUALITY),
            Some(ServiceType::Value(Type::TypeDefinition(scalar))) => {
                if flag(&scalar.annotations, local_date_time) { return Ok(Self::ORDERED); }
                // A closed list of codes is compared by code, not searched.
                if !allowed_values(scalar)?.is_empty() { return Ok(Self::EQUALITY); }
                scalar.underlying_type.to_string()
            }
            None => name.to_string(),
        };
        Ok(match primitive.as_str() {
            "Edm.String" => Self::TEXT,
            "Edm.Boolean" | "Edm.Guid" | "Edm.Binary" => Self::EQUALITY,
            "Edm.Byte" | "Edm.SByte" | "Edm.Int16" | "Edm.Int32" | "Edm.Int64" | "Edm.Single" | "Edm.Double" | "Edm.Decimal"
            | "Edm.Date" | "Edm.DateTimeOffset" | "Edm.TimeOfDay" | "Edm.Duration" => Self::ORDERED,
            _ => Self::NONE,
        })
    }

    /// The subset `Capabilities.FilterExpressionType` names.
    fn of_expression(name: &str) -> Result<Self, Error> {
        let equals = Self { null: true, equals: true, ..Self::NONE };
        let search = Self { contains: true, starts_with: true, ends_with: true, ..Self::NONE };
        Ok(match name {
            "SingleValue" => equals,
            "MultiValue" => Self { one_of: true, ..equals },
            "SingleRange" => Self { ordered: true, ..equals },
            "MultiRange" => Self { one_of: true, ordered: true, ..equals },
            "SearchExpression" => search,
            "MultiRangeOrSearchExpression" =>
                Self { null: true, equals: true, one_of: true, ordered: true, ..search },
            other => return Err(Error::other(format!("unknown filter expression {other}"))),
        })
    }

    /// The predicates written with the functions and operators a service supports. An empty list supports all.
    fn of_functions(names: &BTreeSet<&str>) -> Self {
        if names.is_empty() { return Self::TEXT; }
        let supports = |required: &[&str]| required.iter().all(|name| names.contains(name));
        Self {
            null: supports(&["eq", "ne"]),
            equals: supports(&["eq"]),
            not_equals: supports(&["ne"]),
            one_of: supports(&["eq", "or"]),
            ordered: supports(&["lt", "le", "gt", "ge", "and"]),
            contains: supports(&[CONTAINS, TO_LOWER, "ne", "and", "not"]),
            starts_with: supports(&[STARTS_WITH, TO_LOWER]),
            ends_with: supports(&[ENDS_WITH, TO_LOWER]),
        }
    }

    /// The type stating these predicates, or None for a property no filter can compare.
    pub(super) fn marker(self) -> Option<TokenStream> {
        let Self { null, equals, not_equals, one_of, ordered, contains, starts_with, ends_with } = self;
        (equals || not_equals || one_of || ordered || contains || starts_with || ends_with).then(|| quote! {
            ::odata_protocol::Allowed<#null, #equals, #not_equals, #one_of, #ordered, #contains, #starts_with, #ends_with>
        })
    }
}

/// An entity set's own annotation, else the one its container gives every set.
fn declared<'a>(service: &'a ODataService<'_>, set: &'a EntitySet, term: &str) -> Option<&'a Annotation> {
    let suffix = format!("/{}", set.name);
    annotation(&set.annotations, term)
        .or_else(|| service.annotations.iter().filter(|(target, _)| target.ends_with(&suffix))
            .flat_map(|(_, annotations)| annotations).copied().find(|value| value.term.to_string() == term))
        .or_else(|| service.container_annotations.iter().copied().find(|value| value.term.to_string() == term))
}

fn restriction<'a>(service: &'a ODataService<'_>, set: &'a EntitySet) -> Option<&'a AnnotationRecord> {
    declared(service, set, FILTER_RESTRICTIONS).and_then(|term| term.record.as_ref())
}

fn paths<'a>(restriction: &'a AnnotationRecord, member: &str) -> &'a [String] {
    restriction.property_value(member).and_then(|value| value.collection.as_ref())
        .map_or(&[], |collection| collection.property_paths.as_slice())
}

/// Whether the set answers only filtered requests, and the properties each filter has to compare.
pub(super) fn required_filters<'a>(service: &'a ODataService<'_>, set: &'a EntitySet) -> (bool, &'a [String]) {
    let Some(restriction) = restriction(service, set) else { return (false, &[]) };
    let required = paths(restriction, "RequiredProperties");
    let filter = restriction.property_value("RequiresFilter").and_then(|value| value.bool_value) == Some(true);
    (filter || !required.is_empty(), required)
}

/// What the entity sets of one record leave of its properties' predicates.
pub(super) struct RecordPredicates<'a> {
    every: Predicates,
    restricted: BTreeMap<&'a str, Predicates>,
}

impl<'a> RecordPredicates<'a> {
    /// `types` are the record's own type and those it derives from.
    pub(super) fn read(service: &'a ODataService<'_>, types: &BTreeSet<QualifiedName<'_>>) -> Result<Self, Error> {
        let mut every = Predicates::TEXT;
        let mut restricted = BTreeMap::<&str, Predicates>::new();
        let mut restrict = |path: &'a str, left: Predicates| {
            restricted.entry(path).and_modify(|kept| *kept = kept.both(left)).or_insert(left);
        };
        for resource in &service.resources {
            let Resource::Collection(set) = resource else { continue };
            if !types.contains(&QualifiedName::from(&set.entity_type)) { continue; }
            if let Some(functions) = declared(service, set, FILTER_FUNCTIONS).and_then(|term| term.collection.as_ref()) {
                every = every.both(Predicates::of_functions(&functions.strings.iter().map(String::as_str).collect()));
            }
            let Some(restriction) = restriction(service, set) else { continue };
            if restriction.property_value("Filterable").and_then(|value| value.bool_value) == Some(false) {
                every = Predicates::NONE;
            }
            for path in paths(restriction, "NonFilterableProperties") { restrict(path, Predicates::NONE); }
            for entry in records(restriction, "FilterExpressionRestrictions") {
                let path = entry.property_value("Property").and_then(|value| value.property_path.as_deref())
                    .ok_or_else(|| Error::other(format!("{} restricts filters of an unnamed property", set.name)))?;
                restrict(path, Predicates::of_expression(string(entry, "AllowedExpressions")?)?);
            }
        }
        Ok(Self { every, restricted })
    }

    pub(super) fn of_property(
        &self, service: &ODataService<'_>, name: &str, ty: &TypeName, required: bool, local_date_time: &str,
    ) -> Result<Predicates, Error> {
        let allowed = Predicates::of_type(service, ty, local_date_time)?.both(self.every);
        let allowed = self.restricted.get(name).map_or(allowed, |restricted| allowed.both(*restricted));
        Ok(Predicates { null: allowed.null && !required, ..allowed })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::SchemaBundle;
    use crate::edmx::Edmx;

    /// The predicates left on each property of `Example.Order` when its entity set carries `annotations`.
    fn predicates(annotations: &str) -> BTreeMap<String, Predicates> {
        let document = Edmx::parse(&format!(r#"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Example">
            <EnumType Name="State"><Member Name="Open"/></EnumType>
            <TypeDefinition Name="Reference" UnderlyingType="Edm.String"/>
            <EntityType Name="Order"><Key><PropertyRef Name="number"/></Key>
              <Property Name="number" Type="Edm.Int32" Nullable="false"/>
              <Property Name="reference" Type="Example.Reference"/>
              <Property Name="state" Type="Example.State"/>
              <Property Name="lines" Type="Collection(Edm.String)"/>
            </EntityType>
            <EntityContainer Name="Service"><EntitySet Name="Orders" EntityType="Example.Order">{annotations}</EntitySet></EntityContainer>
          </Schema></edmx:DataServices></edmx:Edmx>"#)).expect("CSDL parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let Some(Resource::Collection(set)) = service.resources.first() else { panic!("expected an entity set") };
        let order = QualifiedName::from(&set.entity_type);
        let allowed = RecordPredicates::read(&service, &BTreeSet::from([order])).expect("the restrictions are readable");
        let Some(ServiceType::Entity(entity)) = service.types.get(&order) else { panic!("expected an entity type") };
        entity.properties.iter().map(|property| {
            let crate::edmx::property::PropertyAttrs::StructuralProperty(structural) = &property.attrs else {
                panic!("expected a structural property")
            };
            let name = property.name.to_string();
            let left = allowed.of_property(&service, &name, &structural.ptype, name == "number", "ERP.localDateTimeFormat")
                .expect("the type is declared");
            (name, left)
        }).collect()
    }

    fn restricted(members: &str) -> BTreeMap<String, Predicates> {
        predicates(&format!(r#"<Annotation Term="Capabilities.FilterRestrictions"><Record>{members}</Record></Annotation>"#))
    }

    #[test]
    fn the_type_of_a_property_says_how_it_compares() {
        let every = predicates("");
        assert_eq!(every["number"], Predicates { null: false, ..Predicates::ORDERED });
        assert_eq!(every["reference"], Predicates::TEXT);
        assert_eq!(every["state"], Predicates::EQUALITY);
        assert!(every["lines"].marker().is_none());
    }

    #[test]
    fn filter_restrictions_take_predicates_away() {
        assert!(restricted(r#"<PropertyValue Property="Filterable" Bool="false"/>"#)
            .values().all(|left| left.marker().is_none()));
        let named = restricted(r#"<PropertyValue Property="NonFilterableProperties"><Collection>
            <PropertyPath>reference</PropertyPath></Collection></PropertyValue>"#);
        assert!(named["reference"].marker().is_none());
        assert_eq!(named["state"], Predicates::EQUALITY);
        let single = restricted(r#"<PropertyValue Property="FilterExpressionRestrictions"><Collection><Record>
            <PropertyValue Property="Property" PropertyPath="reference"/>
            <PropertyValue Property="AllowedExpressions" String="SingleValue"/></Record></Collection></PropertyValue>"#);
        assert_eq!(single["reference"], Predicates { null: true, equals: true, ..Predicates::NONE });
    }

    #[test]
    fn supported_functions_limit_every_property() {
        let left = predicates(r#"<Annotation Term="Capabilities.FilterFunctions"><Collection>
            <String>eq</String><String>startswith</String><String>tolower</String></Collection></Annotation>"#);
        assert_eq!(left["reference"], Predicates { equals: true, starts_with: true, ..Predicates::NONE });
        assert_eq!(left["number"], Predicates { equals: true, ..Predicates::NONE });
    }
}
