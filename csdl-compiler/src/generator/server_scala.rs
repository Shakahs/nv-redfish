// SPDX-License-Identifier: Apache-2.0
//! Scala bindings for a service that answers an OData entity container through Apache Olingo.

use crate::compiler::service::{ODataService, Resource, ServiceType};
use crate::compiler::QualifiedName;
use crate::edmx::annotation::PropertyValue;
use crate::edmx::property::PropertyAttrs;
use crate::edmx::entity_type::Key;
use crate::edmx::{Action, Annotation, AnnotationRecord, ComplexType, EnumType, Property, Type, TypeDefinition, TypeName};
use crate::generator::client_rust::odata::{
    annotation, declared_failures, declared_permissions, flag, records, string, Libraries,
};
use crate::{IsNullable, OneOrCollection};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::convert::TryFrom as _;
use std::fmt::Write as _;
use std::io::{Error, Result};

/// The library that maps every resource of the service to its permissions.
const OPERATION_PERMISSIONS: &str = "operation_permissions";

/// A JVM method has at most 255 parameter slots, and an instance method uses one for its receiver.
const MAXIMUM_CONSTRUCTOR_FIELDS: usize = 253;

struct Field<'a> {
    name: &'a str,
    ty: String,
}

/// The server's own mapping of CSDL types to Scala, which the CSDL does not state.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScalaRegistry {
    /// The Scala type of each CSDL type, by the CSDL type's qualified name.
    types: BTreeMap<String, ScalaType>,
    /// How each entity type that an operation takes or answers maps to a managed JPA entity.
    records: BTreeMap<String, Persistence>,
}

/// The managed JPA entity for one CSDL entity type.
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Persistence {
    /// The JPA entity class.
    entity: String,
}

/// One operation's domain handler declaration and its typed OData entry point.
struct ServedAction {
    handler: String,
    action: String,
    /// The entry that serves the operation through the contract. An action taking a decoded JPA entity has none:
    /// Exxcellent discovers it on that entity.
    contract: Option<String>,
}

/// What a served operation answers.
enum ServedAnswer {
    /// The registered JPA entity type.
    Entity(Persistence),
    /// One complex value, answered as Olingo's complex value.
    Complex { ty: String, contract: String },
    /// A collection of complex values.
    Complexes { ty: String, contract: String },
}

/// The handler method of an action: its name with a lower-case first letter.
fn handler_name(action: &str) -> String {
    let mut letters = action.chars();
    letters.next().map_or_else(String::new, |first| first.to_lowercase().chain(letters).collect())
}

/// The registry and Scala library metadata may already spell an absolute reference with `_root_`.
fn root_qualified_name(name: &str) -> String {
    format!("_root_.{}", name.trim_start_matches("_root_."))
}

struct Generator<'a> {
    service: &'a ODataService<'a>,
    libraries: &'a Libraries,
    sessions: BTreeSet<&'a str>,
    /// The Scala type of each CSDL type, by the CSDL type's qualified name.
    registry: &'a BTreeMap<String, ScalaType>,
    /// How each entity type maps to a managed JPA entity, by its qualified name.
    records: &'a BTreeMap<String, Persistence>,
}

/// The registry's entry for one CSDL type.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ScalaType {
    /// The Scala type's fully qualified name.
    #[serde(rename = "type")]
    scala: String,
    /// The generated model holds the Scala type itself and declares no class for the CSDL type.
    #[serde(default)]
    held: bool,
    /// The domain function from the stated value to the domain value.
    read: Option<String>,
    /// The domain function from the stated value to the domain value, or to the reason it is refused.
    parse: Option<String>,
    /// The domain function from the domain value to the stated value.
    write: Option<String>,
    /// The Scala record holding a complex type's properties, which `read` or `parse` takes and `write` answers.
    record: Option<String>,
    /// The Scala type of each member of a complex type's `kind` property.
    #[serde(default)]
    cases: BTreeMap<String, KindCase>,
}

/// The Scala type one kind of a complex type converts to.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct KindCase {
    /// The case's fully qualified name, which ends in `.type` for a case without data.
    #[serde(rename = "type")]
    scala: String,
    /// The properties that hold this kind's data, named as the case's fields. The others are absent.
    #[serde(default)]
    properties: BTreeSet<String>,
    /// The properties holding data the case itself may leave absent.
    #[serde(default)]
    optional: BTreeSet<String>,
}

/// The property that names which kind a complex type holds.
const KIND: &str = "kind";

impl ScalaType {
    /// The entry states the domain's own functions rather than a type whose fields correspond to the model's.
    fn refined(&self) -> bool {
        self.read.is_some() || self.parse.is_some() || self.write.is_some()
    }
}

/// Check that the cases of an entry are the members of the type's `kind` and account for each of its other properties.
fn check_cases(service: &ODataService<'_>, name: &str, declared: &ServiceType<'_>, entry: &ScalaType) -> Result<()> {
    let ServiceType::Value(Type::ComplexType(record)) = declared else {
        return Err(Error::other(format!("{name} is no complex type, so the Scala registry gives it no cases")));
    };
    let mut kinds = None;
    let mut held = BTreeSet::new();
    for property in &record.properties {
        let field = property.name.inner().inner();
        match &property.attrs {
            PropertyAttrs::StructuralProperty(kind) if field.as_str() == KIND =>
                kinds = service.types.get(&QualifiedName::from(kind.ptype.inner())),
            _ => { held.insert(field.as_str()); }
        }
    }
    let Some(ServiceType::Value(Type::EnumType(kinds))) = kinds else {
        return Err(Error::other(format!("{name} has no enumerated {KIND} property for its cases")));
    };
    if !kinds.members.iter().map(|member| member.name.to_string()).collect::<BTreeSet<_>>().iter().eq(entry.cases.keys()) {
        return Err(Error::other(format!("the cases of {name} are not the members of its {KIND}")));
    }
    if entry.cases.values().flat_map(|case| &case.properties).map(String::as_str).collect::<BTreeSet<_>>() != held {
        return Err(Error::other(format!("the cases of {name} do not hold exactly its other properties")));
    }
    for case in entry.cases.values() {
        if !case.optional.is_subset(&case.properties) {
            return Err(Error::other(format!("the optional properties of {name} are not data of its cases")));
        }
    }
    Ok(())
}

/// Check that every entry of the registry fits the type the CSDL declares under its name.
// [impl -> dsn~register-scala-domain-types~3]
fn check_registry(service: &ODataService<'_>, registry: &ScalaRegistry) -> Result<()> {
    let declared = service.types.iter().map(|(name, declared)| (name.to_string(), declared)).collect::<BTreeMap<_, _>>();
    for (name, entry) in &registry.types {
        let Some(declared) = declared.get(name) else {
            return Err(Error::other(format!("the Scala registry names {name}, which the CSDL does not declare")));
        };
        if entry.read.is_some() && entry.parse.is_some() {
            return Err(Error::other(format!("the Scala registry gives {name} both a read and a parse function")));
        }
        if entry.refined() && entry.record.is_none() && !matches!(declared, ServiceType::Value(Type::TypeDefinition(_))) {
            return Err(Error::other(format!("{name} is no type definition, so the Scala registry gives it no functions")));
        }
        if !entry.cases.is_empty() {
            check_cases(service, name, declared, entry)?;
        }
    }
    for name in registry.records.keys() {
        if !matches!(declared.get(name), Some(ServiceType::Entity(_))) {
            return Err(Error::other(format!("the Scala registry stores {name}, which the CSDL declares as no entity type")));
        }
    }
    Ok(())
}

/// Which way a generated conversion runs.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Direction {
    /// From the generated model to the Scala domain type: what a request states.
    Read,
    /// From the Scala domain type to the generated model: what an operation answers.
    Write,
}

fn primitive(name: &str) -> Result<&'static str> {
    Ok(match name {
        "Edm.String" => "String",
        "Edm.Int16" => "Short",
        "Edm.Int32" => "Int",
        "Edm.Int64" => "Long",
        "Edm.Decimal" => "BigDecimal",
        "Edm.Double" => "Double",
        "Edm.Boolean" => "Boolean",
        "Edm.Date" => "java.time.LocalDate",
        "Edm.DateTimeOffset" => "java.time.Instant",
        "Edm.Binary" => "Vector[Byte]",
        _ => return Err(Error::other(format!("unsupported EDM primitive {name}"))),
    })
}

/// The contract states the kinds of a value with an enumeration, never with derived complex types.
// [impl -> dsn~state-kinds-without-unions~1]
pub(crate) fn refuse_inheritance(name: &str, record: &ComplexType) -> Result<()> {
    if record.is_abstract.into_inner() || record.base_type.is_some() {
        return Err(Error::other(format!("{name} is an abstract or derived complex type; state its kinds with an enumeration")));
    }
    Ok(())
}

fn local_name(qualified: &str) -> &str {
    qualified.rsplit('.').next().unwrap_or(qualified)
}

fn variant_name(member: &str) -> String {
    let mut letters = member.chars();
    letters.next().map_or_else(String::new, |first| first.to_uppercase().chain(letters).collect())
}

/// The names of the security schemes whose key travels in a session cookie.
fn session_schemes<'a>(service: &'a ODataService<'a>) -> Result<BTreeSet<&'a str>> {
    let mut sessions = BTreeSet::new();
    let schemes = service.container_annotations.iter()
        .filter(|term| term.term.to_string() == "Authorization.Authorizations")
        .filter_map(|term| term.collection.as_ref());
    for scheme in schemes.flat_map(|schemes| &schemes.record) {
        let cookie = scheme.property_value("Location").is_some_and(|location| {
            location.enum_members().any(|member| member.mname.to_string() == "Cookie")
        });
        if cookie && scheme.record_type.as_deref() == Some("Authorization.ApiKey") {
            sessions.insert(string(scheme, "Name")?);
        }
    }
    Ok(sessions)
}

impl Generator<'_> {
    fn runtime(&self, name: &str) -> String {
        root_qualified_name(&format!("{}.{name}", self.libraries.scala_runtime))
    }

    fn type_name(&self, qualified: &str) -> Result<String> {
        if qualified.starts_with("Edm.") {
            return primitive(qualified).map(ToOwned::to_owned);
        }
        if !self.libraries.types.contains_key(qualified) {
            return Err(Error::other(format!("unassigned type {qualified}")));
        }
        if let Some(entry) = self.registry.get(qualified).filter(|entry| entry.held) {
            return Ok(root_qualified_name(&entry.scala));
        }
        Ok(root_qualified_name(&format!("{}.{qualified}", self.libraries.scala_package)))
    }

    /// The Scala domain type the registry names for a CSDL type.
    fn domain(&self, qualified: &str) -> Result<String> {
        self.registry.get(qualified).map(|entry| root_qualified_name(&entry.scala))
            .ok_or_else(|| Error::other(format!("{qualified} is not in the Scala registry")))
    }

    /// The Scala domain type of a property's item type.
    fn item_domain(&self, ty: &TypeName) -> Result<String> {
        let item_type = ty.inner().to_string();
        if item_type.starts_with("Edm.") { primitive(&item_type).map(ToOwned::to_owned) } else { self.domain(&item_type) }
    }

    /// Whether the type is an open enumeration, whose domain library may hold a member the contract does not declare.
    fn open_enum(&self, qualified: &str) -> Option<&EnumType> {
        match self.declared(qualified) {
            Some(ServiceType::Value(Type::EnumType(codes))) if flag(&codes.annotations, &self.libraries.open_enum) => Some(codes),
            _ => None,
        }
    }

    /// Write an open enumeration where its property may be absent: a member the contract does not declare is left out.
    fn open_enum_write(&self, qualified: &str, value: &str) -> Result<String> {
        let Some(codes) = self.open_enum(qualified) else {
            return Err(Error::other(format!("{qualified} is no open enumeration")));
        };
        let domain = self.domain(qualified)?;
        let contract = self.type_name(qualified)?;
        let cases = codes.members.iter().map(|member| {
            let member = member.name.to_string();
            format!("      case {domain}.`{}` => Some({contract}.`{member}`)\n", variant_name(&member))
        }).collect::<String>();
        Ok(format!("({value}) match {{\n{cases}      case _: {domain}.`$Unknown` => None\n    }}"))
    }

    /// The contract conversion of one collection item and the Scala type that item converts to.
    fn read_collection(&self, ty: &TypeName, annotations: &[Annotation]) -> Result<(String, String)> {
        let item_type = ty.inner().to_string();
        let item_domain = self.item_domain(ty)?;
        let item = if flag(annotations, &self.libraries.sparse) {
            format!("value.fold[Either[String, Option[{item_domain}]]](Right(None))(item => ({}).map(Some(_)))",
                self.read_value(&item_type, "item")?)
        } else { self.read_value(&item_type, "item")? };
        let converted = if flag(annotations, &self.libraries.sparse) { format!("Option[{item_domain}]") } else { item_domain };
        Ok((converted, item))
    }

    fn read_sequence(converted: &str, item: &str, source: &str) -> String {
        format!("{source}.foldLeft(Right(List.empty): Either[String, List[{converted}]]) {{ (values, item) =>\n        for {{ accumulated <- values\n              converted <- {item} }} yield accumulated :+ converted\n      }}")
    }

    /// The contract conversion of one collection item, and whether it is an open enumeration left out when it has no
    /// declared member.
    fn write_collection_item(&self, ty: &TypeName, annotations: &[Annotation]) -> Result<(bool, String)> {
        let item_type = ty.inner().to_string();
        let open = self.open_enum(&item_type).is_some();
        if flag(annotations, &self.libraries.sparse) {
            let item = if open {
                format!("item.flatMap(value => {})", self.open_enum_write(&item_type, "value")?)
            } else {
                format!("item.map(value => {})", self.write_value(&item_type, "value")?)
            };
            Ok((open, item))
        } else {
            let item = if open { self.open_enum_write(&item_type, "item")? } else { self.write_value(&item_type, "item")? };
            Ok((open, item))
        }
    }

    /// The contract conversion of a collection from `source`.
    fn write_collection_values(&self, ty: &TypeName, annotations: &[Annotation], source: &str) -> Result<String> {
        let (open, item) = self.write_collection_item(ty, annotations)?;
        if open && !flag(annotations, &self.libraries.sparse) {
            Ok(format!("{source}.flatMap(item => {item}).toVector"))
        } else {
            Ok(format!("{source}.map(item => {item}).toVector"))
        }
    }

    /// Every type a conversion of `root` reaches through properties, `root` included.
    fn reach(&self, root: &str, reached: &mut BTreeSet<String>) -> Result<()> {
        if root.starts_with("Edm.") || !reached.insert(root.to_owned()) {
            return Ok(());
        }
        let properties = match self.declared(root) {
            Some(ServiceType::Entity(entity)) => &entity.properties,
            Some(ServiceType::Value(Type::ComplexType(record))) => &record.properties,
            _ => return Ok(()),
        };
        let cased = self.registry.get(root).is_some_and(|entry| !entry.cases.is_empty());
        for property in properties {
            // The registry's cases stand for the kind.
            if cased && property.name.inner().inner().as_str() == KIND { continue; }
            let ty = match &property.attrs {
                PropertyAttrs::StructuralProperty(p) => p.ptype.inner().to_string(),
                PropertyAttrs::NavigationProperty(p) => p.ptype.inner().to_string(),
            };
            self.reach(&ty, reached)?;
        }
        Ok(())
    }

    // [impl -> req~eliminate-chimney~1, req~compile-odata-with-nv-redfish~3, dsn~register-scala-domain-types~3]
    /// Read one stated CSDL value through its registered domain type and functions.
    fn read_value(&self, qualified: &str, stated: &str) -> Result<String> {
        if qualified.starts_with("Edm.") {
            return Ok(format!("Right({stated})"));
        }
        let entry = self.registry.get(qualified).ok_or_else(|| Error::other(format!("{qualified} is not in the Scala registry")))?;
        let (domain, contract) = (self.domain(qualified)?, self.type_name(qualified)?);
        if entry.held {
            return Ok(format!("Right({stated})"));
        }
        match self.declared(qualified) {
            Some(ServiceType::Value(Type::TypeDefinition(_))) => {
                let value = format!("{stated}.value");
                if let Some(parse) = &entry.parse {
                    Ok(format!("{}({value})", root_qualified_name(parse)))
                } else if let Some(read) = &entry.read {
                    Ok(format!("Right({}({value}))", root_qualified_name(read)))
                } else if entry.refined() {
                    Err(Error::other(format!("the Scala registry gives {qualified} no read function")))
                } else {
                    Ok(format!("Right({domain}({value}))"))
                }
            }
            Some(ServiceType::Value(Type::EnumType(codes))) => {
                let cases = codes.members.iter().map(|member| {
                    let member = member.name.to_string();
                    format!("      case {contract}.`{member}` => Right({domain}.`{}`)\n", variant_name(&member))
                }).collect::<String>();
                Ok(format!("({stated}) match {{\n{cases}    }}"))
            }
            Some(ServiceType::Value(Type::ComplexType(record))) => {
                if !entry.cases.is_empty() {
                    return self.read_cases(qualified, entry, &domain, record, stated);
                }
                let target = entry.record.as_deref().unwrap_or(&domain);
                let fields = self.read_properties(&record.properties, stated)?;
                let constructed = format!("{}({})", root_qualified_name(target), fields.0);
                let expression = match fields.1 {
                    Some(for_body) => for_body(constructed),
                    None => format!("Right({constructed})"),
                };
                let expression = if let Some(parse) = &entry.parse {
                    format!("({expression}).flatMap(value => {}(value))", root_qualified_name(parse))
                } else if let Some(read) = &entry.read {
                    format!("({expression}).map(value => {}(value))", root_qualified_name(read))
                } else if entry.record.is_some() {
                    return Err(Error::other(format!("the Scala registry gives {qualified} no read function")));
                } else {
                    expression
                };
                Ok(expression)
            }
            Some(ServiceType::Entity(entity)) => {
                let properties = entity.properties.iter().filter(|property| matches!(&property.attrs, PropertyAttrs::StructuralProperty(_)));
                let fields = self.read_properties(properties, stated)?;
                let constructed = format!("{}({})", root_qualified_name(&domain), fields.0);
                Ok(match fields.1 {
                    Some(wrap) => wrap(constructed),
                    None => format!("Right({constructed})"),
                })
            }
            _ => Err(Error::other(format!("{qualified} is not a readable CSDL value"))),
        }
    }

    // [impl -> req~eliminate-chimney~1, req~compile-odata-with-nv-redfish~3, dsn~register-scala-domain-types~3]
    /// Write one registered domain value in the published CSDL shape.
    fn write_value(&self, qualified: &str, value: &str) -> Result<String> {
        if qualified.starts_with("Edm.") {
            return Ok(value.to_owned());
        }
        let entry = self.registry.get(qualified).ok_or_else(|| Error::other(format!("{qualified} is not in the Scala registry")))?;
        let contract = self.type_name(qualified)?;
        if entry.held {
            return Ok(value.to_owned());
        }
        match self.declared(qualified) {
            Some(ServiceType::Value(Type::TypeDefinition(_))) => {
                let stated = if let Some(write) = &entry.write {
                    format!("{}({value})", root_qualified_name(write))
                } else if entry.refined() {
                    return Err(Error::other(format!("the Scala registry gives {qualified} no write function")));
                } else {
                    format!("{value}.value")
                };
                Ok(format!("{contract}({stated})"))
            }
            Some(ServiceType::Value(Type::EnumType(codes))) => {
                if flag(&codes.annotations, &self.libraries.open_enum) {
                    return Err(Error::other(format!(
                        "the open enumeration {qualified} is written only where its property may be absent")));
                }
                let domain = self.domain(qualified)?;
                let cases = codes.members.iter().map(|member| {
                    let member = member.name.to_string();
                    format!("      case {domain}.`{}` => {contract}.`{member}`\n", variant_name(&member))
                }).collect::<String>();
                Ok(format!("({value}) match {{\n{cases}    }}"))
            }
            Some(ServiceType::Value(Type::ComplexType(record))) => {
                if !entry.cases.is_empty() {
                    return self.write_cases(qualified, entry, &contract, record, value);
                }
                let source = if let Some(write) = &entry.write {
                    format!("{}({value})", root_qualified_name(write))
                } else if entry.record.is_some() {
                    return Err(Error::other(format!("the Scala registry gives {qualified} no write function")));
                } else {
                    value.to_owned()
                };
                let fields = self.write_properties(&record.properties, &source)?;
                Ok(format!("{}({fields})", root_qualified_name(&contract)))
            }
            _ => Err(Error::other(format!("{qualified} is not a writable CSDL value"))),
        }
    }

    fn read_properties<'p>(&self, properties: impl IntoIterator<Item = &'p Property>, stated: &str) -> Result<(String, Option<Box<dyn Fn(String) -> String>>)> {
        let mut names = Vec::new();
        let mut bindings = Vec::new();
        for property in properties {
            let name = property.name.inner().inner();
            let PropertyAttrs::StructuralProperty(attributes) = &property.attrs else {
                return Err(Error::other(format!("{} has a navigation property that cannot be converted as a complex value", property.name)));
            };
            let local = format!("read{}", variant_name(name));
            let expression = self.read_field(&attributes.ptype, attributes.nullable, &attributes.annotations, &format!("{stated}.`{name}`"))?;
            names.push(format!("`{name}` = {local}"));
            bindings.push(format!("{local} <- {expression}"));
        }
        let wrap = if bindings.is_empty() { None } else {
            Some(Box::new(move |constructed: String| format!("for {{ {} }} yield {constructed}", bindings.join("\n      "))) as Box<dyn Fn(String) -> String>)
        };
        Ok((names.join(", "), wrap))
    }

    fn read_field(&self, ty: &TypeName, nullable: Option<IsNullable>, annotations: &[Annotation], stated: &str) -> Result<String> {
        let item_type = ty.inner().to_string();
        let item_domain = self.item_domain(ty)?;
        match ty {
            OneOrCollection::One(_) => {
                if nullable.is_none_or(IsNullable::into_inner) {
                    let read = self.read_value(&item_type, "value")?;
                    Ok(format!("{stated}.fold[Either[String, Option[{item_domain}]]](Right(None))(value => ({read}).map(Some(_)))"))
                } else { Ok(self.read_value(&item_type, stated)?) }
            }
            OneOrCollection::Collection(_) => {
                let (converted, item) = self.read_collection(ty, annotations)?;
                if flag(annotations, &self.libraries.optional_collection) {
                    let sequence = Self::read_sequence(&converted, &item, "values");
                    Ok(format!("{stated}.fold[Either[String, Option[List[{converted}]]]](Right(None))(values => ({sequence}).map(Some(_)))"))
                } else { Ok(Self::read_sequence(&converted, &item, stated)) }
            }
        }
    }

    fn write_properties(&self, properties: &[Property], value: &str) -> Result<String> {
        properties.iter().map(|property| {
            let name = property.name.inner().inner();
            let PropertyAttrs::StructuralProperty(attributes) = &property.attrs else {
                return Err(Error::other(format!("{} has a navigation property that cannot be converted as a complex value", property.name)));
            };
            Ok(format!("`{name}` = {}", self.write_field(&attributes.ptype, attributes.nullable, &attributes.annotations, &format!("{value}.`{name}`"))?))
        }).collect::<Result<Vec<_>>>().map(|fields| fields.join(", "))
    }

    fn write_field(&self, ty: &TypeName, nullable: Option<IsNullable>, annotations: &[Annotation], value: &str) -> Result<String> {
        let item_type = ty.inner().to_string();
        match ty {
            OneOrCollection::One(_) => {
                let open = self.open_enum(&item_type).is_some();
                if nullable.is_none_or(IsNullable::into_inner) {
                    if open {
                        Ok(format!("{value}.flatMap(item => {})", self.open_enum_write(&item_type, "item")?))
                    } else { Ok(format!("{value}.map(item => {})", self.write_value(&item_type, "item")?)) }
                } else if open {
                    Err(Error::other(format!(
                        "the open enumeration {item_type} is required, so an unrecognized value cannot be absent")))
                } else { Ok(self.write_value(&item_type, value)?) }
            }
            OneOrCollection::Collection(_) => {
                if flag(annotations, &self.libraries.optional_collection) {
                    Ok(format!("{value}.map(items => {})", self.write_collection_values(ty, annotations, "items")?))
                } else { self.write_collection_values(ty, annotations, value) }
            }
        }
    }

    fn read_cases(&self, qualified: &str, entry: &ScalaType, domain: &str, record: &ComplexType, stated: &str) -> Result<String> {
        let kind_type = record.properties.iter().find_map(|property| {
            (property.name.inner().inner().as_str() == KIND).then(|| match &property.attrs {
                PropertyAttrs::StructuralProperty(attributes) => self.type_name(&attributes.ptype.inner().to_string()).ok(),
                PropertyAttrs::NavigationProperty(_) => None,
            }).flatten()
        }).ok_or_else(|| Error::other(format!("{qualified} has no kind property")))?;
        let mut cases = String::new();
        for (member, case) in &entry.cases {
            let constant = format!("{kind_type}.`{}`", variant_name(member));
            let scala = case.scala.strip_suffix(".type").unwrap_or(&case.scala);
            let scala = root_qualified_name(scala);
            let mut foreign = Vec::new();
            for property in &record.properties {
                let name = property.name.inner().inner();
                if name == KIND || case.properties.contains(name) { continue; }
                foreign.push(match &property.attrs {
                    PropertyAttrs::StructuralProperty(attributes) => match &attributes.ptype {
                        OneOrCollection::Collection(_) if !flag(&attributes.annotations, &self.libraries.optional_collection) =>
                            format!("Option.when({stated}.`{name}`.nonEmpty)(\"{name}\")"),
                        OneOrCollection::One(_) if !attributes.nullable.is_none_or(IsNullable::into_inner) =>
                            return Err(Error::other(format!(
                                "{qualified}/{name} is required, so another kind cannot leave it absent"))),
                        _ => format!("{stated}.`{name}`.map(_ => \"{name}\")"),
                    },
                    PropertyAttrs::NavigationProperty(_) => format!("{stated}.`{name}`.map(_ => \"{name}\")"),
                });
            }
            let invalid = if foreign.is_empty() { "None".to_owned() } else {
                format!("List[Option[String]]({}).flatten.headOption", foreign.join(", "))
            };
            let mut names = Vec::new();
            let mut bindings = Vec::new();
            for property in &record.properties {
                let name = property.name.inner().inner();
                if !case.properties.contains(name) { continue; }
                let PropertyAttrs::StructuralProperty(attributes) = &property.attrs else {
                    return Err(Error::other(format!("{qualified}/{name} is a navigation property")));
                };
                let optional = case.optional.contains(name);
                let target = format!("{stated}.`{name}`");
                let expression = match &attributes.ptype {
                    OneOrCollection::One(ty) => {
                        let nullable = attributes.nullable.is_none_or(IsNullable::into_inner);
                        if optional {
                            if !nullable {
                                return Err(Error::other(format!(
                                    "{qualified}/{name} is optional in its case, so the contract must allow it to be absent")));
                            }
                            self.read_field(&attributes.ptype, attributes.nullable, &attributes.annotations, &target)?
                        } else if nullable {
                            let item_type = ty.to_string();
                            let item_domain = if item_type.starts_with("Edm.") {
                                primitive(&item_type)?.to_owned()
                            } else { self.domain(&item_type)? };
                            let read = self.read_value(&item_type, "value")?;
                            format!("{target}.fold[Either[String, {item_domain}]](Left(\"{member} states no {name}\"))(value => {read})")
                        } else {
                            self.read_field(&attributes.ptype, attributes.nullable, &attributes.annotations, &target)?
                        }
                    }
                    OneOrCollection::Collection(_) => {
                        let optional_collection = flag(&attributes.annotations, &self.libraries.optional_collection);
                        if optional {
                            if !optional_collection {
                                return Err(Error::other(format!(
                                    "{qualified}/{name} is optional in its case, so the contract must allow it to be absent")));
                            }
                            self.read_field(&attributes.ptype, attributes.nullable, &attributes.annotations, &target)?
                        } else {
                            let (converted, item) = self.read_collection(&attributes.ptype, &attributes.annotations)?;
                            if optional_collection {
                                let sequence = Self::read_sequence(&converted, &item, "values");
                                format!("{target}.fold[Either[String, List[{converted}]]](Left(\"{member} states no {name}\"))(values => {sequence})")
                            } else {
                                Self::read_sequence(&converted, &item, &target)
                            }
                        }
                    }
                };
                let local = format!("read{}", variant_name(name));
                names.push(format!("`{name}` = {local}"));
                bindings.push(format!("{local} <- {expression}"));
            }
            let read = if names.is_empty() {
                format!("Right({scala})")
            } else {
                format!("for {{ {} }} yield {scala}({})", bindings.join("\n      "), names.join(", "))
            };
            let _ = writeln!(cases, "      case {constant} => {invalid}.fold[Either[String, {domain}]]({read})(name => Left(s\"{member} states no $name\"))");
        }
        Ok(format!("({stated}.`{KIND}`) match {{\n{cases}    }}"))
    }

    fn write_cases(&self, qualified: &str, entry: &ScalaType, contract: &str, record: &ComplexType, value: &str) -> Result<String> {
        let kind_type = record.properties.iter().find_map(|property| {
            (property.name.inner().inner().as_str() == KIND).then(|| match &property.attrs {
                PropertyAttrs::StructuralProperty(attributes) => self.type_name(&attributes.ptype.inner().to_string()).ok(),
                PropertyAttrs::NavigationProperty(_) => None,
            }).flatten()
        }).ok_or_else(|| Error::other(format!("{qualified} has no kind property")))?;
        let mut cases = String::new();
        for (member, case) in &entry.cases {
            let constant = format!("{kind_type}.`{}`", variant_name(member));
            let scala = case.scala.strip_suffix(".type").unwrap_or(&case.scala);
            let scala = root_qualified_name(scala);
            let mut fields = vec![format!("`{KIND}` = {constant}")];
            for property in &record.properties {
                let name = property.name.inner().inner();
                if name == KIND { continue; }
                let field = if case.properties.contains(name) {
                    let PropertyAttrs::StructuralProperty(attributes) = &property.attrs else {
                        return Err(Error::other(format!("{qualified}/{name} is a navigation property")));
                    };
                    let target = format!("value.`{name}`");
                    let optional = case.optional.contains(name);
                    let optional_collection = flag(&attributes.annotations, &self.libraries.optional_collection);
                    match &attributes.ptype {
                        OneOrCollection::One(ty) => {
                            let nullable = attributes.nullable.is_none_or(IsNullable::into_inner);
                            if optional {
                                if !nullable {
                                    return Err(Error::other(format!(
                                        "{qualified}/{name} is optional in its case, so the contract must allow it to be absent")));
                                }
                                self.write_field(&attributes.ptype, attributes.nullable, &attributes.annotations, &target)?
                            } else {
                                let item_type = ty.to_string();
                                let open = self.open_enum(&item_type).is_some();
                                if nullable {
                                    if open { self.open_enum_write(&item_type, &target)? }
                                    else { format!("Some({})", self.write_value(&item_type, &target)?) }
                                } else if open {
                                    return Err(Error::other(format!(
                                        "the open enumeration {item_type} is required, so an unrecognized value cannot be absent")));
                                } else {
                                    self.write_value(&item_type, &target)?
                                }
                            }
                        }
                        OneOrCollection::Collection(_) => {
                            if optional {
                                if !optional_collection {
                                    return Err(Error::other(format!(
                                        "{qualified}/{name} is optional in its case, so the contract must allow it to be absent")));
                                }
                                self.write_field(&attributes.ptype, attributes.nullable, &attributes.annotations, &target)?
                            } else {
                                let values = self.write_collection_values(&attributes.ptype, &attributes.annotations, &target)?;
                                if optional_collection { format!("Some({values})") } else { values }
                            }
                        }
                    }
                } else {
                    match &property.attrs {
                        PropertyAttrs::StructuralProperty(attributes) => match &attributes.ptype {
                            OneOrCollection::Collection(_) if !flag(&attributes.annotations, &self.libraries.optional_collection) =>
                                "Vector.empty".to_owned(),
                            OneOrCollection::One(_) if !attributes.nullable.is_none_or(IsNullable::into_inner) =>
                                return Err(Error::other(format!(
                                    "{qualified}/{name} is required, so another kind cannot leave it absent"))),
                            _ => "None".to_owned(),
                        },
                        PropertyAttrs::NavigationProperty(_) => "None".to_owned(),
                    }
                };
                fields.push(format!("`{name}` = {field}"));
            }
            if case.properties.is_empty() {
                let _ = writeln!(cases, "      case {scala} => {}({})", root_qualified_name(contract), fields.join(", "));
            } else {
                let _ = writeln!(cases, "      case value: {scala} => {}({})", root_qualified_name(contract), fields.join(", "));
            }
        }
        Ok(format!("({value}) match {{\n{cases}    }}"))
    }

    /// Convert a stated value to its registered domain type, returning all refusals through an Either.
    fn read_as(&self, qualified: &str, stated: &str, _domain: &str) -> Result<String> {
        Ok(format!("accepted({})", self.read_value(qualified, stated)?))
    }

    /// Check that every reached type has a complete, compiler-checked conversion shape.
    fn validate_conversion(&self, qualified: &str, direction: Direction) -> Result<()> {
        match direction {
            Direction::Read => { self.read_value(qualified, "stated")?; }
            Direction::Write => if self.open_enum(qualified).is_none() { self.write_value(qualified, "value")?; }
        }
        Ok(())
    }

    fn field_type(
        &self, ty: &TypeName, nullable: Option<IsNullable>, navigation: bool, annotations: &[Annotation],
    ) -> Result<String> {
        let element = self.type_name(&ty.inner().to_string())?;
        let (value, optional) = match ty {
            OneOrCollection::Collection(_) => {
                let item = if flag(annotations, &self.libraries.sparse) { format!("Option[{element}]") } else { element };
                (format!("Vector[{item}]"), flag(annotations, &self.libraries.optional_collection))
            }
            OneOrCollection::One(_) => (element, nullable.is_none_or(IsNullable::into_inner)),
        };
        // A navigation may be absent unless expanded, even for a required relationship.
        Ok(if navigation || optional { format!("Option[{value}]") } else { value })
    }

    fn fields<'p>(&self, properties: &[&'p Property]) -> Result<Vec<Field<'p>>> {
        properties.iter().map(|property| {
            let ty = match &property.attrs {
                PropertyAttrs::StructuralProperty(p) => self.field_type(&p.ptype, p.nullable, false, &p.annotations),
                PropertyAttrs::NavigationProperty(p) => self.field_type(&p.ptype, p.nullable, true, &p.annotations),
            }?;
            Ok(Field { name: property.name.inner().inner(), ty })
        }).collect()
    }

    fn parameters<'p>(&self, operation: &'p Action, bound: bool) -> Result<Vec<Field<'p>>> {
        operation.parameters.iter().skip(usize::from(bound)).map(|parameter| Ok(Field {
            name: parameter.name.inner().inner(),
            ty: self.field_type(&parameter.ptype, parameter.nullable, false, &parameter.annotations)?,
        })).collect()
    }

    fn result(&self, operation: &Action) -> Result<String> {
        operation.return_type.as_ref().map_or_else(|| Ok("Unit".to_owned()), |result| {
            self.field_type(&result.rtype, result.nullable, false, &operation.annotations)
        })
    }

    fn scalar(&self, name: &str, qualified: &str, scalar: &TypeDefinition) -> Result<String> {
        let value = primitive(&scalar.underlying_type.to_string())?;
        let values = self.runtime("ODataValue");
        let described = format!("{values}.named[{name}, {value}](\"{qualified}\", {name}(_), _.value)");
        Ok(format!("final case class {name}(value: {value})
object {name} {{
  given {values}[{name}] = {described}
}}
"))
    }

    fn codes(&self, name: &str, qualified: &str, codes: &EnumType) -> Result<String> {
        let mut cases = String::new();
        let mut variants = Vec::new();
        let mut numbers = Vec::new();
        for (position, member) in codes.members.iter().enumerate() {
            let wire = member.name.to_string();
            let variant = format!("`{wire}`");
            let number = match &member.value {
                Some(value) => value.parse::<i64>().map_err(Error::other)?,
                None => i64::try_from(position).map_err(Error::other)?,
            };
            let _ = writeln!(cases, "  case object {variant} extends {name} {{ val csdlName = \"{wire}\" }}");
            numbers.push(format!("case {variant} => {number}"));
            variants.push(variant);
        }
        let values = self.runtime("ODataValue");
        Ok(format!("sealed trait {name} {{ def csdlName: String }}
object {name} {{
{cases}  def values: List[{name}] = List({})
  given {values}[{name}] = {values}.coded[{name}](\"{qualified}\",
    values, {{ {} }})
}}
", variants.join(", "), numbers.join("; ")))
    }

    fn record(&self, name: &str, qualified: &str, kind: &str, properties: &[&Property]) -> Result<String> {
        let fields = self.fields(properties)?;
        let wide = fields.len() > MAXIMUM_CONSTRUCTOR_FIELDS;
        let mut members = String::new();
        let mut writes = String::new();
        let mut reads = String::new();
        for Field { name: field, ty } in &fields {
            let _ = writeln!(writes, "      fields.writeField(\"{field}\", record.`{field}`)");
            if wide {
                let _ = writeln!(members, "  def `{field}`: {ty}");
                let _ = writeln!(reads, "        val `{field}`: {ty} = fields.readField(\"{field}\")");
            } else {
                let _ = writeln!(members, "  `{field}`: {ty},");
                let _ = writeln!(reads, "        fields.readField[{ty}](\"{field}\"),");
            }
        }
        let declaration = if wide {
            format!("trait {name} {{\n{members}}}")
        } else {
            format!("final case class {name}(\n{members})")
        };
        let (open, close) = if wide { (format!("new {name} {{"), "}") } else { (format!("{name}("), ")") };
        let [record, reader, writer] = [kind, "ODataFieldReader", "ODataFieldWriter"].map(|ty| self.runtime(ty));
        Ok(format!("{declaration}
object {name} {{
  given {record}[{name}] = new {record}[{name}] {{
    val typeName = \"{qualified}\"
    protected def writeFields(record: {name}, fields: {writer}): Unit = {{
{writes}    }}
    protected def readFields(fields: {reader}): Either[String, {name}] =
      {reader}.buildRecord[{name}]({open}
{reads}      {close})
  }}
}}
"))
    }

    fn model(&self, qualified: QualifiedName<'_>, ty: &ServiceType<'_>) -> Result<String> {
        let wire = qualified.to_string();
        let name = local_name(&wire);
        match ty {
            // The registry names a library type the model holds itself; the runtime's ODataValue reads and writes it.
            ServiceType::Value(Type::TypeDefinition(_)) if self.registry.get(&wire).is_some_and(|entry| entry.held) =>
                Ok(String::new()),
            ServiceType::Value(Type::TypeDefinition(scalar)) => self.scalar(name, &wire, scalar),
            ServiceType::Value(Type::EnumType(codes)) => self.codes(name, &wire, codes),
            ServiceType::Value(Type::ComplexType(record)) => {
                refuse_inheritance(&wire, record)?;
                self.record(name, &wire, "ODataComplex", &record.properties.iter().collect::<Vec<_>>())
            }
            ServiceType::Entity(entity) => {
                let mut properties = entity.properties.iter().collect::<Vec<_>>();
                let mut base = entity.base_type.as_ref();
                while let Some(inherited) = base {
                    let Some(ServiceType::Entity(ancestor)) = self.service.types.get(&QualifiedName::from(inherited))
                        else { return Err(Error::other(format!("unknown base entity {inherited}"))); };
                    properties = ancestor.properties.iter().chain(properties).collect();
                    base = ancestor.base_type.as_ref();
                }
                self.record(name, &wire, "ODataEntity", &properties)
            }
        }
    }

    fn permission_list(&self) -> Result<String> {
        Ok(format!("List[(String, List[({}, Option[String])])]", self.type_name(&self.libraries.permission_type)?))
    }

    fn permissions(&self, owner: &str, restriction: &AnnotationRecord, member: &str) -> Result<String> {
        let permission = self.type_name(&self.libraries.permission_type)?;
        let mut source = format!("  val {member}: {} = List(\n", self.permission_list()?);
        for (scheme, scopes) in declared_permissions(restriction)? {
            if !self.sessions.contains(scheme) {
                return Err(Error::other(format!("undeclared session scheme {scheme} for {owner}")));
            }
            let _ = writeln!(source, "    (\"{scheme}\", List(");
            for (scope, properties) in scopes {
                let properties = properties.map_or_else(|| "None".to_owned(), |names| format!("Some(\"{names}\")"));
                let _ = writeln!(source, "      ({permission}.{scope}, {properties}),");
            }
            source.push_str("    )),\n");
        }
        source.push_str("  )\n");
        Ok(source)
    }

    fn input(fields: &[Field<'_>]) -> String {
        let mut source = "  final case class Input(\n".to_owned();
        for Field { name, ty } in fields {
            let _ = writeln!(source, "    `{name}`: {ty},");
        }
        source.push_str("  )\n");
        source
    }

    fn operation_values(&self, fields: &[Field<'_>], output: &str, failures: &[(&str, &str, Option<&str>)]) -> Result<String> {
        let [value, reader, refusal] =
            ["ODataValue", "ODataFieldReader", "ODataRefusal"].map(|ty| self.runtime(ty));
        let mut reads = String::new();
        for Field { name, ty } in fields {
            let _ = writeln!(reads, "      parameters.readField[{ty}](\"{name}\"),");
        }
        let mut refusals = String::new();
        for (status, failure, payload_term) in failures {
            let term = payload_term.map_or_else(String::new, |term| format!(", Some(\"{term}\")"));
            let _ = writeln!(refusals, "    case Failure.Http{status}{}(reason) => {refusal}.describe[{}]({status}, reason{term})",
                local_name(failure), self.type_name(failure)?);
        }
        Ok(format!("  def readInput(parameters: {reader}): Either[String, Input] =
    {reader}.buildRecord[Input](Input(
{reads}    ))
  def output: {value}[Output] = summon[{value}[{output}]]
  def describeFailure(failure: Failure): {refusal} = failure match {{
{refusals}  }}
"))
    }

    fn resource(&self, resource: &Resource<'_>) -> Result<String> {
        let name = resource.name();
        let (annotations, term, fields, output) = match resource {
            Resource::Collection(set) => (&set.annotations, "Capabilities.ReadRestrictions", Vec::new(),
                format!("Vector[{}]", self.type_name(&set.entity_type.to_string())?)),
            Resource::Action(_, operation) | Resource::Function(_, operation) => (&operation.annotations,
                "Capabilities.OperationRestrictions", self.parameters(operation, false)?, self.result(operation)?),
            // The bound record arrives in the URL. The body carries only the remaining parameters.
            Resource::BoundAction(_, _, operation) => (&operation.annotations,
                "Capabilities.OperationRestrictions", self.parameters(operation, true)?, self.result(operation)?),
        };
        let restriction = annotation(annotations, term).and_then(|term| term.record.as_ref())
            .ok_or_else(|| Error::other(format!("{name} has no {term}")))?;
        let (parent, method) = match resource {
            Resource::Collection(_) => (String::new(), "GET"),
            Resource::Function(..) => (format!(" extends {}", self.runtime("ODataOperation")), "GET"),
            Resource::Action(..) | Resource::BoundAction(..) => (format!(" extends {}", self.runtime("ODataOperation")), "POST"),
        };
        let owner = name.to_string();
        let permissions = self.permissions(&owner, restriction, "permissions")?;
        let by_key = read_by_key(restriction)
            .map(|restriction| self.permissions(&owner, restriction, "keyPermissions")).transpose()?.unwrap_or_default();
        let failures = declared_failures(self.service, &owner, restriction)?;
        let mut cases = String::new();
        for (status, failure, _) in &failures {
            let _ = writeln!(cases, "    case Http{status}{}(reason: {})", local_name(failure), self.type_name(failure)?);
        }
        let values = if matches!(resource, Resource::Collection(_)) {
            String::new()
        } else {
            self.operation_values(&fields, &output, &failures)?
        };
        Ok(format!("object {name}{parent} {{
  val method = \"{method}\"
  val resource = \"{name}\"
  type Output = {output}
{}{permissions}{by_key}  enum Failure {{
{cases}  }}
{values}}}
", Self::input(&fields)))
    }

    /// The properties and key of an entity type, those of its base types included.
    fn entity(&self, qualified: &str) -> Result<(Vec<&Property>, Option<&Key>)> {
        let unknown = || Error::other(format!("{qualified} is not an entity type"));
        let Some((_, ServiceType::Entity(entity))) =
            self.service.types.iter().find(|(name, _)| name.to_string() == qualified) else { return Err(unknown()) };
        let mut properties = entity.properties.iter().collect::<Vec<_>>();
        let mut key = entity.key.as_ref();
        let mut base = entity.base_type.as_ref();
        while let Some(inherited) = base {
            let Some(ServiceType::Entity(ancestor)) = self.service.types.get(&QualifiedName::from(inherited))
                else { return Err(Error::other(format!("unknown base entity {inherited}"))); };
            properties.extend(ancestor.properties.iter());
            key = key.or(ancestor.key.as_ref());
            base = ancestor.base_type.as_ref();
        }
        Ok((properties, key))
    }

    /// The registered managed JPA entity for a CSDL entity.
    fn persistence(&self, qualified: &str) -> Result<Persistence> {
        self.records.get(qualified).cloned()
            .ok_or_else(|| Error::other(format!("the Scala registry states no managed JPA entity for {qualified}")))
    }

    /// The declaration of the type of the given qualified name.
    fn declared(&self, qualified: &str) -> Option<&ServiceType<'_>> {
        self.service.types.iter().find(|(name, _)| name.to_string() == qualified).map(|(_, declared)| declared)
    }

    /// The type of an entity's single key.
    fn key(&self, qualified: &str) -> Result<String> {
        let (properties, key) = self.entity(qualified)?;
        let [reference] = key.map(|key| key.property_ref.as_slice()).unwrap_or_default() else {
            return Err(Error::other(format!("{qualified} needs exactly one key property to bind an action")));
        };
        let name = reference.name.inner().inner();
        let property = properties.iter().find(|property| property.name.inner().inner() == name)
            .ok_or_else(|| Error::other(format!("unknown key field {qualified}/{name}")))?;
        let PropertyAttrs::StructuralProperty(property) = &property.attrs else {
            return Err(Error::other(format!("key must be a structural field: {qualified}/{name}")));
        };
        Ok(property.ptype.inner().to_string())
    }

    /// The handler's domain type for a scalar the request states, and the argument that carries `value`, the value Olingo
    /// read, into it. A type definition reaches the handler as its domain type, never as the primitive beneath it.
    fn scalar_argument(&self, ty: &str, value: &str) -> Result<(String, String)> {
        if ty.starts_with("Edm.") {
            return Ok((primitive(ty)?.to_owned(), value.to_owned()));
        }
        match self.declared(ty) {
            Some(ServiceType::Value(Type::TypeDefinition(_))) if self.registry.get(ty).is_some_and(|entry| entry.held) =>
                Err(Error::other(format!("{ty} is held as a library type, which Olingo cannot read as an operation parameter"))),
            Some(ServiceType::Value(Type::TypeDefinition(_))) => {
                let domain = self.domain(ty)?;
                let argument = self.read_as(ty, &format!("{}({value})", self.type_name(ty)?), &domain)?;
                Ok((domain, argument))
            }
            _ => Err(Error::other(format!("{ty} is not a scalar"))),
        }
    }

    /// The JVM type Olingo reads a scalar of the given type as.
    fn boxed(&self, ty: &str) -> Result<&'static str> {
        let underlying = match self.declared(ty) {
            Some(ServiceType::Value(Type::TypeDefinition(scalar))) => scalar.underlying_type.to_string(),
            _ => ty.to_owned(),
        };
        Ok(match underlying.as_str() {
            "Edm.String" => "String",
            "Edm.Int16" => "java.lang.Short",
            "Edm.Int32" => "java.lang.Integer",
            "Edm.Int64" => "java.lang.Long",
            "Edm.Boolean" => "java.lang.Boolean",
            "Edm.Double" => "java.lang.Double",
            "Edm.Decimal" => "java.math.BigDecimal",
            "Edm.Date" => "java.time.LocalDate",
            _ => return Err(Error::other(format!("{ty} cannot be read as an operation parameter"))),
        })
    }

    /// What an operation answers: a managed entity, a complex value, or a collection of complex values.
    fn served_answer(&self, name: &str, operation: &Action) -> Result<ServedAnswer> {
        let Some(result) = operation.return_type.as_ref() else {
            return Err(Error::other(format!("{name} must answer a record to be served")));
        };
        let ty = result.rtype.inner().to_string();
        let declared = self.service.types.get(&QualifiedName::from(result.rtype.inner()));
        match (&result.rtype, declared) {
            (OneOrCollection::One(_), Some(ServiceType::Entity(_))) =>
                Ok(ServedAnswer::Entity(self.persistence(&ty)?)),
            (OneOrCollection::One(_), Some(ServiceType::Value(Type::ComplexType(_)))) =>
                Ok(ServedAnswer::Complex { contract: self.type_name(&ty)?, ty }),
            (OneOrCollection::Collection(_), Some(ServiceType::Value(Type::ComplexType(_)))) =>
                Ok(ServedAnswer::Complexes { contract: self.type_name(&ty)?, ty }),
            _ => Err(Error::other(format!("{name} must answer an entity record or complex values to be served"))),
        }
    }

    /// Bind one typed operation to the domain handler implemented by the application.
    fn served_action(&self, resource: &Resource<'_>) -> Result<Option<ServedAction>> {
        let (operation, binding, function) = match resource {
            Resource::Action(_, operation) => (*operation, None, false),
            Resource::Function(_, operation) => (*operation, None, true),
            Resource::BoundAction(set, _, operation) => (*operation, Some(set.entity_type.to_string()), false),
            Resource::Collection(_) => return Ok(None),
        };
        let name = resource.name().to_string();
        let operation_type = root_qualified_name(&format!("{}.{}.operations.{name}", self.libraries.scala_package,
            self.libraries.roots.get(&name).ok_or_else(|| Error::other(format!("unassigned resource {name}")))?));
        let answer = self.served_answer(&name, operation)?;
        let mut handler_parameters = Vec::new();
        let mut parameters = Vec::new();
        let mut arguments = Vec::new();
        let mut stated = Vec::new();
        let mut decoded_entity = false;
        if let Some(bound) = &binding {
            // The request's URL names the record. The handler reads it by this key under the caller's grants.
            let parameter = operation.parameters.first()
                .ok_or_else(|| Error::other(format!("{name} has no binding parameter")))?.name.inner().inner();
            let key = self.key(bound)?;
            let boxed = self.boxed(&key)?;
            let (domain, argument) = self.scalar_argument(&key, &format!("required[{boxed}](`{parameter}`, \"{parameter}\")"))?;
            handler_parameters.push(format!("`{parameter}`: {domain}"));
            parameters.push(format!("`{parameter}`: {boxed} | Null"));
            stated.push(format!("stated.readScalar[{boxed}](\"{parameter}\").orNull"));
            arguments.push(argument);
        }
        for parameter in operation.parameters.iter().skip(usize::from(binding.is_some())) {
            let field = parameter.name.inner().inner();
            let ty = match &parameter.ptype {
                OneOrCollection::One(ty) => ty.to_string(),
                OneOrCollection::Collection(_) =>
                    return Err(Error::other(format!("{name}/{field} must be one value to be served"))),
            };
            let declared = self.service.types.get(&QualifiedName::from(parameter.ptype.inner()));
            match declared {
                Some(ServiceType::Value(Type::ComplexType(_))) => {
                    let domain = self.domain(&ty)?;
                    handler_parameters.push(format!("`{field}`: {domain}"));
                    parameters.push(format!("`{field}`: _root_.org.apache.olingo.commons.api.data.ComplexValue | Null"));
                    stated.push(format!("stated.readComplex(\"{field}\").orNull"));
                    arguments.push(self.read_as(&ty,
                        &format!("readDraft[{}](`{field}`, \"{field}\")", self.type_name(&ty)?), &domain)?);
                }
                Some(ServiceType::Entity(_)) if !function => {
                    // Exxcellent invokes an entity action with the mapped, managed JPA entity.
                    decoded_entity = true;
                    let record = self.persistence(&ty)?;
                    let entity = root_qualified_name(&record.entity);
                    handler_parameters.push(format!("`{field}`: {entity}"));
                    parameters.push(format!("`{field}`: {entity}"));
                    arguments.push(format!("required(`{field}`, \"{field}\")"));
                }
                Some(ServiceType::Entity(_)) => {
                    let domain = self.domain(&ty)?;
                    handler_parameters.push(format!("`{field}`: {domain}"));
                    parameters.push(format!("`{field}`: _root_.org.apache.olingo.commons.api.data.Entity | Null"));
                    stated.push(format!("stated.readRecord(\"{field}\").orNull"));
                    arguments.push(self.read_as(&ty,
                        &format!("readRecord[{}](`{field}`, \"{field}\")", self.type_name(&ty)?), &domain)?);
                }
                _ => {
                    let boxed = self.boxed(&ty)?;
                    let (domain, argument) = self.scalar_argument(&ty, &format!("required[{boxed}](`{field}`, \"{field}\")"))?;
                    handler_parameters.push(format!("`{field}`: {domain}"));
                    parameters.push(format!("`{field}`: {boxed} | Null"));
                    stated.push(format!("stated.readScalar[{boxed}](\"{field}\").orNull"));
                    arguments.push(argument);
                }
            }
        }
        let restriction = annotation(&operation.annotations, "Capabilities.OperationRestrictions")
            .and_then(|term| term.record.as_ref())
            .ok_or_else(|| Error::other(format!("{name} has no Capabilities.OperationRestrictions")))?;
        let failures = declared_failures(self.service, &name, restriction)?;
        if failures.is_empty() {
            return Err(Error::other(format!("{name} declares no failures")));
        }
        let mut cases = String::new();
        let mut refusals = Vec::new();
        for (status, failure, _) in &failures {
            let domain = self.domain(failure)?;
            let written = self.write_value(failure, "failure")?;
            let binder = if written.contains("failure") { "failure" } else { "_" };
            let _ = writeln!(cases, "      case {binder}: {domain} => {operation_type}.describeFailure(\
                {operation_type}.Failure.Http{status}{}({written}))", local_name(failure));
            refusals.push(domain);
        }
        let refusals = refusals.join(" | ");
        let complex = self.runtime("ODataComplex");
        let value = "_root_.org.apache.olingo.commons.api.data.ComplexValue";
        let (answered, result, row, kind) = match answer {
            ServedAnswer::Entity(Persistence { entity, .. }) => {
                let entity = root_qualified_name(&entity);
                (entity.clone(), entity, "identity".to_owned(), "RecordAnswer")
            }
            ServedAnswer::Complex { ty, contract } => {
                let domain = self.domain(&ty)?;
                (domain.clone(), value.to_owned(),
                    format!("(record: {domain}) => summon[{complex}[{contract}]].writeComplex({})", self.write_value(&ty, "record")?),
                    "ComplexAnswer")
            }
            ServedAnswer::Complexes { ty, contract } => {
                let domain = self.domain(&ty)?;
                (format!("List[{domain}]"), format!("_root_.java.util.List[{value}]"),
                    format!("(records: List[{domain}]) => _root_.scala.jdk.javaapi.CollectionConverters.asJava(
      records.map(record => summon[{complex}[{contract}]].writeComplex({})))", self.write_value(&ty, "record")?),
                    "ComplexCollectionAnswer")
            }
        };
        let method = handler_name(&name);
        // A scope that names only some properties governs those properties, not the operation.
        let alternatives = declared_permissions(restriction)?.into_iter().map(|(_, scopes)| {
            let required = scopes.into_iter().filter(|(_, properties)| properties.is_none_or(|names| names.starts_with('*')))
                .map(|(scope, _)| format!("\"{scope}\"")).collect::<Vec<_>>();
            format!("List({})", required.join(", "))
        }).collect::<Vec<_>>().join(", ");
        let contract = (!decoded_entity).then(|| format!(
            "    {}(\"{name}\", List({alternatives}))({} =>\n      {}.{kind}({method}({}))),\n",
            self.runtime("ContractOperation"), if stated.is_empty() { "_" } else { "stated" }, self.runtime("OperationAnswer"), stated.join(", ")));
        Ok(Some(ServedAction {
            contract,
            handler: format!("  def {method}({}): _root_.zio.IO[{refusals}, {answered}]\n", handler_parameters.join(", ")),
            action: format!("  def {method}({}): {result} =
    answer(handlers.{method}({}), {row}) {{
{cases}    }}
", parameters.join(", "), arguments.join(", ")),
        }))
    }

    /// The CSDL types an operation converts: what it reads from the request, and what it answers and refuses with.
    fn converted_types(&self, resource: &Resource<'_>) -> Result<Vec<(Direction, String)>> {
        let (operation, binding) = match resource {
            Resource::Action(_, operation) | Resource::Function(_, operation) => (*operation, None),
            Resource::BoundAction(set, _, operation) => (*operation, Some(set.entity_type.to_string())),
            Resource::Collection(_) => return Ok(Vec::new()),
        };
        let name = resource.name().to_string();
        let mut converted = Vec::new();
        if let Some(bound) = &binding {
            converted.push((Direction::Read, self.key(bound)?));
        }
        for parameter in operation.parameters.iter().skip(usize::from(binding.is_some())) {
            let ty = parameter.ptype.inner().to_string();
            // Exxcellent passes an action's entity parameter as the registered managed JPA type.
            if !matches!(resource, Resource::Function(_, _)) && matches!(self.declared(&ty), Some(ServiceType::Entity(_))) {
                continue;
            }
            converted.push((Direction::Read, ty));
        }
        if let Some(result) = &operation.return_type {
            let ty = result.rtype.inner().to_string();
            // Entity answers use the managed JPA type explicitly registered for the entity.
            if !matches!(self.declared(&ty), Some(ServiceType::Entity(_))) {
                converted.push((Direction::Write, ty));
            }
        }
        if let Some(restriction) = annotation(&operation.annotations, "Capabilities.OperationRestrictions")
            .and_then(|term| term.record.as_ref()) {
            for (_, failure, _) in declared_failures(self.service, &name, restriction)? {
                converted.push((Direction::Write, failure.to_owned()));
            }
        }
        Ok(converted)
    }

    /// The handler trait and typed operation methods of a served library.
    fn served_actions(&self, library: &str, package: &str) -> Result<String> {
        let resources = self.service.resources.iter()
            .filter(|resource| self.libraries.roots.get(&resource.name().to_string()).map(String::as_str) == Some(library))
            .collect::<Vec<_>>();
        let mut reached = BTreeMap::<Direction, BTreeSet<String>>::new();
        for resource in &resources {
            for (direction, root) in self.converted_types(resource)? {
                self.reach(&root, reached.entry(direction).or_default())?;
            }
        }
        let unregistered = reached.values().flatten().filter(|ty| !self.registry.contains_key(*ty))
            .map(String::as_str).collect::<BTreeSet<_>>();
        if !unregistered.is_empty() {
            return Err(Error::other(format!("{library} reaches CSDL types that are not in the Scala registry: {}",
                unregistered.into_iter().collect::<Vec<_>>().join(", "))));
        }
        let mut actions = Vec::new();
        for resource in resources {
            actions.extend(self.served_action(resource)?);
        }
        if actions.is_empty() {
            return Err(Error::other(format!("{library} serves no actions")));
        }
        for (direction, types) in &reached {
            for ty in types {
                if !self.registry[ty].held {
                    self.validate_conversion(ty, *direction)?;
                }
            }
        }
        let handlers = actions.iter().map(|action| action.handler.as_str()).collect::<String>();
        let methods = actions.iter().map(|action| action.action.as_str()).collect::<Vec<_>>().join("\n");
        let entries = actions.iter().filter_map(|action| action.contract.as_deref()).collect::<String>();
        let operation = self.runtime("ContractOperation");
        let contract = if entries.is_empty() {
            String::new()
        } else {
            format!("  /** The operations the service serves through the published contract. */
  def contractOperations: List[{operation}] = List(
{entries}  )
")
        };
        let trait_name = format!("{}ActionHandlers", variant_name(library));
        let [handler_base, complex, entity, refusal] =
            ["ODataActionHandlers", "ODataComplex", "ODataEntity", "ODataRefusal"].map(|ty| self.runtime(ty));
        let exception = "_root_.org.apache.olingo.server.api.ODataApplicationException";
        let errors = self.runtime("ODataOperationErrors");
        let clock = self.runtime("ErpWallClockInstantConversions");
        // Each reader is written only where an operation reads its kind of parameter, so none goes unused.
        let required = "  private def required[V](value: V | Null, parameter: String): V =
    if value == null then throw invalid(s\"The $parameter is required\") else value
";
        let candidates = [
            ("accepted(", "  private def accepted[V](read: Either[String, V]): V =
    read.fold(reason => throw invalid(reason), identity)
".to_owned()),
            ("readRecord[", format!("  private def readRecord[R](value: _root_.org.apache.olingo.commons.api.data.Entity | Null, parameter: String)
      (using declared: {entity}[R]): R =
    val record = required(value, parameter)
    declared.readValue(_root_.org.apache.olingo.commons.api.data.Property(record.getType, parameter,
      _root_.org.apache.olingo.commons.api.data.ValueType.ENTITY, record))
      .fold(reason => throw invalid(reason), identity)
")),
            ("readDraft[", format!("  private def readDraft[C](value: _root_.org.apache.olingo.commons.api.data.ComplexValue | Null, parameter: String)
      (using declared: {complex}[C]): C =
    declared.readComplex(required(value, parameter)).fold(reason => throw invalid(reason), identity)
")),
        ];
        let used = candidates.iter().filter(|(call, _)| methods.contains(call))
            .map(|(_, reader)| reader.as_str()).collect::<Vec<_>>();
        let readers = if used.is_empty() && !["required(", "required["].iter().any(|call| methods.contains(call)) {
            String::new()
        } else {
            format!("  private def invalid(reason: String): {exception} =
    new {exception}(reason, 400, _root_.java.util.Locale.ROOT, \"InvalidParameters\")

{required}{}", used.join("\n"))
        };
        Ok(format!("package {package} {{

/** The business rules behind the {library} operations, in domain types. */
@_root_.scala.annotation.experimental
trait {trait_name} extends {handler_base} {{
  final def handlerType: Class[? <: {handler_base}] = classOf[{trait_name}]
{handlers}}}

/** Convert Olingo parameters to domain inputs and return the declared record or operation failure. */
@_root_.scala.annotation.experimental
final class {}Actions(handlers: {trait_name}, errors: {errors}) extends {clock} {{
{contract}{methods}{readers}
  private def answer[F <: Throwable, R, E](work: _root_.zio.IO[F, R], row: R => E)(describe: F => {refusal}): E =
    _root_.my.groupId.codec.BlockingShell.runWrite(work) match {{
      case Right(record) => row(record)
      case Left(failure) =>
        val refused = describe(failure)
        val code = failure.getClass.getSimpleName
        throw refused.annotationTerm.fold[{exception}](
          new {exception}(failure.getMessage, refused.status, _root_.java.util.Locale.ROOT, code))(term =>
          new _root_.org.apache.olingo.jpa.exception.ODataErrorException(
            errors.describeFailure(refused.status, code, failure.getMessage, term, refused.value), _root_.java.util.Locale.ROOT))
    }}
}}
}}
", variant_name(library)))
    }

    fn filter_function(&self, qualified: QualifiedName<'_>, function: &Action) -> Result<String> {
        let wire = qualified.to_string();
        let name = local_name(&wire);
        let binding = function.parameters.first()
            .ok_or_else(|| Error::other(format!("missing binding parameter for {wire}")))?;
        let row = self.field_type(&binding.ptype, binding.nullable, false, &binding.annotations)?;
        let restriction = annotation(&function.annotations, "Capabilities.OperationRestrictions")
            .and_then(|term| term.record.as_ref())
            .ok_or_else(|| Error::other(format!("{wire} has no Capabilities.OperationRestrictions")))?;
        Ok(format!("object {name} {{\n  val name = \"{wire}\"\n  type Row = {row}\n{}{}}}\n",
            Self::input(&self.parameters(function, true)?), self.permissions(name, restriction, "permissions")?))
    }

    /// The value a constant annotation expression states for a property of the given type.
    fn constant(&self, value: Option<&PropertyValue>, ty: &TypeName, nullable: bool) -> Result<String> {
        let invalid = || Error::other(format!("invalid constant of {}", ty.inner()));
        if matches!(ty, OneOrCollection::Collection(_)) {
            let items = value.and_then(|value| value.collection.as_ref()).ok_or_else(invalid)?;
            let mut elements = items.strings.iter().map(|text| serde_json::to_string(text).map_err(Error::from))
                .collect::<Result<Vec<_>>>()?;
            elements.extend(items.enum_members().map(|member| format!("{}.{}", member.tname.inner().name, member.mname)));
            for record in &items.record {
                elements.push(self.constant_record(record, ty)?);
            }
            return Ok(format!("Vector({})", elements.join(", ")));
        }
        let literal = match value {
            None if nullable => return Ok("None".to_owned()),
            None => return Err(invalid()),
            Some(value) => if let Some(text) = &value.string_value {
                serde_json::to_string(text)?
            } else if let Some(record) = &value.record {
                self.constant_record(record, ty)?
            } else {
                value.enum_members().next()
                    .map(|member| format!("{}.{}", member.tname.inner().name, member.mname)).ok_or_else(invalid)?
            }
        };
        Ok(if nullable { format!("Some({literal})") } else { literal })
    }

    fn constant_record(&self, record: &AnnotationRecord, ty: &TypeName) -> Result<String> {
        let Some(ServiceType::Value(Type::ComplexType(declaration))) =
            self.service.types.get(&QualifiedName::from(ty.inner()))
        else { return Err(Error::other(format!("{} is not a complex type", ty.inner()))); };
        let fields = declaration.properties.iter().map(|property| match &property.attrs {
            PropertyAttrs::StructuralProperty(p) => self.constant(record.property_value(property.name.inner().inner()),
                &p.ptype, p.nullable.is_none_or(IsNullable::into_inner)),
            PropertyAttrs::NavigationProperty(_) =>
                Err(Error::other(format!("{} cannot state a navigation", ty.inner()))),
        }).collect::<Result<Vec<_>>>()?;
        Ok(format!("{}({})", declaration.name, fields.join(", ")))
    }

    /// The library holding the service's permission catalog, and its source.
    fn permission_catalog(&self) -> Result<(&str, String)> {
        let term = &self.libraries.permission_mapping;
        let missing = || Error::other(format!("the service states no {term}"));
        let ty = self.service.terms.iter().find(|(name, _)| name.to_string() == *term)
            .and_then(|(_, declaration)| declaration.ttype.as_ref()).ok_or_else(missing)?;
        let mapping = self.service.annotations.values().flatten().find(|tag| tag.term.to_string() == *term)
            .and_then(|tag| tag.record.as_ref()).ok_or_else(missing)?;
        let qualified = ty.inner().to_string();
        let library = self.libraries.types.get(&qualified)
            .ok_or_else(|| Error::other(format!("unassigned type {qualified}")))?;
        Ok((library, format!("package {}.{} {{
object ServicePermissions {{
  val catalog: {} = {}
}}
}}
", self.libraries.scala_package, ty.inner().inner().namespace, ty.inner().inner().name, self.constant_record(mapping, ty)?)))
    }

    /// The permissions of every resource, for a check that knows only the name a request used.
    fn operation_permissions(&self) -> Result<String> {
        let mut cases = String::new();
        let mut names = String::new();
        let mut permissions = String::new();
        let mut key_permissions = String::new();
        for resource in &self.service.resources {
            let name = resource.name();
            let library = self.libraries.roots.get(name.as_ref())
                .ok_or_else(|| Error::other(format!("unassigned resource {name}")))?;
            let declaration = root_qualified_name(&format!("{}.{library}.operations.{name}", self.libraries.scala_package));
            let _ = writeln!(cases, "  case object {name} extends ODataResource");
            let _ = writeln!(names, "    case \"{name}\" => Some({name})");
            let _ = writeln!(permissions, "    ODataResource.{name} -> {declaration}.permissions,");
            if let Resource::Collection(set) = resource {
                let by_key = annotation(&set.annotations, "Capabilities.ReadRestrictions")
                    .and_then(|term| term.record.as_ref()).and_then(read_by_key);
                if by_key.is_some() {
                    let _ = writeln!(key_permissions, "    ODataResource.{name} -> {declaration}.keyPermissions,");
                }
            }
        }
        let list = self.permission_list()?;
        Ok(format!("package {} {{
sealed trait ODataResource
object ODataResource {{
{cases}  def fromUriName(name: String): Option[ODataResource] = name match {{
{names}    case _ => None
  }}
}}
object OperationPermissions {{
  val permissions: Map[ODataResource, {list}] = Map(
{permissions}  )
  val readByKeyPermissions: Map[ODataResource, {list}] = Map(
{key_permissions}  )
}}
}}
", self.libraries.scala_package))
    }
}

/// The restriction on reading one record by its key, when it declares permissions of its own.
fn read_by_key(restriction: &AnnotationRecord) -> Option<&AnnotationRecord> {
    restriction.property_value("ReadByKeyRestrictions").and_then(|value| value.record.as_ref())
        .filter(|by_key| !records(by_key, "Permissions").is_empty())
}

/// Generate independently compilable Scala libraries in deterministic schema order.
///
/// # Errors
/// Returns an error if the selected roots, types, permissions or permission catalog cannot be resolved, or the Scala
/// registry does not fit the service.
pub fn generate_libraries(
    service: &ODataService<'_>, libraries: &Libraries, scala: &ScalaRegistry,
) -> Result<BTreeMap<String, String>> {
    check_registry(service, scala)?;
    let generator = Generator {
        service, libraries, sessions: session_schemes(service)?, registry: &scala.types, records: &scala.records,
    };
    let mut operations = BTreeMap::<&String, String>::new();
    for resource in &service.resources {
        let library = libraries.roots.get(resource.name().as_ref())
            .ok_or_else(|| Error::other(format!("unassigned resource {}", resource.name())))?;
        operations.entry(library).or_default().push_str(&generator.resource(resource)?);
    }
    for (qualified, function) in &service.bound_functions {
        if let Some(library) = libraries.filters.get(&qualified.to_string()) {
            operations.entry(library).or_default().push_str(&generator.filter_function(*qualified, function)?);
        }
    }
    let mut sources = libraries.roots.values().chain(libraries.types.values())
        .map(|library| (library.clone(), String::new())).collect::<BTreeMap<_, _>>();
    for (library, items) in operations {
        let _ = writeln!(sources.entry(library.clone()).or_default(),
            "package {}.{library}.operations {{\n{items}}}", libraries.scala_package);
    }
    let (library, catalog) = generator.permission_catalog()?;
    sources.entry(library.to_owned()).or_default().push_str(&catalog);

    let mut namespaces = BTreeMap::<(&String, String), String>::new();
    for (qualified, ty) in &service.types {
        if let Some(library) = libraries.types.get(&qualified.to_string()) {
            namespaces.entry((library, qualified.namespace.to_string())).or_default()
                .push_str(&generator.model(*qualified, ty)?);
        }
    }
    for ((library, namespace), items) in namespaces {
        let _ = writeln!(sources.entry(library.clone()).or_default(),
            "package {}.{namespace} {{\n{items}}}", libraries.scala_package);
    }
    sources.insert(OPERATION_PERMISSIONS.to_owned(), generator.operation_permissions()?);
    for (library, package) in &libraries.served_actions {
        sources.insert(format!("{library}_actions"), generator.served_actions(library, package)?);
    }
    Ok(sources)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::SchemaBundle;
    use crate::edmx::Edmx;

    /// The registry entries of every type the fixture's operations reach.
    fn registry() -> serde_json::Value {
        serde_json::json!({
            "types": {
                "Example.Task": {"type": "example.Task"},
                "Example.TaskId": {"type": "example.TaskId"},
                "Example.Note": {"type": "example.Note"},
                "Example.Missing": {"type": "example.Missing"},
                "Example.Blank": {"type": "example.Blank"},
                "Example.Amount": {"type": "squants.market.Money", "held": true},
            },
            "records": {
                "Example.Task": {
                    "entity": "example.db.TaskEntity",
                },
            },
        })
    }

    /// The fixture's registry with an entry for the task's identifier that names the given function.
    fn refined(direction: &str, function: &str) -> serde_json::Value {
        let mut registry = registry();
        registry["types"]["Example.TaskId"][direction] = function.into();
        registry
    }

    /// Root-qualify paths exactly as an absolute Scala name can appear in generated metadata.
    fn root_registry_paths(registry: &mut serde_json::Value) {
        fn root_path(entry: &mut serde_json::Value, field: &str) {
            let Some(path) = entry.get(field).and_then(serde_json::Value::as_str).map(str::to_owned) else {
                return;
            };
            entry[field] = serde_json::json!(format!("_root_.{}", path.trim_start_matches("_root_.")));
        }

        for entry in registry["types"].as_object_mut().expect("the registry lists types").values_mut() {
            for field in ["type", "read", "parse", "write", "record"] {
                root_path(entry, field);
            }
            if let Some(cases) = entry.get_mut("cases").and_then(serde_json::Value::as_object_mut) {
                for case in cases.values_mut() {
                    root_path(case, "type");
                }
            }
        }
        for record in registry["records"].as_object_mut().expect("the registry lists records").values_mut() {
            root_path(record, "entity");
        }
    }

    const SERVED_SERVICE: &str = r##"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Example">
            <EntityType Name="Task"><Key><PropertyRef Name="id"/></Key>
              <Property Name="id" Type="Example.TaskId" Nullable="false"/></EntityType>
            <TypeDefinition Name="TaskId" UnderlyingType="Edm.Int64"/>
            <TypeDefinition Name="Amount" UnderlyingType="Edm.Decimal"/>
            <ComplexType Name="Note"><Property Name="text" Type="Edm.String"/>
              <Property Name="amount" Type="Example.Amount"/></ComplexType>
            <ComplexType Name="Missing"><Property Name="reason" Type="Edm.String"/></ComplexType>
            <ComplexType Name="Blank" />
            <Action Name="Close" IsBound="true">
              <Parameter Name="task" Type="Example.Task" Nullable="false"/>
              <Parameter Name="note" Type="Example.Note" Nullable="false"/>
              <ReturnType Type="Example.Task" Nullable="false"/>
              <Annotation Term="Capabilities.OperationRestrictions"><Record>
                <PropertyValue Property="Permissions"><Collection>
                  <Record><PropertyValue Property="SchemeName" String="Session"/><PropertyValue Property="Scopes"><Collection>
                    <Record><PropertyValue Property="Scope" String="EditTasks"/></Record></Collection></PropertyValue></Record>
                </Collection></PropertyValue>
                <PropertyValue Property="ErrorResponses"><Collection><Record>
                  <PropertyValue Property="StatusCode" String="404"/>
                  <Annotation Term="Core.Links"><Collection><Record>
                    <PropertyValue Property="rel" String="describedby"/>
                    <PropertyValue Property="href" String="#Example.Missing"/>
                  </Record></Collection></Annotation>
                </Record><Record>
                  <PropertyValue Property="StatusCode" String="409"/>
                  <Annotation Term="Core.Links"><Collection><Record>
                    <PropertyValue Property="rel" String="describedby"/>
                    <PropertyValue Property="href" String="#Example.Blank"/>
                  </Record></Collection></Annotation>
                </Record></Collection></PropertyValue>
              </Record></Annotation>
            </Action>
            <Function Name="Read">
              <Parameter Name="id" Type="Example.TaskId" Nullable="false"/>
              <Parameter Name="draft" Type="Example.Task" Nullable="false"/>
              <ReturnType Type="Collection(Example.Note)" Nullable="false"/>
              <Annotation Term="Capabilities.OperationRestrictions"><Record>
                <PropertyValue Property="Permissions"><Collection>
                  <Record><PropertyValue Property="SchemeName" String="Session"/><PropertyValue Property="Scopes"><Collection>
                    <Record><PropertyValue Property="Scope" String="ReadTasks"/></Record></Collection></PropertyValue></Record>
                  <Record><PropertyValue Property="SchemeName" String="Session"/><PropertyValue Property="Scopes"><Collection>
                    <Record><PropertyValue Property="Scope" String="EditTasks"/></Record></Collection></PropertyValue></Record>
                </Collection></PropertyValue>
                <PropertyValue Property="ErrorResponses"><Collection><Record>
                  <PropertyValue Property="StatusCode" String="404"/>
                  <Annotation Term="Core.Links"><Collection><Record>
                    <PropertyValue Property="rel" String="describedby"/>
                    <PropertyValue Property="href" String="#Example.Missing"/>
                  </Record></Collection></Annotation>
                </Record></Collection></PropertyValue>
              </Record></Annotation>
            </Function>
            <EntityContainer Name="Service"><EntitySet Name="TaskCollection" EntityType="Example.Task"/>
              <FunctionImport Name="Read" Function="Example.Read"/></EntityContainer>
          </Schema></edmx:DataServices>
        </edmx:Edmx>"##;

    fn served_libraries() -> Libraries {
        serde_json::from_value(serde_json::json!({
            "CodeLabels": "ERP.CodeLabels", "DomainValues": "domain_values", "EnumValue": "ERP.EnumValue",
            "OpenEnum": "ERP.openEnum", "OptionalCollection": "ERP.OptionalCollection",
            "PermissionMapping": "ERP.Security.PermissionMapping", "PermissionType": "ERP.Security.ApplicationPermission",
            "Roots": {"Close": "task", "Read": "task", "TaskCollection": "task"}, "ScalaPackage": "erp", "ScalaRuntime": "example.odata",
            "Sensitive": "ERP.sensitive", "ServedActions": {"task": "example.db"}, "Sparse": "ERP.sparse", "UnitPrice": "ERP.UsdUnitPrice",
            "Types": {"Example.Amount": "task", "Example.Blank": "task", "Example.Missing": "task", "Example.Note": "task", "Example.Task": "task", "Example.TaskId": "task"},
        })).expect("libraries fixture reads")
    }

    fn served(registry: serde_json::Value) -> Result<String> {
        served_from(SERVED_SERVICE, registry)
    }

    fn served_from(source: &str, registry: serde_json::Value) -> Result<String> {
        let document = Edmx::parse(source).expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let libraries = served_libraries();
        let scala = serde_json::from_value::<ScalaRegistry>(registry).expect("the registry reads");
        check_registry(&service, &scala)?;
        let generator = Generator {
            service: &service, libraries: &libraries, sessions: BTreeSet::new(), registry: &scala.types, records: &scala.records,
        };
        generator.served_actions("task", "example.db")
    }

    // [utest -> req~eliminate-chimney~1, dsn~bind-record-operations~1]
    #[test]
    fn unbound_action_converts_the_decoded_entity_through_registered_fields() {
        let action = SERVED_SERVICE
            .replace("<Function Name=", "<Action Name=")
            .replace("</Function>", "</Action>")
            .replace("FunctionImport", "ActionImport")
            .replace("Function=\"Example.Read\"", "Action=\"Example.Read\"");
        let source = served_from(&action, registry()).expect("the action with an entity argument generates");
        assert!(source.contains("def read(`id`: java.lang.Long | Null, `draft`: _root_.example.db.TaskEntity)"), "{source}");
        assert!(source.contains("def read(`id`: _root_.example.TaskId, `draft`: _root_.example.db.TaskEntity)"), "{source}");
        assert!(!source.contains("ContractOperation(\"Read\""), "Exxcellent serves the action from its entity\n{source}");
        assert!(source.contains("handlers.read("), "{source}");
        assert!(source.contains("required(`draft`, \"draft\")"), "{source}");
        assert!(!source.contains("private def readRecord["), "{source}");
        assert!(!source.contains("chimney"), "{source}");
    }

    // [utest -> req~eliminate-chimney~1, dsn~bind-record-operations~1]
    #[test]
    fn served_action_runs_its_handler_in_domain_types_and_answers_the_stated_entity() {
        let source = served(registry()).expect("the task actions generate");
        for expected in [
            "package example.db {",
            "trait TaskActionHandlers extends _root_.example.odata.ODataActionHandlers {",
            "  def close(",
            "_root_.example.db.TaskEntity]",
            "  def read(`id`: _root_.example.TaskId, `draft`: _root_.example.Task): _root_.zio.IO[_root_.example.Missing, List[_root_.example.Note]]",
            "final class TaskActions(handlers: TaskActionHandlers",
            "def close(`task`: java.lang.Long | Null, `note`: _root_.org.apache.olingo.commons.api.data.ComplexValue | Null): _root_.example.db.TaskEntity",
            "_root_.example.odata.ContractOperation(\"Close\", List(List(\"EditTasks\")))(stated =>",
            "_root_.example.odata.OperationAnswer.RecordAnswer(close(stated.readScalar[java.lang.Long](\"task\").orNull, stated.readComplex(\"note\").orNull))",
            "_root_.example.odata.ContractOperation(\"Read\", List(List(\"ReadTasks\"), List(\"EditTasks\")))(stated =>",
            "_root_.example.odata.OperationAnswer.ComplexCollectionAnswer(read(stated.readScalar[java.lang.Long](\"id\").orNull, stated.readRecord(\"draft\").orNull))",
            "handlers.close(",
            "case failure: _root_.example.Missing =>",
            "case _: _root_.example.Blank =>",
            "def read(",
            "new _root_.org.apache.olingo.jpa.exception.ODataErrorException(",
            "errors.describeFailure(refused.status, code, failure.getMessage, term, refused.value), _root_.java.util.Locale.ROOT)",
            "): _root_.java.util.List[_root_.org.apache.olingo.commons.api.data.ComplexValue] =",
            "handlers.read(",
            "summon[_root_.example.odata.ODataComplex[_root_.erp.Example.Note]].writeComplex(",
            "private def required[V]",
            "private def readRecord[R]",
            "private def accepted[V](read: Either[String, V]): V",
        ] {
            assert!(source.contains(expected), "missing {} in\n{}", expected, source);
        }
        assert!(!source.contains("chimney"), "generated actions contain no Chimney conversion\n{source}");
    }

    /// Each registered type converts through direct compiler-checked constructors; held types remain identical.
    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn served_actions_convert_registered_types_directly() {
        let source = served(registry()).expect("the task actions generate");
        assert!(source.contains("_root_.example.TaskId("), "{source}");
        assert!(source.contains("_root_.example.Note("), "{source}");
        assert!(source.contains("_root_.erp.Example.Note("), "{source}");
        assert!(source.contains("_root_.erp.Example.Missing("), "{source}");
        assert!(!source.contains("chimney"), "generated actions contain no Chimney conversion\n{source}");
    }

    /// Absolute registry paths produce one Scala root qualifier in every generated action conversion.
    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn served_actions_root_qualify_registered_types_once() {
        let mut registry = registry();
        registry["types"]["Example.TaskId"]["parse"] = "example.TaskId.parse".into();
        registry["types"]["Example.TaskId"]["write"] = "example.TaskId.value".into();
        registry["types"]["Example.Note"]["record"] = "example.NoteProperties".into();
        registry["types"]["Example.Note"]["parse"] = "example.Note.of".into();
        registry["types"]["Example.Note"]["write"] = "example.Note.properties".into();
        root_registry_paths(&mut registry);

        let source = served(registry).expect("root-qualified registered paths generate");
        assert!(!source.contains("_root_._root_"), "{source}");
        for expected in [
            "_root_.example.TaskId.parse(",
            "_root_.example.NoteProperties(",
            "_root_.example.Note.of(",
            "_root_.example.Note.properties(",
            "_root_.example.db.TaskEntity",
        ] {
            assert!(source.contains(expected), "missing {} in\n{}", expected, source);
        }
    }

    /// A refined type uses the named function and generation stops when a needed direction is absent.
    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn served_actions_convert_refined_values_through_the_registered_domain_functions() {
        let source = served(refined("read", "example.TaskId.number")).expect("the task actions generate");
        assert!(source.contains("_root_.example.TaskId.number("), "{source}");
        let failure = served(refined("write", "example.TaskId.value"))
            .expect_err("a refined value read without a read function is not converted");
        assert_eq!(failure.to_string(), "the Scala registry gives Example.TaskId no read function");
    }

    /// A value the domain can refuse is parsed through its registered Either function.
    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn served_actions_refuse_values_the_registered_domain_function_refuses() {
        let source = served(refined("parse", "example.TaskId.parse")).expect("the task actions generate");
        for expected in [
            "_root_.example.TaskId.parse(",
            "private def accepted[V](read: Either[String, V]): V",
            "read.fold(reason => throw invalid(reason), identity)",
        ] {
            assert!(source.contains(&expected), "missing {expected} in\n{source}");
        }
        assert!(!source.contains("chimney"), "generated actions contain no Chimney conversion\n{source}");
    }

    /// A record the domain can refuse is constructed through its declared fields and parser.
    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn served_actions_refuse_records_the_registered_domain_function_refuses() {
        let mut registry = registry();
        registry["types"]["Example.Note"] = serde_json::json!({
            "type": "example.Note", "record": "example.NoteProperties", "parse": "example.Note.of", "write": "example.Note.properties",
        });
        let source = served(registry).expect("the task actions generate");
        assert!(source.contains("for { readText <-"), "{source}");
        assert!(source.contains(").flatMap(value => _root_.example.Note.of(value))"), "{source}");
        assert!(!source.contains("chimney"), "generated actions contain no Chimney conversion\n{source}");
    }

    /// The registry is explicit: a type an operation reaches without an entry stops generation, which names it.
    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn served_actions_need_every_reached_type_in_the_registry() {
        let mut registry = registry();
        registry["types"].as_object_mut().expect("the types are an object").remove("Example.Amount");
        let failure = served(registry).expect_err("an unregistered type is not converted");
        assert_eq!(failure.to_string(), "task reaches CSDL types that are not in the Scala registry: Example.Amount");
    }

    /// An entry for a type the CSDL does not declare, or a function for a type that is no type definition, is refused.
    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn the_registry_fits_the_declared_types() {
        let mut unknown = registry();
        unknown["types"]["Example.Gone"] = serde_json::json!({"type": "example.Gone"});
        assert_eq!(served(unknown).expect_err("an undeclared type is refused").to_string(),
            "the Scala registry names Example.Gone, which the CSDL does not declare");
        let mut structured = registry();
        structured["types"]["Example.Note"]["parse"] = "example.Note.parse".into();
        assert_eq!(served(structured).expect_err("a record takes no function").to_string(),
            "Example.Note is no type definition, so the Scala registry gives it no functions");
    }

    // [utest -> dsn~bind-record-operations~1]
    #[test]
    fn served_action_needs_the_registry_to_map_the_entity_to_jpa() {
        let mut registry = registry();
        registry["records"] = serde_json::json!({});
        let failure = served(registry).expect_err("an entity without a record is not served");
        assert_eq!(failure.to_string(), "the Scala registry states no managed JPA entity for Example.Task");
    }

    const KINDS: &str = r#"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Example">
            <EnumType Name="SelectionKind"><Member Name="All"/><Member Name="Listed"/></EnumType>
            <ComplexType Name="Selection"><Property Name="kind" Type="Example.SelectionKind" Nullable="false"/>
              <Property Name="note" Type="Edm.String"/></ComplexType>
            <EntityContainer Name="Service"/>
          </Schema></edmx:DataServices></edmx:Edmx>"#;

    /// The conversion of `Example.Selection`, whose kinds the registry gives `cases`.
    fn cased(cases: serde_json::Value, direction: Direction, input: &str) -> Result<String> {
        cased_in(KINDS, cases, direction, input)
    }

    /// The conversion of the fixture's `Example.Selection`-shaped complex type, whose kinds the registry gives `cases`.
    fn cased_in(source: &str, cases: serde_json::Value, direction: Direction, input: &str) -> Result<String> {
        cased_named(source, "Example.Selection", "Example.SelectionKind", "example.Selection", cases, direction, input)
    }

    fn cased_named(source: &str, complex: &str, kind: &str, scala_type: &str, cases: serde_json::Value,
        direction: Direction, input: &str) -> Result<String> {
        let document = Edmx::parse(source).expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let mut libraries = served_libraries();
        libraries.types = [complex, kind].iter().map(|ty| ((*ty).to_owned(), "task".to_owned())).collect();
        let mut types = serde_json::Map::new();
        types.insert(complex.to_owned(), serde_json::json!({"type": scala_type, "cases": cases}));
        let scala = serde_json::from_value::<ScalaRegistry>(serde_json::json!({"types": types, "records": {}}))
            .expect("the registry reads");
        check_registry(&service, &scala)?;
        let generator = Generator { service: &service, libraries: &libraries, sessions: BTreeSet::new(), registry: &scala.types, records: &scala.records };
        match direction {
            Direction::Read => generator.read_value(complex, input),
            Direction::Write => generator.write_value(complex, input),
        }
    }

    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn an_open_enumeration_keeps_every_member_and_leaves_out_only_an_unrecognized_value() {
        let document = Edmx::parse(r#"<edmx:Edmx Version="4.01" xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx"><edmx:DataServices>
            <Schema Namespace="Example" xmlns="http://docs.oasis-open.org/odata/ns/edm">
              <EnumType Name="PlaceKind"><Annotation Term="ERP.openEnum" Bool="true"/><Member Name="STREET"/><Member Name="BLOCK"/><Member Name="pricingKey"/></EnumType>
              <ComplexType Name="HeldPlace"><Property Name="place" Type="Example.PlaceKind"/></ComplexType>
              <ComplexType Name="RequiredPlace"><Property Name="place" Type="Example.PlaceKind" Nullable="false"/></ComplexType>
            </Schema></edmx:DataServices></edmx:Edmx>"#).expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let mut libraries = served_libraries();
        libraries.types = ["Example.PlaceKind", "Example.HeldPlace", "Example.RequiredPlace"]
            .map(|ty| (ty.to_owned(), "task".to_owned())).into();
        let scala = serde_json::from_value::<ScalaRegistry>(serde_json::json!({
            "types": {
                "Example.PlaceKind": {"type": "example.PlaceKind"},
                "Example.HeldPlace": {"type": "example.HeldPlace"},
                "Example.RequiredPlace": {"type": "example.RequiredPlace"},
            },
            "records": {},
        })).expect("the registry reads");
        let generator = Generator { service: &service, libraries: &libraries, sessions: BTreeSet::new(), registry: &scala.types, records: &scala.records };
        let (place, declared) = service.types.iter()
            .find(|(name, _)| name.to_string() == "Example.PlaceKind").expect("the place kind is declared");
        let model = generator.model(*place, declared).expect("the place kind model generates");
        for expected in [
            "case object `STREET` extends PlaceKind { val csdlName = \"STREET\" }",
            "case object `BLOCK` extends PlaceKind { val csdlName = \"BLOCK\" }",
            "case object `pricingKey` extends PlaceKind { val csdlName = \"pricingKey\" }",
        ] {
            assert!(model.contains(expected), "{}: {}", expected, model);
        }
        assert!(!model.contains("$Unknown"), "{}", model);
        let read = generator.read_value("Example.PlaceKind", "value").expect("the place kind is read");
        assert!(read.contains("case _root_.erp.Example.PlaceKind.`pricingKey` => Right(_root_.example.PlaceKind.`PricingKey`)"), "{}", read);
        assert!(!read.contains("$Unknown"), "{}", read);
        let written = generator.write_value("Example.HeldPlace", "value").expect("the held place is written");
        for expected in [
            "case _root_.example.PlaceKind.`STREET` => Some(_root_.erp.Example.PlaceKind.`STREET`)",
            "case _root_.example.PlaceKind.`BLOCK` => Some(_root_.erp.Example.PlaceKind.`BLOCK`)",
            "case _root_.example.PlaceKind.`PricingKey` => Some(_root_.erp.Example.PlaceKind.`pricingKey`)",
            "case _: _root_.example.PlaceKind.`$Unknown` => None",
        ] {
            assert!(written.contains(expected), "{}: {}", expected, written);
        }
        assert!(written.contains("value.`place`.flatMap(item =>"), "{}", written);
        assert!(!written.contains("chimney"), "{}", written);
        let required = generator.write_value("Example.RequiredPlace", "value")
            .expect_err("a required open enumeration cannot leave an unrecognized value out");
        assert_eq!(required.to_string(),
            "the open enumeration Example.PlaceKind is required, so an unrecognized value cannot be absent");
    }

    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3, dsn~state-kinds-without-unions~1]
    #[test]
    fn a_kind_converts_to_its_registered_case_and_refuses_another_kinds_data() {
        let cases = || serde_json::json!({
            "All": {"type": "example.Selection.All.type"},
            "Listed": {"type": "example.Selection.Listed", "properties": ["note"]},
        });
        let read = cased(cases(), Direction::Read, "input").expect("the selection reads");
        assert!(read.contains("case _root_.erp.Example.SelectionKind.`All` =>"), "{}", read);
        assert!(read.contains("Left(s\"All states no $name\")"), "{}", read);
        assert!(read.contains("_root_.example.Selection.Listed("), "{}", read);
        assert!(read.contains("input.`note`"), "{read}");
        assert!(read.contains("Left(\"Listed states no note\")"), "{read}");
        assert!(!read.contains("stated."), "{read}");
        assert!(!read.contains("chimney"), "{}", read);
        let write = cased(cases(), Direction::Write, "value").expect("the selection writes");
        assert!(write.contains("case _root_.example.Selection.All => _root_.erp.Example.Selection(`kind` = _root_.erp.Example.SelectionKind.`All`, `note` = None)"), "{}", write);
        assert!(write.contains("case value: _root_.example.Selection.Listed => _root_.erp.Example.Selection("), "{}", write);
        assert!(write.contains("`note` = Some(value.`note`)"), "{}", write);
        assert!(!write.contains("chimney"), "{}", write);
    }

    // [utest -> dsn~state-kinds-without-unions~1, dsn~register-scala-domain-types~3]
    #[test]
    fn optional_kind_data_stays_optional_and_required_kind_data_names_the_missing_property() {
        let cases = || serde_json::json!({
            "All": {"type": "example.Selection.All.type"},
            "Listed": {"type": "example.Selection.Listed", "properties": ["note"], "optional": ["note"]},
        });
        let read = cased(cases(), Direction::Read, "input").expect("the optional selection reads");
        assert!(read.contains("input.`note`.fold[Either[String, Option[String]]](Right(None))(value => (Right(value)).map(Some(_)))"), "{}", read);
        assert!(read.contains("_root_.example.Selection.Listed("), "{}", read);
        let write = cased(cases(), Direction::Write, "value").expect("the optional selection writes");
        assert!(write.contains("`note` = value.`note`.map(item => item)"), "{}", write);
        let failure = cased(serde_json::json!({
            "All": {"type": "example.Selection.All.type"},
            "Listed": {"type": "example.Selection.Listed", "properties": ["note"], "optional": ["other"]},
        }), Direction::Read, "input").expect_err("optional data must belong to its case");
        assert_eq!(failure.to_string(), "the optional properties of Example.Selection are not data of its cases");
        let required_note = KINDS.replace("<Property Name=\"note\" Type=\"Edm.String\"/>",
            "<Property Name=\"note\" Type=\"Edm.String\" Nullable=\"false\"/>");
        let failure = cased_in(&required_note, serde_json::json!({
            "All": {"type": "example.Selection.All.type"},
            "Listed": {"type": "example.Selection.Listed", "properties": ["note"]},
        }), Direction::Write, "value").expect_err("required data cannot be left out for another kind");
        assert_eq!(failure.to_string(),
            "Example.Selection/note is required, so another kind cannot leave it absent");
        let single_kind = r#"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
              <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Example">
                <EnumType Name="OnlySelectionKind"><Member Name="Only"/></EnumType>
                <ComplexType Name="OnlySelection"><Property Name="kind" Type="Example.OnlySelectionKind" Nullable="false"/>
                  <Property Name="note" Type="Edm.String" Nullable="false"/></ComplexType>
              </Schema></edmx:DataServices></edmx:Edmx>"#;
        let failure = cased_named(single_kind, "Example.OnlySelection", "Example.OnlySelectionKind",
            "example.OnlySelection", serde_json::json!({
                "Only": {"type": "example.OnlySelection.Only", "properties": ["note"], "optional": ["note"]},
            }), Direction::Write, "value").expect_err("required data cannot be marked optional");
        assert_eq!(failure.to_string(),
            "Example.OnlySelection/note is optional in its case, so the contract must allow it to be absent");
    }

    // [utest -> dsn~state-kinds-without-unions~1, dsn~register-scala-domain-types~3]
    #[test]
    fn kind_data_and_another_kinds_absence_follow_the_declared_collection_shape() {
        let source = r#"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
              <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Example">
                <EnumType Name="BagKind"><Member Name="All"/><Member Name="Listed"/></EnumType>
                <ComplexType Name="Bag"><Property Name="kind" Type="Example.BagKind" Nullable="false"/>
                  <Property Name="required" Type="Collection(Edm.String)" Nullable="false">
                    <Annotation Term="ERP.CollectionName" String="Example.StringList" />
                  </Property>
                  <Property Name="optional" Type="Collection(Edm.String)" Nullable="false">
                    <Annotation Term="ERP.CollectionName" String="Example.StringList" />
                    <Annotation Term="ERP.OptionalCollection" Bool="true" />
                  </Property>
                </ComplexType>
                <EntityContainer Name="Service"/>
              </Schema></edmx:DataServices></edmx:Edmx>"#;
        let document = Edmx::parse(source).expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let mut libraries = served_libraries();
        libraries.types = ["Example.Bag", "Example.BagKind"].map(|ty| (ty.to_owned(), "task".to_owned())).into();
        let scala = serde_json::from_value::<ScalaRegistry>(serde_json::json!({
            "types": {"Example.Bag": {"type": "example.Bag", "cases": {
                "All": {"type": "example.Bag.All", "properties": ["required"]},
                "Listed": {"type": "example.Bag.Listed", "properties": ["optional"]},
            }}},
            "records": {},
        })).expect("the registry reads");
        check_registry(&service, &scala).expect("the registry fits the kinds");
        let generator = Generator { service: &service, libraries: &libraries, sessions: BTreeSet::new(),
            registry: &scala.types, records: &scala.records };
        let read = generator.read_value("Example.Bag", "input").expect("the bag reads");
        assert!(read.contains("input.`optional`.fold[Either[String, List[String]]](Left(\"Listed states no optional\"))"), "{}", read);
        assert!(read.contains("Option.when(input.`required`.nonEmpty)(\"required\")"), "{}", read);
        assert!(read.contains("input.`required`.foldLeft(Right(List.empty): Either[String, List[String]])"), "{}", read);
        let write = generator.write_value("Example.Bag", "value").expect("the bag writes");
        assert!(write.contains("`required` = value.`required`.map(item => item).toVector"), "{}", write);
        assert!(write.contains("`required` = Vector.empty"), "{}", write);
        assert!(write.contains("`optional` = Some(value.`optional`.map(item => item).toVector)"), "{}", write);
        assert!(write.contains("`optional` = None"), "{}", write);
    }

    // [utest -> req~eliminate-chimney~1, dsn~register-scala-domain-types~3]
    #[test]
    fn direct_conversion_preserves_required_optional_and_sparse_collection_shapes() {
        let document = Edmx::parse(r#"<edmx:Edmx Version="4.01" xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx"><edmx:DataServices>
            <Schema Namespace="Example" xmlns="http://docs.oasis-open.org/odata/ns/edm">
              <ComplexType Name="Bag">
                <Property Name="required" Type="Collection(Edm.String)" Nullable="false"/>
                <Property Name="optional" Type="Collection(Edm.String)" Nullable="false">
                  <Annotation Term="ERP.OptionalCollection" Bool="true"/>
                </Property>
                <Property Name="sparse" Type="Collection(Edm.String)" Nullable="false">
                  <Annotation Term="ERP.sparse" Bool="true"/>
                </Property>
              </ComplexType>
            </Schema></edmx:DataServices></edmx:Edmx>"#).expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let mut libraries = served_libraries();
        libraries.types = [("Example.Bag".to_owned(), "task".to_owned())].into();
        let scala = serde_json::from_value::<ScalaRegistry>(serde_json::json!({
            "types": {"Example.Bag": {"type": "example.Bag"}}, "records": {},
        })).expect("the registry reads");
        let generator = Generator { service: &service, libraries: &libraries, sessions: BTreeSet::new(),
            registry: &scala.types, records: &scala.records };
        let read = generator.read_value("Example.Bag", "stated").expect("the bag reads");
        assert!(read.contains("readRequired <-"), "{read}");
        assert!(read.contains("readOptional <- stated."), "{read}");
        assert!(read.contains("Option[List[String]]"), "{read}");
        assert!(read.contains("readSparse <- stated."), "{read}");
        assert!(read.contains("Either[String, Option[String]]"), "{read}");
        let write = generator.write_value("Example.Bag", "value").expect("the bag writes");
        assert!(write.contains("required"), "{write}");
        assert!(write.contains("optional"), "{write}");
        assert!(write.contains("sparse"), "{write}");
        assert!(write.contains("items.map(item => item)"), "{write}");
        assert!(write.contains("item.map(value => value)"), "{write}");
    }

    // [utest -> req~eliminate-chimney~1, dsn~state-kinds-without-unions~1]
    #[test]
    fn the_registered_cases_are_the_declared_kinds_and_hold_every_property() {
        let failure = cased(serde_json::json!({"All": {"type": "example.Selection.All.type"}}), Direction::Read, "stated").expect_err("a kind lacks a case");
        assert_eq!(failure.to_string(), "the cases of Example.Selection are not the members of its kind");
        let failure = cased(serde_json::json!({
            "All": {"type": "example.Selection.All.type"}, "Listed": {"type": "example.Selection.Listed"},
        }), Direction::Read, "stated").expect_err("no case holds the note");
        assert_eq!(failure.to_string(), "the cases of Example.Selection do not hold exactly its other properties");
    }

    // [utest -> dsn~state-kinds-without-unions~1]
    #[test]
    fn a_derived_complex_type_is_refused() {
        let document = Edmx::parse(&KINDS.replace("<ComplexType Name=\"Selection\">", "<ComplexType Name=\"Selection\" Abstract=\"true\">"))
            .expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let Some((_, ServiceType::Value(Type::ComplexType(record)))) = service.types.iter()
            .find(|(name, _)| name.to_string() == "Example.Selection") else { panic!("expected a complex type") };
        assert!(refuse_inheritance("Example.Selection", record).is_err());
    }
}
