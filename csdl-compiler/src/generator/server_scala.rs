// SPDX-License-Identifier: Apache-2.0
//! Scala bindings for a service that answers an OData entity container through Apache Olingo.

use crate::compiler::service::{ODataService, Resource, ServiceType};
use crate::compiler::QualifiedName;
use crate::edmx::annotation::PropertyValue;
use crate::edmx::property::PropertyAttrs;
use crate::edmx::entity_type::{EntityType, Key};
use crate::edmx::{Action, Annotation, AnnotationRecord, ComplexType, EnumType, Property, Type, TypeDefinition, TypeName};
use crate::generator::client_rust::odata::{
    annotation, declared_failures, declared_permissions, flag, records, string, Libraries,
};
use crate::{IsNullable, OneOrCollection};
use std::collections::{BTreeMap, BTreeSet};
use std::convert::TryFrom as _;
use std::fmt::Write as _;
use std::io::{Error, Result};

/// The library that maps every resource of the service to its permissions.
const OPERATION_PERMISSIONS: &str = "operation_permissions";

/// A JVM method has at most 255 parameter slots, and an instance method uses one for its receiver.
const MAXIMUM_CONSTRUCTOR_FIELDS: usize = 253;

/// The package of SAP's operation annotations.
const EDM: &str = "_root_.com.sap.olingo.jpa.metadata.core.edm.annotation";
/// The term naming the JPA entity class that stores an entity type.
const JPA_ENTITY: &str = "ERP.JpaEntity";
/// The term naming the domain record a stored row of an entity type reads as.
const STORED_RECORD: &str = "ERP.StoredRecord";
/// The term naming the repository whose givens convert between the stored record and its JPA entity.
const RECORD_CONVERSIONS: &str = "ERP.RecordConversions";

struct Field<'a> {
    name: &'a str,
    ty: String,
}

/// The persistence an entity type states in the CSDL.
struct Persistence {
    entity: String,
    stored: String,
    conversions: String,
}

/// One operation a library serves: its handler method and its SAP action or function method.
struct ServedAction {
    /// The package of the JPA entity the operation answers, binds or reads, which SAP scans for operations.
    package: Option<String>,
    conversions: Option<String>,
    function: bool,
    handler: String,
    action: String,
}

/// What a served operation answers.
enum ServedAnswer {
    /// The stored record of an entity type, answered as its JPA entity.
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

struct Generator<'a> {
    service: &'a ODataService<'a>,
    libraries: &'a Libraries,
    sessions: BTreeSet<&'a str>,
    /// The registry: the Scala type of each CSDL type, by the CSDL type's qualified name.
    registry: BTreeMap<String, ScalaType>,
}

/// The term naming the Scala domain type a CSDL type converts to and from.
const SCALA_TYPE: &str = "ERP.ScalaType";
/// The term marking a Scala library type that the generated model holds itself.
const HOLD_SCALA_TYPE: &str = "ERP.HoldScalaType";
/// The term naming the domain function from a type definition's stated value to its refined Scala domain value.
const SCALA_READ: &str = "ERP.ScalaRead";
/// The term naming the domain function from a refined Scala domain value to the value its type definition states.
const SCALA_WRITE: &str = "ERP.ScalaWrite";

/// The registry's entry for one CSDL type.
struct ScalaType {
    /// The Scala type's fully qualified name.
    scala: String,
    /// The generated model holds the Scala type itself and declares no class for the CSDL type.
    held: bool,
    /// The domain function from the stated value to the domain value.
    read: Option<String>,
    /// The domain function from the domain value to the stated value.
    write: Option<String>,
}

impl ScalaType {
    /// The entry states the domain's own functions rather than a type whose fields correspond to the model's.
    fn refined(&self) -> bool {
        self.read.is_some() || self.write.is_some()
    }
}

/// Read the registry from the `Annotations` blocks that target CSDL types.
// [impl -> dsn~register-scala-domain-types~2]
fn scala_types(service: &ODataService<'_>) -> Result<BTreeMap<String, ScalaType>> {
    let mut registry = BTreeMap::new();
    for (target, annotations) in &service.annotations {
        let find = |term: &str| annotations.iter().copied().find(|annotation| annotation.term.to_string() == term);
        let Some(entry) = find(SCALA_TYPE) else {
            if [HOLD_SCALA_TYPE, SCALA_READ, SCALA_WRITE].into_iter().any(|term| find(term).is_some()) {
                return Err(Error::other(format!("{target} has no {SCALA_TYPE}")));
            }
            continue;
        };
        let Some(declared) = service.types.iter().find(|(name, _)| name.to_string() == *target).map(|(_, declared)| declared)
        else {
            return Err(Error::other(format!("{SCALA_TYPE} targets {target}, which the CSDL does not declare")));
        };
        let scala = entry.string.clone().ok_or_else(|| Error::other(format!("{target} names no {SCALA_TYPE}")))?;
        let function = |term: &str| find(term).map(|annotation| annotation.string.clone()
            .ok_or_else(|| Error::other(format!("{target} names no function for {term}")))).transpose();
        let registered = ScalaType {
            scala,
            held: find(HOLD_SCALA_TYPE).and_then(|annotation| annotation.bool_value) == Some(true),
            read: function(SCALA_READ)?,
            write: function(SCALA_WRITE)?,
        };
        if registered.refined() && !matches!(declared, ServiceType::Value(Type::TypeDefinition(_))) {
            return Err(Error::other(format!("{target} is no type definition, so it names no {SCALA_READ} or {SCALA_WRITE}")));
        }
        registry.insert((*target).to_owned(), registered);
    }
    Ok(registry)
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
        format!("_root_.{}.{name}", self.libraries.scala_runtime)
    }

    fn type_name(&self, qualified: &str) -> Result<String> {
        if qualified.starts_with("Edm.") {
            return primitive(qualified).map(ToOwned::to_owned);
        }
        if !self.libraries.types.contains_key(qualified) {
            return Err(Error::other(format!("unassigned type {qualified}")));
        }
        if let Some(entry) = self.registry.get(qualified).filter(|entry| entry.held) {
            return Ok(format!("_root_.{}", entry.scala));
        }
        Ok(format!("_root_.{}.{qualified}", self.libraries.scala_package))
    }

    /// The Scala domain type the registry names for a CSDL type.
    fn domain(&self, qualified: &str) -> Result<String> {
        self.registry.get(qualified).map(|entry| format!("_root_.{}", entry.scala))
            .ok_or_else(|| Error::other(format!("{qualified} has no {SCALA_TYPE} in the registry")))
    }

    /// The branches of a union, each with the type its single property wraps.
    fn branches(&self, union: &str) -> Result<Vec<(String, String, String)>> {
        let mut branches = Vec::new();
        for (child, declaration) in &self.service.types {
            let ServiceType::Value(Type::ComplexType(ComplexType { base_type: Some(base), properties, .. })) = declaration else {
                continue;
            };
            if QualifiedName::from(base).to_string() != union {
                continue;
            }
            let [Property { name, attrs: PropertyAttrs::StructuralProperty(wrapped), .. }] = properties.as_slice() else {
                return Err(Error::other(format!("{child} must wrap exactly one value")));
            };
            branches.push((child.to_string(), name.inner().inner().to_owned(), wrapped.ptype.inner().to_string()));
        }
        Ok(branches)
    }

    /// Every type a conversion of `root` reaches through properties and union branches, `root` included.
    fn reach(&self, root: &str, reached: &mut BTreeSet<String>) -> Result<()> {
        if root.starts_with("Edm.") || !reached.insert(root.to_owned()) {
            return Ok(());
        }
        let properties = match self.declared(root) {
            Some(ServiceType::Entity(entity)) => &entity.properties,
            Some(ServiceType::Value(Type::ComplexType(record))) if record.is_abstract.into_inner() => {
                for (_, _, wrapped) in self.branches(root)? {
                    self.reach(&wrapped, reached)?;
                }
                return Ok(());
            }
            Some(ServiceType::Value(Type::ComplexType(record))) => &record.properties,
            _ => return Ok(()),
        };
        for property in properties {
            let ty = match &property.attrs {
                PropertyAttrs::StructuralProperty(p) => p.ptype.inner().to_string(),
                PropertyAttrs::NavigationProperty(p) => p.ptype.inner().to_string(),
            };
            self.reach(&ty, reached)?;
        }
        Ok(())
    }

    /// The conversion of one registered type in one direction, declared in a library's actions.
    fn conversion(&self, qualified: &str, direction: Direction) -> Result<String> {
        let transformer = "_root_.io.scalaland.chimney.Transformer";
        let (domain, contract) = (self.domain(qualified)?, self.type_name(qualified)?);
        let (from, to) = match direction {
            Direction::Read => (&contract, &domain),
            Direction::Write => (&domain, &contract),
        };
        let name = match direction { Direction::Read => "read", Direction::Write => "write" };
        // A refined domain value converts through the domain's own function for the direction.
        let entry = &self.registry[qualified];
        if entry.refined() {
            let (function, term) = match direction {
                Direction::Read => (&entry.read, SCALA_READ),
                Direction::Write => (&entry.write, SCALA_WRITE),
            };
            let function = function.as_ref()
                .ok_or_else(|| Error::other(format!("{qualified} is {name} but names no {term}")))?;
            let body = match direction {
                Direction::Read => format!("stated => _root_.{function}(stated.value)"),
                Direction::Write => format!("value => {contract}(_root_.{function}(value))"),
            };
            return Ok(format!("  private given `{name} {qualified}`: {transformer}[{from}, {to}] = {body}\n"));
        }
        let abstract_union = matches!(self.declared(qualified),
            Some(ServiceType::Value(Type::ComplexType(record))) if record.is_abstract.into_inner());
        if !abstract_union {
            return Ok(format!("  private given `{name} {qualified}`: {transformer}[{from}, {to}] = {transformer}.derive[{from}, {to}]\n"));
        }
        let mut cases = String::new();
        for (branch, field, wrapped) in self.branches(qualified)? {
            let (case, value, branch) = (self.domain(&wrapped)?, self.type_name(&wrapped)?, self.type_name(&branch)?);
            // A branch converts through the conversion declared for its wrapped type, named rather than searched for.
            let converted = if self.registry.get(&wrapped).is_some_and(|entry| entry.held) {
                match direction {
                    Direction::Read => format!("summon[{transformer}[{value}, {case}]]"),
                    Direction::Write => format!("summon[{transformer}[{case}, {value}]]"),
                }
            } else {
                format!("`{name} {wrapped}`")
            };
            let _ = match direction {
                Direction::Read => writeln!(cases, "      case branch: {branch} => {converted}.transform(branch.`{field}`)"),
                Direction::Write => match case.strip_suffix(".type") {
                    Some(singleton) => writeln!(cases, "      case {singleton} => {branch}({converted}.transform({singleton}))"),
                    None => writeln!(cases, "      case branch: {case} => {branch}({converted}.transform(branch))"),
                },
            };
        }
        Ok(format!("  private given `{name} {qualified}`: {transformer}[{from}, {to}] = (union: {from}) => union match {{
{cases}    }}
"))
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
        let value = if flag(&scalar.annotations, &self.libraries.local_date_time) {
            "java.time.LocalDateTime"
        } else {
            primitive(&scalar.underlying_type.to_string())?
        };
        let values = self.runtime("ODataValue");
        Ok(format!("final case class {name}(value: {value})
object {name} {{
  given {values}[{name}] = {values}.named[{name}, {value}](\"{qualified}\", {name}(_), _.value)
}}
"))
    }

    fn codes(&self, name: &str, qualified: &str, codes: &EnumType) -> Result<String> {
        let mut cases = String::new();
        let mut variants = Vec::new();
        let mut numbers = Vec::new();
        for (position, member) in codes.members.iter().enumerate() {
            let wire = member.name.to_string();
            let variant = format!("`{}`", variant_name(&wire));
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

    fn alternatives(&self, name: &str, qualified: QualifiedName<'_>) -> Result<String> {
        let branches = self.service.types.iter().filter_map(|(child, declaration)| match declaration {
            ServiceType::Value(Type::ComplexType(ComplexType { base_type: Some(base), .. }))
                if QualifiedName::from(base) == qualified => Some(child.to_string()),
            _ => None,
        }).collect::<Vec<_>>();
        if branches.is_empty() {
            return Err(Error::other(format!("no alternatives of {qualified}")));
        }
        let [value, alternative, alternatives, complex] =
            ["ODataValue", "ODataAlternative", "ODataAlternatives", "ODataComplex"].map(|ty| self.runtime(ty));
        let mut described = String::new();
        let mut found = String::new();
        for branch in &branches {
            let ty = self.type_name(branch)?;
            let _ = writeln!(described, "      case branch: {ty} => {alternative}(branch, summon[{complex}[{ty}]])");
            let _ = writeln!(found, "      case \"{branch}\" => Some(summon[{complex}[{ty}]])");
        }
        Ok(format!("sealed trait {name}
object {name} {{
  given {value}[{name}] = new {alternatives}[{name}] {{
    val typeName = \"{qualified}\"
    protected def describeAlternative(value: {name}): {alternative}[?] = value match {{
{described}    }}
    protected def findAlternative(name: String): Option[{value}[? <: {name}]] = name match {{
{found}      case _ => None
    }}
  }}
}}
"))
    }

    fn record(&self, name: &str, qualified: &str, parent: &str, kind: &str, properties: &[&Property]) -> Result<String> {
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
            format!("final case class {name}(\n{members}){parent}")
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
            ServiceType::Value(Type::ComplexType(record)) if record.is_abstract.into_inner() =>
                self.alternatives(name, qualified),
            ServiceType::Value(Type::ComplexType(record)) => {
                let mut properties = record.properties.iter().collect::<Vec<_>>();
                let mut parent = String::new();
                let mut base = record.base_type.as_ref();
                while let Some(inherited) = base {
                    let Some(ServiceType::Value(Type::ComplexType(ancestor))) =
                        self.service.types.get(&QualifiedName::from(inherited))
                    else { return Err(Error::other(format!("unknown base type {inherited}"))); };
                    if parent.is_empty() && ancestor.is_abstract.into_inner() {
                        parent = format!(" extends {}", self.type_name(&inherited.to_string())?);
                    }
                    properties = ancestor.properties.iter().chain(properties).collect();
                    base = ancestor.base_type.as_ref();
                }
                self.record(name, &wire, &parent, "ODataComplex", &properties)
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
                self.record(name, &wire, "", "ODataEntity", &properties)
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
        let path = self.service.resource_paths.get(name.inner()).copied();
        let path = path.map(|path| serde_json::to_string(path).map(|path| format!(
            "  final val Route = {path}\n  override val resourcePath = Some({path})\n")))
            .transpose().map_err(Error::from)?.unwrap_or_default();
        Ok(format!("object {name}{parent} {{
  val method = \"{method}\"
  val resource = \"{name}\"
{path}
  type Output = {output}
{}{permissions}{by_key}  enum Failure {{
{cases}  }}
{values}}}
", Self::input(&fields)))
    }

    /// The entity type of the given name, with its base types' properties and key.
    fn entity(&self, qualified: &str) -> Result<(&EntityType, Vec<&Property>, Option<&Key>)> {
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
        Ok((entity, properties, key))
    }

    /// The persistence an entity type states: its JPA entity class, the domain record a stored row reads as, and the
    /// repository whose givens convert between them.
    fn persistence(&self, qualified: &str) -> Result<Persistence> {
        let (entity, _, _) = self.entity(qualified)?;
        let stated = |term: &str| annotation(&entity.annotations, term).and_then(|value| value.string.clone())
            .ok_or_else(|| Error::other(format!("{qualified} states no {term}")));
        Ok(Persistence {
            entity: stated(JPA_ENTITY)?,
            stored: stated(STORED_RECORD)?,
            conversions: stated(RECORD_CONVERSIONS)?,
        })
    }

    /// The declaration of the type of the given qualified name.
    fn declared(&self, qualified: &str) -> Option<&ServiceType<'_>> {
        self.service.types.iter().find(|(name, _)| name.to_string() == qualified).map(|(_, declared)| declared)
    }

    /// The type and JavaBeans getter of an entity's single key.
    fn key(&self, qualified: &str) -> Result<(String, String)> {
        let (_, properties, key) = self.entity(qualified)?;
        let [reference] = key.map(|key| key.property_ref.as_slice()).unwrap_or_default() else {
            return Err(Error::other(format!("{qualified} needs exactly one key property to bind an action")));
        };
        let name = reference.name.inner().inner();
        let property = properties.iter().find(|property| property.name.inner().inner() == name)
            .ok_or_else(|| Error::other(format!("unknown key field {qualified}/{name}")))?;
        let PropertyAttrs::StructuralProperty(property) = &property.attrs else {
            return Err(Error::other(format!("key must be a structural field: {qualified}/{name}")));
        };
        Ok((property.ptype.inner().to_string(), format!("get{}", variant_name(name))))
    }

    /// The handler's domain type for a scalar the request states, and the argument that carries `value`, the value SAP
    /// read, into it. A type definition reaches the handler as its domain type, never as the primitive beneath it.
    fn scalar_argument(&self, ty: &str, value: &str) -> Result<(String, String)> {
        if ty.starts_with("Edm.") {
            return Ok((primitive(ty)?.to_owned(), value.to_owned()));
        }
        match self.declared(ty) {
            Some(ServiceType::Value(Type::TypeDefinition(_))) if self.registry.get(ty).is_some_and(|entry| entry.held) =>
                Err(Error::other(format!("{ty} is held as a library type, which SAP cannot read as an operation parameter"))),
            Some(ServiceType::Value(Type::TypeDefinition(_))) => {
                let domain = self.domain(ty)?;
                let argument = format!("{}({value}).transformInto[{domain}]", self.type_name(ty)?);
                Ok((domain, argument))
            }
            _ => Err(Error::other(format!("{ty} is not a scalar"))),
        }
    }

    /// The JVM type SAP reads a scalar of the given type as.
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

    /// What an operation answers: the stored record of an entity, a complex value, or a collection of complex values.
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

    /// The handler method and SAP action or function method of one operation a library serves.
    fn served_action(&self, resource: &Resource<'_>) -> Result<Option<ServedAction>> {
        let (operation, binding, function) = match resource {
            Resource::Action(_, operation) => (*operation, None, false),
            Resource::Function(_, operation) => (*operation, None, true),
            Resource::BoundAction(set, _, operation) => (*operation, Some(set.entity_type.to_string()), false),
            Resource::Collection(_) => return Ok(None),
        };
        let name = resource.name().to_string();
        let operation_type = format!("_root_.{}.{}.operations.{name}", self.libraries.scala_package,
            self.libraries.roots.get(&name).ok_or_else(|| Error::other(format!("unassigned resource {name}")))?);
        let answer = self.served_answer(&name, operation)?;
        let mut packages = Vec::new();
        let mut handler_parameters = Vec::new();
        let mut sap_parameters = Vec::new();
        let mut arguments = Vec::new();
        if let Some(bound) = &binding {
            let parameter = operation.parameters.first()
                .ok_or_else(|| Error::other(format!("{name} has no binding parameter")))?.name.inner().inner();
            let (key, getter) = self.key(bound)?;
            let entity = self.persistence(bound)?.entity;
            let (domain, argument) = self.scalar_argument(&key, &format!(
                "boundKey(Option(`{parameter}`).flatMap(record => Option(record.{getter}())), \"{parameter}\")"))?;
            handler_parameters.push(format!("`{parameter}`: {domain}"));
            sap_parameters.push(format!("@{EDM}.EdmParameter(name = \"{parameter}\") `{parameter}`: _root_.{entity}"));
            arguments.push(argument);
            packages.push(entity);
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
                    sap_parameters.push(format!("@{EDM}.EdmParameter(name = \"{field}\", typeName = \"{ty}\", \
                        isNullable = false) `{field}`: _root_.org.apache.olingo.commons.api.data.ComplexValue"));
                    arguments.push(format!("readDraft[{}](`{field}`, \"{field}\").transformInto[{domain}]",
                        self.type_name(&ty)?));
                }
                Some(ServiceType::Entity(_)) => {
                    let entity = self.persistence(&ty)?.entity;
                    let domain = self.domain(&ty)?;
                    handler_parameters.push(format!("`{field}`: {domain}"));
                    sap_parameters.push(format!("@{EDM}.EdmParameter(name = \"{field}\", `type` = classOf[_root_.{entity}], \
                        isNullable = false) `{field}`: _root_.org.apache.olingo.commons.api.data.Entity"));
                    arguments.push(format!("readRecord[{}](`{field}`, \"{field}\").transformInto[{domain}]",
                        self.type_name(&ty)?));
                    packages.push(entity);
                }
                _ => {
                    let (domain, argument) = self.scalar_argument(&ty, &format!("required(`{field}`, \"{field}\")"))?;
                    let stated = if ty.starts_with("Edm.") { String::new() } else { format!(", typeName = \"{ty}\"") };
                    handler_parameters.push(format!("`{field}`: {domain}"));
                    sap_parameters.push(format!("@{EDM}.EdmParameter(name = \"{field}\"{stated}, isNullable = false) \
                        `{field}`: {}", self.boxed(&ty)?));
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
            let _ = writeln!(cases, "      case failure: {domain} => {operation_type}.describeFailure(\
                {operation_type}.Failure.Http{status}{}(failure.transformInto[{}]))", local_name(failure), self.type_name(failure)?);
            refusals.push(domain);
        }
        let refusals = refusals.join(" | ");
        let complex = self.runtime("ODataComplex");
        let value = "_root_.org.apache.olingo.commons.api.data.ComplexValue";
        let (conversions, answered, returned, sap_result, row) = match answer {
            ServedAnswer::Entity(Persistence { entity, stored, conversions }) => {
                let row = format!("(record: _root_.{stored}) =>
      summon[_root_.io.scalaland.chimney.Transformer[_root_.{stored}, _root_.{entity}]].transform(record)");
                packages.insert(0, entity.clone());
                (Some(conversions), format!("_root_.{stored}"), format!("`type` = classOf[_root_.{entity}]"),
                    format!("_root_.{entity}"), row)
            }
            ServedAnswer::Complex { ty, contract } => {
                let domain = self.domain(&ty)?;
                (None, domain.clone(), format!("`type` = classOf[{value}], typeName = \"{ty}\""), value.to_owned(),
                    format!("(record: {domain}) => summon[{complex}[{contract}]].writeComplex(record.transformInto[{contract}])"))
            }
            ServedAnswer::Complexes { ty, contract } => {
                let domain = self.domain(&ty)?;
                (None, format!("Vector[{domain}]"),
                    format!("`type` = classOf[{value}], typeName = \"{ty}\", isCollection = true"),
                    format!("_root_.java.util.List[{value}]"),
                    format!("(records: Vector[{domain}]) => _root_.scala.jdk.javaapi.CollectionConverters.asJava(
      records.map(record => summon[{complex}[{contract}]].writeComplex(record.transformInto[{contract}])))"))
            }
        };
        let annotation = if function {
            format!("@{EDM}.EdmFunction(name = \"{name}\", isBound = false, hasFunctionImport = true, \
                returnType = new {EDM}.EdmFunction.ReturnType({returned}, isNullable = false))")
        } else {
            format!("@{EDM}.EdmAction(name = \"{name}\", isBound = {}, \
                returnType = new {EDM}.EdmFunction.ReturnType({returned}, isNullable = false))", binding.is_some())
        };
        let method = handler_name(&name);
        let package = packages.first().map(|entity| entity.rsplit_once('.').map(|(package, _)| package.to_owned())
            .ok_or_else(|| Error::other(format!("{entity} names no package")))).transpose()?;
        Ok(Some(ServedAction {
            package,
            conversions,
            function,
            handler: format!("  def {method}({}): _root_.zio.IO[{refusals}, {answered}]\n", handler_parameters.join(", ")),
            action: format!("  {annotation}
  def {method}({}): {sap_result} =
    answer(handlers.{method}({}), {row}) {{
{cases}    }}
", sap_parameters.join(", "), arguments.join(", ")),
        }))
    }

    /// The handler trait and SAP action class of every action a served library holds.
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
            converted.push((Direction::Read, self.key(bound)?.0));
        }
        for parameter in operation.parameters.iter().skip(usize::from(binding.is_some())) {
            converted.push((Direction::Read, parameter.ptype.inner().to_string()));
        }
        if let Some(result) = &operation.return_type {
            let ty = result.rtype.inner().to_string();
            // A stored record answers as its JPA entity, through the record conversions the entity type names.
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

    fn served_actions(&self, library: &str) -> Result<String> {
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
            return Err(Error::other(format!("{library} reaches CSDL types with no {SCALA_TYPE} in the registry: {}",
                unregistered.into_iter().collect::<Vec<_>>().join(", "))));
        }
        let mut actions = Vec::new();
        for resource in resources {
            actions.extend(self.served_action(resource)?);
        }
        if actions.is_empty() {
            return Err(Error::other(format!("{library} serves no actions")));
        }
        let packages = actions.iter().filter_map(|action| action.package.as_deref()).collect::<BTreeSet<_>>();
        let package = match packages.iter().collect::<Vec<_>>().as_slice() {
            [package] => **package,
            [] => return Err(Error::other(format!("{library} answers, binds and reads no stored record"))),
            [first, other, ..] =>
                return Err(Error::other(format!("{library} stores its records in both {first} and {other}"))),
        };
        let conversions = actions.iter().filter_map(|action| action.conversions.clone()).collect::<BTreeSet<_>>();
        let mut registered = String::new();
        for (direction, types) in &reached {
            for ty in types {
                if !self.registry[ty].held {
                    registered.push_str(&self.conversion(ty, *direction)?);
                }
            }
        }
        let imports = conversions.iter().map(|object| format!("  import _root_.{object}.given\n")).collect::<String>();
        let handlers = actions.iter().map(|action| action.handler.as_str()).collect::<String>();
        let methods = actions.iter().map(|action| action.action.as_str()).collect::<Vec<_>>().join("\n");
        let trait_name = format!("{}ActionHandlers", variant_name(library));
        let [handler_base, complex, entity, refusal] =
            ["ODataActionHandlers", "ODataComplex", "ODataEntity", "ODataRefusal"].map(|ty| self.runtime(ty));
        let exception = "_root_.org.apache.olingo.server.api.ODataApplicationException";
        let extension = "_root_.com.sap.olingo.jpa.metadata.core.edm.mapper.extension";
        let functions = if actions.iter().any(|action| action.function) {
            format!(" with {extension}.ODataFunction")
        } else {
            String::new()
        };
        // Each reader is written only where an operation reads its kind of parameter, so none goes unused.
        let candidates = [
            ("boundKey(", "  private def boundKey[K](key: Option[K], parameter: String): K =
    key.getOrElse(throw invalid(s\"The $parameter key is required\"))
".to_owned()),
            ("required(", "  private def required[V](value: V, parameter: String): V =
    Option(value).getOrElse(throw invalid(s\"The $parameter is required\"))
".to_owned()),
            ("readRecord[", format!("  private def readRecord[R](value: _root_.org.apache.olingo.commons.api.data.Entity, parameter: String)
      (using declared: {entity}[R]): R =
    Option(value).toRight(s\"The $parameter is required\").flatMap(entity => declared.readValue(
      _root_.org.apache.olingo.commons.api.data.Property(entity.getType, parameter,
        _root_.org.apache.olingo.commons.api.data.ValueType.ENTITY, entity)))
      .fold(reason => throw invalid(reason), identity)
")),
            ("readDraft[", format!("  private def readDraft[C](value: _root_.org.apache.olingo.commons.api.data.ComplexValue, parameter: String)
      (using declared: {complex}[C]): C =
    Option(value).toRight(s\"The $parameter is required\").flatMap(declared.readComplex)
      .fold(reason => throw invalid(reason), identity)
")),
        ];
        let used = candidates.iter().filter(|(call, _)| methods.contains(call))
            .map(|(_, reader)| reader.as_str()).collect::<Vec<_>>();
        let readers = if used.is_empty() {
            String::new()
        } else {
            format!("  private def invalid(reason: String): {exception} =
    new {exception}(reason, 400, _root_.java.util.Locale.ROOT, \"InvalidParameters\")

{}", used.join("\n"))
        };
        Ok(format!("package {package} {{

/** The business rules behind the {library} operations, in domain types. */
@_root_.scala.annotation.experimental
trait {trait_name} extends {handler_base} {{
  final def handlerType: Class[? <: {handler_base}] = classOf[{trait_name}]
{handlers}}}

/** SAP's {library} operations. Each reads its parameters, runs its handler, and answers the stored record, the
  * complex values or the declared failure.
  */
@_root_.scala.annotation.experimental
final class {}Actions(parameters: _root_.com.sap.olingo.jpa.metadata.api.JPARequestParameterMap)
    extends {extension}.ODataAction{functions} {{
  import _root_.io.scalaland.chimney.dsl.*
{imports}{registered}
  private val handlers = parameters.get(classOf[{trait_name}].getName).asInstanceOf[{trait_name}]
  private val metadata =
    parameters.get(classOf[_root_.org.apache.olingo.server.api.ServiceMetadata].getName)
      .asInstanceOf[_root_.org.apache.olingo.server.api.ServiceMetadata]

{methods}{readers}
  private def answer[F <: Throwable, R, E](work: _root_.zio.IO[F, R], row: R => E)(describe: F => {refusal}): E =
    _root_.my.groupId.codec.BlockingShell.runWrite(work) match {{
      case Right(record) => row(record)
      case Left(failure) =>
        val refused = describe(failure)
        val code = failure.getClass.getSimpleName
        throw refused.annotationTerm.fold[{exception}](
          new {exception}(failure.getMessage, refused.status, _root_.java.util.Locale.ROOT, code))(term =>
          new _root_.com.sap.olingo.jpa.metadata.api.JPAOperationError(
            failure.getMessage, refused.status, code, term, refused.value, metadata))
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
            let declaration = format!("_root_.{}.{library}.operations.{name}", self.libraries.scala_package);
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
/// Returns an error if the selected roots, types, permissions or permission catalog cannot be resolved.
pub fn generate_libraries(service: &ODataService<'_>, libraries: &Libraries) -> Result<BTreeMap<String, String>> {
    let generator = Generator { service, libraries, sessions: session_schemes(service)?, registry: scala_types(service)? };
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
    for library in &libraries.served_actions {
        sources.insert(format!("{library}_actions"), generator.served_actions(library)?);
    }
    Ok(sources)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::SchemaBundle;
    use crate::edmx::Edmx;

    /// The registry entries of every type the fixture's operations reach.
    const REGISTRY: &str = r#"
            <Annotations Target="Example.Task"><Annotation Term="ERP.ScalaType" String="example.Task"/></Annotations>
            <Annotations Target="Example.TaskId"><Annotation Term="ERP.ScalaType" String="example.TaskId"/></Annotations>
            <Annotations Target="Example.Note"><Annotation Term="ERP.ScalaType" String="example.Note"/></Annotations>
            <Annotations Target="Example.Missing"><Annotation Term="ERP.ScalaType" String="example.Missing"/></Annotations>
            <Annotations Target="Example.Amount"><Annotation Term="ERP.ScalaType" String="squants.market.Money"/>
              <Annotation Term="ERP.HoldScalaType" Bool="true"/></Annotations>"#;

    fn served_service(persistence: &str, registry: &str) -> String {
        format!(r##"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Example">
            <EntityType Name="Task"><Key><PropertyRef Name="id"/></Key>
              <Property Name="id" Type="Example.TaskId" Nullable="false"/>{persistence}</EntityType>
            <TypeDefinition Name="TaskId" UnderlyingType="Edm.Int64"/>
            <TypeDefinition Name="Amount" UnderlyingType="Edm.Decimal"/>
            <ComplexType Name="Note"><Property Name="text" Type="Edm.String"/>
              <Property Name="amount" Type="Example.Amount"/></ComplexType>{registry}
            <ComplexType Name="Missing"><Property Name="reason" Type="Edm.String"/></ComplexType>
            <Action Name="Close" IsBound="true">
              <Parameter Name="task" Type="Example.Task" Nullable="false"/>
              <Parameter Name="note" Type="Example.Note" Nullable="false"/>
              <ReturnType Type="Example.Task" Nullable="false"/>
              <Annotation Term="Capabilities.OperationRestrictions"><Record>
                <PropertyValue Property="ErrorResponses"><Collection><Record>
                  <PropertyValue Property="StatusCode" String="404"/>
                  <Annotation Term="Core.Links"><Collection><Record>
                    <PropertyValue Property="rel" String="describedby"/>
                    <PropertyValue Property="href" String="#Example.Missing"/>
                  </Record></Collection></Annotation>
                </Record></Collection></PropertyValue>
              </Record></Annotation>
            </Action>
            <Function Name="Read">
              <Parameter Name="id" Type="Example.TaskId" Nullable="false"/>
              <Parameter Name="draft" Type="Example.Task" Nullable="false"/>
              <ReturnType Type="Collection(Example.Note)" Nullable="false"/>
              <Annotation Term="Capabilities.OperationRestrictions"><Record>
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
        </edmx:Edmx>"##)
    }

    fn served_libraries() -> Libraries {
        serde_json::from_value(serde_json::json!({
            "CodeLabels": "ERP.CodeLabels", "DomainValues": "domain_values", "EnumValue": "ERP.EnumValue",
            "LocalDateTime": "ERP.localDateTimeFormat", "OptionalCollection": "ERP.OptionalCollection",
            "PermissionMapping": "ERP.Security.PermissionMapping", "PermissionType": "ERP.Security.ApplicationPermission",
            "Roots": {"Close": "task", "Read": "task", "TaskCollection": "task"}, "ScalaPackage": "erp", "ScalaRuntime": "example.odata",
            "Sensitive": "ERP.sensitive", "ServedActions": ["task"], "Sparse": "ERP.sparse", "UnitPrice": "ERP.UsdUnitPrice",
            "Types": {"Example.Amount": "task", "Example.Missing": "task", "Example.Note": "task", "Example.Task": "task", "Example.TaskId": "task"},
        })).expect("libraries fixture reads")
    }

    fn served(persistence: &str, registry: &str) -> Result<String> {
        let document = Edmx::parse(&served_service(persistence, registry)).expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("the service compiles");
        let libraries = served_libraries();
        let generator = Generator { service: &service, libraries: &libraries, sessions: BTreeSet::new(), registry: scala_types(&service).expect("the registry reads") };
        generator.served_actions("task")
    }

    // [utest -> dsn~bind-record-operations~1]
    #[test]
    fn served_action_runs_its_handler_in_domain_types_and_answers_the_stated_entity() {
        let source = served(r#"<Annotation Term="ERP.JpaEntity" String="example.db.TaskEntity"/>
            <Annotation Term="ERP.StoredRecord" String="example.Task[example.Issued]"/>
            <Annotation Term="ERP.RecordConversions" String="example.db.TaskRepository"/>"#, REGISTRY)
            .expect("the task actions generate");
        for expected in [
            "package example.db {",
            "trait TaskActionHandlers extends _root_.example.odata.ODataActionHandlers {",
            "  def close(`task`: _root_.example.TaskId, `note`: _root_.example.Note): _root_.zio.IO[_root_.example.Missing, _root_.example.Task[example.Issued]]",
            "  def read(`id`: _root_.example.TaskId, `draft`: _root_.example.Task): _root_.zio.IO[_root_.example.Missing, Vector[_root_.example.Note]]",
            "final class TaskActions(",
            "extends _root_.com.sap.olingo.jpa.metadata.core.edm.mapper.extension.ODataAction with _root_.com.sap.olingo.jpa.metadata.core.edm.mapper.extension.ODataFunction {",
            "  import _root_.example.db.TaskRepository.given",
            "EdmAction(name = \"Close\", isBound = true, returnType = new _root_.com.sap.olingo.jpa.metadata.core.edm.annotation.EdmFunction.ReturnType(`type` = classOf[_root_.example.db.TaskEntity], isNullable = false))",
            "EdmParameter(name = \"task\") `task`: _root_.example.db.TaskEntity",
            "EdmParameter(name = \"note\", typeName = \"Example.Note\", isNullable = false) `note`: _root_.org.apache.olingo.commons.api.data.ComplexValue",
            "handlers.close(_root_.erp.Example.TaskId(boundKey(Option(`task`).flatMap(record => Option(record.getId())), \"task\")).transformInto[_root_.example.TaskId], readDraft[_root_.erp.Example.Note](`note`, \"note\").transformInto[_root_.example.Note])",
            "case failure: _root_.example.Missing => _root_.erp.task.operations.Close.describeFailure(_root_.erp.task.operations.Close.Failure.Http404Missing(failure.transformInto[_root_.erp.Example.Missing]))",
            "EdmFunction(name = \"Read\", isBound = false, hasFunctionImport = true, returnType = new _root_.com.sap.olingo.jpa.metadata.core.edm.annotation.EdmFunction.ReturnType(`type` = classOf[_root_.org.apache.olingo.commons.api.data.ComplexValue], typeName = \"Example.Note\", isCollection = true, isNullable = false))",
            "EdmParameter(name = \"id\", typeName = \"Example.TaskId\", isNullable = false) `id`: java.lang.Long",
            "EdmParameter(name = \"draft\", `type` = classOf[_root_.example.db.TaskEntity], isNullable = false) `draft`: _root_.org.apache.olingo.commons.api.data.Entity",
            "def read(@",
            "): _root_.java.util.List[_root_.org.apache.olingo.commons.api.data.ComplexValue] =",
            "handlers.read(_root_.erp.Example.TaskId(required(`id`, \"id\")).transformInto[_root_.example.TaskId], readRecord[_root_.erp.Example.Task](`draft`, \"draft\").transformInto[_root_.example.Task])",
            "summon[_root_.example.odata.ODataComplex[_root_.erp.Example.Note]].writeComplex(record.transformInto[_root_.erp.Example.Note])",
            "private def required[V]",
            "private def readRecord[R]",
        ] {
            assert!(source.contains(expected), "missing {expected} in\n{source}");
        }
    }

    /// Each registered type converts through its own transformer, in the directions the operations need. A held type
    /// is the same Scala type on both sides and needs none.
    // [utest -> dsn~register-scala-domain-types~2]
    #[test]
    fn served_actions_convert_each_registered_type_through_its_own_transformer() {
        let source = served(r#"<Annotation Term="ERP.JpaEntity" String="example.db.TaskEntity"/>
            <Annotation Term="ERP.StoredRecord" String="example.Task[example.Issued]"/>
            <Annotation Term="ERP.RecordConversions" String="example.db.TaskRepository"/>"#, REGISTRY)
            .expect("the task actions generate");
        let transformer = "_root_.io.scalaland.chimney.Transformer";
        for (name, from, to) in [
            ("read Example.TaskId", "_root_.erp.Example.TaskId", "_root_.example.TaskId"),
            ("read Example.Task", "_root_.erp.Example.Task", "_root_.example.Task"),
            ("read Example.Note", "_root_.erp.Example.Note", "_root_.example.Note"),
            ("write Example.Note", "_root_.example.Note", "_root_.erp.Example.Note"),
            ("write Example.Missing", "_root_.example.Missing", "_root_.erp.Example.Missing"),
        ] {
            let expected = format!("  private given `{name}`: {transformer}[{from}, {to}] = {transformer}.derive[{from}, {to}]");
            assert!(source.contains(&expected), "missing {expected} in\n{source}");
        }
        assert!(!source.contains("Example.Amount`"), "a held type has no transformer in\n{source}");
        assert!(!source.contains("write Example.Task`"), "nothing answers the task's model in\n{source}");
    }

    /// A type definition whose domain type refines the stated value converts through the domain function its entry
    /// names for the direction an operation reaches, and generation stops when that function is not named.
    // [utest -> dsn~register-scala-domain-types~2]
    #[test]
    fn served_actions_convert_refined_values_through_the_registered_domain_functions() {
        let persistence = r#"<Annotation Term="ERP.JpaEntity" String="example.db.TaskEntity"/>
            <Annotation Term="ERP.StoredRecord" String="example.Task[example.Issued]"/>
            <Annotation Term="ERP.RecordConversions" String="example.db.TaskRepository"/>"#;
        let refined = |function: &str| REGISTRY.replace(
            r#"<Annotation Term="ERP.ScalaType" String="example.TaskId"/>"#,
            &format!(r#"<Annotation Term="ERP.ScalaType" String="example.TaskId"/>{function}"#));
        let source = served(persistence, &refined(r#"<Annotation Term="ERP.ScalaRead" String="example.TaskId.number"/>"#))
            .expect("the task actions generate");
        let expected = "  private given `read Example.TaskId`: _root_.io.scalaland.chimney.Transformer[_root_.erp.Example.TaskId, \
            _root_.example.TaskId] = stated => _root_.example.TaskId.number(stated.value)";
        assert!(source.contains(expected), "missing {expected} in\n{source}");
        let failure = served(persistence, &refined(r#"<Annotation Term="ERP.ScalaWrite" String="example.TaskId.value"/>"#))
            .expect_err("a refined value read without a read function is not converted");
        assert_eq!(failure.to_string(), "Example.TaskId is read but names no ERP.ScalaRead");
    }

    /// The registry is explicit: a type an operation reaches without an entry stops generation, which names it.
    // [utest -> dsn~register-scala-domain-types~2]
    #[test]
    fn served_actions_need_every_reached_type_in_the_registry() {
        let registry = REGISTRY.lines()
            .filter(|line| !line.contains("Example.Amount") && !line.contains("HoldScalaType"))
            .collect::<Vec<_>>().join("\n");
        let failure = served(r#"<Annotation Term="ERP.JpaEntity" String="example.db.TaskEntity"/>
            <Annotation Term="ERP.StoredRecord" String="example.Task[example.Issued]"/>
            <Annotation Term="ERP.RecordConversions" String="example.db.TaskRepository"/>"#, &registry)
            .expect_err("an unregistered type is not converted");
        assert_eq!(failure.to_string(), "task reaches CSDL types with no ERP.ScalaType in the registry: Example.Amount");
    }

    // [utest -> dsn~bind-record-operations~1]
    #[test]
    fn served_action_needs_the_entity_to_state_its_persistence() {
        let failure = served("", REGISTRY).expect_err("an entity without persistence is not served");
        assert_eq!(failure.to_string(), "Example.Task states no ERP.JpaEntity");
    }
}
