// SPDX-License-Identifier: Apache-2.0
//! Scala bindings for a service that answers an OData entity container through Apache Olingo.

use crate::compiler::service::{ODataService, Resource, ServiceType};
use crate::compiler::QualifiedName;
use crate::edmx::annotation::PropertyValue;
use crate::edmx::property::PropertyAttrs;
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

struct Field<'a> {
    name: &'a str,
    ty: String,
}

struct Generator<'a> {
    service: &'a ODataService<'a>,
    libraries: &'a Libraries,
    sessions: BTreeSet<&'a str>,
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
        Ok(format!("_root_.{}.{qualified}", self.libraries.scala_package))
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

    fn operation_values(&self, fields: &[Field<'_>], output: &str, failures: &[(&str, &str)]) -> Result<String> {
        let [value, reader, refusal] =
            ["ODataValue", "ODataFieldReader", "ODataRefusal"].map(|ty| self.runtime(ty));
        let mut reads = String::new();
        for Field { name, ty } in fields {
            let _ = writeln!(reads, "      parameters.readField[{ty}](\"{name}\"),");
        }
        let mut refusals = String::new();
        for (status, failure) in failures {
            let _ = writeln!(refusals, "    case Failure.Http{status}{}(reason) => {refusal}.describe[{}]({status}, reason)",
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
        };
        let restriction = annotation(annotations, term).and_then(|term| term.record.as_ref())
            .ok_or_else(|| Error::other(format!("{name} has no {term}")))?;
        let (parent, method) = match resource {
            Resource::Collection(_) => (String::new(), "GET"),
            Resource::Function(..) => (format!(" extends {}", self.runtime("ODataOperation")), "GET"),
            Resource::Action(..) => (format!(" extends {}", self.runtime("ODataOperation")), "POST"),
        };
        let owner = name.to_string();
        let permissions = self.permissions(&owner, restriction, "permissions")?;
        let by_key = read_by_key(restriction)
            .map(|restriction| self.permissions(&owner, restriction, "keyPermissions")).transpose()?.unwrap_or_default();
        let failures = declared_failures(&owner, restriction)?;
        let mut cases = String::new();
        for (status, failure) in &failures {
            let _ = writeln!(cases, "    case Http{status}{}(reason: {})", local_name(failure), self.type_name(failure)?);
        }
        let values = if matches!(resource, Resource::Collection(_)) {
            String::new()
        } else {
            self.operation_values(&fields, &output, &failures)?
        };
        let path = match resource {
            Resource::Action(import, _) | Resource::Function(import, _) =>
                annotation(&import.annotations, "Core.ResourcePath").map(|value| {
                    let path = value.string.as_deref().ok_or_else(|| Error::other(format!("{name} has a non-string Core.ResourcePath")))?;
                    if path.split('/').any(|part| part.is_empty() || part == "." || part == ".." || part.contains(['{', '}'])) {
                        return Err(Error::other(format!("{name} has an invalid Core.ResourcePath")));
                    }
                    Ok(path)
                }).transpose()?,
            Resource::Collection(_) => None,
        };
        let path = path.map(|path| serde_json::to_string(path).map(|path| format!(
            "  final val Route = \"/api/\" + {path}\n  override val resourcePath = Some({path})\n")))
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
    let generator = Generator { service, libraries, sessions: session_schemes(service)? };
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
    Ok(sources)
}
