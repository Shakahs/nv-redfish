// SPDX-License-Identifier: Apache-2.0
//! OData services expose entity sets and unbound operations at the container root.
//! Their type graph is independent of the Redfish resource hierarchy.

use super::{schema_index::SchemaIndex, Error, QualifiedName, SchemaBundle};
use crate::edmx::{Action, Annotation, EntitySet, EntityType, OperationImport, Schema, SimpleIdentifier, Term, Type};
use std::collections::BTreeMap;

/// A type the service declares.
pub enum ServiceType<'a> {
    /// An entity type, whose records have a key.
    Entity(&'a EntityType),
    /// A complex type, an enumeration or a type definition.
    Value(&'a Type),
}

/// A resource at the container root.
pub enum Resource<'a> {
    /// An entity set.
    Collection(&'a EntitySet),
    /// A function import and the unbound function it exposes.
    Function(&'a OperationImport, &'a Action),
    /// An action import and the unbound action it exposes.
    Action(&'a OperationImport, &'a Action),
    /// An action bound to a record of the entity set, or to the collection, by its first parameter.
    BoundAction(&'a EntitySet, QualifiedName<'a>, &'a Action),
}

impl Resource<'_> {
    /// The resource's name in a URL.
    #[must_use]
    pub const fn name(&self) -> &SimpleIdentifier {
        match self {
            Self::Collection(set) => &set.name,
            Self::Function(import, _) | Self::Action(import, _) => &import.name,
            Self::BoundAction(_, _, action) => action.name.inner(),
        }
    }
}

/// The declarations of a service with its imports resolved.
pub struct ODataService<'a> {
    /// Every declared type by its qualified name.
    pub types: BTreeMap<QualifiedName<'a>, ServiceType<'a>>,
    /// The container's entity sets, then its actions, then its functions.
    pub resources: Vec<Resource<'a>>,
    /// Functions whose first parameter is the record or collection they apply to.
    pub bound_functions: Vec<(QualifiedName<'a>, &'a Action)>,
    /// Annotations declared apart from their target, by the target's path.
    pub annotations: BTreeMap<&'a str, Vec<&'a Annotation>>,
    /// Annotations written inside the entity container.
    pub container_annotations: Vec<&'a Annotation>,
    /// Every term the document declares.
    pub terms: BTreeMap<QualifiedName<'a>, &'a Term>,
}

fn resolve_import<'a>(
    index: &SchemaIndex<'a>,
    import: &'a OperationImport,
    operations: fn(&Schema) -> &[Action],
) -> Result<&'a Action, Error<'a>> {
    let target = QualifiedName::from(&import.operation);
    let mut matches = index.get(&target.namespace).into_iter().flat_map(operations)
        .filter(|op| !op.is_bound.into_inner() && op.name.inner() == target.name);
    match (matches.next(), matches.next()) {
        (Some(operation), None) => Ok(operation),
        _ => Err(Error::InvalidImport(target)),
    }
}

impl SchemaBundle {
    /// Resolve service declarations while retaining each original qualified type.
    ///
    /// # Errors
    /// Rejects inheritance cycles, unknown entity sets and unresolved imports.
    pub fn compile_odata(&self) -> Result<ODataService<'_>, Error<'_>> {
        let index = SchemaIndex::build(self.all_docs())?;
        let mut types = BTreeMap::new();
        let mut resources = Vec::new();
        let mut bound_functions = Vec::new();
        let mut annotations = BTreeMap::new();
        let mut container_annotations = Vec::new();
        let mut terms = BTreeMap::new();
        for schema in self.all_docs().flat_map(|doc| &doc.data_services.schemas) {
            for function in &schema.functions {
                if function.is_bound.into_inner() {
                    bound_functions.push((QualifiedName::new(&schema.namespace, function.name.inner()), function));
                }
            }
            for group in &schema.external_annotations {
                annotations.entry(group.target.as_str()).or_insert_with(Vec::new).extend(&group.annotations);
            }
            for (name, term) in &schema.terms {
                terms.insert(QualifiedName::new(&schema.namespace, name), term);
            }
            for (name, entity) in &schema.entity_types {
                types.insert(QualifiedName::new(&schema.namespace, name), ServiceType::Entity(entity));
            }
            for (name, value) in &schema.types {
                types.insert(QualifiedName::new(&schema.namespace, name), ServiceType::Value(value));
            }
        }
        for container in self.root_docs.iter().flat_map(|doc| &doc.data_services.schemas)
            .filter_map(|schema| schema.entity_container.as_ref()) {
            container_annotations.extend(&container.annotations);
            for set in &container.entity_sets {
                let target = QualifiedName::from(&set.entity_type);
                index.find_entity_type(target).ok_or(Error::EntityTypeNotFound(target))?;
                resources.push(Resource::Collection(set));
            }
            for import in &container.action_imports {
                resources.push(Resource::Action(import, resolve_import(&index, import, |s| &s.actions)?));
            }
            for import in &container.function_imports {
                resources.push(Resource::Function(import, resolve_import(&index, import, |s| &s.functions)?));
            }
        }
        let sets = resources.iter().filter_map(|resource| match resource {
            Resource::Collection(set) => Some(*set),
            _ => None,
        }).collect::<Vec<_>>();
        for schema in self.root_docs.iter().flat_map(|doc| &doc.data_services.schemas) {
            for action in schema.actions.iter().filter(|action| action.is_bound.into_inner()) {
                let name = QualifiedName::new(&schema.namespace, action.name.inner());
                let binding = action.parameters.first().ok_or(Error::InvalidBinding(name))?;
                let target = QualifiedName::from(binding.ptype.inner());
                let mut matches = sets.iter().filter(|set| QualifiedName::from(&set.entity_type) == target);
                match (matches.next(), matches.next()) {
                    (Some(set), None) => resources.push(Resource::BoundAction(*set, name, action)),
                    _ => return Err(Error::InvalidBinding(name)),
                }
            }
        }
        Ok(ODataService { types, resources, bound_functions, annotations, container_annotations, terms })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::edmx::Edmx;

    fn bound_service(sets: &str) -> String {
        format!(r#"<edmx:Edmx xmlns:edmx="http://docs.oasis-open.org/odata/ns/edmx" Version="4.01">
          <edmx:DataServices><Schema xmlns="http://docs.oasis-open.org/odata/ns/edm" Namespace="Example">
            <EntityType Name="Task"><Key><PropertyRef Name="id"/></Key><Property Name="id" Type="Edm.Int64" Nullable="false"/></EntityType>
            <Action Name="Close" IsBound="true"><Parameter Name="task" Type="Example.Task" Nullable="false"/>
              <Parameter Name="note" Type="Edm.String"/></Action>
            <EntityContainer Name="Service">{sets}</EntityContainer>
          </Schema></edmx:DataServices>
        </edmx:Edmx>"#)
    }

    // [utest -> dsn~compile-odata-client-models~2]
    #[test]
    fn bound_action_resolves_to_the_one_entity_set_of_its_binding_type() {
        let document = Edmx::parse(&bound_service(r#"<EntitySet Name="TaskCollection" EntityType="Example.Task"/>"#))
            .expect("CSDL fixture parses");
        let bundle = SchemaBundle::new(vec![document], vec![]);
        let service = bundle.compile_odata().expect("bound action resolves");
        let bound = service.resources.iter().find_map(|resource| match resource {
            Resource::BoundAction(set, qualified, action) => Some((set, qualified, action)),
            _ => None,
        }).expect("a bound action resource");
        assert_eq!(bound.0.name.to_string(), "TaskCollection");
        assert_eq!(bound.1.to_string(), "Example.Close");
        assert_eq!(bound.2.name.inner().to_string(), "Close");
        assert_eq!(service.resources.iter().find(|resource| matches!(resource, Resource::BoundAction(..)))
            .map(|resource| resource.name().to_string()), Some("Close".to_owned()));
    }

    // [utest -> dsn~compile-odata-client-models~2]
    #[test]
    fn bound_action_needs_exactly_one_entity_set_of_its_binding_type() {
        for sets in ["", r#"<EntitySet Name="Open" EntityType="Example.Task"/><EntitySet Name="Closed" EntityType="Example.Task"/>"#] {
            let document = Edmx::parse(&bound_service(sets)).expect("CSDL fixture parses");
            let bundle = SchemaBundle::new(vec![document], vec![]);
            assert!(matches!(bundle.compile_odata(), Err(Error::InvalidBinding(_))), "{sets}");
        }
    }
}
