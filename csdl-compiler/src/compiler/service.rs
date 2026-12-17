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
}

impl Resource<'_> {
    /// The resource's name in a URL.
    #[must_use]
    pub const fn name(&self) -> &SimpleIdentifier {
        match self {
            Self::Collection(set) => &set.name,
            Self::Function(import, _) | Self::Action(import, _) => &import.name,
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
            .filter_map(|schema| schema.entity_container.as_ref())
        {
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
        Ok(ODataService { types, resources, bound_functions, annotations, container_annotations, terms })
    }
}
