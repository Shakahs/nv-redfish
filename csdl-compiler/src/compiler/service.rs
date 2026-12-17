// SPDX-License-Identifier: Apache-2.0
//! OData services expose entity sets and unbound operations at the container root.
//! Their type graph is independent of the Redfish resource hierarchy.

use super::{schema_index::SchemaIndex, Error, QualifiedName, SchemaBundle};
use crate::edmx::{Action, Annotation, EntitySet, EntityType, OperationImport, Schema, SimpleIdentifier, Type};
use std::collections::BTreeMap;

pub enum ServiceType<'a> {
    Entity(&'a EntityType),
    Value(&'a Type),
}

pub enum Resource<'a> {
    Collection(&'a EntitySet),
    Function(&'a OperationImport, &'a Action),
    Action(&'a OperationImport, &'a Action),
}

impl Resource<'_> {
    #[must_use]
    pub const fn name(&self) -> &SimpleIdentifier {
        match self {
            Self::Collection(set) => &set.name,
            Self::Function(import, _) | Self::Action(import, _) => &import.name,
        }
    }
}

pub struct ODataService<'a> {
    pub types: BTreeMap<QualifiedName<'a>, ServiceType<'a>>,
    pub resources: Vec<Resource<'a>>,
    pub bound_functions: Vec<(QualifiedName<'a>, &'a Action)>,
    pub annotations: BTreeMap<&'a str, Vec<&'a Annotation>>,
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
        for schema in self.all_docs().flat_map(|doc| &doc.data_services.schemas) {
            for function in &schema.functions {
                if function.is_bound.into_inner() {
                    bound_functions.push((QualifiedName::new(&schema.namespace, function.name.inner()), function));
                }
            }
            for group in &schema.external_annotations {
                annotations.entry(group.target.as_str()).or_insert_with(Vec::new).extend(&group.annotations);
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
        Ok(ODataService { types, resources, bound_functions, annotations })
    }
}
