//! Collection addressing for generated entity sets.

use odata_protocol::{
    AllowedPredicates, CollectionPredicate, FilterableProperty, Navigation, Projectable, Projected, ProjectedProperty,
    ProjectedRecord, Property, PropertyFilter, RecordOrRecordCollection, RecordProperty, Selector,
};
use reqwest::Url;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::marker::PhantomData;
use std::sync::Arc;
use url::form_urlencoded::{Serializer, Target};

use odata_url_symbols::{
    AGGREGATE, APPLY, AS, ASC, AVERAGE, COUNT, COUNTDISTINCT, DESC, EXPAND, FILTER,
    FILTER_TRANSFORMATION, GROUPBY, MAX, MIN, ORDERBY, SELECT, SKIP, SUM, TOP, WITH,
};

/// OData has no standard method for counting the records that hold a value for a property. The service announces this one.
const COUNT_RECORDED_VALUES: &str = "ERP.count";

/// The order `$orderby` puts a property's values in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SortDirection {
    Ascending,
    Descending,
}

/// How `$apply` aggregates a property's values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AggregateMethod {
    Count,
    DistinctCount,
    Sum,
    Min,
    Max,
    Average,
}

/// One property on the way to a field, which holds the next record of the path.
#[derive(Clone, Copy)]
struct PathStep {
    name: &'static str,
    expands: bool,
}

/// A structural field reached through zero or more CSDL properties that hold records.
#[must_use]
pub struct PropertyPath<R, V, const GROUP: bool, const AGG: bool> {
    links: Vec<PathStep>,
    name: &'static str,
    literal: super::Literal,
    predicates: AllowedPredicates,
    record: PhantomData<fn(R) -> V>,
}

impl<R, V, const G: bool, const A: bool> From<&Property<R, V, G, A>> for PropertyPath<R, V, G, A> {
    fn from(field: &Property<R, V, G, A>) -> Self {
        Self { links: Vec::new(), name: field.name, literal: field.literal, predicates: field.predicates, record: PhantomData }
    }
}

impl<R, V, const G: bool, const A: bool, P> From<&FilterableProperty<R, V, G, A, P>> for PropertyPath<R, V, G, A> {
    fn from(field: &FilterableProperty<R, V, G, A, P>) -> Self { Self::from(&field.property) }
}

impl<R: Projectable + 'static, V: 'static, const G: bool, const A: bool> From<&ProjectedProperty<R, V, G, A>> for PropertyPath<R, V, G, A> {
    fn from(field: &ProjectedProperty<R, V, G, A>) -> Self {
        Self::from(field.property())
    }
}

impl<R, V, const G: bool, const A: bool> PropertyPath<R, V, G, A> {
    pub fn through<Parent, Kind: RecordProperty, const L: bool, const M: bool>(
        mut self, link: &Selector<Parent, R, Kind, L, M>,
    ) -> PropertyPath<Parent, V, G, A> {
        self.links.insert(0, PathStep { name: link.name, expands: Kind::EXPANDS });
        PropertyPath { links: self.links, name: self.name, literal: self.literal, predicates: self.predicates, record: PhantomData }
    }

    /// The field's `OData` path from the collection's own record.
    #[must_use]
    pub fn path(&self) -> String {
        self.links.iter().map(|step| step.name).chain(std::iter::once(self.name)).collect::<Vec<_>>().join("/")
    }

    /// How a filter writes this field's values.
    #[must_use]
    pub fn literal(&self) -> super::Literal { self.literal }

    /// The field's own name on the record that declares it.
    #[must_use]
    pub fn name(&self) -> &'static str { self.name }

    /// The predicates the CSDL allows on this field, for a caller that knows its type only at run time.
    pub fn filter(&self) -> PropertyFilter<R, V> where V: Serialize {
        // A field of a related record is null when there is no such record.
        let null = self.predicates.null || (self.predicates.equals && !self.links.is_empty());
        PropertyFilter::new(self.path(), self.literal, AllowedPredicates { null, ..self.predicates })
    }

    /// This path for a grouping, when the CSDL declares the field groupable.
    #[must_use]
    pub fn groupable(&self) -> Option<PropertyPath<R, V, true, A>> {
        G.then(|| PropertyPath { links: self.links.clone(), name: self.name, literal: self.literal, predicates: self.predicates, record: PhantomData })
    }

    /// This path for a measure, when the CSDL declares the field aggregatable.
    #[must_use]
    pub fn aggregatable(&self) -> Option<PropertyPath<R, V, G, true>> {
        A.then(|| PropertyPath { links: self.links.clone(), name: self.name, literal: self.literal, predicates: self.predicates, record: PhantomData })
    }
}

impl<R, V, const G: bool, const A: bool> Clone for PropertyPath<R, V, G, A> {
    fn clone(&self) -> Self {
        Self { links: self.links.clone(), name: self.name, literal: self.literal, predicates: self.predicates, record: PhantomData }
    }
}

/// A related record, or collection of them, reached from a record `R` through zero or more CSDL properties that hold
/// records.
#[must_use]
pub struct NavigationPath<R, V> {
    links: Vec<PathStep>,
    name: &'static str,
    record: PhantomData<fn(R) -> V>,
}

impl<R, V, const G: bool, const A: bool> From<&Navigation<R, V, G, A>> for NavigationPath<R, V> {
    fn from(navigation: &Navigation<R, V, G, A>) -> Self {
        Self { links: Vec::new(), name: navigation.name, record: PhantomData }
    }
}

impl<R, V> NavigationPath<R, V> {
    pub fn through<Parent, Holder: RecordOrRecordCollection<R>, Kind: RecordProperty, const L: bool, const M: bool>(
        mut self, holder: &Selector<Parent, Holder, Kind, L, M>,
    ) -> NavigationPath<Parent, V> {
        self.links.insert(0, PathStep { name: holder.name, expands: Kind::EXPANDS });
        NavigationPath { links: self.links, name: self.name, record: PhantomData }
    }
}

type ReadProjectedValue<R, V> = dyn for<'row> Fn(&'row <R as Projectable>::Projection) -> Projected<&'row V> + Send + Sync;

/// A generated property and the route to its value through projected records.
#[must_use]
pub struct ProjectionPath<R: Projectable, V, const GROUP: bool, const AGG: bool> {
    property_path: PropertyPath<R, V, GROUP, AGG>,
    read: Arc<ReadProjectedValue<R, V>>,
}

impl<R: Projectable + 'static, V: 'static, const G: bool, const A: bool> From<&'static ProjectedProperty<R, V, G, A>>
    for ProjectionPath<R, V, G, A>
{
    fn from(field: &'static ProjectedProperty<R, V, G, A>) -> Self {
        Self {
            property_path: PropertyPath::from(field),
            read: Arc::new(move |row| match field.read(row) {
                Projected::Omitted => Projected::Omitted,
                Projected::Null => Projected::Null,
                Projected::Value(value) => Projected::Value(value),
                Projected::Invalid(error) => Projected::Invalid(error.clone()),
            }),
        }
    }
}

impl<R: Projectable + 'static, V: 'static, const G: bool, const A: bool> ProjectionPath<R, V, G, A> {
    pub fn through<P: Projectable + 'static, Kind: RecordProperty + 'static, const NG: bool, const NA: bool>(
        self, holder: &'static ProjectedRecord<P, R, Kind, NG, NA>,
    ) -> ProjectionPath<P, V, G, A> {
        let Self { property_path, read } = self;
        ProjectionPath {
            property_path: property_path.through(holder.selector()),
            read: Arc::new(move |row| match holder.read(row) {
                Projected::Omitted => Projected::Omitted,
                Projected::Null => Projected::Null,
                Projected::Value(record) => read(record.as_ref()),
                Projected::Invalid(error) => Projected::Invalid(error.clone()),
            }),
        }
    }

    #[must_use]
    pub fn read<'row>(&self, row: &'row R::Projection) -> Projected<&'row V> {
        (self.read)(row)
    }
}

impl<R: Projectable, V, const G: bool, const A: bool> Clone for ProjectionPath<R, V, G, A> {
    fn clone(&self) -> Self {
        Self { property_path: self.property_path.clone(), read: self.read.clone() }
    }
}

impl<R: Projectable, V, const G: bool, const A: bool> From<&ProjectionPath<R, V, G, A>> for PropertyPath<R, V, G, A> {
    fn from(field: &ProjectionPath<R, V, G, A>) -> Self {
        field.property_path.clone()
    }
}

impl<R: Projectable, V, const G: bool, const A: bool> From<&Self> for ProjectionPath<R, V, G, A> {
    fn from(field: &Self) -> Self { field.clone() }
}

/// What a request asks of one record: its fields, including those of the complex values it holds, and
/// the related records to expand.
#[derive(Clone, Debug, Default)]
struct Selection {
    /// Whether the request reads the whole record, whichever of its fields it also names.
    whole: bool,
    fields: BTreeSet<String>,
    links: BTreeMap<String, Self>,
}

impl Selection {
    /// The selection of the record `steps` reach, and the complex properties between that record and the path's end.
    fn open_record(&mut self, steps: Vec<PathStep>) -> (&mut Self, Vec<&'static str>) {
        let mut record = self;
        let mut within_record = Vec::new();
        for step in steps {
            within_record.push(step.name);
            if step.expands {
                record = record.links.entry(std::mem::take(&mut within_record).join("/")).or_default();
            }
        }
        (record, within_record)
    }

    fn expand<R, V>(&mut self, navigation: NavigationPath<R, V>) {
        let (record, mut within_record) = self.open_record(navigation.links);
        within_record.push(navigation.name);
        record.links.entry(within_record.join("/")).or_default().whole = true;
    }

    fn expansions(&self) -> String {
        self.links.iter().map(|(link, child)| {
            let mut options = Vec::new();
            if !child.whole && !child.fields.is_empty() {
                options.push(format!("{SELECT}={}", child.columns()));
            }
            if !child.links.is_empty() {
                options.push(format!("{EXPAND}={}", child.expansions()));
            }
            if options.is_empty() { link.clone() } else { format!("{link}({})", options.join(";")) }
        }).collect::<Vec<_>>().join(",")
    }

    fn columns(&self) -> String {
        self.fields.iter().map(String::as_str).collect::<Vec<_>>().join(",")
    }
}

/// The related records an operation's answer carries inline beside the record `R` it returns.
#[derive(Debug)]
#[must_use]
pub struct RelatedRecordsExpansion<R> {
    related: Selection,
    record: PhantomData<fn() -> R>,
}

impl<R> Default for RelatedRecordsExpansion<R> {
    fn default() -> Self { Self { related: Selection::default(), record: PhantomData } }
}

impl<R> RelatedRecordsExpansion<R> {
    pub fn expand<V>(mut self, navigation: impl Into<NavigationPath<R, V>>) -> Self {
        self.related.expand(navigation.into());
        self
    }

    #[must_use]
    pub fn apply(&self, mut url: Url) -> Url {
        if !self.related.links.is_empty() {
            url.query_pairs_mut().append_pair(EXPAND, &self.related.expansions());
        }
        super::encode_query_spaces(url)
    }
}

#[derive(Clone, Debug)]
enum Measure {
    Records,
    Property { path: String, method: AggregateMethod },
}

impl Measure {
    fn expression(&self, index: usize) -> String {
        let expression = match self {
            Self::Records => COUNT.to_owned(),
            Self::Property { path, method } => match method {
                AggregateMethod::Count => format!("{path} {WITH} {COUNT_RECORDED_VALUES}"),
                AggregateMethod::DistinctCount => format!("{path} {WITH} {COUNTDISTINCT}"),
                AggregateMethod::Sum => format!("{path} {WITH} {SUM}"),
                AggregateMethod::Min => format!("{path} {WITH} {MIN}"),
                AggregateMethod::Max => format!("{path} {WITH} {MAX}"),
                AggregateMethod::Average => format!("{path} {WITH} {AVERAGE}"),
            },
        };
        format!("{expression} {AS} {}", odata_protocol::AggregateValues::measure_name(index))
    }
}

fn sort_expression(field: &str, direction: SortDirection) -> String {
    let direction = match direction {
        SortDirection::Ascending => ASC,
        SortDirection::Descending => DESC,
    };
    format!("{field} {direction}")
}

// [impl -> dsn~generate-one-erp-api-client~1]
#[derive(Debug)]
#[must_use]
pub struct CollectionQuery<R> {
    filters: Vec<CollectionPredicate<R>>,
    groups: Vec<String>,
    selected: Selection,
    count: bool,
    measures: Vec<Measure>,
    order: Vec<String>,
    window: Option<(u64, u64)>,
    record: PhantomData<fn() -> R>,
}

impl<R> Default for CollectionQuery<R> {
    fn default() -> Self {
        Self { filters: vec![], groups: vec![], selected: Selection::default(), count: false, measures: vec![], order: vec![], window: None, record: PhantomData }
    }
}

impl<R> Clone for CollectionQuery<R> {
    fn clone(&self) -> Self {
        Self {
            filters: self.filters.clone(),
            groups: self.groups.clone(),
            selected: self.selected.clone(),
            count: self.count,
            measures: self.measures.clone(),
            order: self.order.clone(),
            window: self.window,
            record: PhantomData,
        }
    }
}

impl<R> CollectionQuery<R> {
    pub fn with_count(mut self) -> Self {
        self.count = true;
        self
    }

    pub fn select<V, const G: bool, const A: bool>(mut self, field: impl Into<PropertyPath<R, V, G, A>>) -> Self {
        let field = field.into();
        let (record, mut within_record) = self.selected.open_record(field.links);
        within_record.push(field.name);
        record.fields.insert(within_record.join("/"));
        self
    }

    pub fn page(mut self, skip: u64, top: u64) -> Self {
        self.window = Some((skip, top));
        self
    }

    pub fn order_by<V, const G: bool, const A: bool>(mut self, field: impl Into<PropertyPath<R, V, G, A>>, direction: SortDirection) -> Self {
        self.order.push(sort_expression(&field.into().path(), direction));
        self
    }

    pub fn expand<V>(mut self, navigation: impl Into<NavigationPath<R, V>>) -> Self {
        self.selected.expand(navigation.into());
        self
    }

    pub fn group_by<V, const A: bool>(mut self, field: impl Into<PropertyPath<R, V, true, A>>) -> Self {
        self.groups.push(field.into().path());
        self
    }

    /// Fetch all choices after the caller has applied the other columns' filters.
    pub fn distinct<V, const A: bool>(self, field: impl Into<PropertyPath<R, V, true, A>>) -> Self {
        Self { filters: self.filters, ..Self::default() }.group_by(field)
    }

    pub fn aggregate<V, const G: bool>(mut self, field: impl Into<PropertyPath<R, V, G, true>>, method: AggregateMethod) -> Self {
        self.measures.push(Measure::Property { path: field.into().path(), method });
        self
    }

    /// Count the records of each group, or of the whole collection, whatever their properties hold.
    pub fn aggregate_count(mut self) -> Self {
        self.measures.push(Measure::Records);
        self
    }

    /// Sort transformed rows by a measure already requested on the same property.
    #[must_use]
    pub fn order_by_aggregate<V, const G: bool>(
        mut self, field: impl Into<PropertyPath<R, V, G, true>>, method: AggregateMethod, direction: SortDirection,
    ) -> Option<Self> {
        let path = field.into().path();
        let index = self.measures.iter().position(|measure| matches!(measure, Measure::Property { path: measured, method: by }
            if *measured == path && *by == method))?;
        self.order.push(sort_expression(&odata_protocol::AggregateValues::measure_name(index), direction));
        Some(self)
    }

    fn transformation(&self) -> Option<String> {
        let aggregate = (!self.measures.is_empty()).then(|| {
            let measures = self.measures.iter().enumerate().map(|(index, measure)| measure.expression(index))
                .collect::<Vec<_>>().join(",");
            format!("{AGGREGATE}({measures})")
        });
        if self.groups.is_empty() {
            return aggregate;
        }
        let keys = self.groups.join(",");
        Some(match aggregate {
            Some(measures) => format!("{GROUPBY}(({keys}),{measures})"),
            None => format!("{GROUPBY}(({keys}))"),
        })
    }

    pub fn where_matches(mut self, predicate: CollectionPredicate<R>) -> Self {
        self.filters.push(predicate);
        self
    }

    /// The first property a collection requires in every filter that this query leaves out.
    pub(crate) fn missing_filter(&self, requires_filter: bool, required: &[&'static str]) -> Option<&'static str> {
        let compared = self.filters.iter().flat_map(CollectionPredicate::properties).collect::<BTreeSet<_>>();
        required.iter().copied().find(|property| !compared.contains(property))
            .or_else(|| (requires_filter && self.filters.is_empty()).then_some(FILTER))
    }

    /// The conditions on this query's records as the `OData` filter an operation takes, or nothing when it has none.
    #[must_use]
    pub fn filter_expression(&self) -> Option<String> {
        CollectionPredicate::all_of(self.filters.iter().cloned()).map(|filter| filter.to_string())
    }

    /// This query's system query options as a request for its collection writes them, which a download states as the
    /// rows it holds.
    #[must_use]
    pub fn query_options(&self) -> String {
        let mut options = Serializer::new(String::new());
        self.append_options(&mut options);
        options.finish().replace('+', "%20")
    }

    pub(crate) fn apply_expansion(&self, mut url: Url, name: &str) -> Url {
        let encoded = self.query_options();
        let options = url::form_urlencoded::parse(encoded.as_bytes())
            .map(|(key, value)| format!("{key}={value}")).collect::<Vec<_>>().join(";");
        let expansion = if options.is_empty() { name.to_owned() } else { format!("{name}({options})") };
        url.query_pairs_mut().append_pair(EXPAND, &expansion);
        super::encode_query_spaces(url)
    }

    #[must_use]
    pub fn apply(&self, mut url: Url) -> Url {
        self.append_options(&mut url.query_pairs_mut());
        if url.query() == Some("") {
            url.set_query(None);
        }
        super::encode_query_spaces(url)
    }

    fn append_options<T: Target>(&self, options: &mut Serializer<'_, T>) {
        let filter = self.filter_expression().unwrap_or_default();
        if let Some(mut transformation) = self.transformation() {
            if !filter.is_empty() {
                transformation = format!("{FILTER_TRANSFORMATION}({filter})/{transformation}");
            }
            options.append_pair(APPLY, &transformation);
        } else if !filter.is_empty() {
            options.append_pair(FILTER, &filter);
        }
        if self.count {
            options.append_pair(COUNT, &true.to_string());
        }
        if !self.selected.fields.is_empty() {
            options.append_pair(SELECT, &self.selected.columns());
        }
        if !self.order.is_empty() {
            options.append_pair(ORDERBY, &self.order.join(","));
        }
        if !self.selected.links.is_empty() {
            options.append_pair(EXPAND, &self.selected.expansions());
        }
        if let Some((skip, top)) = self.window {
            options.append_pair(SKIP, &skip.to_string());
            options.append_pair(TOP, &top.to_string());
        }
    }
}
