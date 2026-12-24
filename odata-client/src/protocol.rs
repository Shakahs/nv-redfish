//! Wire metadata for the generated `OData` service bindings.

mod filter;
pub use filter::{Allowed, AllowedPredicates, CollectionPredicate, FilterableProperty, PropertyFilter, format_literal};

use serde::{Serialize, de::DeserializeOwned};
use serde_json::Value;

pub const JSON_MEDIA_TYPE: &str = "application/json";
pub const ODATA_VERSION: &str = "4.01";

#[derive(Clone, Copy)]
pub enum Resource {
    EntitySet,
    Function(&'static [(&'static str, Literal)]),
    Action,
    /// An action bound to the entity set or, when it names a binding, to the one record whose key that field holds.
    BoundAction(BoundAction),
}

/// Where a bound action is addressed: `{collection}({key})/{action}`, or `{collection}/{action}` for a collection binding.
#[derive(Clone, Copy)]
pub struct BoundAction {
    pub collection: &'static str,
    /// The namespace-qualified action name.
    pub action: &'static str,
    /// The field holding the bound record's key, and the record's key properties.
    pub binding: Option<(&'static str, KeyProperties)>,
}

/// A record's key properties: each one's name, its literal form, and whether the key names it even when it is the only one.
pub type KeyProperties = &'static [(&'static str, Literal, bool)];

#[derive(Clone, Copy)]
pub enum Literal {
    String,
    Scalar,
    Json,
    Enum(&'static str),
    Binary,
}

#[derive(Clone, Copy)]
pub enum ResponseShape {
    Record,
    Value,
    Empty,
}

pub trait Operation: Serialize + Send + Sync {
    type Output: DeserializeOwned + Send + Sync;
    type Error;
    const NAME: &'static str;
    const RESOURCE: Resource;
    const RESPONSE: ResponseShape;
    fn decode_error(status: u16, code: &str, error: &Value) -> Option<Self::Error>;
}

/// A Boolean CSDL function evaluated on one row in a collection filter.
pub trait FilterFunction<R>: Serialize {
    const NAME: &'static str;
    const ARGUMENTS: &'static [(&'static str, Literal)];
}

pub trait CollectionOperation: Operation<Output = Vec<Self::Row>> {
    type Row: DeserializeOwned + Projectable + Send + Sync;
    /// Whether the collection answers only filtered requests.
    const REQUIRES_FILTER: bool = false;
    /// The properties every filter of the collection has to compare.
    const REQUIRED_FILTERS: &'static [&'static str] = &[];
}

/// An entity set whose key is declared in the CSDL.
pub trait EntitySet: CollectionOperation<Row: KeyedEntity> {}

/// An entity set accepting new records of its generated insertion type.
pub trait InsertableEntitySet: EntitySet {
    type Insert: Serialize + Send + Sync;
}

/// An entity set whose stored records may be deleted by key.
pub trait DeletableEntitySet: EntitySet {}

/// An entity set whose stored records the caller may change, field by field.
pub trait EditableEntitySet: EntitySet {
    /// The fields an edit may change, each left unchanged unless set or cleared.
    type Update: Serialize + Send + Sync;
}

/// What an edit does to one field of a stored record.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FieldChange<T> {
    #[default]
    Unchanged,
    Cleared,
    Set(T),
}

impl<T> FieldChange<T> {
    #[must_use]
    pub const fn is_unchanged(&self) -> bool {
        matches!(self, Self::Unchanged)
    }
}

impl<T> From<Option<T>> for FieldChange<T> {
    fn from(value: Option<T>) -> Self {
        value.map_or(Self::Cleared, Self::Set)
    }
}

impl<T: Serialize> Serialize for FieldChange<T> {
    fn serialize<S: serde::Serializer>(&self, encoder: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Set(value) => value.serialize(encoder),
            Self::Unchanged | Self::Cleared => encoder.serialize_none(),
        }
    }
}

pub trait KeyedEntity: Projectable {
    type Key: Serialize;
    const KEY_PROPERTIES: KeyProperties;
    /// The key a returned row carries, unless the request left a key property out.
    fn read_key(row: &Self::Projection) -> Option<Self::Key>;
}

pub trait Projectable {
    type Projection: DeserializeOwned + Send + Sync;
    /// The measures a transformed row carries beside its properties.
    fn aggregate_values(row: &Self::Projection) -> &AggregateValues;
    /// The first field that failed to decode, including fields in related records.
    fn first_invalid_field(row: &Self::Projection) -> Option<(&'static str, &str)>;
}

/// A selected value can be absent, explicitly null, readable or invalid.
/// The invalid case retains the field's decoding failure for the UI.
#[derive(Clone, Debug, Default, PartialEq)]
pub enum Projected<T> {
    #[default]
    Omitted,
    Null,
    Value(T),
    Invalid(String),
}

impl<'de, T: DeserializeOwned> serde::Deserialize<'de> for Projected<T> {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let value = Value::deserialize(decoder)?;
        Ok(if value.is_null() {
            Self::Null
        } else {
            serde_json::from_value(value).map_or_else(|error| Self::Invalid(error.to_string()), Self::Value)
        })
    }
}

/// Decode an `Edm.Decimal` as the digits the service wrote.
///
/// A number read back from a `serde_json::Value` reaches its visitor as an `f64` whenever its text survives an `f64`
/// round trip, which `BigDecimal` would expand to the float's binary value; the number's own text keeps the decimal.
///
/// The service writes the decimal as a number, or as a string under `IEEE754Compatible`.
///
/// # Errors
/// Returns a Serde error when the value is neither a number nor a string holding one.
pub fn read_decimal<'de, D: serde::Deserializer<'de>>(decoder: D) -> Result<bigdecimal::BigDecimal, D::Error> {
    use serde::{Deserialize, de::Error};
    match Value::deserialize(decoder)? {
        Value::Number(number) => number.as_str().parse().map_err(D::Error::custom),
        Value::String(text) => text.parse().map_err(D::Error::custom),
        other => Err(D::Error::custom(format!("Expected a decimal, found {other}"))),
    }
}

/// Decode an `Edm.Binary` from the URL-safe alphabet the protocol names or the standard one Olingo writes.
///
/// # Errors
/// Returns a Serde error when the value is not a string of base64.
pub fn read_binary<'de, D: serde::Deserializer<'de>>(decoder: D) -> Result<Vec<u8>, D::Error> {
    use serde::{Deserialize, de::IntoDeserializer};
    use serde_with::{DeserializeAs, base64::{Base64, UrlSafe}};
    let text = String::deserialize(decoder)?.replace('+', "-").replace('/', "_");
    <Base64<UrlSafe> as DeserializeAs<'_, Vec<u8>>>::deserialize_as(text.into_deserializer())
}

/// Decode a requested field that the service declares non-nullable.
///
/// # Errors
/// Returns a Serde error for malformed JSON. Domain failures stay on the field.
pub fn read_required_field<'de, D: serde::Deserializer<'de>, T: DeserializeOwned>(
    decoder: D,
) -> Result<Projected<T>, D::Error> {
    use serde::Deserialize;
    Ok(match Projected::deserialize(decoder)? {
        Projected::Null => Projected::Invalid("Null for a required property".to_owned()),
        other => other,
    })
}

/// A transformed row can carry several dynamic aggregate aliases.
#[derive(Clone, Debug, Default, PartialEq, serde::Deserialize)]
#[serde(transparent)]
pub struct AggregateValues(serde_json::Map<String, Value>);

impl AggregateValues {
    #[must_use]
    pub fn measure_name(index: usize) -> String {
        format!("measure{index}")
    }

    #[must_use]
    pub fn read_measure<T: DeserializeOwned>(&self, index: usize) -> Projected<T> {
        use serde::Deserialize;
        self.0.get(&Self::measure_name(index)).map_or(Projected::Omitted, |value| {
            Projected::deserialize(value).unwrap_or_else(|error| Projected::Invalid(error.to_string()))
        })
    }
}

/// The frontend supplies one presentation per domain type.
pub trait DomainValueVisitor<T> {
    type Cell;
    fn visit_domain_value(&self, value: &T) -> Self::Cell;
}

impl<T> Projected<T> {
    pub fn visit<V: DomainValueVisitor<T>>(&self, visitor: &V) -> Projected<V::Cell> {
        match self {
            Self::Value(value) => Projected::Value(visitor.visit_domain_value(value)),
            Self::Omitted => Projected::Omitted,
            Self::Null => Projected::Null,
            Self::Invalid(error) => Projected::Invalid(error.clone()),
        }
    }
}

/// A value that holds one record `R`, or a collection of them.
pub trait RecordOrRecordCollection<R> {}
impl<R> RecordOrRecordCollection<R> for R {}
impl<R> RecordOrRecordCollection<R> for Vec<R> {}

pub struct Structural;
pub struct Relationship;

/// How a request reads through a property that holds a record.
pub trait RecordProperty {
    /// Whether the record is a related one, which a response carries only when the request expands it.
    const EXPANDS: bool;
}

impl RecordProperty for Structural {
    const EXPANDS: bool = false;
}

impl RecordProperty for Relationship {
    const EXPANDS: bool = true;
}

pub type Property<R, V, const GROUP: bool, const AGG: bool> = Selector<R, V, Structural, GROUP, AGG>;
pub type Navigation<R, V, const GROUP: bool, const AGG: bool> = Selector<R, V, Relationship, GROUP, AGG>;

/// What a filter may do with a property the CSDL gives no predicates.
const NO_PREDICATES: AllowedPredicates = AllowedPredicates {
    null: false, equals: false, not_equals: false, one_of: false, ordered: false, contains: false, starts_with: false, ends_with: false,
};

/// A property on a generated record.
pub struct Selector<R, V, Kind, const GROUP: bool, const AGG: bool> {
    pub name: &'static str,
    pub literal: Literal,
    /// The predicates a filter may apply to the property.
    pub predicates: AllowedPredicates,
    /// The most characters the property's column keeps, when it is text.
    pub max_length: Option<usize>,
    /// What to tell the user who leaves a property blank that an edit has to supply.
    pub required_message: Option<&'static str>,
    record: std::marker::PhantomData<fn(R, Kind) -> V>,
}

impl<R, V, Kind, const GROUP: bool, const AGG: bool> Selector<R, V, Kind, GROUP, AGG> {
    #[must_use]
    pub const fn groupable(&self) -> bool { GROUP }

    #[must_use]
    pub const fn aggregatable(&self) -> bool { AGG }

    #[must_use]
    pub const fn new(name: &'static str, literal: Literal) -> Self {
        Self { name, literal, predicates: NO_PREDICATES, max_length: None, required_message: None, record: std::marker::PhantomData }
    }

    #[must_use]
    pub const fn with_max_length(mut self, max_length: usize) -> Self {
        self.max_length = Some(max_length);
        self
    }

    #[must_use]
    pub const fn with_required_message(mut self, message: &'static str) -> Self {
        self.required_message = Some(message);
        self
    }
}

/// A generated field that can both select a property and read its typed projection.
pub struct ProjectedProperty<R: Projectable + 'static, V: 'static, const GROUP: bool, const AGG: bool> {
    property: &'static Property<R, V, GROUP, AGG>,
    read: fn(&R::Projection) -> &Projected<V>,
}

impl<R: Projectable + 'static, V: 'static, const GROUP: bool, const AGG: bool> ProjectedProperty<R, V, GROUP, AGG> {
    #[must_use]
    pub const fn new(
        property: &'static Property<R, V, GROUP, AGG>,
        read: fn(&R::Projection) -> &Projected<V>,
    ) -> Self {
        Self { property, read }
    }

    #[must_use]
    pub const fn property(&self) -> &'static Property<R, V, GROUP, AGG> {
        self.property
    }

    #[must_use]
    pub fn read<'row>(&self, row: &'row R::Projection) -> &'row Projected<V> {
        (self.read)(row)
    }
}

/// A generated property that holds one record, and the projected record it reads.
pub struct ProjectedRecord<R: Projectable + 'static, V: Projectable + 'static, Kind: 'static, const GROUP: bool, const AGG: bool> {
    selector: &'static Selector<R, V, Kind, GROUP, AGG>,
    read: fn(&R::Projection) -> &Projected<Box<V::Projection>>,
}

pub type ProjectedNavigation<R, V, const GROUP: bool, const AGG: bool> = ProjectedRecord<R, V, Relationship, GROUP, AGG>;
pub type ProjectedComplexProperty<R, V, const GROUP: bool, const AGG: bool> = ProjectedRecord<R, V, Structural, GROUP, AGG>;

impl<R: Projectable + 'static, V: Projectable + 'static, Kind: 'static, const GROUP: bool, const AGG: bool> ProjectedRecord<R, V, Kind, GROUP, AGG> {
    #[must_use]
    pub const fn new(
        selector: &'static Selector<R, V, Kind, GROUP, AGG>,
        read: fn(&R::Projection) -> &Projected<Box<V::Projection>>,
    ) -> Self {
        Self { selector, read }
    }

    #[must_use]
    pub const fn selector(&self) -> &'static Selector<R, V, Kind, GROUP, AGG> {
        self.selector
    }

    #[must_use]
    pub fn read<'row>(&self, row: &'row R::Projection) -> &'row Projected<Box<V::Projection>> {
        (self.read)(row)
    }
}
