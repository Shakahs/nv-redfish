//! Filter predicates on the generated properties of a collection's records.
//!
//! The generator states with each property which predicates the CSDL allows on it: those its type compares by, less those
//! its `Capabilities.FilterRestrictions` and `Capabilities.FilterFunctions` rule out. A property that cannot be filtered
//! is a plain [`Property`] and has none. [`FilterQuery`] writes the expression.

use std::collections::BTreeSet;
use std::marker::PhantomData;
use std::ops::Deref;

use nv_redfish_core::{FilterLiteral, FilterQuery, TextFunction};
use odata_url_symbols::{BINARY, NULL};
use serde::{Serialize, ser::Error};
use serde_json::Value;

use crate::{FilterFunction, Literal, Property, Selector};

/// The value as a URL writes it, or None when it is no value of that literal form.
#[must_use]
pub fn format_literal(value: &Value, kind: Literal) -> Option<String> {
    if value.is_null() {
        return Some(NULL.into());
    }
    match kind {
        Literal::Json => Some(value.to_string()),
        Literal::String => Some(format!("'{}'", value.as_str()?.replace('\'', "''"))),
        Literal::Enum(name) => Some(format!("{name}'{}'", value.as_str()?.replace('\'', "''"))),
        Literal::Binary => Some(format!("{BINARY}'{}'", value.as_str()?)),
        Literal::Scalar => match value {
            Value::String(text) => Some(text.clone()),
            Value::Number(_) | Value::Bool(_) => Some(value.to_string()),
            _ => None,
        },
    }
}

/// A filter on the records `R` of one collection.
#[derive(Debug)]
#[must_use]
pub struct CollectionPredicate<R> {
    filter: FilterQuery,
    record: PhantomData<fn() -> R>,
}

impl<R> Clone for CollectionPredicate<R> {
    fn clone(&self) -> Self { Self::from(self.filter.clone()) }
}

impl<R> PartialEq for CollectionPredicate<R> {
    fn eq(&self, other: &Self) -> bool { self.filter.expression() == other.filter.expression() }
}

impl<R> From<FilterQuery> for CollectionPredicate<R> {
    fn from(filter: FilterQuery) -> Self { Self { filter, record: PhantomData } }
}

/// The predicate as `$filter` writes it.
impl<R> std::fmt::Display for CollectionPredicate<R> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.filter.expression().unwrap_or_default())
    }
}

impl<R> CollectionPredicate<R> {
    /// Records every predicate keeps, or None without any predicate.
    #[must_use]
    pub fn all_of(predicates: impl IntoIterator<Item = Self>) -> Option<Self> { predicates.into_iter().reduce(Self::and) }

    /// Records at least one predicate keeps, or None without any predicate.
    #[must_use]
    pub fn any_of(predicates: impl IntoIterator<Item = Self>) -> Option<Self> { predicates.into_iter().reduce(Self::or) }

    pub fn and(self, other: Self) -> Self { self.filter.and().then(other.filter).into() }

    pub fn or(self, other: Self) -> Self { self.filter.or().then(other.filter).into() }

    pub fn negate(self) -> Self { self.filter.not().into() }

    /// This condition on the record that a property of `Parent` holds, as one on `Parent` itself.
    pub fn through<Parent, Kind, const G: bool, const A: bool>(
        self, link: &Selector<Parent, R, Kind, G, A>,
    ) -> CollectionPredicate<Parent> {
        self.filter.under(&link.name).into()
    }

    /// Records for which a bound Boolean function of the contract answers true.
    ///
    /// # Errors
    /// Rejects a missing argument or a value incompatible with its EDM type.
    pub fn matching<F: FilterFunction<R>>(function: &F) -> Result<Self, serde_json::Error> {
        let input = serde_json::to_value(function)?;
        let arguments = F::ARGUMENTS.iter().map(|&(name, kind)| {
            input.get(name).and_then(|value| format_literal(value, kind)).map(|value| format!("{name}={value}"))
                .ok_or_else(|| serde_json::Error::custom(format!("Invalid argument {name}")))
        }).collect::<Result<Vec<_>, _>>()?;
        Ok(FilterQuery::call(format!("{}({})", F::NAME, arguments.join(","))).into())
    }

    /// The paths of the properties this predicate tests.
    #[must_use]
    pub fn properties(&self) -> BTreeSet<&str> { self.filter.properties() }
}

/// The predicates the CSDL allows on a property.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AllowedPredicates {
    pub null: bool,
    pub equals: bool,
    pub not_equals: bool,
    pub one_of: bool,
    pub ordered: bool,
    pub contains: bool,
    pub starts_with: bool,
    pub ends_with: bool,
}

/// [`AllowedPredicates`] as a type, so that a predicate the CSDL does not allow does not compile.
pub struct Allowed<
    const NULL_TEST: bool, const EQUALS: bool, const NOT_EQUALS: bool, const ONE_OF: bool,
    const ORDERED: bool, const CONTAINED: bool, const STARTS_WITH: bool, const ENDS_WITH: bool,
>;

/// A generated property a filter can compare.
pub struct FilterableProperty<R, V, const GROUP: bool, const AGG: bool, P> {
    pub property: Property<R, V, GROUP, AGG>,
    predicates: PhantomData<fn() -> P>,
}

impl<R, V, const G: bool, const A: bool, P> Deref for FilterableProperty<R, V, G, A, P> {
    type Target = Property<R, V, G, A>;
    fn deref(&self) -> &Self::Target { &self.property }
}

impl<
    R, V, const G: bool, const A: bool,
    const N: bool, const E: bool, const D: bool, const I: bool, const O: bool, const C: bool, const S: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<N, E, D, I, O, C, S, T>> {
    #[must_use]
    pub const fn new(mut property: Property<R, V, G, A>) -> Self {
        property.predicates = AllowedPredicates {
            null: N, equals: E, not_equals: D, one_of: I, ordered: O, contains: C, starts_with: S, ends_with: T,
        };
        Self { property, predicates: PhantomData }
    }
}

type Filtered<R> = Result<CollectionPredicate<R>, serde_json::Error>;

/// One of `FilterQuery`'s comparisons of a path with a literal.
type Comparison<'p> = fn(&&'p str, FilterLiteral) -> FilterQuery;

fn encode<V: Serialize>(value: &V, kind: Literal) -> Result<FilterLiteral, serde_json::Error> {
    match (serde_json::to_value(value)?, kind) {
        (Value::Null, _) => Err(serde_json::Error::custom("A comparison needs a value")),
        (Value::String(text), Literal::String) => Ok(FilterLiteral::String(text)),
        (value, kind) => format_literal(&value, kind).map(FilterLiteral::Encoded)
            .ok_or_else(|| serde_json::Error::custom("The value has no literal of the property's type")),
    }
}

fn compare<'p, R, V: Serialize>(path: &'p str, kind: Literal, comparison: Comparison<'p>, value: &V) -> Filtered<R> {
    Ok(comparison(&path, encode(value, kind)?).into())
}

fn compare_null<'p, R>(path: &'p str, comparison: Comparison<'p>) -> CollectionPredicate<R> {
    comparison(&path, FilterLiteral::Null).into()
}

fn match_fragment<R, V: Serialize>(path: &str, function: TextFunction, fragment: &V) -> Filtered<R> {
    let Value::String(text) = serde_json::to_value(fragment)? else {
        return Err(serde_json::Error::custom("A text search needs text"));
    };
    Ok(FilterQuery::text_ignoring_case(&path, function, text).into())
}

fn exclude_fragment<R, V: Serialize>(path: &str, fragment: &V) -> Filtered<R> {
    Ok(compare_null(path, FilterQuery::ne).and(match_fragment(path, TextFunction::Contains, fragment)?.negate()))
}

fn match_range<R, V: Serialize>(path: &str, kind: Literal, first: &V, last: &V) -> Filtered<R> {
    Ok(compare(path, kind, FilterQuery::ge, first)?.and(compare(path, kind, FilterQuery::le, last)?))
}

fn match_choices<'a, R, V: Serialize + 'a>(path: &str, kind: Literal, values: impl IntoIterator<Item = &'a V>) -> Filtered<R> {
    let choices = values.into_iter().map(|value| compare(path, kind, FilterQuery::eq, value)).collect::<Result<Vec<_>, _>>()?;
    CollectionPredicate::any_of(choices).ok_or_else(|| serde_json::Error::custom("A choice needs a value"))
}

/// Predicates of properties that can be null.
impl<
    R, V, const G: bool, const A: bool,
    const E: bool, const D: bool, const I: bool, const O: bool, const C: bool, const S: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<true, E, D, I, O, C, S, T>> {
    pub fn is_null(&self) -> CollectionPredicate<R> { compare_null(self.name, FilterQuery::eq) }

    pub fn is_not_null(&self) -> CollectionPredicate<R> { compare_null(self.name, FilterQuery::ne) }
}

impl<
    R, V: Serialize, const G: bool, const A: bool,
    const N: bool, const D: bool, const I: bool, const O: bool, const C: bool, const S: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<N, true, D, I, O, C, S, T>> {
    /// # Errors
    /// Rejects a value that cannot be written as the property's EDM type.
    pub fn equals(&self, value: &V) -> Filtered<R> { compare(self.name, self.literal, FilterQuery::eq, value) }
}

impl<
    R, V: Serialize, const G: bool, const A: bool,
    const N: bool, const E: bool, const I: bool, const O: bool, const C: bool, const S: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<N, E, true, I, O, C, S, T>> {
    /// # Errors
    /// Rejects a value that cannot be written as the property's EDM type.
    pub fn not_equals(&self, value: &V) -> Filtered<R> { compare(self.name, self.literal, FilterQuery::ne, value) }
}

impl<
    R, V: Serialize, const G: bool, const A: bool,
    const N: bool, const E: bool, const D: bool, const O: bool, const C: bool, const S: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<N, E, D, true, O, C, S, T>> {
    /// # Errors
    /// Rejects an empty choice and a value that cannot be written as the property's EDM type.
    pub fn one_of<'a>(&self, values: impl IntoIterator<Item = &'a V>) -> Filtered<R> where V: 'a {
        match_choices(self.name, self.literal, values)
    }
}

/// Predicates of ordered values: numbers, money, dates and times, and text.
impl<
    R, V: Serialize, const G: bool, const A: bool,
    const N: bool, const E: bool, const D: bool, const I: bool, const C: bool, const S: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<N, E, D, I, true, C, S, T>> {
    /// # Errors
    /// Rejects a value that cannot be written as the property's EDM type.
    pub fn less_than(&self, value: &V) -> Filtered<R> { compare(self.name, self.literal, FilterQuery::lt, value) }

    /// # Errors
    /// Rejects a value that cannot be written as the property's EDM type.
    pub fn at_most(&self, value: &V) -> Filtered<R> { compare(self.name, self.literal, FilterQuery::le, value) }

    /// # Errors
    /// Rejects a value that cannot be written as the property's EDM type.
    pub fn greater_than(&self, value: &V) -> Filtered<R> { compare(self.name, self.literal, FilterQuery::gt, value) }

    /// # Errors
    /// Rejects a value that cannot be written as the property's EDM type.
    pub fn at_least(&self, value: &V) -> Filtered<R> { compare(self.name, self.literal, FilterQuery::ge, value) }

    /// Values from `first` to `last`, both included.
    ///
    /// # Errors
    /// Rejects a value that cannot be written as the property's EDM type.
    pub fn between(&self, first: &V, last: &V) -> Filtered<R> { match_range(self.name, self.literal, first, last) }
}

impl<
    R, V: Serialize, const G: bool, const A: bool,
    const N: bool, const E: bool, const D: bool, const I: bool, const O: bool, const S: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<N, E, D, I, O, true, S, T>> {
    /// Text holding `fragment`, whatever the case of either.
    ///
    /// # Errors
    /// Rejects a value that is not text.
    pub fn contains(&self, fragment: &V) -> Filtered<R> { match_fragment(self.name, TextFunction::Contains, fragment) }

    /// Text present and not holding `fragment`, whatever the case of either.
    ///
    /// # Errors
    /// Rejects a value that is not text.
    pub fn not_contains(&self, fragment: &V) -> Filtered<R> { exclude_fragment(self.name, fragment) }
}

impl<
    R, V: Serialize, const G: bool, const A: bool,
    const N: bool, const E: bool, const D: bool, const I: bool, const O: bool, const C: bool, const T: bool,
> FilterableProperty<R, V, G, A, Allowed<N, E, D, I, O, C, true, T>> {
    /// # Errors
    /// Rejects a value that is not text.
    pub fn starts_with(&self, fragment: &V) -> Filtered<R> { match_fragment(self.name, TextFunction::StartsWith, fragment) }
}

impl<
    R, V: Serialize, const G: bool, const A: bool,
    const N: bool, const E: bool, const D: bool, const I: bool, const O: bool, const C: bool, const S: bool,
> FilterableProperty<R, V, G, A, Allowed<N, E, D, I, O, C, S, true>> {
    /// # Errors
    /// Rejects a value that is not text.
    pub fn ends_with(&self, fragment: &V) -> Filtered<R> { match_fragment(self.name, TextFunction::EndsWith, fragment) }
}

/// Predicates on a collection of records that the record holds or relates to.
impl<R, V, Kind, const G: bool, const A: bool> Selector<R, Vec<V>, Kind, G, A> {
    /// Records with at least one related record that `condition` keeps.
    pub fn any(&self, condition: CollectionPredicate<V>) -> CollectionPredicate<R> {
        FilterQuery::any(&self.name, Some(condition.filter)).into()
    }

    /// Records whose related records `condition` all keeps, including a record without any.
    pub fn all(&self, condition: CollectionPredicate<V>) -> CollectionPredicate<R> {
        FilterQuery::all(&self.name, condition.filter).into()
    }

    /// Records with at least one related record.
    pub fn is_not_empty(&self) -> CollectionPredicate<R> { FilterQuery::any(&self.name, None).into() }

    pub fn is_empty(&self) -> CollectionPredicate<R> { self.is_not_empty().negate() }
}

/// The predicates of a property whose type a caller knows only at run time, such as the column of a grid.
///
/// Each answers None when the CSDL does not allow it on the property or the value cannot be written as its type.
#[must_use]
pub struct PropertyFilter<R, V> {
    path: String,
    literal: Literal,
    allowed: AllowedPredicates,
    record: PhantomData<fn(R) -> V>,
}

impl<R, V: Serialize> PropertyFilter<R, V> {
    pub const fn new(path: String, literal: Literal, allowed: AllowedPredicates) -> Self {
        Self { path, literal, allowed, record: PhantomData }
    }

    fn compare<'p>(&'p self, allowed: bool, comparison: Comparison<'p>, value: &V) -> Option<CollectionPredicate<R>> {
        allowed.then(|| compare(&self.path, self.literal, comparison, value).ok()).flatten()
    }

    #[must_use]
    pub fn is_null(&self) -> Option<CollectionPredicate<R>> { self.allowed.null.then(|| compare_null(&self.path, FilterQuery::eq)) }

    #[must_use]
    pub fn is_not_null(&self) -> Option<CollectionPredicate<R>> { self.allowed.null.then(|| compare_null(&self.path, FilterQuery::ne)) }

    #[must_use]
    pub fn equals(&self, value: &V) -> Option<CollectionPredicate<R>> { self.compare(self.allowed.equals, FilterQuery::eq, value) }

    #[must_use]
    pub fn not_equals(&self, value: &V) -> Option<CollectionPredicate<R>> { self.compare(self.allowed.not_equals, FilterQuery::ne, value) }

    #[must_use]
    pub fn less_than(&self, value: &V) -> Option<CollectionPredicate<R>> { self.compare(self.allowed.ordered, FilterQuery::lt, value) }

    #[must_use]
    pub fn at_most(&self, value: &V) -> Option<CollectionPredicate<R>> { self.compare(self.allowed.ordered, FilterQuery::le, value) }

    #[must_use]
    pub fn greater_than(&self, value: &V) -> Option<CollectionPredicate<R>> { self.compare(self.allowed.ordered, FilterQuery::gt, value) }

    #[must_use]
    pub fn at_least(&self, value: &V) -> Option<CollectionPredicate<R>> { self.compare(self.allowed.ordered, FilterQuery::ge, value) }

    #[must_use]
    pub fn between(&self, first: &V, last: &V) -> Option<CollectionPredicate<R>> {
        self.allowed.ordered.then(|| match_range(&self.path, self.literal, first, last).ok()).flatten()
    }

    #[must_use]
    pub fn contains(&self, fragment: &V) -> Option<CollectionPredicate<R>> {
        self.match_fragment(self.allowed.contains, TextFunction::Contains, fragment)
    }

    #[must_use]
    pub fn not_contains(&self, fragment: &V) -> Option<CollectionPredicate<R>> {
        self.allowed.contains.then(|| exclude_fragment(&self.path, fragment).ok()).flatten()
    }

    #[must_use]
    pub fn starts_with(&self, fragment: &V) -> Option<CollectionPredicate<R>> {
        self.match_fragment(self.allowed.starts_with, TextFunction::StartsWith, fragment)
    }

    #[must_use]
    pub fn ends_with(&self, fragment: &V) -> Option<CollectionPredicate<R>> {
        self.match_fragment(self.allowed.ends_with, TextFunction::EndsWith, fragment)
    }

    fn match_fragment(&self, allowed: bool, function: TextFunction, fragment: &V) -> Option<CollectionPredicate<R>> {
        allowed.then(|| match_fragment(&self.path, function, fragment).ok()).flatten()
    }
}
