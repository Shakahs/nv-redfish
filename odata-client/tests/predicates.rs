//! The typed predicates of generated properties, as `$filter` writes them.

use odata_protocol::{Allowed, CollectionPredicate, FilterableProperty, Literal, Navigation, Property};

struct Store;
struct Order;

type Text = Allowed<true, true, true, true, true, true, true, true>;
type RequiredNumber = Allowed<false, true, true, true, true, false, false, false>;
type Code = Allowed<true, true, true, true, false, false, false, false>;

const NAME: FilterableProperty<Store, String, true, false, Text> =
    FilterableProperty::new(Property::new("name", Literal::String));
const NUMBER: FilterableProperty<Store, i32, true, true, RequiredNumber> =
    FilterableProperty::new(Property::new("number", Literal::Scalar));
const ORDERS: Navigation<Store, Vec<Order>, false, false> = Navigation::new("orders", Literal::Json);
const STATE: FilterableProperty<Order, String, true, false, Code> =
    FilterableProperty::new(Property::new("state", Literal::Enum("Example.State")));
const STORE: Navigation<Order, Store, false, false> = Navigation::new("store", Literal::Json);

#[track_caller]
fn written<R>(predicate: Result<CollectionPredicate<R>, serde_json::Error>, expected: &str) {
    assert_eq!(predicate.expect("the value has a literal").to_string(), expected);
}

#[test]
fn comparisons_write_the_value_as_the_property_type() {
    written(NUMBER.equals(&7), "number eq 7");
    written(NUMBER.between(&7, &9), "number ge 7 and number le 9");
    written(NAME.not_equals(&"O'Brien".to_owned()), "name ne 'O''Brien'");
    written(STATE.equals(&"Open".to_owned()), "state eq Example.State'Open'");
    written(NUMBER.one_of([&7, &9]), "number eq 7 or number eq 9");
    assert!(NUMBER.one_of([]).is_err());
}

#[test]
fn text_searches_ignore_case() {
    written(NAME.contains(&"MarKet".to_owned()), "contains(tolower(name),'market')");
    written(NAME.not_contains(&"x".to_owned()), "name ne null and not (contains(tolower(name),'x'))");
    written(NAME.starts_with(&"A".to_owned()), "startswith(tolower(name),'a')");
    written(NAME.ends_with(&"Z".to_owned()), "endswith(tolower(name),'z')");
}

#[test]
fn joined_predicates_keep_their_meaning() {
    let either = NAME.is_null().or(NUMBER.equals(&1).unwrap());
    assert_eq!(NUMBER.less_than(&9).unwrap().and(either).to_string(), "number lt 9 and (name eq null or number eq 1)");
    assert!(CollectionPredicate::<Store>::all_of([]).is_none());
}

#[test]
fn predicates_reach_related_records_and_collections() {
    written(NUMBER.at_least(&3).map(|store| store.through(&STORE)), "store/number ge 3");
    written(STATE.equals(&"Open".to_owned()).map(|order| ORDERS.any(order)), "orders/any(item0:item0/state eq Example.State'Open')");
    assert_eq!(ORDERS.is_empty().to_string(), "not (orders/any())");
    let sibling = ORDERS.any(STATE.is_null()).through(&STORE);
    assert_eq!(ORDERS.all(sibling).to_string(), "orders/all(item1:item1/store/orders/any(item0:item0/state eq null))");
}

#[test]
fn a_property_states_what_its_predicates_allow() {
    let allowed = NUMBER.property.predicates;
    assert!(allowed.equals && allowed.ordered && !allowed.null && !allowed.contains);
}
