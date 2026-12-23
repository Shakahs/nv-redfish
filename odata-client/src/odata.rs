//! HTTP transport for the generated `OData` service bindings.

mod changes;
mod query;
mod reqwest_http_client;
pub use changes::{Change, ChangePage, DeltaLink, UncheckedChangePage};
pub use query::{AggregateMethod, CollectionQuery, NavigationPath, ProjectionPath, PropertyPath, RelatedRecordsExpansion, SortDirection};
pub use reqwest_http_client::{ReqwestHttpClient, ReqwestHttpClientError};
use http::{HeaderMap, HeaderName, HeaderValue};
use nv_redfish_bmc_http::{BmcCredentials, HttpClient, ModificationDecodeError};
use nv_redfish_core::{ModificationResponse, NoRepair, ODataETag, ODataId};
use odata_url_symbols::AT;
use odata_protocol::{ODATA_VERSION, format_literal};
use serde::{Deserialize, de::{DeserializeOwned, Error, IgnoredAny}};
use serde_json::Value;
use std::collections::HashSet;
use url::Url;

pub use odata_protocol::{AllowedPredicates, BoundAction, CollectionOperation, CollectionPredicate, DeletableEntitySet, DomainValueVisitor, EditableEntitySet, EntitySet, FieldChange, FilterableProperty, InsertableEntitySet, KeyedEntity, Literal, Navigation, Operation, Projectable, Projected, ProjectedProperty, PropertyFilter, RecordOrRecordCollection, Resource, ResponseShape};

#[derive(Debug)]
pub enum Failure<E> {
    SessionEnded,
    InvalidEndpoint,
    InvalidParameter(&'static str),
    Transport(ReqwestHttpClientError),
    Contract(serde_json::Error),
    Service { status: u16, error: E },
    /// The service refused the values the request gave these fields.
    RejectedFields(Vec<RejectedField>),
    Http { status: u16, message: Option<String> },
}

/// One field a service refused, with the reason the user is told.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct RejectedField {
    /// The property the reason is about.
    pub target: String,
    pub message: String,
}

impl<E> Failure<E> {
    #[must_use]
    pub fn status(&self) -> Option<u16> {
        match self {
            Self::Http { status, .. } | Self::Service { status, .. } => Some(*status),
            Self::RejectedFields(_) => Some(400),
            _ => None,
        }
    }
}

impl<E> Failure<E> {
    /// A refusal that declares no error of its own, an answer that is not the declared type, or no answer.
    #[must_use]
    pub fn from_request_error(error: ReqwestHttpClientError) -> Self {
        match error {
            ReqwestHttpClientError::Response(ModificationDecodeError::InvalidResponse { status, .. }) =>
                Self::Http { status: status.as_u16(), message: None },
            ReqwestHttpClientError::Response(ModificationDecodeError::Json(error)) | ReqwestHttpClientError::Encode(error) =>
                Self::Contract(error),
            // The error names the property that did not decode.
            ReqwestHttpClientError::Response(ModificationDecodeError::Decode(error)) =>
                Self::Contract(serde_json::Error::custom(error)),
            unanswered => Self::Transport(unanswered),
        }
    }
}

#[derive(Deserialize)]
struct ErrorEnvelope {
    error: ServiceError,
}

#[derive(Deserialize)]
struct ServiceError {
    code: Option<String>,
    message: Option<String>,
    #[serde(default)]
    details: Vec<RejectedField>,
    #[serde(flatten)]
    fields: serde_json::Map<String, Value>,
}

#[derive(Deserialize)]
struct Envelope<T> {
    value: T,
}

/// Page metadata can be absent when the caller has not requested a count.
#[derive(Debug, Deserialize)]
pub struct CollectionPage<T> {
    pub value: Vec<T>,
    #[serde(rename = "@odata.count", alias = "@count")]
    pub count: Option<u64>,
    #[serde(rename = "@odata.nextLink", alias = "@nextLink")]
    pub next_link: Option<ODataId>,
    #[serde(rename = "@odata.deltaLink", alias = "@deltaLink")]
    pub delta_link: Option<ODataId>,
}

fn collection_link(collection: &Url, response: &Url, link: &str) -> Option<Url> {
    let url = response.join(link).ok()?;
    (url.origin() == collection.origin() && url.path() == collection.path()
        && url.username().is_empty() && url.password().is_none() && url.fragment().is_none())
        .then_some(url)
}

// [impl -> dsn~generate-one-erp-api-client~1]
/// Resolve a generated resource at a tenant or platform service root.
///
/// # Errors
/// Rejects invalid endpoints and parameters that cannot be encoded.
pub fn operation_url<O: Operation>(endpoint: &str, operation: &O) -> Result<Url, Failure<O::Error>> {
    let mut url = Url::parse(endpoint).map_err(|_| Failure::InvalidEndpoint)?;
    if let Resource::BoundAction(bound) = O::RESOURCE {
        let mut segments = url.path_segments_mut().map_err(|()| Failure::InvalidEndpoint)?;
        segments.pop_if_empty();
        match bound.binding {
            Some((field, properties)) => {
                let input = serde_json::to_value(operation).map_err(Failure::Contract)?;
                segments.push(&format!("{}({})", bound.collection, key_predicate(&input[field], properties)?));
            }
            None => { segments.push(bound.collection); }
        }
        segments.push(bound.action);
        drop(segments);
        return Ok(url);
    }
    let mut segment = O::NAME.to_owned();
    if let Resource::Function(parameters) = O::RESOURCE {
        let input = serde_json::to_value(operation).map_err(Failure::Contract)?;
        segment.push('(');
        for (index, &(field, kind)) in parameters.iter().enumerate() {
            if index != 0 {
                segment.push(',');
            }
            let alias = format!("{AT}{field}");
            segment.push_str(field);
            segment.push('=');
            segment.push_str(&alias);
            let literal = format_literal(&input[field], kind).ok_or(Failure::InvalidParameter(field))?;
            url.query_pairs_mut().append_pair(&alias, &literal);
        }
        segment.push(')');
    }
    url.path_segments_mut().map_err(|()| Failure::InvalidEndpoint)?.pop_if_empty().push(&segment);
    Ok(encode_query_spaces(url))
}

/// Resolve one entity using the key defined on its collection's CSDL entity type.
///
/// # Errors
/// Rejects an invalid service root or an invalid EDM key literal.
pub fn entity_url<O: EntitySet>(endpoint: &str, operation: &O, key: &<O::Row as KeyedEntity>::Key)
    -> Result<Url, Failure<O::Error>>
{
    let mut url = operation_url(endpoint, operation)?;
    let values = serde_json::to_value(key).map_err(Failure::Contract)?;
    let predicate = key_predicate(&values, O::Row::KEY_PROPERTIES)?;
    url.path_segments_mut().map_err(|()| Failure::InvalidEndpoint)?
        .pop().push(&format!("{}({predicate})", O::NAME));
    Ok(url)
}

/// The key predicate of one record: its single key value alone, or each named key property.
fn key_predicate<E>(values: &Value, properties: &[(&'static str, Literal, bool)]) -> Result<String, Failure<E>> {
    Ok(properties.iter().map(|&(name, kind, aliased)| {
        let value = values.get(name).filter(|value| !value.is_null())
            .and_then(|value| format_literal(value, kind)).ok_or(Failure::InvalidParameter(name))?;
        Ok(if properties.len() == 1 && !aliased { value } else { format!("{name}={value}") })
    }).collect::<Result<Vec<_>, _>>()?.join(","))
}

/// Resolve a generated collection-valued navigation on a keyed parent.
///
/// # Errors
/// Rejects an invalid service root or an invalid EDM key literal.
pub fn navigation_url<O: EntitySet, R, const G: bool, const A: bool>(
    endpoint: &str, operation: &O, key: &<O::Row as KeyedEntity>::Key,
    navigation: &Navigation<O::Row, Vec<R>, G, A>,
) -> Result<Url, Failure<O::Error>> {
    let mut url = entity_url(endpoint, operation, key)?;
    url.path_segments_mut().map_err(|()| Failure::InvalidEndpoint)?.push(navigation.name);
    Ok(url)
}

// URL query pairs use form encoding. OData parses URI spaces and leaves '+' literal.
// A plus in the original data is already percent encoded by query_pairs_mut.
fn encode_query_spaces(mut url: Url) -> Url {
    if let Some(query) = url.query().filter(|query| query.contains('+')) {
        url.set_query(Some(&query.replace('+', " ")));
    }
    url
}

/// A grid reads either a collection directly or a collection on a keyed record.
pub trait CollectionSource {
    type Row: Projectable;
    type Error;
    type Request: CollectionOperation<Error = Self::Error>;

    /// # Errors
    /// Returns the service root or key encoding failure.
    fn collection_url(&self, endpoint: &str) -> Result<Url, Failure<Self::Error>>;

    /// The collection property returned inline with its owning entity.
    fn expansion(&self) -> Option<&'static str> { None }

    fn query_url(&self, url: Url, query: &CollectionQuery<Self::Row>) -> Url {
        match self.expansion() {
            Some(name) => query.apply_expansion(url, name),
            None => query.apply(url),
        }
    }

    /// # Errors
    /// Names the property a request has to filter by, or `$filter` itself, when the collection requires it.
    fn check_filter(&self, _query: &CollectionQuery<Self::Row>) -> Result<(), Failure<Self::Error>> { Ok(()) }
}

impl<O: CollectionOperation> CollectionSource for O {
    type Row = O::Row;
    type Error = O::Error;
    type Request = O;

    fn collection_url(&self, endpoint: &str) -> Result<Url, Failure<Self::Error>> {
        operation_url(endpoint, self)
    }

    fn check_filter(&self, query: &CollectionQuery<Self::Row>) -> Result<(), Failure<Self::Error>> {
        query.missing_filter(O::REQUIRES_FILTER, O::REQUIRED_FILTERS).map_or(Ok(()), |missing| Err(Failure::InvalidParameter(missing)))
    }
}

/// Request the owning entity with a typed collection expanded inside it.
// [impl -> dsn~read-lines-with-invoice~1]
pub struct ExpandedCollection<O: EntitySet, R, const G: bool, const A: bool> {
    pub parent: O,
    pub key: <O::Row as KeyedEntity>::Key,
    pub navigation: Navigation<O::Row, Vec<R>, G, A>,
}

impl<O: EntitySet, R: Projectable, const G: bool, const A: bool> CollectionSource for ExpandedCollection<O, R, G, A> {
    type Row = R;
    type Error = O::Error;
    type Request = O;

    fn collection_url(&self, endpoint: &str) -> Result<Url, Failure<Self::Error>> {
        entity_url(endpoint, &self.parent, &self.key)
    }

    fn expansion(&self) -> Option<&'static str> { Some(self.navigation.name) }
}

/// The generated navigation and the parent whose records it selects.
pub struct RelatedCollection<O: EntitySet, R, const G: bool, const A: bool> {
    pub parent: O,
    pub key: <O::Row as KeyedEntity>::Key,
    pub navigation: Navigation<O::Row, Vec<R>, G, A>,
}

impl<O: EntitySet, R: Projectable, const G: bool, const A: bool> CollectionSource for RelatedCollection<O, R, G, A> {
    type Row = R;
    type Error = O::Error;
    type Request = O;

    fn collection_url(&self, endpoint: &str) -> Result<Url, Failure<Self::Error>> {
        navigation_url(endpoint, &self.parent, &self.key, &self.navigation)
    }
}

/// The operation's declared error in a refused response, its refused fields, or the status alone.
#[must_use]
pub fn decode_http_failure<O: Operation>(status: u16, body: &str) -> Failure<O::Error> {
    let Ok(ErrorEnvelope { error }) = serde_json::from_str(body) else {
        return Failure::Http { status, message: None };
    };
    if let Some(code) = error.code
        && let Some(outcome) = O::decode_error(status, &code, &Value::Object(error.fields))
    {
        return Failure::Service { status, error: outcome };
    }
    if status == 400 && !error.details.is_empty() {
        return Failure::RejectedFields(error.details);
    }
    Failure::Http { status, message: error.message }
}

fn request_failure<O: Operation>(error: ReqwestHttpClientError, observe_status: impl FnOnce(u16)) -> Failure<O::Error> {
    if let ReqwestHttpClientError::Response(ModificationDecodeError::InvalidResponse { status, text, .. }) = &error {
        observe_status(status.as_u16());
        return decode_http_failure::<O>(status.as_u16(), text);
    }
    Failure::from_request_error(error)
}

/// The record a change answered with, or the empty output of an operation that answers nothing.
fn answered_output<T: DeserializeOwned, E>(answer: ModificationResponse<T>) -> Result<T, Failure<E>> {
    let document = match answer {
        ModificationResponse::Entity(output) => return Ok(output),
        ModificationResponse::Task(_) => return Err(Failure::Http { status: 202, message: None }),
        ModificationResponse::Message(document) => document,
        ModificationResponse::Empty => Value::Null,
    };
    serde_json::from_value(document).map_err(Failure::Contract)
}

const MAXIMUM_VERSION: HeaderName = HeaderName::from_static("odata-maxversion");
const PREFER: HeaderName = HeaderName::from_static("prefer");
const RETURN_REPRESENTATION: &str = "return=representation";

/// A generated service addressed at one endpoint.
///
/// Each request reports the status of a refused response to the caller's `observe_status`.
#[derive(Clone, Debug)]
pub struct ServiceClient {
    http: ReqwestHttpClient,
    endpoint: String,
    headers: HeaderMap,
}

impl ServiceClient {
    #[must_use]
    pub fn new(endpoint: String) -> Self {
        Self::with_custom_headers(endpoint, HeaderMap::new())
    }

    /// A client sending `headers` with every request.
    #[must_use]
    pub fn with_custom_headers(endpoint: String, mut headers: HeaderMap) -> Self {
        headers.insert(MAXIMUM_VERSION, HeaderValue::from_static(ODATA_VERSION));
        Self { http: ReqwestHttpClient::default(), endpoint, headers }
    }

    fn headers_preferring(&self, preference: &'static str) -> HeaderMap {
        let mut headers = self.headers.clone();
        headers.insert(PREFER, HeaderValue::from_static(preference));
        headers
    }

    async fn read<O: Operation, T: DeserializeOwned + Send + Sync>(
        &self, url: Url, headers: &HeaderMap, observe_status: impl FnOnce(u16),
    ) -> Result<T, Failure<O::Error>> {
        self.http.get(url, &BmcCredentials::Anonymous, None, headers, &NoRepair).await
            .map_err(|error| request_failure::<O>(error, observe_status))
    }

    #[must_use]
    pub fn endpoint(&self) -> &str {
        &self.endpoint
    }

    /// Request a typed collection with the selected query options.
    ///
    /// # Errors
    /// Reports invalid queries, service failures and malformed responses.
    pub async fn collection<O: CollectionSource>(&self, operation: &O,
        query: &CollectionQuery<O::Row>, observe_status: impl FnOnce(u16))
        -> Result<CollectionPage<<O::Row as Projectable>::Projection>, Failure<O::Error>>
    {
        operation.check_filter(query)?;
        let url = operation.collection_url(&self.endpoint)?;
        self.read_collection_page::<O::Request, _>(operation.query_url(url, query), operation.expansion(), observe_status).await
    }

    /// Read one record by the entity set's generated CSDL key.
    ///
    /// # Errors
    /// Reports transport, service, key and decoding failures.
    pub async fn entity<O: EntitySet>(&self, operation: &O, key: &<O::Row as KeyedEntity>::Key,
        observe_status: impl FnOnce(u16),
    ) -> Result<O::Row, Failure<O::Error>> {
        self.expanded_entity(operation, key, &RelatedRecordsExpansion::default(), observe_status).await
    }

    /// Insert a record and read its generated key and stored fields.
    ///
    /// # Errors
    /// Reports refused fields, service refusals, transport and decoding failures.
    pub async fn insert_entity<O: InsertableEntitySet>(&self, operation: &O, insert: &O::Insert,
        observe_status: impl FnOnce(u16),
    ) -> Result<<O::Row as Projectable>::Projection, Failure<O::Error>> {
        let url = operation_url(&self.endpoint, operation)?;
        let headers = self.headers_preferring(RETURN_REPRESENTATION);
        let answer = self.http.post(url, insert, &BmcCredentials::Anonymous, &headers).await
            .map_err(|error| request_failure::<O>(error, observe_status))?;
        answered_output(answer)
    }

    /// Delete the stored record identified by its generated key.
    ///
    /// # Errors
    /// Reports invalid keys, service refusals and transport failures.
    pub async fn delete_entity<O: DeletableEntitySet>(&self, operation: &O, key: &<O::Row as KeyedEntity>::Key,
        observe_status: impl FnOnce(u16),
    ) -> Result<(), Failure<O::Error>> {
        let url = entity_url(&self.endpoint, operation, key)?;
        self.http.delete::<IgnoredAny>(url, &BmcCredentials::Anonymous, &self.headers).await
            .map(|_| ()).map_err(|error| request_failure::<O>(error, observe_status))
    }

    /// Change the fields `update` sets or clears on one stored record, and read the record as stored.
    ///
    /// # Errors
    /// Reports refused fields, refusals, transport and decoding failures.
    pub async fn update_entity<O: EditableEntitySet>(&self, operation: &O, key: &<O::Row as KeyedEntity>::Key,
        update: &O::Update, observe_status: impl FnOnce(u16),
    ) -> Result<<O::Row as Projectable>::Projection, Failure<O::Error>> {
        let url = entity_url(&self.endpoint, operation, key)?;
        let headers = self.headers_preferring(RETURN_REPRESENTATION);
        // The service versions no record, so the change applies to whatever the key holds, as nv-redfish's own does.
        let any_version = ODataETag::from("*".to_owned());
        let answer = self.http.patch(url, any_version, update, &BmcCredentials::Anonymous, &headers).await
            .map_err(|error| request_failure::<O>(error, observe_status))?;
        answered_output(answer)
    }

    /// Read a complete keyed entity and the relationships requested for it.
    ///
    /// # Errors
    /// Reports transport, service, key and decoding failures.
    pub async fn expanded_entity<O: EntitySet>(&self, operation: &O, key: &<O::Row as KeyedEntity>::Key,
        related: &RelatedRecordsExpansion<O::Row>, observe_status: impl FnOnce(u16),
    ) -> Result<O::Row, Failure<O::Error>> {
        let url = related.apply(entity_url(&self.endpoint, operation, key)?);
        self.read::<O, _>(url, &self.headers, observe_status).await
    }

    /// Read a keyed entity with typed property selection and navigation expansion.
    ///
    /// # Errors
    /// Reports transport, service, key and projection failures.
    pub async fn projected_entity<O: EntitySet>(&self, operation: &O, key: &<O::Row as KeyedEntity>::Key,
        query: &CollectionQuery<O::Row>, observe_status: impl FnOnce(u16),
    ) -> Result<<O::Row as Projectable>::Projection, Failure<O::Error>> {
        let url = query.apply(entity_url(&self.endpoint, operation, key)?);
        self.read::<O, _>(url, &self.headers, observe_status).await
    }

    /// Read a complete collection query, following the service's continuation links.
    ///
    /// # Errors
    /// Reports service and decoding failures, links outside the collection, and repeated continuations.
    pub async fn collect<O: CollectionSource>(&self, operation: &O, query: &CollectionQuery<O::Row>,
        mut observe_status: impl FnMut(u16),
    ) -> Result<Vec<<O::Row as Projectable>::Projection>, Failure<O::Error>> {
        operation.check_filter(query)?;
        let collection = operation.collection_url(&self.endpoint)?;
        let mut request = operation.query_url(collection.clone(), query);
        let mut visited = HashSet::new();
        let mut records = Vec::new();
        loop {
            if !visited.insert(request.clone()) {
                return Err(Failure::InvalidEndpoint);
            }
            let page = self.read_collection_page::<O::Request, <O::Row as Projectable>::Projection>(
                request.clone(), operation.expansion(), &mut observe_status).await?;
            records.extend(page.value);
            let Some(link) = page.next_link else { return Ok(records) };
            request = collection_link(&collection, &request, &link.to_string()).ok_or(Failure::InvalidEndpoint)?;
        }
    }

    async fn read_collection_page<O: CollectionOperation, P: DeserializeOwned + Send + Sync>(
        &self, url: Url, expansion: Option<&str>, observe_status: impl FnOnce(u16))
        -> Result<CollectionPage<P>, Failure<O::Error>>
    {
        if let Some(name) = expansion {
            // Expanded collections carry their annotations beside the property on the parent.
            let mut parent: serde_json::Map<String, Value> = self.read::<O, _>(url, &self.headers, observe_status).await?;
            let mut page = serde_json::Map::new();
            if let Some(rows) = parent.remove(name) {
                page.insert("value".to_owned(), rows);
            }
            for (key, value) in parent {
                if let Some(annotation) = key.strip_prefix(name).filter(|suffix| suffix.starts_with('@')) {
                    page.insert(annotation.to_owned(), value);
                }
            }
            return serde_json::from_value(Value::Object(page)).map_err(Failure::Contract);
        }
        self.read::<O, _>(url, &self.headers, observe_status).await
    }

    /// Send a generated operation, within `timeout` when one is given.
    ///
    /// # Errors
    /// Reports serialization, transport, protocol and declared service failures.
    pub async fn execute<O: Operation>(&self, operation: &O, timeout: Option<std::time::Duration>, observe_status: impl FnOnce(u16))
        -> Result<O::Output, Failure<O::Error>>
    {
        let url = operation_url(&self.endpoint, operation)?;
        self.send_operation(operation, url, &self.http.with_timeout(timeout), observe_status).await
    }

    /// Send a generated operation whose answer carries `related` inline. An operation sent without them answers each
    /// related record as a reference at most.
    ///
    /// # Errors
    /// Reports serialization, transport, protocol and declared service failures.
    pub async fn execute_expanded_operation<O: Operation, R>(
        &self, operation: &O, related: &RelatedRecordsExpansion<R>, observe_status: impl FnOnce(u16),
    ) -> Result<O::Output, Failure<O::Error>>
    where
        O::Output: RecordOrRecordCollection<R>,
    {
        let url = related.apply(operation_url(&self.endpoint, operation)?);
        self.send_operation(operation, url, &self.http, observe_status).await
    }

    async fn send_operation<O: Operation>(
        &self, operation: &O, url: Url, http: &ReqwestHttpClient, observe_status: impl FnOnce(u16),
    ) -> Result<O::Output, Failure<O::Error>> {
        match O::RESPONSE {
            ResponseShape::Value => self.request_output::<O, Envelope<O::Output>>(operation, url, http, observe_status).await
                .map(|envelope| envelope.value),
            ResponseShape::Record | ResponseShape::Empty => self.request_output(operation, url, http, observe_status).await,
        }
    }

    async fn request_output<O: Operation, T: DeserializeOwned + Send + Sync>(
        &self, operation: &O, url: Url, http: &ReqwestHttpClient, observe_status: impl FnOnce(u16),
    ) -> Result<T, Failure<O::Error>> {
        let credentials = &BmcCredentials::Anonymous;
        let answer = match O::RESOURCE {
            Resource::EntitySet | Resource::Function(_) =>
                http.get(url, credentials, None, &self.headers, &NoRepair).await.map(ModificationResponse::Entity),
            Resource::Action => http.post(url, operation, credentials, &self.headers).await,
            // The URL addresses the bound record, so the body carries only the remaining parameters.
            Resource::BoundAction(bound) => {
                let mut body = serde_json::to_value(operation).map_err(Failure::Contract)?;
                if let (Some((field, _)), Some(parameters)) = (bound.binding, body.as_object_mut()) {
                    parameters.remove(field);
                }
                http.post(url, &body, credentials, &self.headers).await
            }
        };
        answered_output(answer.map_err(|error| request_failure::<O>(error, observe_status))?)
    }
}
