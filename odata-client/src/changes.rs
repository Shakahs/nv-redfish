//! `OData` change tracking on entity collections.
use super::{CollectionOperation, CollectionQuery, Failure, Projectable, ServiceClient, collection_link, operation_url};
use nv_redfish_core::ODataId;
use odata_url_symbols::DELTATOKEN;
use serde::Deserialize;
use url::Url;

const TRACK_CHANGES: &str = "odata.track-changes";

#[derive(Debug)]
pub enum Change<T, K> {
    Updated(Box<T>),
    Removed(K),
}

#[derive(Debug)]
pub struct ChangePage<T, K> {
    pub changes: Vec<Change<T, K>>,
    pub next: DeltaLink,
}

#[derive(Clone, Debug)]
pub struct DeltaLink(Url);

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum RemovalReason { Changed, Deleted }

#[derive(Deserialize)]
struct Removal {
    reason: RemovalReason,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Entry<T> {
    Removed {
        #[serde(rename = "@id", alias = "@odata.id")]
        id: String,
        #[serde(rename = "@removed", alias = "@odata.removed")]
        removed: Removal,
    },
    Inactive { id: String, reason: RemovalReason },
    Updated(Box<T>),
}

/// A change feed as the service wrote it, before its links are held to the collection it was read from.
#[derive(Deserialize)]
pub struct UncheckedChangePage<T> {
    value: Vec<Entry<T>>,
    #[serde(rename = "@odata.deltaLink", alias = "@deltaLink")]
    link: ODataId,
}

fn checked_link(collection: &Url, link: &str) -> Option<DeltaLink> {
    let url = collection_link(collection, collection, link)?;
    url.query_pairs().any(|(key, value)| key == DELTATOKEN && !value.is_empty())
        .then_some(DeltaLink(url))
}

impl<T> UncheckedChangePage<T> {
    /// The changes of a collection keyed by a single numeric entity key.
    ///
    /// # Errors
    /// Rejects links that leave the selected workspace collection.
    pub fn validate_for_collection<K: std::str::FromStr, E>(self, collection: &Url) -> Result<ChangePage<T, K>, Failure<E>> {
        let next = checked_link(collection, &self.link.to_string()).ok_or(Failure::InvalidEndpoint)?;
        let changes = self.value.into_iter().map(|entry| {
            let id = match entry {
                Entry::Updated(record) => return Ok(Change::Updated(record)),
                Entry::Removed { id, removed: Removal { reason: RemovalReason::Changed | RemovalReason::Deleted } }
                | Entry::Inactive { id, reason: RemovalReason::Changed | RemovalReason::Deleted } => id,
            };
            let entity = collection.join(&id).map_err(|_| Failure::InvalidEndpoint)?;
            let key = entity.path().strip_prefix(collection.path()).and_then(|tail| tail.strip_prefix('('))
                .and_then(|tail| tail.strip_suffix(')')).and_then(|key| key.parse().ok())
                .filter(|_: &K| entity.origin() == collection.origin()).ok_or(Failure::InvalidEndpoint)?;
            Ok(Change::Removed(key))
        }).collect::<Result<_, _>>()?;
        Ok(ChangePage { changes, next })
    }
}

impl ServiceClient {
    /// Read a tracked snapshot or continue from a server-issued link.
    ///
    /// # Errors
    /// Reports service, transport, malformed feed and workspace errors.
    pub async fn changes<O: CollectionOperation, K: std::str::FromStr>(
        &self, operation: &O, query: &CollectionQuery<O::Row>, previous: Option<&DeltaLink>,
        observe_status: impl FnOnce(u16),
    ) -> Result<ChangePage<<O::Row as Projectable>::Projection, K>, Failure<O::Error>> {
        let collection = operation_url(&self.endpoint, operation)?;
        let (url, headers) = match previous {
            None => (query.apply(collection.clone()), self.headers_preferring(TRACK_CHANGES)),
            Some(link) => (checked_link(&collection, link.0.as_str()).ok_or(Failure::InvalidEndpoint)?.0, self.headers.clone()),
        };
        self.read::<O, UncheckedChangePage<_>>(url, &headers, observe_status).await?.validate_for_collection(&collection)
    }
}
