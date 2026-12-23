//! The HTTP implementation nv-redfish's `HttpClient` runs on in a browser.
//!
//! nv-redfish's own reqwest client configures sockets, redirects and TLS, which reqwest leaves to the browser there.
//! This client only sends the request; nv-redfish decodes the response.

use std::{error::Error, fmt, future::Future, time::Duration};

use http::{HeaderMap, StatusCode, header::{ACCEPT, CONTENT_TYPE, IF_MATCH, IF_NONE_MATCH}};
use nv_redfish_bmc_http::{BmcCredentials, HttpClient, ModificationDecodeError, decode_modification, decode_poll};
use nv_redfish_core::{
    BmcError, BmcErrorClass, BoxTryStream, DecodeError, HttpPushUriUpdateRequest, ModificationResponse,
    MultipartUpdateRequest, ODataETag, Repair, SessionCreateResponse, UploadReader, repair,
};
use odata_protocol::JSON_MEDIA_TYPE;
use reqwest::RequestBuilder;
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use url::Url;

/// Why a request has no usable answer.
#[derive(Debug)]
pub enum ReqwestHttpClientError {
    /// The request was not sent or its response did not arrive.
    Request(reqwest::Error),
    /// The request body could not be written as JSON.
    Encode(serde_json::Error),
    /// The service refused the request, or its answer is not the declared type.
    Response(ModificationDecodeError),
    /// A Redfish upload, session or event stream, none of which an `OData` service has.
    Unsupported,
}

impl ReqwestHttpClientError {
    /// Whether the request ran past its time limit.
    #[must_use]
    pub fn is_timeout(&self) -> bool {
        matches!(self, Self::Request(error) if error.is_timeout())
    }
}

impl fmt::Display for ReqwestHttpClientError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Request(error) => error.fmt(formatter),
            Self::Encode(error) => error.fmt(formatter),
            Self::Response(error) => error.fmt(formatter),
            Self::Unsupported => formatter.write_str("The OData service has no such operation"),
        }
    }
}

impl Error for ReqwestHttpClientError {}

impl BmcError for ReqwestHttpClientError {
    fn error_class(&self) -> BmcErrorClass {
        match self {
            Self::Request(_) => BmcErrorClass::Transport,
            Self::Response(error) => error.error_class(),
            Self::Encode(_) | Self::Unsupported => BmcErrorClass::Other,
        }
    }

    fn response_body(&self) -> Option<&str> {
        match self {
            Self::Response(error) => error.response_body(),
            _ => None,
        }
    }

    fn into_decode_error(self) -> Result<DecodeError, Self> {
        match self {
            Self::Response(error) => error.into_decode_error().map_err(Self::Response),
            other => Err(other),
        }
    }
}

/// Browser reqwest answers with JavaScript values, which stay on the page's only thread.
#[cfg(target_arch = "wasm32")]
fn on_this_thread<F: Future>(work: F) -> impl Future<Output = F::Output> + Send {
    send_wrapper::SendWrapper::new(work)
}

#[cfg(not(target_arch = "wasm32"))]
fn on_this_thread<F: Future + Send>(work: F) -> F { work }

struct Received {
    url: Url,
    status: StatusCode,
    headers: HeaderMap,
    body: Vec<u8>,
}

/// Sends requests through reqwest, which in a browser is the Fetch API.
#[derive(Clone, Debug, Default)]
pub struct ReqwestHttpClient {
    http: reqwest::Client,
    timeout: Option<Duration>,
}

impl ReqwestHttpClient {
    /// This client with a time limit on each request.
    #[must_use]
    pub fn with_timeout(&self, timeout: Option<Duration>) -> Self {
        Self { http: self.http.clone(), timeout }
    }

    fn send(&self, request: RequestBuilder, credentials: &BmcCredentials, headers: &HeaderMap)
        -> impl Future<Output = Result<Received, ReqwestHttpClientError>> + Send + use<>
    {
        let request = match credentials {
            BmcCredentials::UsernamePassword { username, password } => request.basic_auth(username, password.as_ref()),
            BmcCredentials::Token { token } => request.header("X-Auth-Token", token),
            BmcCredentials::Anonymous => request,
        }.header(ACCEPT, JSON_MEDIA_TYPE).headers(headers.clone());
        let request = match self.timeout {
            Some(limit) => request.timeout(limit),
            None => request,
        };
        on_this_thread(async move {
            let response = request.send().await.map_err(ReqwestHttpClientError::Request)?;
            let (url, status, headers) = (response.url().clone(), response.status(), response.headers().clone());
            let body = response.bytes().await.map_err(ReqwestHttpClientError::Request)?.to_vec();
            Ok(Received { url, status, headers, body })
        })
    }

    async fn modify<B: Serialize + Sync, T: DeserializeOwned>(
        &self, request: RequestBuilder, body: &B, credentials: &BmcCredentials, headers: &HeaderMap,
    ) -> Result<ModificationResponse<T>, ReqwestHttpClientError> {
        let body = serde_json::to_vec(body).map_err(ReqwestHttpClientError::Encode)?;
        let request = request.header(CONTENT_TYPE, JSON_MEDIA_TYPE).body(body);
        let answer = self.send(request, credentials, headers).await?;
        decode_modification(&answer.url, answer.status, &answer.headers, &answer.body)
            .map_err(ReqwestHttpClientError::Response)
    }
}

impl HttpClient for ReqwestHttpClient {
    type Error = ReqwestHttpClientError;

    async fn get<T: DeserializeOwned + Send + Sync>(
        &self, url: Url, credentials: &BmcCredentials, etag: Option<ODataETag>, custom_headers: &HeaderMap,
        repair: &impl Repair,
    ) -> Result<T, ReqwestHttpClientError> {
        let request = self.http.get(url);
        let request = match etag {
            Some(etag) => request.header(IF_NONE_MATCH, etag.to_string()),
            None => request,
        };
        let answer = self.send(request, credentials, custom_headers).await?;
        if !answer.status.is_success() {
            return Err(ReqwestHttpClientError::Response(ModificationDecodeError::InvalidResponse {
                url: answer.url, status: answer.status, text: String::from_utf8_lossy(&answer.body).into_owned(),
            }));
        }
        let mut document = serde_json::from_slice(&answer.body)
            .map_err(|error| ReqwestHttpClientError::Response(ModificationDecodeError::Json(error)))?;
        repair.repair(&mut document);
        repair::decode(document).map_err(|error| ReqwestHttpClientError::Response(ModificationDecodeError::Decode(error)))
    }

    async fn poll<T: DeserializeOwned + Send + Sync>(
        &self, url: Url, credentials: &BmcCredentials, custom_headers: &HeaderMap,
    ) -> Result<ModificationResponse<T>, ReqwestHttpClientError> {
        let answer = self.send(self.http.get(url), credentials, custom_headers).await?;
        decode_poll(&answer.url, answer.status, &answer.headers, &answer.body).map_err(ReqwestHttpClientError::Response)
    }

    async fn post<B: Serialize + Send + Sync, T: DeserializeOwned + Send + Sync>(
        &self, url: Url, body: &B, credentials: &BmcCredentials, custom_headers: &HeaderMap,
    ) -> Result<ModificationResponse<T>, ReqwestHttpClientError> {
        self.modify(self.http.post(url), body, credentials, custom_headers).await
    }

    async fn patch<B: Serialize + Send + Sync, T: DeserializeOwned + Send + Sync>(
        &self, url: Url, etag: ODataETag, body: &B, credentials: &BmcCredentials, custom_headers: &HeaderMap,
    ) -> Result<ModificationResponse<T>, ReqwestHttpClientError> {
        let request = self.http.patch(url).header(IF_MATCH, etag.to_string());
        self.modify(request, body, credentials, custom_headers).await
    }

    async fn delete<T: DeserializeOwned + Send + Sync>(
        &self, url: Url, credentials: &BmcCredentials, custom_headers: &HeaderMap,
    ) -> Result<ModificationResponse<T>, ReqwestHttpClientError> {
        let answer = self.send(self.http.delete(url), credentials, custom_headers).await?;
        decode_modification(&answer.url, answer.status, &answer.headers, &answer.body)
            .map_err(ReqwestHttpClientError::Response)
    }

    async fn post_session<B: Serialize + Send + Sync, T: DeserializeOwned + Send + Sync>(
        &self, _: Url, _: &B, _: &HeaderMap,
    ) -> Result<SessionCreateResponse<T>, ReqwestHttpClientError> {
        Err(ReqwestHttpClientError::Unsupported)
    }

    async fn post_multipart_update<U: UploadReader, V: Serialize + Send + Sync, T: DeserializeOwned + Send + Sync>(
        &self, _: Url, _: MultipartUpdateRequest<'_, U, V>, _: &BmcCredentials, _: &HeaderMap,
    ) -> Result<ModificationResponse<T>, ReqwestHttpClientError> {
        Err(ReqwestHttpClientError::Unsupported)
    }

    async fn post_http_push_uri_update<U: UploadReader, T: DeserializeOwned + Send + Sync>(
        &self, _: Url, _: HttpPushUriUpdateRequest<U>, _: &BmcCredentials, _: &HeaderMap,
    ) -> Result<ModificationResponse<T>, ReqwestHttpClientError> {
        Err(ReqwestHttpClientError::Unsupported)
    }

    async fn sse<T: Sized + for<'de> Deserialize<'de> + Send>(
        &self, _: Url, _: &BmcCredentials, _: &HeaderMap,
    ) -> Result<BoxTryStream<T, ReqwestHttpClientError>, ReqwestHttpClientError> {
        Err(ReqwestHttpClientError::Unsupported)
    }
}
