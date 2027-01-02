#![forbid(unsafe_code)]
//! The network protocols of spec 069 against programs that others have written.
//!
//! `net-tests compare <comparison> …` runs a comparison, as `cargo xtask differential net/<comparison>` calls it:
//! - `openssl` is that of TLS: its client here against the server that Node has from OpenSSL, and beside Node's own client;
//! - `http1` is that of HTTP/1.1: its client here beside Node's, and what it sends given to Node's server;
//! - `messages` is that of its messages alone, requests and responses, which a reader here and Node's own parser take apart;
//! - `http2` is that of HTTP/2, as the second one;
//! - `quic` is that of QUIC: its client and its server here, each with the other end that Node has from OpenSSL;
//! - `chromium`, `firefox` and `webkit` have each of these browsers ask a server here that does something strange, beside the client here with its profile.
//!
//! `net-tests <suite> …` runs a suite, as `cargo xtask conformance net/<suite>` calls it: `profiles` has the cases of `tests/profiles/` about HTTP, `hpack` those
//! of http2jp/hpack-test-case, `structured-fields` those of httpwg/structured-field-tests, and `h2spec` the tests of h2spec. `net-tests given --input
//! node=<directory> <text> <line>` says what Node gives for such a line.

mod cache;
mod compare;
mod cookies;
mod examples;
mod h2spec;
mod hpack;
mod http1;
mod http2;
mod http3;
mod messages;
mod openssl;
mod pages;
mod profiles;
mod quic;
mod random;
mod sides;
mod structured;
mod websocket;

use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use conformance::examples::Asks;
use serde_json::Value;

fn compared(mut arguments: impl Iterator<Item = String>) -> Result<bool> {
    let name = arguments.next().context("which comparison?")?;
    let options = compare::options(&name, arguments)?;
    match name.as_str() {
        "openssl" => compare::run::<openssl::OpenSsl>(&options),
        "http1" => compare::run::<http1::Http1>(&options),
        "messages" => compare::run::<messages::Messages>(&options),
        "http2" => compare::run::<http2::Http2>(&options),
        "quic" => compare::run::<quic::Quic>(&options),
        "chromium" | "firefox" | "webkit" => pages::run(&options),
        _ => bail!(
            "no comparison `{name}`: there are `openssl`, `http1`, `messages`, `http2`, `quic`, `chromium`, `firefox` and `webkit`"
        ),
    }
}

/// A browser, as the examples of each text have it asked.
struct Asked {
    websocket: websocket::Page,
    cookies: cookies::Page,
    http3: http3::Page,
}

impl Asks for Asked {
    fn name(&self) -> &str {
        self.websocket.name()
    }

    fn version(&mut self) -> Result<String> {
        self.websocket.version()
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        let others: [&mut dyn Asks; 2] = [&mut self.cookies, &mut self.http3];
        for own in std::iter::once(&mut self.websocket as &mut dyn Asks).chain(others) {
            if let Some(said) = own.ask(request)? {
                return Ok(Some(said));
            }
        }
        Ok(None)
    }
}

/// `--input`, `--runner`, then whom to ask, the text and the line.
fn given(mut arguments: Vec<String>) -> Result<bool> {
    let words = arguments.split_off(arguments.len().saturating_sub(3));
    let [whom, text, line] = &words[..] else { bail!("given … <whom> <text> <line>") };
    profiles::given(&compare::options("", arguments.into_iter())?, whom, text, line)?;
    Ok(true)
}

/// 0 when all are alike, 1 when something is not, 2 when it could not run.
fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1).peekable();
    let done = if arguments.next_if(|first| first == "compare").is_some() {
        compared(arguments)
    } else if arguments.next_if(|first| first == "given").is_some() {
        given(arguments.collect())
    } else {
        return conformance::examples::main(
            &[
                &cache::CacheTests::default(),
                &h2spec::H2spec::default(),
                &hpack::Hpack,
                &profiles::Profiles::default(),
                &structured::Structured,
                &examples::Examples,
            ],
            &|input| {
                Ok(Box::new(Asked {
                    websocket: websocket::Page::of(input)?,
                    cookies: cookies::Page::of(input)?,
                    http3: http3::Page::of(input)?,
                }))
            },
        );
    };
    match done {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}
