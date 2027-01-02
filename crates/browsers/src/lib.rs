#![forbid(unsafe_code)]
//! The pinned browsers, for the comparisons with them (spec 004 FR6, spec 060 FR3).
//!
//! A browser opens a page that a server on this machine gives out, and nothing else speaks to it: the page asks the server for a
//! question and posts the answer, a line of JSON for a line of JSON, as every other program here is asked. A comparison brings
//! a script that defines `answer`, and what is at the other paths that it asks for:
//!
//! ```no_run
//! # use browsers::{Browser, Kind, Site};
//! # use conformance::{Limits, Outcome};
//! # fn main() -> anyhow::Result<()> {
//! let site = Site::new("async function answer(question) { return question.length; }");
//! let limits = Limits { steps: 0, time: std::time::Duration::from_secs(10), memory: 4_096 };
//! let mut browser = Browser::new(Kind::Firefox, "external/firefox/162.0.2".as_ref(), site, limits);
//! let length: Outcome<usize> = browser.ask(&"hello")?;
//! # Ok(())
//! # }
//! ```
//!
//! A question that has no answer in time, or takes the browser too much memory, or ends it, is never one that has an answer:
//! that is what comes back, and the next question gets a new browser.
//!
//! With somebody before the browser (`Browser::with_a_user`), the script has `act(…)` besides: keys, the mouse, fingers and an input method, each as the browser's own remote protocol does
//! it (`user`). `await act(["down", "a"], ["up", "a"])` goes on when the browser has dealt with both.

mod front;
mod group;
mod keyboard;
mod remote;
mod server;
mod socket;
mod start;
mod text;
mod user;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, SyncSender, sync_channel};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};
use conformance::{Limits, Outcome};
use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};

pub use crate::front::Certificate;
use crate::front::{Front, taken};
use crate::group::Group;
pub use crate::remote::{Files, Remote};
use crate::server::Server;
pub use crate::server::{Answers, Request, Response};
use crate::start::With;
pub use crate::start::{Kind, space};
use crate::user::User;

/// What the page does with its questions.
const PAGE: &str = include_str!("page.js");

/// What a page has when somebody is before the browser: `act(…)`, which asks its server for `/act?` with what they do. Any other server can do the same.
pub const ACT: &str = include_str!("act.js");

/// What a comparison gives a browser.
#[derive(Clone)]
pub struct Site {
    script: String,
    answers: Arc<Answers>,
    /// Whether the page is isolated from other origins, which it needs for a `SharedArrayBuffer` (HTML, §7.1.3).
    is_isolated: bool,
}

impl Site {
    /// The page has this script, which defines `answer`, a function from a question to an answer or to a promise of one.
    pub fn new(script: impl Into<String>) -> Site {
        Site {
            script: script.into(),
            answers: Arc::new(|_: &Request| Response::status(404)),
            is_isolated: false,
        }
    }

    /// What is at the other paths than `/`, `/question` and `/answer`.
    pub fn with(self, answers: impl Fn(&Request) -> Response + Send + Sync + 'static) -> Site {
        Site { answers: Arc::new(answers), ..self }
    }

    /// The same page isolated from other origins: it comes with `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp`, and
    /// all else that it asks for is of its own origin.
    pub fn isolated(self) -> Site {
        Site { is_isolated: true, ..self }
    }

    fn page(&self, has_a_user: bool) -> String {
        let Site { script, .. } = self;
        let act = if has_a_user { ACT } else { "" };
        format!(
            "<!doctype html>\n<meta charset=\"utf-8\">\n<body>\n<script>\n{act}{script}\n</script>\n<script>\n{PAGE}</script>\n"
        )
    }
}

/// The command that opens an address, with an empty directory for a profile, and with what else the browser is given.
type Start = dyn Fn(&Path, &str, &With) -> Result<Command> + Send;

/// One browser at a time, started when it is needed.
pub struct Browser {
    start: Box<Start>,
    /// Which one it is, for whoever speaks to it as a user would.
    kind: Option<Kind>,
    site: Site,
    limits: Limits,
    /// With what the page comes over TLS, if it does.
    certificate: Option<Certificate>,
    with: With,
    open: Option<Open>,
}

/// A browser with its page.
struct Open {
    // The browser ends before the server does, and before its profile goes.
    group: Group,
    questions: SyncSender<String>,
    answers: Receiver<Vec<u8>>,
    _front: Option<Front>,
    _server: Server,
    _profile: Profile,
}

impl Browser {
    /// The browser in this directory of an input. The limits are for one question; the time is also for the browser to start.
    pub fn new(kind: Kind, directory: &Path, site: Site, limits: Limits) -> Browser {
        let directory = directory.to_path_buf();
        let start = move |profile: &Path, address: &str, with: &With| {
            kind.command(&directory, profile, address, with)
        };
        Browser { kind: Some(kind), ..Browser::by(start, site, limits) }
    }

    fn by(
        start: impl Fn(&Path, &str, &With) -> Result<Command> + Send + 'static,
        site: Site,
        limits: Limits,
    ) -> Browser {
        let start = Box::new(start);
        Browser { start, kind: None, site, limits, certificate: None, with: With::default(), open: None }
    }

    /// The same with somebody before it, for what a page is not told by itself: its window is the one in front, and the script has `act(…)`, which has them press keys, move the mouse, touch
    /// the screen or write with an input method (`user`).
    pub fn with_a_user(mut self) -> Browser {
        self.with.user = true;
        self
    }

    /// The same with WebGPU on a machine without a GPU: SwiftShader computes on the processor. Its driver comes with Chromium, whose input is in this directory, for Firefox too.
    pub fn with_webgpu(mut self, chromium: &Path) -> Browser {
        self.with.swiftshader = Some(chromium.join("shell/chrome-headless-shell-linux64"));
        self
    }

    /// The same with the libraries of a directory in front of the system's. WebKit's build for Linux takes some from there that a page can see, such as zlib, so they are pinned beside it (spec 062 FR14).
    pub fn with_libraries(mut self, directory: PathBuf) -> Browser {
        self.with.libraries.push(directory);
        self
    }

    /// The same with what a browser of this kind takes from the system for its text, made of these sources, so that it is pinned beside it (spec 064 FR22): WebKit's build for Linux has HarfBuzz and FreeType from there, which shape
    /// its text and draw its glyphs, Firefox only FreeType, and Chromium neither. The system's HarfBuzz is in Firefox, too, for GTK: its own is in its program. `has_its_libraries` says whether they are open.
    pub fn with_text(self, kind: Kind, harfbuzz: &Path, freetype: &Path) -> Result<Browser> {
        Ok(match kind {
            Kind::Chromium => self,
            Kind::Firefox => self.with_libraries(text::freetype(freetype)?),
            Kind::Webkit => {
                self.with_libraries(text::harfbuzz(harfbuzz)?).with_libraries(text::freetype(freetype)?)
            }
        })
    }

    /// Whether its processes have every library that is pinned for it open, and no other copy of one: a browser that never asks for it, or that has found the system's first, was not asked with what is pinned. To be called after a question.
    pub fn has_its_libraries(&self) -> Result<()> {
        let open = self.open.iter().flat_map(|open| open.group.files()).collect();
        text::are_open(&self.with.libraries, &open)
    }

    /// The same with modules of GIO from a directory. WebKit's build for Linux has its TLS from there, and none without them.
    pub fn with_modules(mut self, directory: PathBuf) -> Browser {
        self.with.modules = Some(directory);
        self
    }

    /// The same where servers that are none of this program's have this certificate, its bytes in DER, at these ports of `localhost`, and the page may ask them. Chromium and WebKit take any
    /// certificate then.
    pub fn trusting(mut self, certificate: &[u8], ports: &[u16]) -> Browser {
        self.with.trusts = ports.iter().map(|port| taken("localhost", *port, certificate)).collect();
        self
    }

    /// The same behind a proxy, at this port of this machine, which so is every host that there is. It gets whole requests for `http`, and a `CONNECT` for `https`, behind which it has this certificate, a file
    /// in PEM, whatever the name of the host is. Firefox takes it for these hosts only. The browser's own page, at 127.0.0.1, goes past the proxy.
    pub fn through(
        mut self,
        port: u16,
        certificate: &Path,
        hosts: impl Iterator<Item = String>,
    ) -> Result<Browser> {
        let certificate = front::read(certificate)?;
        self.with.proxy = Some(port);
        self.with.trusts = hosts.map(|host| taken(&host, 443, &certificate)).collect();
        Ok(self)
    }

    /// The same where servers of HTTP/3 are at these ports of this machine, each with the name of its host below `localhost`, and with this certificate, a file in PEM, whose key has this SHA-256 in base64. A browser would have to be told of them by a server of another version, as an
    /// alternative service, and is told before it starts instead.
    pub fn over_http3(mut self, hosts: Vec<(String, u16)>, certificate: &Path, key: &str) -> Result<Browser> {
        let certificate = front::read(certificate)?;
        self.with.trusts = hosts.iter().map(|(host, port)| taken(host, *port, &certificate)).collect();
        self.with.http3 = Some((hosts, key.to_string()));
        Ok(self)
    }

    /// The same with a page that comes over TLS, which Firefox wants for dictionaries (RFC 9842). Its profile takes this one certificate for the address.
    pub fn over_tls(self, certificate: Certificate) -> Browser {
        Browser { certificate: Some(certificate), ..self }
    }

    /// Ask one question, and wait for how it ends. An error only if no browser can be started.
    pub fn ask<A: DeserializeOwned>(&mut self, question: &impl Serialize) -> Result<Outcome<A>> {
        // One that ended after its last answer is not this question's fault.
        if self.open.as_mut().is_some_and(|open| open.group.ended().is_some()) {
            self.open = None;
        }
        let mut open = match self.open.take() {
            Some(open) => open,
            None => self.start()?,
        };
        let question = serde_json::to_string(&json!({ "question": question }))?;
        if open.questions.send(question).is_err() {
            return Ok(Outcome::Broken("its server ended".to_string()));
        }
        let outcome = open.answer(self.limits);
        if matches!(outcome, Outcome::Answer(_)) {
            self.open = Some(open);
        }
        Ok(outcome)
    }

    fn start(&self) -> Result<Open> {
        let (questions, asked) = sync_channel(1);
        let (answered, answers) = sync_channel(1);
        let asked = Mutex::new(asked);
        let site = self.site.clone();
        let has_a_user = self.with.user;
        let user: Arc<Mutex<Option<User>>> = Arc::default();
        let their = Arc::clone(&user);
        let respond = move |request: &Request| match (request.method.as_str(), request.path.as_str()) {
            ("GET", "/") if site.is_isolated => {
                Response::new("text/html; charset=utf-8", site.page(has_a_user))
                    .with("Cross-Origin-Opener-Policy", "same-origin")
                    .with("Cross-Origin-Embedder-Policy", "require-corp")
            }
            ("GET", "/") => Response::new("text/html; charset=utf-8", site.page(has_a_user)),
            ("GET", "/question") => {
                // It waits here until there is a question, or nobody asks any more.
                match asked.lock().unwrap_or_else(PoisonError::into_inner).recv() {
                    Ok(question) => Response::new("application/json", question),
                    Err(_) => Response::status(404),
                }
            }
            ("POST", "/answer") => {
                let _ = answered.send(request.body.clone());
                Response::new("text/plain", "")
            }
            ("GET", path) if has_a_user && path.starts_with("/act?") => did(&their, &path["/act?".len()..]),
            _ => (site.answers)(request),
        };
        let server = Server::start(Arc::new(respond))?;
        let profile = Profile::new()?;
        let front = match &self.certificate {
            Some(certificate) => Some(Front::start(certificate, &server, &profile.0)?),
            None => None,
        };
        let address = front.as_ref().map_or_else(|| server.address(), Front::address);
        let address = format!("{address}/");
        let mut command = (self.start)(&profile.0, &address, &self.with)?;
        let group = Group::start(&mut command, &profile.0)?;
        if has_a_user {
            let kind = self.kind.context("nobody knows which browser this is")?;
            *user.lock().unwrap_or_else(PoisonError::into_inner) =
                Some(User::of(kind, &profile.0, &address)?);
        }
        Ok(Open { group, questions, answers, _front: front, _server: server, _profile: profile })
    }
}

/// Whoever is before a browser does what its page asks for, the acts in a list of JSON behind `/act?`. The answer is why they could not, and nothing when they did.
fn did(user: &Mutex<Option<User>>, acts: &str) -> Response {
    let acts = || serde_json::from_str(&unescaped(acts)?).context("reading what somebody is to do");
    let done = match &mut *user.lock().unwrap_or_else(PoisonError::into_inner) {
        Some(user) => acts().and_then(|acts| user.act(&acts)),
        None => Err(anyhow::anyhow!("nobody is before this browser yet")),
    };
    Response::new("text/plain; charset=utf-8", done.err().map_or_else(String::new, |why| format!("{why:#}")))
}

/// What `encodeURIComponent` has escaped (ECMA-262 §19.2.6.4).
fn unescaped(text: &str) -> Result<String> {
    let mut out = Vec::new();
    let mut rest = text.as_bytes();
    while let [first, after @ ..] = rest {
        rest = after;
        if *first != b'%' {
            out.push(*first);
            continue;
        }
        let digits = after.get(..2).and_then(|digits| std::str::from_utf8(digits).ok());
        out.push(u8::from_str_radix(digits.context("two digits behind `%`")?, 16)?);
        rest = &after[2..];
    }
    Ok(String::from_utf8(out)?)
}

impl Open {
    fn answer<A: DeserializeOwned>(&mut self, limits: Limits) -> Outcome<A> {
        let deadline = Instant::now() + limits.time;
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return Outcome::OutOfTime;
            }
            match self.answers.recv_timeout(left.min(Duration::from_millis(200))) {
                Ok(said) => return understood(&said),
                Err(RecvTimeoutError::Disconnected) => {
                    return Outcome::Broken("its server ended".to_string());
                }
                Err(RecvTimeoutError::Timeout) => {}
            }
            if let Some(status) = self.group.ended() {
                return Outcome::Broken(format!("the browser ended ({status})"));
            }
            let used = self.group.memory();
            if used > limits.memory {
                return Outcome::OutOfMemory(used);
            }
        }
    }
}

/// What the page says: an answer, or what its script threw.
fn understood<A: DeserializeOwned>(said: &[u8]) -> Outcome<A> {
    let shown = || conformance::excerpt(&String::from_utf8_lossy(said));
    let Ok(mut value) = serde_json::from_slice::<Value>(said) else {
        return Outcome::Broken(format!("`{}` is no JSON", shown()));
    };
    if let Some(error) = value.get("error").and_then(Value::as_str) {
        return Outcome::Broken(format!("the page threw {error}"));
    }
    // An answer of `undefined` is not there.
    match serde_json::from_value(value["answer"].take()) {
        Ok(answer) => Outcome::Answer(answer),
        Err(why) => Outcome::Broken(format!("`{}` is no answer: {why}", shown())),
    }
}

/// An empty directory for a browser to write to, which goes when this is dropped.
struct Profile(PathBuf);

impl Profile {
    fn new() -> Result<Profile> {
        static NUMBER: AtomicUsize = AtomicUsize::new(0);
        let number = NUMBER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("lean-web-browser-{}-{number}", std::process::id()));
        std::fs::create_dir_all(&path).with_context(|| format!("creating {}", path.display()))?;
        Ok(Profile(path))
    }
}

impl Drop for Profile {
    fn drop(&mut self) {
        // A process that is just ending may still write to it.
        for _ in 0..20 {
            if std::fs::remove_dir_all(&self.0).is_ok() || !self.0.exists() {
                return;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
    }
}

#[cfg(test)]
mod tests;
