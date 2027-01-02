//! The tests of HTTP caches that http-tests/cache-tests has, 480 of them. The suite has its own client and its own server, and it judges by itself. Both run in Node as they are (`node.js`), and between the two stands the
//! cache here, with a connection of HTTP/1.1 of this library for each request that it sends on.
//!
//! - `browser/<kind>/<set>/<test>`: the cache of a browser, which one user has, asked through Fetch (`Way::fetched`): the 387 tests that the suite has for browsers.
//! - `shared/<kind>/<set>/<test>`: a cache that many share, and nothing but HTTP: the 475 that it has for all others.
//!
//! The kind is `required` for what RFC 9111 requires, `optimal` for what a good cache does besides, and `check` for what a cache does where there is no right and wrong. Whoever reads the last ones as failures is misled.
//!
//! The clock is made up, so that a pause of three seconds takes no time.

use std::path::PathBuf;
use std::sync::{Mutex, OnceLock, PoisonError};

use anyhow::{Context as _, Result, bail};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::http1::{Field, bytes_of, fields_of};
use crate::sides::{Ask, END, Side, show_hex, unhex};

/// The suite, and the program that runs its JavaScript.
const INPUT: &str = "cache-tests";
const NODE: &str = "node";

/// When every test begins, in milliseconds: half a second after Jan 2 2027, 9:00:00 UTC, for a date has no part of a second and the clock of the suite's server has.
const BEGINNING: u64 = 1_798_880_400_500;

/// How long a request is on its way to the server, and a response on its way back, in milliseconds.
const ON_ITS_WAY: u64 = 10;

/// A test of the suite.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Test {
    set: String,
    id: String,
    /// `required`, `optimal` or `check`.
    kind: String,
    is_for_browsers: bool,
    is_for_others: bool,
}

/// What the suite's client wants: a request, or nothing more.
#[derive(Deserialize)]
#[serde(tag = "is", rename_all = "camelCase", deny_unknown_fields)]
enum Step {
    Fetch(Wanted),
    /// `true`, or the kind of the failure and what the suite says of it.
    Over {
        result: Value,
    },
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Wanted {
    /// The time in milliseconds.
    now: u64,
    method: String,
    url: String,
    fields: Vec<(String, String)>,
    content: Option<String>,
    /// Its cache mode (Fetch, §2.2.5).
    mode: String,
}

/// What the suite's server has said on a connection, and when that was.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Served {
    now: u64,
    out: String,
}

/// A response, from the server or from the cache, and the interim ones in front of it.
#[derive(Clone, Default)]
struct Response {
    status: u64,
    fields: Vec<Field>,
    content: Vec<u8>,
    is_whole: bool,
    interim: Vec<(u64, Vec<Field>)>,
}

/// Fields for the program here.
fn told(own: &[Field]) -> Value {
    own.iter().map(|(name, value)| json!([name, value])).collect()
}

/// And for Node.
fn shown(own: &[Field]) -> Value {
    own.iter().map(|(name, value)| json!([show_hex(name), show_hex(value)])).collect()
}

fn has(own: &[Field], name: &str) -> bool {
    own.iter().any(|(other, _)| other.eq_ignore_ascii_case(name.as_bytes()))
}

fn response_of(own: &Value) -> Result<Response> {
    Ok(Response {
        status: own["status"].as_u64().context("a response has a status")?,
        fields: fields_of(&own["fields"])?,
        content: bytes_of(&own["content"])?,
        is_whole: own["isComplete"] == true,
        interim: Vec::new(),
    })
}

/// A test on its way: the program here with the cache, and the suite.
struct Way<'a, 'b> {
    ask: Ask<'a, Over>,
    suite: &'b mut Side,
    is_browser: bool,
}

impl Way<'_, '_> {
    /// One request of HTTP/1.1 to the suite's server, on a connection of its own, and the time when the whole response is there. None for a server that ends the connection without one.
    fn sent(&mut self, wanted: &Wanted, fields: &[Field], now: u64) -> Result<(Option<Response>, u64), Over> {
        (self.ask)(&json!({ "ask": "http1", "server": [1, 1] }))?;
        let mut request =
            json!({ "ask": "request", "method": wanted.method, "uri": wanted.url, "fields": told(fields) });
        if let Some(content) = &wanted.content {
            request["content"] = json!(content);
        }
        let out = (self.ask)(&request)?;
        let bytes = out["out"].as_str().unwrap_or("");
        if bytes.is_empty() {
            return Err(anyhow::anyhow!("the client here does not send {request}: {out}").into());
        }
        let served: Served =
            self.suite.ask(&json!({ "ask": "serve", "bytes": bytes, "at": now + ON_ITS_WAY }))?;
        let mut all = vec![(self.ask)(&json!({ "ask": "receive", "bytes": served.out }))?];
        if all[0]["isClosed"] != true {
            all.push((self.ask)(&json!({ "ask": "end" }))?);
        }
        let (mut whole, mut interim) = (None, Vec::new());
        for event in all.iter().flat_map(|own| own["events"].as_array().into_iter().flatten()) {
            match event["is"].as_str().unwrap_or("") {
                "interim" => {
                    interim.push((event["status"].as_u64().unwrap_or(0), fields_of(&event["fields"])?))
                }
                "response" => whole = Some(response_of(&event["response"])?),
                _ => {}
            }
        }
        Ok((whole.map(|own| Response { interim, ..own }), served.now + ON_ITS_WAY))
    }

    /// Ask the cache something about a request, at a time in milliseconds.
    fn cached(
        &mut self,
        what: &str,
        wanted: &Wanted,
        fields: &[Field],
        now: u64,
        more: Value,
    ) -> Result<Value, Over> {
        let mut asked = json!({ "ask": what, "method": wanted.method, "uri": wanted.url, "request": told(fields), "now": now / 1_000 });
        for (name, value) in more.as_object().into_iter().flatten() {
            asked[name] = value.clone();
        }
        (self.ask)(&asked)
    }

    /// Ask the server, with what the cache wants to know besides, and give the response to the cache: what whoever asked gets is what the cache says then. None when nobody has answered.
    fn through(
        &mut self,
        wanted: &Wanted,
        fields: &[Field],
        more: &[Field],
        now: u64,
    ) -> Result<(Option<Response>, u64), Over> {
        let asked: Vec<Field> = fields.iter().chain(more).cloned().collect();
        let (response, then) = self.sent(wanted, &asked, now)?;
        let Some(response) = response else { return Ok((None, then)) };
        // A 304 is for whoever asked for it, and so is a part.
        let has_own = match response.status {
            304 => has(fields, "If-None-Match") || has(fields, "If-Modified-Since"),
            206 => has(fields, "Range"),
            _ => false,
        };
        let given = json!({
            "sentAt": now / 1_000, "receivedAt": then / 1_000, "status": response.status, "fields": told(&response.fields), "content": response.content,
            "isComplete": response.is_whole, "hasOwn": has_own,
        });
        let said = self.cached("store", wanted, fields, then, given)?;
        Ok((Some(Response { interim: response.interim, ..response_of(&said["response"])? }), then))
    }

    /// What a cache does with a request, as RFC 9111 has it.
    fn looked_up(
        &mut self,
        wanted: &Wanted,
        fields: &[Field],
        now: u64,
    ) -> Result<(Option<Response>, u64), Over> {
        let looked = self.cached("look", wanted, fields, now, json!({}))?;
        let more = looked.get("request").map(fields_of).transpose()?.unwrap_or_default();
        match looked["does"].as_str().unwrap_or("") {
            "use" | "unavailable" => Ok((Some(response_of(&looked["response"])?), now)),
            "useAndRevalidate" => {
                // At the same time, and here one behind the other.
                let (_, then) = self.through(wanted, fields, &more, now)?;
                Ok((Some(response_of(&looked["response"])?), then))
            }
            "revalidate" | "complete" | "forward" => self.through(wanted, fields, &more, now),
            other => Err(anyhow::anyhow!("a cache that does `{other}`").into()),
        }
    }

    /// A cache that many share. Where the server does not answer, or only with an error, what is stale may have to do (RFC 9111, 4.2.4; RFC 5861, 4).
    fn shared(
        &mut self,
        wanted: &Wanted,
        fields: &[Field],
        now: u64,
    ) -> Result<(Option<Response>, u64), Over> {
        let (response, then) = self.looked_up(wanted, fields, now)?;
        let status = response.as_ref().map(|own| own.status);
        let status = status.map_or(json!({}), |own| json!({ "status": own }));
        let own = self.cached("staleIfError", wanted, fields, then, status)?;
        if !own.is_null() {
            return Ok((Some(response_of(&own)?), then));
        }
        if response.is_some() {
            return Ok((response, then));
        }
        let looked = self.cached("look", wanted, fields, then, json!({ "isDisconnected": true }))?;
        Ok((Some(response_of(&looked["response"])?), then))
    }

    /// The steps of Fetch that lie between a page and the cache of its browser, as far as the suite's requests reach them (Fetch, §4.6, steps 8.15 to 8.18, 8.24 and 10).
    fn fetched(&mut self, wanted: &Wanted, own: &[Field], now: u64) -> Result<(Option<Response>, u64), Over> {
        const CONDITIONS: [&str; 5] =
            ["If-Modified-Since", "If-None-Match", "If-Unmodified-Since", "If-Match", "If-Range"];
        let mut fields = own.to_vec();
        let mut mode = wanted.mode.as_str();
        if mode == "default" && CONDITIONS.iter().any(|name| has(&fields, name)) {
            mode = "no-store";
        }
        let mut add = |name: &str, value: &str| {
            if !has(&fields, name) {
                fields.push((name.into(), value.into()));
            }
        };
        match mode {
            "default" => {}
            "no-cache" => add("Cache-Control", "max-age=0"),
            "no-store" => {
                add("Pragma", "no-cache");
                add("Cache-Control", "no-cache");
            }
            _ => return Err(anyhow::anyhow!("the suite has no request with the mode `{mode}`").into()),
        }
        if has(own, "Range") {
            fields.push(("Accept-Encoding".into(), "identity".into()));
        }
        let (response, then) = match mode {
            "no-store" => self.sent(wanted, &fields, now)?,
            _ => self.looked_up(wanted, &fields, now)?,
        };
        // A page does not see these (Fetch, §2.2.6, a basic filtered response).
        const HIDDEN: [&str; 2] = ["set-cookie", "set-cookie2"];
        let is_shown =
            |(name, _): &Field| HIDDEN.iter().all(|own| !name.eq_ignore_ascii_case(own.as_bytes()));
        let response = response.map(|mut own| {
            own.fields.retain(is_shown);
            own
        });
        Ok((response, then))
    }

    /// A whole test, and how it has ended: `true`, or the kind of the failure and what the suite says of it.
    fn run(&mut self, test: &str) -> Result<Value, Over> {
        // `CDN-Cache-Control` is for the caches of a content delivery network, which the suite takes every shared one for (RFC 9213, 3.1).
        let rules = match self.is_browser {
            true => json!({}),
            false => json!({ "isShared": true, "targets": ["CDN-Cache-Control"] }),
        };
        (self.ask)(&json!({ "ask": "cache", "rules": rules }))?;
        let begun = json!({ "ask": "begin", "id": test, "isBrowser": self.is_browser, "at": BEGINNING });
        let mut step: Step = self.suite.ask(&begun)?;
        loop {
            let wanted = match step {
                Step::Over { result } => return Ok(result),
                Step::Fetch(wanted) => wanted,
            };
            let fields = wanted.fields.iter().map(|(name, value)| Ok((unhex(name)?, unhex(value)?)));
            let fields: Vec<Field> = fields.collect::<Result<_>>()?;
            let (response, at) = match self.is_browser {
                true => self.fetched(&wanted, &fields, wanted.now)?,
                false => self.shared(&wanted, &fields, wanted.now)?,
            };
            step = self.suite.ask(&match response {
                None => json!({ "ask": "fail", "at": at }),
                Some(own) => json!({
                    "ask": "reply", "at": at, "status": own.status, "fields": shown(&own.fields), "content": show_hex(&own.content),
                    "interim": own.interim.iter().map(|(status, fields)| json!([status, shown(fields)])).collect::<Value>(),
                }),
            })?;
        }
    }
}

/// How a test ended, in the suite's words.
fn verdict(result: &Value) -> Result<Verdict> {
    Ok(match result {
        Value::Bool(true) => Verdict::pass(),
        Value::Array(own) => match &own[..] {
            [Value::String(kind), Value::String(why)] => Verdict::fail(format!("{kind}: {why}")),
            _ => bail!("the suite says `{result}`"),
        },
        _ => bail!("the suite says `{result}`"),
    })
}

/// The suite in Node, which is kept for the next test.
#[derive(Default)]
pub struct CacheTests {
    /// The directories of Node and of the suite.
    places: OnceLock<(PathBuf, PathBuf)>,
    free: Mutex<Vec<Side>>,
}

impl CacheTests {
    /// The suite in a program that nobody else uses now, with its tests where it has just been opened.
    fn open(&self) -> Result<(Side, Vec<Test>)> {
        let (node, suite) = self.places.get().context("the inputs are known")?;
        let mut side = Side::node(node, &format!("{END}{}", include_str!("node.js")))?;
        let suite = suite.canonicalize().with_context(|| format!("finding {}", suite.display()))?;
        let tests = side.ask(&json!({ "ask": "open", "directory": suite }))?;
        Ok((side, tests))
    }

    fn free(&self) -> std::sync::MutexGuard<'_, Vec<Side>> {
        self.free.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Suite for CacheTests {
    fn name(&self) -> &str {
        "cache-tests"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let _ =
            self.places.set((inputs.directory(NODE)?.to_path_buf(), inputs.directory(INPUT)?.to_path_buf()));
        let (side, tests) = self.open()?;
        self.free().push(side);
        let mut cases = Vec::new();
        for test in &tests {
            for (cache, is_for) in [("browser", test.is_for_browsers), ("shared", test.is_for_others)] {
                if is_for {
                    let id = format!("{cache}/{}/{}/{}", test.kind, test.set, test.id);
                    let request = json!({ "cache": cache, "test": test.id });
                    cases.push(Case { id, request, expected: Value::Null });
                }
            }
        }
        Ok(cases)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let free = self.free().pop();
        let mut suite = match free {
            Some(side) => side,
            None => self.open()?.0,
        };
        let test = case.request["test"].as_str().context("a case has a test")?;
        let is_browser = case.request["cache"] == "browser";
        let mut way = Way { ask: &mut |request| program.ask(request), suite: &mut suite, is_browser };
        let said = way.run(test)?;
        self.free().push(suite);
        Ok(verdict(&said)?)
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}
