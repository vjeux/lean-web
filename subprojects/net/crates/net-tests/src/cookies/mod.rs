//! What browsers do with cookies, for the examples of the drafts about them (spec 006 FR17, spec 069 FR13): a browser whose addresses are all behind a proxy, which is every host that an example names.
//!
//! An example is a script, `{"cookies": […]}`, and its answer what was seen, `{"sent": […]}`: for each step that asks, the value of `Cookie` as the server got it, or `null` without one. Its steps are
//!
//! - `https://site.example/a/b`: a page of that origin asks for this address with `fetch`;
//! - `https://site.example/a/b < a=b; Path=/x | c=d`: the same, and the answer has a `Set-Cookie` for each of these. Of such a step nothing is told;
//! - `https://other.example -> https://site.example/a`: a page of the first asks for the second with `fetch`; with `=>` it goes there, and with `=>>` it sends a form there with `POST`. What is set stands behind `<` here too;
//! - `https://other.example(https://site.example) -> https://site.example/a`: a page of the second, which a page of the first has in itself, asks;
//! - `https://site.example/a <404 a=b`: what is set comes with this status;
//! - `https://site.example/a ?`: what `document.cookie` has in a page at this address, and `https://site.example/a ! a=b` sets it;
//! - `wait 1100`: so many milliseconds go by.
//!
//! `{a*4096}` stands for as many of these, and `\xff` for a byte that is no character.
//!
//! A host in `.example` is another one in each script, `site.example` is `site7.example`, so that nothing is there when a script begins. A script with other hosts gets a browser that has seen nothing.

pub mod ours;

use std::io::{BufRead as _, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use browsers::{Browser, Kind, Request, Response, Site};
use conformance::examples::Asks;
use conformance::{Limits, Outcome};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::pages::with_tls;

const SERVER: &str = include_str!("server.js");
const PAGE: &str = include_str!("page.js");

/// What posts what was seen and goes on to the next question.
const BACK: &str = "<!doctype html><script>fetch(\"/answer\", { method: \"POST\", body: JSON.stringify({ answer: JSON.parse(decodeURIComponent(location.hash.slice(1))) }) })\
                    .then(() => location.replace(\"/\"))</script>";

const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(20), memory: 8_192 };

/// How many scripts a browser can have, and the hosts of each, for which Firefox has to be told the certificate before it starts.
const SCRIPTS: usize = 1_000;
const HOSTS: &[&str] = &["site", "www.site", "a.www.site", "other", "www.other"];

/// Node with the hosts, until it is dropped.
struct Hosts {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    port: u16,
}

impl Hosts {
    fn start(node: &Path, certificate: &Path, key: &Path) -> Result<Hosts> {
        let mut child = Command::new(node)
            .args(["-e", SERVER])
            .args([certificate, key])
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .with_context(|| format!("starting {}", node.display()))?;
        let input = child.stdin.take().context("its input")?;
        let output = BufReader::new(child.stdout.take().context("its output")?);
        let mut own = Hosts { child, input, output, port: 0 };
        own.port = own.line()?.parse().context("a port")?;
        Ok(own)
    }

    fn line(&mut self) -> Result<String> {
        let mut line = String::new();
        self.output.read_line(&mut line)?;
        Ok(line.trim().to_string())
    }

    /// Where a browser begins a script.
    fn first(&mut self, steps: &[String]) -> Result<String> {
        writeln!(self.input, "{}", json!({ "steps": steps }))?;
        let said: Value = serde_json::from_str(&self.line()?).context("reading where a script begins")?;
        said["first"].as_str().map(str::to_string).context("an address")
    }
}

impl Drop for Hosts {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Node's program in the directory of its input.
pub fn program(directory: &Path) -> Result<PathBuf> {
    let release = directory.join("release");
    let versions = std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))?;
    let mut programs =
        versions.filter_map(|own| Some(own.ok()?.path().join("bin/node"))).filter(|own| own.is_file());
    programs.next().with_context(|| format!("no program in {}", release.display()))
}

/// A step with `{a*4096}` for as many of these.
pub fn repeated(step: &str) -> String {
    let mut out = String::new();
    let mut rest = step;
    while let Some((before, after)) = rest.split_once('{') {
        let many = after.split_once('}').and_then(|(own, after)| {
            let (one, count) = own.split_once('*')?;
            Some((one.repeat(count.parse().ok()?), after))
        });
        out += before;
        match many {
            Some((own, after)) => (out, rest) = (out + &own, after),
            None => (out, rest) = (out + "{", after),
        }
    }
    out + rest
}

/// What was seen, with more than 64 of one character as `{a*4096}`.
pub fn shortened(sent: &Value) -> Value {
    let one = |own: &str| {
        let mut out = String::new();
        let mut rest = own;
        while let Some(first) = rest.chars().next() {
            let after = rest.trim_start_matches(first);
            let count = (rest.len() - after.len()) / first.len_utf8();
            out += &if count > 64 { format!("{{{first}*{count}}}") } else { first.to_string().repeat(count) };
            rest = after;
        }
        out
    };
    match sent {
        Value::String(own) => json!(one(own)),
        Value::Array(all) => all.iter().map(shortened).collect(),
        _ => sent.clone(),
    }
}

/// The newest version of an input.
pub fn newest(input: &Path) -> Result<PathBuf> {
    let versions = std::fs::read_dir(input).with_context(|| format!("reading {}", input.display()))?;
    let versions = versions.filter_map(|own| Some(own.ok()?.path())).filter(|own| own.is_dir());
    versions.max().with_context(|| format!("no version of {}", input.display()))
}

/// A script.
#[derive(Clone, Debug, Deserialize)]
pub struct Script {
    pub cookies: Vec<String>,
}

/// Chromium, Firefox or WebKit, with all hosts behind it.
pub struct Page {
    name: &'static str,
    directory: PathBuf,
    node: PathBuf,
    /// The packages from which WebKit's build has its TLS.
    tls: PathBuf,
    browser: Option<(Browser, Hosts)>,
    /// How many scripts this browser has had.
    number: usize,
}

impl Page {
    /// The browser of this input, with the Node that is beside it among the inputs.
    pub fn of(input: &Path) -> Result<Page> {
        let name = input.parent().and_then(Path::file_name).and_then(|own| own.to_str());
        let name = ["chromium", "firefox", "webkit"].into_iter().find(|own| Some(*own) == name);
        let all = input.ancestors().nth(2).context("the inputs")?;
        Ok(Page {
            name: name.context("a browser")?,
            directory: input.into(),
            node: newest(&all.join("node"))?,
            tls: newest(&all.join("ubuntu-tls"))?,
            browser: None,
            number: 0,
        })
    }
}

/// A browser with its hosts.
fn start(
    name: &str,
    directory: &Path,
    node: &Path,
    tls: &Path,
    others: Vec<String>,
) -> Result<(Browser, Hosts)> {
    let keys = node.join("test/fixtures/keys");
    let [certificate, key] = ["agent2-cert.pem", "agent2-key.pem"].map(|name| keys.join(name));
    let hosts = Hosts::start(&program(node)?, &certificate, &key)?;
    let site = Site::new(PAGE).with(|request: &Request| match request.path.as_str() {
        "/back" => Response::new("text/html; charset=utf-8", BACK),
        _ => Response::status(404),
    });
    let names =
        (0..SCRIPTS).flat_map(|n| HOSTS.iter().map(move |host| format!("{host}{n}.example"))).chain(others);
    let mut browser = Browser::new(Kind::named(name)?, directory, site, LIMITS);
    if name == "webkit" {
        browser = with_tls(browser, tls)?;
    }
    Ok((browser.through(hosts.port, &certificate, names)?, hosts))
}

impl Asks for Page {
    fn name(&self) -> &str {
        self.name
    }

    fn version(&mut self) -> Result<String> {
        self.directory.file_name().and_then(|own| own.to_str()).map(str::to_string).context("a version")
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        if request.get("cookies").is_none() {
            return Ok(None);
        }
        let script: Script =
            serde_json::from_value(request.clone()).with_context(|| format!("reading {request}"))?;
        // A host that is the same in every script has what another one has left there.
        let words = script.cookies.iter().flat_map(|step| step.split([' ', '(', ')']));
        let hosts = words.filter_map(|word| word.split_once("://")?.1.split('/').next().map(str::to_string));
        let others: Vec<String> = hosts.filter(|host| !host.ends_with(".example")).collect();
        if !others.is_empty() || self.number + 1 >= SCRIPTS {
            (self.browser, self.number) = (None, 0);
        }
        self.number += 1;
        let number = self.number;
        let steps: Vec<String> = script
            .cookies
            .iter()
            .map(|step| {
                repeated(step)
                    .replace("ite.example", &format!("ite{number}.example"))
                    .replace("SITE.example", &format!("SITE{number}.example"))
                    .replace("other.example", &format!("other{number}.example"))
            })
            .collect();
        let (browser, server) = match &mut self.browser {
            Some(own) => own,
            none => none.insert(start(self.name, &self.directory, &self.node, &self.tls, others)?),
        };
        let first = server.first(&steps)?;
        match browser.ask::<Value>(&json!({ "first": first }))? {
            Outcome::Answer(sent) => Ok(Some(json!({ "sent": shortened(&sent) }))),
            Outcome::OutOfTime => {
                self.browser = None;
                Ok(Some(json!({ "error": "no answer" })))
            }
            other => bail!("{} gives no answer to {request}: {other:?}", self.name),
        }
    }
}
