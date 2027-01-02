//! HTTP/3 (RFC 9114) with QPACK (RFC 9204) and its datagrams (RFC 9297): connections that somebody has written down step by step, for the client here and for a browser.
//!
//! An example is `{"http3": [<step>, …]}`: `< …` is what the server does and `> …` what the page does.
//!
//! - `> GET /a | x-a: b` asks for an address with a field, `> POST /a hello` sends this content, and `> abort 1` gives the first request up;
//! - `< 0 HEADERS 200 | a: b; DATA hello; FIN` is what the server says on a stream: here on that of the first request, with two frames, and its end. A stream is a number, or one of the server's own: `control`, `encoder`, `decoder`,
//!   `push 3`, `uni`, which has nothing but what stands there, and `bidi`; `uni2` is another one of that kind. The bytes that say what such a stream is for go in front by themselves, and a script that says nothing of `control` has one with empty `SETTINGS`;
//! - on a stream stand frames by their names, `HEADERS`, `DATA`, `PUSH_PROMISE 0 | :method: GET | …`, `SETTINGS 1=100 7=5`, `GOAWAY 0`, `CANCEL_PUSH 0`, `MAX_PUSH_ID 0`; any bytes as `0x0141…`; and `FIN`, `RESET <code>`, `STOP <code>`. In
//!   `HEADERS 200` the server allows every origin to read the answer. All strings of these are as they are, so that they say nothing of QPACK;
//! - `< 2/0 …` is a stream of the second connection that the client has made, and `< close 256` ends the connection;
//! - `wait 500` lets so many milliseconds go by.
//!
//! The answer has what the page sees of each request, `page`: `200 hello`, `200 fail` when it broke off, `200 waits` when its end has not come, and `none` without an answer: whether a browser asks again then, waits or tells its page that it failed is its own. `server` is what the client told the server: `close 0x105`
//! for the end of the connection with a code of HTTP/3, `0 reset 0x10c` for a stream that it gave up, and `0 stop 0x10c` for one of which it wants no more. What it tells at the end, when the page is gone, is not there.
//!
//! `show` has more: `settings`, the places of `SETTINGS` among the frames on the client's control stream; `streams`, the kinds of its one-way streams; `reserved`, whether its settings have one that is reserved for nothing; `connections`, how many it has made;
//! `content`, how many bytes each request brought; `end`, whether each has ended; `answers`, what its decoder of QPACK said, `section 0` and `cancelled 0`, but not when it said how many entries it has, for that is its own; and names of
//! fields, for these of each request, in the order in which they stand there.

pub mod ours;
mod qpack;
mod script;

use std::io::{BufRead as _, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use browsers::{Browser, Kind, Site};
use conformance::examples::Asks;
use conformance::{Limits, Outcome};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::cookies::{newest, program, shortened};
use crate::quic::library::compiled;
use qpack::Strings;
use script::{Seen, Step};

const SERVER: &str = include_str!("server.js");
const PAGE: &str = include_str!("page.js");
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(25), memory: 8_192 };

/// How many scripts a browser can have: it has to know before it starts where somebody speaks HTTP/3, and each script has a host and a port of its own.
const SCRIPTS: usize = 400;

/// What is asked for.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Script {
    pub http3: Vec<String>,
    #[serde(default)]
    pub show: Vec<String>,
}

/// The host of a script. An answer has `localhost` for it.
fn host(number: usize) -> String {
    format!("h{number}.localhost")
}

/// What the server says when it begins.
#[derive(Deserialize)]
struct Begun {
    control: u16,
    ports: Vec<u16>,
    key: String,
}

/// Node with the server, until it is dropped.
struct Server {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    begun: Begun,
}

impl Server {
    fn start(node: &Path, source: &Path) -> Result<Server> {
        let library = compiled(node, source)?;
        let keys = node.join("test/fixtures/keys");
        let named = |name: &str, own: PathBuf| format!("const {name} = {:?};\n", own.display().to_string());
        let script = [
            named("LIBRARY", library),
            named("CERTIFICATE", keys.join("agent2-cert.pem")),
            named("KEY", keys.join("agent2-key.pem")),
            format!("const COUNT = {SCRIPTS};\n"),
            SERVER.to_string(),
        ];
        let file = library_beside(&script.concat())?;
        let mut child = Command::new(program(node)?)
            .arg(&file)
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .with_context(|| format!("starting {}", node.display()))?;
        let input = child.stdin.take().context("its input")?;
        let mut output = BufReader::new(child.stdout.take().context("its output")?);
        let mut line = String::new();
        output.read_line(&mut line)?;
        let begun =
            serde_json::from_str(&line).with_context(|| format!("reading how the server began: {line}"))?;
        Ok(Server { child, input, output, begun })
    }

    fn begin(&mut self, steps: &[Step]) -> Result<()> {
        writeln!(self.input, "{}", script::told(steps))?;
        self.output.read_line(&mut String::new())?;
        Ok(())
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The server's script in a file, for it is too long for a command line.
fn library_beside(script: &str) -> Result<PathBuf> {
    conformance::once("http3", "server.js", &script, |own| {
        let file = own.join("made.js");
        std::fs::write(&file, script)?;
        Ok(file)
    })
}

/// What a browser did: what its page saw, and its connections.
#[derive(Debug, Deserialize)]
struct Came {
    page: Value,
    connections: Vec<Seen>,
}

/// Chromium or Firefox with its page.
pub struct Page {
    name: &'static str,
    directory: PathBuf,
    node: PathBuf,
    source: PathBuf,
    browser: Option<(Browser, Server)>,
    strings: Strings,
    /// How many scripts this browser has had.
    number: usize,
}

impl Page {
    pub fn of(input: &Path) -> Result<Page> {
        let name = input.parent().and_then(Path::file_name).and_then(|own| own.to_str());
        let name = ["chromium", "firefox", "webkit"].into_iter().find(|own| Some(*own) == name);
        let all = input.ancestors().nth(2).context("the inputs")?;
        let node = newest(&all.join("node"))?;
        let source = all.join("node-source").join(node.file_name().context("a version of Node")?);
        Ok(Page {
            name: name.context("a browser")?,
            directory: input.into(),
            node,
            source,
            browser: None,
            strings: Strings::new()?,
            number: 0,
        })
    }
}

impl Asks for Page {
    fn name(&self) -> &str {
        self.name
    }

    fn version(&mut self) -> Result<String> {
        self.directory.file_name().and_then(|own| own.to_str()).map(str::to_string).context("a version")
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        // WebKit's build for Linux has no HTTP/3.
        if request.get("http3").is_none() || self.name == "webkit" {
            return Ok(None);
        }
        let script: Script =
            serde_json::from_value(request.clone()).with_context(|| format!("reading {request}"))?;
        let steps = script::steps(&script.http3)?;
        for step in &steps {
            if let Step::Page(own) = step {
                script::is_known(own)?;
            }
        }
        if self.number >= SCRIPTS {
            (self.browser, self.number) = (None, 0);
        }
        let (browser, server) = match &mut self.browser {
            Some(own) => own,
            none => {
                let server = Server::start(&self.node, &self.source)?;
                let certificate = self.node.join("test/fixtures/keys/agent2-cert.pem");
                let browser = Browser::new(Kind::named(self.name)?, &self.directory, Site::new(PAGE), LIMITS);
                let hosts = server.begun.ports.iter().enumerate().map(|(n, port)| (host(n), *port)).collect();
                let browser = browser.over_http3(hosts, &certificate, &server.begun.key)?;
                none.insert((browser, server))
            }
        };
        server.begin(&steps)?;
        let origin = format!("https://{}:{}", host(self.number), server.begun.ports[self.number]);
        self.number += 1;
        match browser.ask::<Came>(&json!({ "control": server.begun.control, "origin": origin }))? {
            Outcome::Answer(own) => {
                let mut out =
                    json!({ "page": shortened(&own.page), "server": script::server(&own.connections) });
                let more =
                    script::shown(&own.connections, &script.show, &mut |block| self.strings.section(block))?;
                out.as_object_mut()
                    .context("an answer")?
                    .extend(more.as_object().cloned().unwrap_or_default());
                Ok(Some(out))
            }
            Outcome::OutOfTime => {
                self.browser = None;
                Ok(Some(json!({ "error": "no answer" })))
            }
            other => bail!("{} gives no answer to {request}: {other:?}", self.name),
        }
    }
}
