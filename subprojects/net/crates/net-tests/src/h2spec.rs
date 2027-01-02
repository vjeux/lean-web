//! h2spec, a program of others that speaks HTTP/2 wrongly on purpose and looks at what comes back: 147 tests of a server and 57 of a client. It runs as it is, built from its source, and a bridge here
//! carries the bytes between its socket and the end in Lean.
//!
//! - `server/<text>/<section>/<number>-<name>`: h2spec is the client, and each of its connections has a server here, which answers every request with a few words.
//! - `client/<section>/<number>-<name>`: h2spec is the server, and a client here asks it for a page.
//!
//! h2spec says whether a test has passed, and that is the result. It goes by RFC 7540, which RFC 9113 has replaced.
//!
//! The server answers a request that is wrong with the error of its stream alone, as Node's does (`answersFaults`). One that says 400 before that closes the stream with it: “a server MAY send an HTTP response prior to
//! closing or resetting the stream” (RFC 9113, 8.1.1), and h2spec waits for the error all the same.

use std::collections::{BTreeMap, VecDeque};
use std::io::{BufRead as _, BufReader, ErrorKind, Read as _, Write as _};
use std::net::{Ipv4Addr, Shutdown, SocketAddrV4, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::mpsc::{Receiver, TryRecvError, channel};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Inputs, Over, Status, Suite, Verdict};
use serde_json::{Value, json};

use crate::sides::{show_hex, unhex};
use crate::structured::slug;

/// The program that tests servers, and the one that tests clients.
const OF_SERVERS: &str = "h2spec";
const OF_CLIENTS: &str = "h2specd";

/// The modules that it is built with stand in these directories of the input, each below its address and with its version: `module-sys/golang.org/x/sys@v0.0.0-…`.
const MODULE: &str = "module-";

/// A test that takes longer than this has hung.
const MOST: Duration = Duration::from_secs(60);
const PAUSE: Duration = Duration::from_millis(1);

/// What the server here answers.
const WORDS: &str = "a few words";

/// Where the program that tests clients listens: for who wants to see the results, and from there on for each test.
const REPORTS: u16 = 20_000;
const TESTS: u16 = 20_001;

/// The modules beside the source, each with its address and its directory.
fn modules(source: &Path) -> Result<Vec<(String, PathBuf)>> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(source).with_context(|| format!("reading {}", source.display()))? {
        let mut at = entry?.path();
        if !at.file_name().and_then(|name| name.to_str()).is_some_and(|name| name.starts_with(MODULE)) {
            continue;
        }
        let mut address = Vec::new();
        loop {
            let mut inside = std::fs::read_dir(&at)?.collect::<std::io::Result<Vec<_>>>()?;
            let one = inside.pop().filter(|_| inside.is_empty());
            let one = one.with_context(|| format!("{} has one module", at.display()))?;
            at = one.path();
            let name = one.file_name().into_string().ok().context("an address is UTF-8")?;
            match name.split_once('@') {
                Some((name, _)) => break address.push(name.to_string()),
                None => address.push(name),
            }
        }
        found.push((address.join("/"), at));
    }
    found.sort();
    Ok(found)
}

/// Build one of the two programs as Go does it without `go.mod`: every package is below the address of its module. Nothing of this machine goes into it, and nothing of the network.
fn compiled(source: &Path, go: &Path, program: &str) -> Result<PathBuf> {
    const ADDRESS: &str = "github.com/summerwind/h2spec";
    conformance::once(program, program, &(source, go, program), |own| {
        let source = source.canonicalize().with_context(|| format!("finding {}", source.display()))?;
        let mut all = modules(&source)?;
        all.push((ADDRESS.to_string(), source));
        for (address, directory) in all {
            let to = own.join("src").join(&address);
            std::fs::create_dir_all(to.parent().context("an address has a host")?)?;
            std::os::unix::fs::symlink(directory, &to).with_context(|| format!("naming {address}"))?;
        }
        let compiler = go.canonicalize()?.join("release/go/bin/go");
        let made = own.join(program);
        let mut command = Command::new(&compiler);
        command.env_clear().current_dir(own).env("GOPATH", own).env("GOCACHE", own.join("cache"));
        command.envs([("GO111MODULE", "off"), ("CGO_ENABLED", "0"), ("GOTOOLCHAIN", "local")]);
        command.args(["build", "-trimpath", "-o"]).arg(&made).arg(format!("{ADDRESS}/cmd/{program}"));
        let done = command.output().with_context(|| format!("starting {}", compiler.display()))?;
        ensure!(done.status.success(), "{command:?}: {}", String::from_utf8_lossy(&done.stderr));
        Ok(made)
    })
}

/// A line of what h2spec prints, without its colors, and of one that was written again only what stands there at the end.
fn plain(line: &str) -> String {
    let mut out = String::new();
    let mut rest = line.rsplit('\r').next().unwrap_or(line);
    while let Some((before, after)) = rest.split_once('\u{1b}') {
        out.push_str(before);
        rest = after.split_once('m').map_or("", |(_, after)| after);
    }
    (out + rest).trim().to_string()
}

/// `6.9.1. The Flow-Control Window`: the number of a section.
fn section(line: &str) -> Option<&str> {
    let number = line.split_once(' ')?.0.strip_suffix('.')?;
    let is_number = |part: &str| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit());
    number.split('.').all(is_number).then_some(number)
}

/// `1: Sends a PING frame`, and where it has run with a mark before it: the mark, the number and the name of a test.
fn test(line: &str) -> Option<(Option<char>, usize, &str)> {
    let mark = line.chars().next().filter(|mark| ['✔', '×'].contains(mark));
    let (number, name) = line.trim_start_matches(['✔', '×', ' ']).split_once(": ")?;
    Some((mark, number.parse().ok()?, name))
}

/// A test of h2spec: its section, its number there, and its name.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Test {
    section: String,
    number: usize,
    name: String,
}

impl Test {
    fn id(&self) -> String {
        format!("{}/{}-{}", self.section, self.number, slug(&self.name))
    }
}

/// The tests of a server, from the list that h2spec prints when it is to run none: a text begins with a line that is no section and no test, and there are three of them.
fn of_servers(said: &[String]) -> Result<Vec<(&'static str, Test)>> {
    const TEXTS: [(&str, &str); 3] = [
        ("Generic tests for HTTP/2 server", "generic"),
        ("Hypertext Transfer Protocol Version 2 (HTTP/2)", "http2"),
        ("HPACK: Header Compression for HTTP/2", "hpack"),
    ];
    let (mut text, mut of, mut found) = ("", "", Vec::new());
    for line in said.iter().filter(|line| !line.is_empty()) {
        if let Some(name) = section(line) {
            of = name;
        } else if let Some((None, number, name)) = test(line) {
            let own = Test { section: of.to_string(), number, name: name.to_string() };
            found.push((text, own));
        } else {
            let known = TEXTS.iter().find(|(title, _)| title == line);
            text = known.with_context(|| format!("h2spec has no tests of `{line}`"))?.1;
        }
    }
    Ok(found)
}

/// The tests of a client, from the page on which h2spec shows them, in the order of their ports.
fn of_clients(page: &str) -> Vec<Test> {
    let (mut of, mut number, mut found) = (String::new(), 0, Vec::new());
    for part in page.split("<div>").skip(1) {
        let text = part.split("</div>").next().unwrap_or(part);
        if let Some((_, name)) = text.split_once("</a>") {
            number += 1;
            found.push(Test { section: of.clone(), number, name: name.to_string() });
        } else if let Some(name) = section(text) {
            (of, number) = (name.to_string(), 0);
        }
    }
    found
}

/// What h2spec says of a test that has run. None when it has not said it, or not all of it.
fn verdict(said: &[String]) -> Option<Verdict> {
    let at = said.iter().position(|line| test(line).is_some())?;
    let behind = || said[at + 1..].iter().take_while(|line| !line.is_empty());
    match test(&said[at])? {
        (Some('✔'), ..) => Some(Verdict::pass()),
        (None, ..) => Some(Verdict { status: Status::Skip, why: "h2spec does not run it".to_string() }),
        _ => {
            if let Some(why) = behind().find_map(|line| line.strip_prefix("Error: ")) {
                return Some(Verdict::fail(format!("h2spec ends with: {why}")));
            }
            let is_wanted = |line: &&String| !line.starts_with("-> ") && !line.starts_with("Actual: ");
            let wanted: Vec<&str> =
                behind().filter(is_wanted).map(|line| line.trim_start_matches("Expected: ")).collect();
            let came = behind().find_map(|line| line.strip_prefix("Actual: "))?;
            Some(Verdict::fail(format!(
                "waits for {}, and the last thing that came is {came}",
                wanted.join(" or ")
            )))
        }
    }
}

/// A program of h2spec that is running, and the lines that it has said so far.
struct Running {
    child: Child,
    lines: Receiver<String>,
    said: Vec<String>,
    has_ended: bool,
    begun: Instant,
}

impl Running {
    /// It ends when it is dropped, and when nobody is there any more who would drop it.
    fn start(program: &Path, arguments: &[String]) -> Result<Running> {
        let mut command = Command::new("setpriv");
        command.args(["--pdeathsig", "KILL", "--"]).arg(program).args(arguments);
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null());
        let mut child = command.spawn().with_context(|| format!("starting {}", program.display()))?;
        let output = BufReader::new(child.stdout.take().context("its output was asked for")?);
        let (sender, lines) = channel();
        std::thread::spawn(move || {
            for line in output.split(b'\n').map_while(Result::ok) {
                if sender.send(plain(&String::from_utf8_lossy(&line))).is_err() {
                    break;
                }
            }
        });
        Ok(Running { child, lines, said: Vec::new(), has_ended: false, begun: Instant::now() })
    }

    /// All that it has said until now. One that says nothing for too long is an error.
    fn look(&mut self) -> Result<&[String]> {
        loop {
            match self.lines.try_recv() {
                Ok(line) => self.said.push(line),
                Err(why) => {
                    self.has_ended |= why == TryRecvError::Disconnected;
                    break;
                }
            }
        }
        ensure!(self.begun.elapsed() < MOST, "h2spec has hung behind {:?}", self.said);
        Ok(&self.said)
    }

    /// The whole of it, once it has ended.
    fn whole(mut self) -> Result<Vec<String>> {
        while !self.has_ended {
            self.look()?;
            std::thread::sleep(PAUSE);
        }
        Ok(std::mem::take(&mut self.said))
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// An address of this machine that no other test has: each program that tests clients listens at 58 ports, and many of them run at once.
fn address() -> Ipv4Addr {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let part = |own: u32| u8::try_from(1 + own % 254).unwrap_or(1);
    let process = std::process::id();
    Ipv4Addr::new(127, part(process / 254), part(process), part(NEXT.fetch_add(1, Ordering::Relaxed)))
}

/// The program that tests clients, at an address of its own.
fn listening(program: &Path) -> Result<(Running, Ipv4Addr)> {
    let at = address();
    let arguments = ["-h", &at.to_string(), "-p", &REPORTS.to_string(), "-f", &TESTS.to_string(), "--strict"];
    Ok((Running::start(program, &arguments.map(String::from))?, at))
}

/// A connection to a port at which a program is going to listen.
fn connected(running: &mut Running, at: SocketAddrV4) -> Result<TcpStream> {
    loop {
        match TcpStream::connect(at) {
            Ok(stream) => return Ok(stream),
            Err(why) if why.kind() == ErrorKind::ConnectionRefused => {
                running.look()?;
                ensure!(!running.has_ended, "h2spec has ended: {:?}", running.said);
                std::thread::sleep(PAUSE);
            }
            Err(why) => return Err(why).with_context(|| format!("connecting to {at}")),
        }
    }
}

type Ask<'a> = &'a mut dyn FnMut(&Value) -> Result<Value, Over>;

/// An end in Lean on a socket. What comes goes in, what it says goes out, and with each event is done what its application would do.
struct End {
    stream: TcpStream,
    is_server: bool,
    /// The requests that are not whole yet, and whether the answer has a content.
    asked: BTreeMap<u64, bool>,
    /// What the answer on a stream still has to say.
    answers: BTreeMap<u64, &'static str>,
    /// Whether the end has closed the connection, or nobody is there any more.
    is_over: bool,
}

impl End {
    fn begin(stream: TcpStream, is_server: bool, ask: Ask<'_>) -> Result<End, Over> {
        stream.set_nonblocking(true).context("a socket that does not wait")?;
        stream.set_nodelay(true).context("a socket without delay")?;
        let mut own =
            End { stream, is_server, asked: BTreeMap::new(), answers: BTreeMap::new(), is_over: false };
        let mut begun = json!({ "ask": "http2", "isServer": is_server });
        if is_server {
            begun["serving"] = json!({ "answersFaults": false });
        }
        let begun = ask(&begun)?;
        own.done(begun, ask)?;
        if !is_server {
            let uri = "http://127.0.0.1/";
            let asked =
                json!({ "ask": "request", "method": "GET", "uri": uri, "fields": [], "hasContent": false });
            let said = ask(&asked)?;
            own.done(said, ask)?;
        }
        Ok(own)
    }

    /// Send what the end has said, and do what follows from it, until nothing does.
    fn done(&mut self, said: Value, ask: Ask<'_>) -> Result<(), Over> {
        let mut all = VecDeque::from([said]);
        while let Some(said) = all.pop_front() {
            self.send(&unhex(said["out"].as_str().unwrap_or(""))?)?;
            if said["isClosed"] == true {
                self.end();
                return Ok(());
            }
            for event in said["events"].as_array().into_iter().flatten() {
                for asked in self.follows(event) {
                    all.push_back(ask(&asked)?);
                }
            }
            // Only the last answer says how much room there is.
            if all.is_empty()
                && let Some(asked) = self.piece(&said)
            {
                all.push_back(ask(&asked)?);
            }
        }
        Ok(())
    }

    /// What an application does with an event: a server answers a whole request, and whoever reads a content gives its room back.
    fn follows(&mut self, event: &Value) -> Vec<Value> {
        let id = event["stream"].as_u64();
        let room = |size: u64| -> Vec<Value> {
            let own = id.map(|id| json!({ "ask": "room", "stream": id, "size": size }));
            if size == 0 {
                Vec::new()
            } else {
                [json!({ "ask": "room", "size": size })].into_iter().chain(own).collect()
            }
        };
        match (event["is"].as_str().unwrap_or(""), id) {
            ("data", _) => room(event["bytes"].as_str().unwrap_or("").len() as u64 / 2),
            ("unread", _) => room(event["size"].as_u64().unwrap_or(0)),
            ("request", Some(id)) => {
                self.asked.insert(id, event["request"]["method"] != "HEAD");
                Vec::new()
            }
            ("done", Some(id)) if self.is_server => {
                let has_content = self.asked.remove(&id) == Some(true);
                if has_content {
                    self.answers.insert(id, WORDS);
                }
                let fields = json!([["content-length", WORDS.len().to_string()]]);
                let status = json!({ "ask": "respond", "stream": id, "status": 200, "fields": fields, "isEnd": !has_content });
                vec![status]
            }
            ("reset", Some(id)) => {
                self.answers.remove(&id);
                Vec::new()
            }
            _ => Vec::new(),
        }
    }

    /// The next piece of an answer for which a stream has room.
    fn piece(&mut self, said: &Value) -> Option<Value> {
        said["streams"].as_array()?.iter().find_map(|own| {
            let (id, room) = (own[0].as_u64()?, usize::try_from(own[2].as_u64()?).ok()?);
            let (now, later) =
                self.answers.get(&id)?.split_at_checked(room).unwrap_or((self.answers[&id], ""));
            if room == 0 {
                return None;
            }
            match later.is_empty() {
                true => self.answers.remove(&id),
                false => self.answers.insert(id, later),
            };
            Some(json!({ "ask": "data", "stream": id, "content": now, "isEnd": later.is_empty() }))
        })
    }

    fn send(&mut self, bytes: &[u8]) -> Result<()> {
        let mut rest = bytes;
        while !rest.is_empty() && !self.is_over {
            match self.stream.write(rest) {
                Ok(size) if size > 0 => rest = &rest[size..],
                Err(why) if [ErrorKind::WouldBlock, ErrorKind::Interrupted].contains(&why.kind()) => {
                    std::thread::sleep(PAUSE);
                }
                // Nobody is there any more.
                _ => self.is_over = true,
            }
        }
        Ok(())
    }

    /// Close our side. What still comes is read and thrown away, for a socket that is closed with unread bytes takes back what it has said.
    fn end(&mut self) {
        let _ = self.stream.shutdown(Shutdown::Write);
        self.is_over = true;
    }

    /// Take what has come. Whether anything has.
    fn take(&mut self, ask: Ask<'_>) -> Result<bool, Over> {
        let mut buffer = vec![0; 1 << 16];
        match self.stream.read(&mut buffer) {
            Ok(size) if size > 0 => {
                if !self.is_over {
                    let said = ask(&json!({ "ask": "receive", "bytes": show_hex(&buffer[..size]) }))?;
                    self.done(said, ask)?;
                }
                Ok(true)
            }
            Err(why) if [ErrorKind::WouldBlock, ErrorKind::Interrupted].contains(&why.kind()) => Ok(false),
            _ => {
                self.is_over = true;
                Ok(false)
            }
        }
    }
}

struct Programs {
    of_servers: PathBuf,
    of_clients: PathBuf,
}

#[derive(Default)]
pub struct H2spec(OnceLock<Programs>);

impl H2spec {
    /// h2spec as a client of our server. Some tests ask on a second connection how long an answer is, and say nothing on their own one before. The program has one connection at a time, so each begins with the first bytes that come.
    fn with_server(&self, test: &str, ask: Ask<'_>) -> Result<Verdict, Over> {
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).context("listening at 127.0.0.1")?;
        listener.set_nonblocking(true).context("a socket that does not wait")?;
        let port = listener.local_addr().context("a listener has a port")?.port().to_string();
        let program = &self.0.get().context("the programs are there")?.of_servers;
        let mut running =
            Running::start(program, &[test, "--strict", "-h", "127.0.0.1", "-p", &port].map(String::from))?;
        let (mut quiet, mut end): (Vec<TcpStream>, Option<End>) = (Vec::new(), None);
        while !running.has_ended {
            if let Ok((stream, _)) = listener.accept() {
                stream.set_nonblocking(true).context("a socket that does not wait")?;
                quiet.push(stream);
            }
            if let Some(at) = quiet.iter().position(
                |own| !matches!(own.peek(&mut [0]), Err(why) if why.kind() == ErrorKind::WouldBlock),
            ) {
                end = Some(End::begin(quiet.swap_remove(at), true, ask)?);
            }
            let has_come = end.as_mut().map(|own| own.take(ask)).transpose()? == Some(true);
            running.look()?;
            if !has_come {
                std::thread::sleep(PAUSE);
            }
        }
        let said = running.whole()?;
        Ok(verdict(&said).with_context(|| format!("h2spec says nothing of {test}: {said:?}"))?)
    }

    /// h2spec as a server for our client, at the port of a test.
    fn with_client(&self, port: u16, ask: Ask<'_>) -> Result<Verdict, Over> {
        let (mut running, at) = listening(&self.0.get().context("the programs are there")?.of_clients)?;
        let mut end = End::begin(connected(&mut running, SocketAddrV4::new(at, port))?, false, ask)?;
        loop {
            let has_come = end.take(ask)?;
            if let Some(own) = verdict(running.look()?) {
                return Ok(own);
            }
            if !has_come {
                std::thread::sleep(PAUSE);
            }
        }
    }
}

/// The page on which the program that tests clients shows its tests.
fn page(program: &Path) -> Result<String> {
    let (mut running, at) = listening(program)?;
    let mut stream = connected(&mut running, SocketAddrV4::new(at, REPORTS))?;
    stream.write_all(format!("GET /report HTTP/1.0\r\nHost: {at}\r\n\r\n").as_bytes())?;
    let mut page = String::new();
    stream.read_to_string(&mut page).context("reading the page of h2spec")?;
    Ok(page)
}

impl Suite for H2spec {
    fn name(&self) -> &str {
        "h2spec"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let (source, go) = (inputs.directory("h2spec")?, inputs.directory("go")?);
        let made = |program: &str| compiled(source, go, program);
        let programs = Programs { of_servers: made(OF_SERVERS)?, of_clients: made(OF_CLIENTS)? };
        let list = Running::start(&programs.of_servers, &["--dryrun", "--strict"].map(String::from))?;
        let mut cases = Vec::new();
        for (text, own) in of_servers(&list.whole()?)? {
            let request = json!({ "server": format!("{text}/{}/{}", own.section, own.number) });
            cases.push(Case { id: format!("server/{text}/{}", own.id()), request, expected: Value::Null });
        }
        for (own, port) in of_clients(&page(&programs.of_clients)?).iter().zip(TESTS..) {
            let request = json!({ "client": port });
            cases.push(Case { id: format!("client/{}", own.id()), request, expected: Value::Null });
        }
        let _ = self.0.set(programs);
        Ok(cases)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let mut ask = |request: &Value| program.ask(request);
        match (case.request["server"].as_str(), case.request["client"].as_u64()) {
            (Some(test), _) => self.with_server(test, &mut ask),
            (_, Some(port)) => self.with_client(u16::try_from(port).context("a port")?, &mut ask),
            _ => Err(anyhow::anyhow!("no test of h2spec: {}", case.id).into()),
        }
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(said: &str) -> Vec<String> {
        said.lines().map(plain).collect()
    }

    /// spec 069 FR8, FR21, spec 004 FR6: what h2spec prints is read as it is meant: its colors and the lines that it writes again are gone, a test has its section and its number, and it has passed, failed with its reason, or not run.
    #[test]
    fn words_of_h2spec() {
        let list = "Generic tests for HTTP/2 server\n  1. Starting HTTP/2\n    1: Sends a client connection preface\n\nHypertext Transfer Protocol Version 2 (HTTP/2)\n  6.9.1. The Flow-Control Window\n    2: Sends 2^31-1: twice\n";
        let found = of_servers(&lines(list)).unwrap();
        let of = |(text, own): &(&str, Test)| format!("{text}/{}", own.id());
        let ids = ["generic/1/1-Sends-a-client-connection-preface", "http2/6.9.1/2-Sends-2-31-1-twice"];
        assert_eq!(found.iter().map(of).collect::<Vec<_>>(), ids);
        assert!(of_servers(&lines("Something else\n  1. A\n    1: B\n")).is_err());
        let page = "<div>0 tests</div><div>Generic tests</div><div>1. Starting</div><div><span></span><a href=\"x\">x</a>Sends a preface</div><br><div>4.1. Format</div><div><a href=\"y\">y</a>One</div><div><a href=\"z\">z</a>Two</div><br>";
        let ids: Vec<String> = of_clients(page).iter().map(Test::id).collect();
        assert_eq!(ids, ["1/1-Sends-a-preface", "4.1/1-One", "4.1/2-Two"]);
        let passed = "Text\n  6.7. PING\n\u{1b}[90m      1: Sends a PING frame\u{1b}[0m\r    \u{1b}[32m✔\u{1b}[0m \u{1b}[90m1:\u{1b}[0m \u{1b}[90mSends a PING frame\u{1b}[0m\n\nFinished in 0.0100 seconds\n";
        assert_eq!(verdict(&lines(passed)), Some(Verdict::pass()));
        let skipped = "Text\n  5.1.2. Streams\n      1: Sends many\r    \u{1b}[36m1: Sends many\u{1b}[0m\n\n";
        assert_eq!(verdict(&lines(skipped)).unwrap().status, Status::Skip);
        let failed = "Text\n  5.1. States\n      8: closed: Sends\r    \u{1b}[31m× 8: closed: Sends\u{1b}[0m\n      \u{1b}[31m-> The endpoint MUST\u{1b}[0m\n         Expected: GOAWAY Frame (Error Code: STREAM_CLOSED)\n                   Connection closed\n           Actual: Timeout\n\nFailures: \n\n    × 8: closed: Sends\n";
        let why = "waits for GOAWAY Frame (Error Code: STREAM_CLOSED) or Connection closed, and the last thing that came is Timeout";
        assert_eq!(verdict(&lines(failed)), Some(Verdict::fail(why)));
        let broken = "× 1: Sends\nError: EOF\n\n";
        assert_eq!(verdict(&lines(broken)), Some(Verdict::fail("h2spec ends with: EOF")));
        // A failure of which not all has come yet, and a run without a test, say nothing.
        assert_eq!(verdict(&lines("× 1: Sends\n-> The endpoint MUST\nExpected: a")), None);
        assert_eq!(verdict(&lines("No matched tests found.\n")), None);
    }

    /// spec 069 FR8, FR21: the end here sends of an answer what there is room for, and the rest when there is more; it gives back the room of what it reads, and answers `HEAD` without a content.
    #[test]
    fn ends_of_h2spec() {
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let mut own =
            End { stream, is_server: true, asked: BTreeMap::new(), answers: BTreeMap::new(), is_over: false };
        let request =
            |id: u64, method: &str| json!({ "is": "request", "stream": id, "request": { "method": method } });
        let done = |id: u64| json!({ "is": "done", "stream": id });
        assert!(own.follows(&request(1, "GET")).is_empty() && own.follows(&request(3, "HEAD")).is_empty());
        let [get, head] = [1, 3].map(|id| own.follows(&done(id)).remove(0));
        assert_eq!((&get["isEnd"], &head["isEnd"]), (&json!(false), &json!(true)));
        let room = |own: &mut End, id: u64, size: u64| {
            own.piece(&json!({ "streams": [[3, "closed", 0], [id, "open", size]] }))
        };
        assert_eq!(room(&mut own, 1, 0), None);
        assert_eq!(
            room(&mut own, 1, 2),
            Some(json!({ "ask": "data", "stream": 1, "content": "a ", "isEnd": false }))
        );
        assert_eq!(
            room(&mut own, 1, 99),
            Some(json!({ "ask": "data", "stream": 1, "content": "few words", "isEnd": true }))
        );
        assert_eq!(room(&mut own, 1, 99), None);
        let data = own.follows(&json!({ "is": "data", "stream": 5, "bytes": "616263" }));
        assert_eq!(
            data,
            [json!({ "ask": "room", "size": 3 }), json!({ "ask": "room", "stream": 5, "size": 3 })]
        );
        assert_eq!(
            own.follows(&json!({ "is": "unread", "stream": null, "size": 7 })),
            [json!({ "ask": "room", "size": 7 })]
        );
    }
}
