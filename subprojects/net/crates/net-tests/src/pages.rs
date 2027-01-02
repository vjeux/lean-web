//! What a pinned browser makes of a server of TLS that does what no stack does by itself (`openssl::Strange`), beside the client here with the profile of that browser (`Net.Profile`).
//!
//! The browser has a page, which asks the server for something with `fetch`. The server is the program here behind a port of this machine, with a certificate that Node has made and that the browser
//! is told to take. It says what the browser answers, and the page says whether it got what stands behind all that the server did.
//!
//! With `PAGES_SHOWS=1` in the environment the server says on standard error what came from the browser and what it answered, for whoever looks at a `--case`.

use std::io::{Read as _, Write as _};
use std::net::{Ipv4Addr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use browsers::{Browser, Kind, Site};
use conformance::{Limits, Outcome, once};
use serde_json::{Value, json};

use crate::compare::{self, Comparison, Options};
use crate::openssl::{self, Made, Strange, Suite, choices_of};
use crate::profiles;
use crate::random::Random;
use crate::sides::{Side, show_hex, unhex};

const PAGE: &str = include_str!("page.js");

/// A browser takes longer than another program to start, and more memory.
const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 8_192 };
/// How long the server waits for a browser that says nothing.
const PATIENCE: Duration = Duration::from_secs(10);
const PAUSE: Duration = Duration::from_millis(2);

/// The answer to the page's request: its first line, and what stands behind the lines of its head that come one by one.
const FIRST: &str = "HTTP/1.1 200 OK\r\n";
const REST: &str = "Access-Control-Allow-Origin: *\r\nContent-Length: 4\r\nConnection: close\r\n\r\nmore";
const CONTENT: &str = "more";

/// The suites for a server with a key for RSA that the browsers have, by their numbers and names, and the last ones of these, which WebKit's library doesn't offer.
const SUITES: [(u16, &str); 12] = [
    (0x1301, "TLS_AES_128_GCM_SHA256"),
    (0x1302, "TLS_AES_256_GCM_SHA384"),
    (0x1303, "TLS_CHACHA20_POLY1305_SHA256"),
    (0xc02f, "ECDHE-RSA-AES128-GCM-SHA256"),
    (0xc030, "ECDHE-RSA-AES256-GCM-SHA384"),
    (0xcca8, "ECDHE-RSA-CHACHA20-POLY1305"),
    (0xc013, "ECDHE-RSA-AES128-SHA"),
    (0xc014, "ECDHE-RSA-AES256-SHA"),
    (0x009c, "AES128-GCM-SHA256"),
    (0x009d, "AES256-GCM-SHA384"),
    (0x002f, "AES128-SHA"),
    (0x0035, "AES256-SHA"),
];
const NOT_OF_WEBKIT: usize = 4;

/// Codes of alerts: those that the texts have (RFC 5246, 7.2; RFC 6066, 9; RFC 7301, 3.2; RFC 9846, 6), and some that nobody knows.
const CODES: [u8; 40] = [
    0, 10, 20, 21, 22, 30, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 60, 70, 71, 80, 86, 90, 100, 109,
    110, 111, 112, 113, 114, 115, 116, 117, 120, 1, 99, 128, 200, 255,
];

/// A browser, and the server that it asks.
pub struct Pages {
    kind: Kind,
    name: String,
    browser: Browser,
    listener: TcpListener,
    /// The server and the client here, and Node, which makes the keys and the certificate.
    server: Side,
    client: Side,
    node: Side,
}

/// What both make of a case.
pub struct Ran {
    version: u16,
    ours: Made,
    theirs: Made,
    /// Why our server ended the connection, which it has no reason to.
    failed: Option<Value>,
}

/// One file of an archive of `ar`, by how its name begins: each has a header of 60 bytes, with the name first and how long it is in the 49th to the 58th, and begins at an even place.
fn member<'a>(archive: &'a [u8], name: &str) -> Result<&'a [u8]> {
    let mut rest = archive.strip_prefix(b"!<arch>\n").context("no archive of `ar`")?;
    while let Some((header, files)) = rest.split_at_checked(60) {
        let size: usize = std::str::from_utf8(&header[48..58])?.trim().parse()?;
        let file = files.get(..size).context("an archive is cut")?;
        if header.starts_with(name.as_bytes()) {
            return Ok(file);
        }
        rest = files.get(size.next_multiple_of(2)..).unwrap_or_default();
    }
    bail!("an archive has no `{name}`")
}

/// The packages with the TLS that WebKit's build for Linux takes from its system, each with a file of it: the module of GIO through which WebKit asks for TLS, and the libraries behind that, by the names by which they are looked for. The
/// other modules of the first package are for proxies, and need more of a desktop.
const OF_THE_SYSTEM: [(&str, &str); 9] = [
    ("glib-networking.deb", "gio/modules/libgiognutls.so"),
    ("libgmp10.deb", "libgmp.so.10"),
    ("libgnutls30t64.deb", "libgnutls.so.30"),
    ("libhogweed6t64.deb", "libhogweed.so.6"),
    ("libidn2-0.deb", "libidn2.so.0"),
    ("libnettle8t64.deb", "libnettle.so.8"),
    ("libp11-kit0.deb", "libp11-kit.so.0"),
    ("libtasn1-6.deb", "libtasn1.so.6"),
    ("libunistring5.deb", "libunistring.so.5"),
];

/// One file of a package of Ubuntu, in a directory of its own.
fn of_the_system(packages: &Path, (package, file): (&str, &str)) -> Result<PathBuf> {
    let package = packages.join(package);
    let package = package.canonicalize().with_context(|| format!("no {}", package.display()))?;
    let name = file.rsplit('/').next().unwrap_or(file);
    let library = once(&format!("ubuntu-{name}"), name, &(&package, file), |own| {
        let archive = std::fs::read(&package)?;
        let data = own.join("data.tar.zst");
        std::fs::write(&data, member(&archive, "data.tar.zst")?)?;
        let status = Command::new("tar").arg("-xf").arg(&data).arg("-C").arg(own).status()?;
        ensure!(status.success(), "unpacking {}", package.display());
        // What the name of a library says is a link to a file with more of its version.
        Ok(own.join("usr/lib/x86_64-linux-gnu").join(file).canonicalize()?)
    })?;
    Ok(library.parent().context("a library is in a directory")?.to_path_buf())
}

/// WebKit's build with the TLS of these packages.
pub fn with_tls(browser: Browser, packages: &Path) -> Result<Browser> {
    let browser = browser.with_modules(of_the_system(packages, OF_THE_SYSTEM[0])?);
    OF_THE_SYSTEM[1..]
        .iter()
        .try_fold(browser, |browser, library| Ok(browser.with_libraries(of_the_system(packages, *library)?)))
}

/// The answer in as many pieces as a case asks for, and the last one behind them.
fn pieces(count: usize) -> Vec<String> {
    let lines = (1..count.max(1)).map(|i| format!("X-Line: {i}\r\n"));
    let mut all: Vec<String> = [FIRST.to_string()].into_iter().chain(lines).collect();
    match count {
        0 => all[0] += REST,
        _ => all.push(REST.to_string()),
    }
    all
}

/// Whether a ClientHello begins here in the clear: the type of its record, a version, a length, and its own type (RFC 5246, 6.2.1 and 7.4).
fn is_hello(bytes: &[u8]) -> bool {
    matches!(bytes, [22, 3, _, _, _, 1, ..])
}

/// What our server hears on a connection, until the browser ends it or says nothing more.
fn talk(mut stream: &TcpStream, server: &mut Side, strange: &Strange, keys: &Value) -> Result<Vec<Value>> {
    stream.set_nonblocking(false)?;
    stream.set_nodelay(true)?;
    stream.set_read_timeout(Some(PATIENCE))?;
    let mut ask = |mut request: Value| -> Result<Value> {
        request["over"] = json!("served");
        request["now"] = json!(1_000);
        server.ask(&request)
    };
    ask(strange.suite.server(keys, &["http/1.1"], &choices_of(strange)))?;
    ask(json!({ "ask": "welcome", "address": "7f000001" }))?;
    let (mut seen, mut request) = (Vec::new(), Vec::new());
    let (mut buffer, mut has_begun, mut is_done) = (vec![0; 1 << 16], false, false);
    while let Ok(size @ 1..) = stream.read(&mut buffer) {
        let mut said = ask(json!({ "ask": "receive", "bytes": show_hex(&buffer[..size]) }))?;
        said["isAgain"] = json!(has_begun && is_hello(&buffer[..size]));
        let mut out = said["out"].as_str().unwrap_or("").to_string();
        if !has_begun && !out.is_empty() {
            out = strange.first()? + &out;
            has_begun = true;
        }
        request.extend(unhex(said["data"].as_str().unwrap_or(""))?);
        if !is_done && request.ends_with(b"\r\n\r\n") {
            out += &strange.last(&pieces(strange.pieces()), &mut ask)?;
            is_done = true;
        }
        if std::env::var_os("PAGES_SHOWS").is_some() {
            eprintln!("came {}\nsaid {}\nsent {out}", show_hex(&buffer[..size]), said["events"]);
        }
        seen.push(said);
        // A browser that is gone reads nothing more, and what it has said is there.
        if stream.write_all(&unhex(&out)?).is_err() {
            continue;
        }
        if is_done {
            let _ = stream.shutdown(std::net::Shutdown::Write);
        }
    }
    Ok(seen)
}

/// The connections of the browser, one after the other, until the page has its answer. What our server has heard on the first one on which the browser says anything.
fn serve(
    listener: &TcpListener,
    server: &mut Side,
    strange: &Strange,
    keys: &Value,
    is_over: &AtomicBool,
) -> Result<Vec<Value>> {
    listener.set_nonblocking(true)?;
    let mut first = Vec::new();
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                let seen = talk(&stream, server, strange, keys)?;
                if first.is_empty() {
                    first = seen;
                }
            }
            Err(why) if why.kind() == std::io::ErrorKind::WouldBlock => {
                if is_over.load(Ordering::Relaxed) {
                    return Ok(first);
                }
                std::thread::sleep(PAUSE);
            }
            Err(why) => return Err(why).context("waiting for a browser"),
        }
    }
}

impl Pages {
    /// What the browser makes of a strange server, and why our server ended the connection, if it did.
    fn ask(&mut self, strange: &Strange) -> Result<(Made, Option<Value>)> {
        let keys = strange.suite.served(&mut self.node)?["keys"].clone();
        let address = format!("https://localhost:{}/", self.listener.local_addr()?.port());
        let is_over = AtomicBool::new(false);
        let (listener, server, browser) = (&self.listener, &mut self.server, &mut self.browser);
        let (page, seen) = std::thread::scope(|scope| {
            let served = scope.spawn(|| serve(listener, server, strange, &keys, &is_over));
            let page = browser.ask::<Option<String>>(&address);
            is_over.store(true, Ordering::Relaxed);
            (page, served.join())
        });
        let seen = seen.map_err(|_| anyhow::anyhow!("the thread of the server ended"))??;
        let has_data = match page? {
            Outcome::Answer(text) => text.as_deref() == Some(CONTENT),
            Outcome::OutOfTime => bail!("{} gives no answer in time", self.name),
            Outcome::OutOfMemory(megabytes) => bail!("{} has {megabytes} MiB", self.name),
            Outcome::Broken(why) => bail!("{}: {why}", self.name),
        };
        ensure!(!seen.is_empty(), "{} asked our server for nothing", self.name);
        let failed = seen.iter().flat_map(|said| openssl::events(said, "failed"));
        let failed = failed.into_iter().find(|event| event["isOurs"] == true);
        let made = Made::of(has_data, strange.asks(), &seen);
        // No server here begins another handshake in the middle of one.
        Ok((made, failed.filter(|_| made != Made::Again)))
    }

    fn has(&self, suite: &Suite) -> bool {
        let of_it = SUITES.len() - if self.kind == Kind::Webkit { NOT_OF_WEBKIT } else { 0 };
        SUITES[..of_it].iter().any(|(number, _)| *number == suite.number)
    }
}

impl Comparison for Pages {
    type Case = Strange;
    type Ran = Ran;
    /// A browser is several programs, and here are three more.
    const PROCESSORS: usize = 6;

    fn new(options: &Options) -> Result<Pages> {
        let kind = Kind::named(&options.name)?;
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).context("listening on 127.0.0.1")?;
        let mut node = openssl::node(&options.node)?;
        let suite = Suite { number: SUITES[3].0, name: SUITES[3].1.to_string() };
        let keys = suite.served(&mut node)?;
        let certificate = unhex(keys["keys"][0]["certificate"].as_str().context("a key has a certificate")?)?;
        let mut browser = Browser::new(kind, options.input(&options.name)?, Site::new(PAGE), LIMITS)
            .trusting(&certificate, &[listener.local_addr()?.port()]);
        if kind == Kind::Webkit {
            browser = with_tls(browser, options.input("ubuntu-tls")?)?;
        }
        let (server, client) = (Side::ours(&options.runner), Side::ours(&options.runner));
        Ok(Pages { kind, name: options.name.clone(), browser, listener, server, client, node })
    }

    fn versions(&mut self) -> Result<String> {
        Ok(format!("{}, which asks a server here", self.name))
    }

    fn random(random: &mut Random) -> Strange {
        let (number, name) = random.pick(&SUITES);
        let alert = |random: &mut Random| {
            let level = if random.percent(85) { 1 } else { random.pick(&[2, 2, 0, 3, 255]) };
            let code = if random.percent(80) { random.pick(&CODES) } else { random.bytes(1)[0] };
            vec![level, code]
        };
        let record = |random: &mut Random| {
            let mut own = alert(random);
            match random.below(20) {
                0 => own.extend(alert(random)),
                1 => own.truncate(1),
                2 => own.extend(random.bytes(1)),
                _ => {}
            }
            show_hex(&own)
        };
        let count = |random: &mut Random| random.pick(&[0, 1, 1, 2, 3, 4, 5, 6]);
        let before = if random.percent(40) { count(random) } else { 0 };
        let behind = count(random) + usize::from(before == 0);
        let between =
            |random: &mut Random| if random.percent(15) { Strange::DATA.to_string() } else { record(random) };
        Strange {
            suite: Suite { number, name: name.to_string() },
            is_mac_first: random.percent(30),
            before: (0..before).map(|_| record(random)).collect(),
            behind: (0..behind).map(|_| between(random)).collect(),
        }
    }

    fn smaller(case: &Strange) -> Vec<Strange> {
        case.smaller()
    }

    fn run(&mut self, case: &Strange) -> Result<Option<Ran>> {
        if !self.has(&case.suite) {
            return Ok(None);
        }
        let Pages { client, node, name, .. } = self;
        let ours = case.made(&mut |request: &Value| client.ask::<Value>(request), node, name, false)?;
        let (theirs, failed) = self.ask(case)?;
        Ok(Some(Ran { version: case.version(), ours, theirs, failed }))
    }
}

/// WebKit's library sends another ClientHello at `no_renegotiation`, which an older server says to that (RFC 5246, 7.2.2), also where it has not had its first answer yet. Nothing here does that.
const AGAIN: &str = "rfc5246/no-renegotiation-before-a-handshake";

impl compare::Ran for Ran {
    fn known(&self) -> Option<&'static str> {
        (self.theirs == Made::Again && self.ours != Made::Again).then_some(AGAIN)
    }
    fn wrong(&self) -> Option<String> {
        if let Some(why) = &self.failed {
            return Some(format!("our server ended the connection: {why}"));
        }
        (self.ours != self.theirs).then(|| "the browser does something else than its profile".to_string())
    }

    fn ended(&self) -> String {
        format!("{}: {}", openssl::name_of(u64::from(self.version)), self.theirs.shown())
    }

    fn shown(&self) -> String {
        format!("  with its profile {}\n  in the browser   {}", self.ours.shown(), self.theirs.shown())
    }
}

/// The comparison. Before it, the browser is held to what the cases of `tests/profiles/` say of it.
pub fn run(options: &Options) -> Result<bool> {
    if options.cases.is_empty() {
        let mut pages = Pages::new(options)?;
        let mut held = 0;
        for (id, strange, gives) in profiles::of_browser(&options.name)? {
            let (made, failed) = pages.ask(&strange).with_context(|| id.clone())?;
            ensure!(failed.is_none(), "{id}: our server ended the connection: {failed:?}");
            ensure!(
                gives == [made.shown()],
                "{id}: {} gives `{}`, and not {gives:?}",
                options.name,
                made.shown()
            );
            held += 1;
        }
        ensure!(held > 0, "no case in tests/profiles is about {}", options.name);
        println!("{held} cases of tests/profiles say what {} does, and it does so", options.name);
    }
    compare::run::<Pages>(options)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compare::Ran as _;

    /// spec 004 FR6, spec 069 FR19: a browser that does something else than its profile says is a difference, and so is a connection that our own server ends.
    #[test]
    fn what_a_browser_does_otherwise_is_refused() {
        let ran = |ours, theirs| Ran { version: 0x0303, ours, theirs, failed: None };
        assert!(ran(Made::GoesOn, Made::GoesOn).wrong().is_none());
        assert!(ran(Made::Says(10), Made::Says(10)).wrong().is_none());
        for (ours, theirs) in [
            (Made::GoesOn, Made::Ends),
            (Made::Ends, Made::GoesOn),
            (Made::Says(10), Made::Says(50)),
            (Made::Ends, Made::Says(0)),
        ] {
            assert!(ran(ours, theirs).wrong().is_some(), "{ours:?} {theirs:?}");
        }
        assert!(Ran { failed: Some(json!({})), ..ran(Made::Ends, Made::Ends) }.wrong().is_some());
        assert_eq!(ran(Made::GoesOn, Made::Again).known(), Some(AGAIN));
        assert!(
            ran(Made::Again, Made::GoesOn).known().is_none()
                && ran(Made::GoesOn, Made::Ends).known().is_none()
        );
    }

    /// spec 069 FR19: the answer to a page comes in as many pieces as a case asks for, and is the same whole with each number of them.
    #[test]
    fn answers_in_pieces() {
        assert_eq!(pieces(0), [format!("{FIRST}{REST}")]);
        assert_eq!(pieces(1), [FIRST, REST]);
        assert_eq!(pieces(3), [FIRST, "X-Line: 1\r\n", "X-Line: 2\r\n", REST]);
        assert!(REST.ends_with(&format!("\r\n\r\n{CONTENT}")));
        assert!(REST.contains(&format!("Content-Length: {}\r\n", CONTENT.len())));
    }

    /// spec 069 FR19: a package of Ubuntu is an archive of `ar`, whose files begin at even places.
    #[test]
    fn packages_are_archives() {
        let file = |name: &str, content: &str| {
            let fill = if content.len() % 2 == 1 { "\n" } else { "" };
            format!(
                "{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n{content}{fill}",
                0,
                0,
                0,
                100_644,
                content.len()
            )
        };
        let archive = ["!<arch>\n", &file("debian-binary", "2.0"), &file("data.tar.zst", "abc")].concat();
        assert_eq!(member(archive.as_bytes(), "data.tar.zst").unwrap(), b"abc");
        assert_eq!(member(archive.as_bytes(), "debian-binary").unwrap(), b"2.0");
        assert!(member(archive.as_bytes(), "control").is_err());
        assert!(
            member(b"PK", "data").is_err() && member(&archive.as_bytes()[..70], "debian-binary").is_err()
        );
    }
}
