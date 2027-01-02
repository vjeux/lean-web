//! A browser that is told by its own protocol what to do, for what no page can ask: what its viewer of PDF shows, and what comes of a click. Chromium has the
//! DevTools protocol for that and Firefox WebDriver BiDi, both of them lines of JSON over a WebSocket on this machine.

use std::io::{BufReader, Read, Write};
use std::net::{Ipv4Addr, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

use crate::group::Group;
use crate::start::{Kind, With};
use crate::{Profile, Response, Server};

/// What every byte that goes out is changed by. It hides nothing here, and nobody else listens.
const MASK: [u8; 4] = [1, 2, 3, 4];

/// A WebSocket as whoever opens it has one (RFC 6455).
struct Socket<S> {
    stream: BufReader<S>,
    /// The number of the last question.
    last: u64,
}

impl Socket<TcpStream> {
    /// What listens at a port of this machine, once it does and answers a first question: a browser can say its port before it answers anything there.
    fn open(
        port: u16,
        path: &str,
        (method, parameters): (&str, Value),
        until: Instant,
    ) -> Result<Socket<TcpStream>> {
        loop {
            let tried = Socket::tried(port, path, until).and_then(|mut socket| {
                socket.ask(method, parameters.clone(), None)?;
                Ok(socket)
            });
            if tried.is_ok() || Instant::now() > until {
                return tried.with_context(|| format!("a WebSocket at port {port}"));
            }
            std::thread::sleep(Duration::from_millis(50));
        }
    }

    fn tried(port: u16, path: &str, until: Instant) -> Result<Socket<TcpStream>> {
        let mut stream = TcpStream::connect((Ipv4Addr::LOCALHOST, port))?;
        let left = until.saturating_duration_since(Instant::now()).max(Duration::from_millis(1));
        stream.set_read_timeout(Some(left))?;
        write!(
            stream,
            "GET {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n\
             Sec-WebSocket-Key: AAAAAAAAAAAAAAAAAAAAAA==\r\nSec-WebSocket-Version: 13\r\n\r\n"
        )?;
        let mut stream = BufReader::new(stream);
        let mut head = Vec::new();
        while !head.ends_with(b"\r\n\r\n") {
            let mut one = [0];
            stream.read_exact(&mut one)?;
            head.push(one[0]);
        }
        let head = String::from_utf8_lossy(&head);

        ensure!(
            head.starts_with("HTTP/1.1 101 "),
            "no WebSocket: {}",
            head.lines().next().unwrap_or_default()
        );
        Ok(Socket { stream, last: 0 })
    }
}

impl<S: Read + Write> Socket<S> {
    /// One frame with a text (RFC 6455 §5.2). What goes out has a mask, and Firefox closes a socket whose mask is 0.
    fn send(&mut self, text: &str) -> Result<()> {
        let mut frame = vec![0x81];
        match text.len() {
            size @ 0..126 => frame.push(0x80 | size as u8),
            size @ 126..0x1_0000 => {
                frame.push(0x80 | 126);
                frame.extend((size as u16).to_be_bytes());
            }
            size => {
                frame.push(0x80 | 127);
                frame.extend((size as u64).to_be_bytes());
            }
        }
        frame.extend(MASK);
        frame.extend(text.bytes().zip(MASK.into_iter().cycle()).map(|(byte, mask)| byte ^ mask));
        Ok(self.stream.get_mut().write_all(&frame)?)
    }

    /// The next message, which can come in several frames.
    fn message(&mut self) -> Result<String> {
        let mut all = Vec::new();
        loop {
            let mut head = [0; 2];
            self.stream.read_exact(&mut head)?;
            let size = match head[1] & 127 {
                126 => {
                    let mut own = [0; 2];
                    self.stream.read_exact(&mut own)?;
                    u64::from(u16::from_be_bytes(own))
                }
                127 => {
                    let mut own = [0; 8];
                    self.stream.read_exact(&mut own)?;
                    u64::from_be_bytes(own)
                }
                size => u64::from(size),
            };
            let mut body = vec![0; usize::try_from(size)?];
            self.stream.read_exact(&mut body)?;
            match head[0] & 15 {
                // A text or what follows one; a ping and a pong are about nothing.
                0 | 1 => all.extend(body),
                9 | 10 => continue,
                _ => bail!("the browser closed its WebSocket"),
            }
            if head[0] & 0x80 != 0 {
                return Ok(String::from_utf8(all)?);
            }
        }
    }

    /// Ask for something by its name, and wait for the answer to that; what the browser tells by itself is passed over.
    fn ask(&mut self, method: &str, parameters: Value, session: Option<&str>) -> Result<Value> {
        self.last += 1;
        let mut question = json!({ "id": self.last, "method": method, "params": parameters });
        if let Some(session) = session {
            question["sessionId"] = json!(session);
        }

        self.send(&question.to_string())?;
        loop {
            let mut answer: Value = serde_json::from_str(&self.message()?)?;
            if answer["id"] != json!(self.last) {
                continue;
            }
            if let Some(why) = answer.get("error") {
                bail!("{method}: {why} {}", answer["message"].as_str().unwrap_or_default());
            }
            return Ok(answer["result"].take());
        }
    }
}

/// A browser with one page, which is told what to do. It is the whole browser, with its viewer of PDF.
pub struct Remote {
    kind: Kind,
    socket: Socket<TcpStream>,
    /// The page: a session of Chromium's protocol, or a context of Firefox's.
    page: String,
    // The browser ends before its profile goes.
    _group: Group,
    _profile: Profile,
}

/// How long a browser can take to start, and how long for one answer.
const TIME: Duration = Duration::from_secs(60);

impl Remote {
    /// The browser in this directory of an input.
    pub fn start(kind: Kind, directory: &Path) -> Result<Remote> {
        let profile = Profile::new()?;
        let with = With { is_whole: true, ..With::default() };
        let mut command = kind.command(directory, &profile.0, "about:blank", &with)?;
        let file = match kind {
            Kind::Chromium => "DevToolsActivePort",
            Kind::Firefox => {
                command.arg("--remote-debugging-port=0");
                "WebDriverBiDiServer.json"
            }
            Kind::Webkit => bail!("WebKit's build for Linux has no such protocol"),
        };
        let group = Group::start(&mut command, &profile.0)?;
        let until = Instant::now() + TIME;
        let (port, path) = address(kind, &profile.0.join(file), until)?;
        let first = match kind {
            Kind::Chromium => ("Browser.getVersion", json!({})),
            _ => ("session.new", json!({ "capabilities": {} })),
        };
        let mut socket = Socket::open(port, &path, first, until)?;
        let page = match kind {
            Kind::Chromium => {
                let target = socket.ask("Target.createTarget", json!({ "url": "about:blank" }), None)?;
                let of = json!({ "targetId": target["targetId"], "flatten": true });
                text(&socket.ask("Target.attachToTarget", of, None)?, "sessionId")?
            }
            _ => {
                let tree = socket.ask("browsingContext.getTree", json!({}), None)?;
                text(&tree["contexts"][0], "context")?
            }
        };
        // From here on each answer has its own time.
        socket.stream.get_ref().set_read_timeout(Some(TIME))?;
        Ok(Remote { kind, socket, page, _group: group, _profile: profile })
    }

    fn ask(&mut self, method: &str, parameters: Value) -> Result<Value> {
        let session = (self.kind == Kind::Chromium).then_some(self.page.as_str());
        self.socket.ask(method, parameters, session)
    }

    /// Make the page this many dots wide and high, and go to an address.
    pub fn open(&mut self, address: &str, [width, height]: [usize; 2]) -> Result<()> {
        match self.kind {
            Kind::Chromium => {
                let size =
                    json!({ "width": width, "height": height, "deviceScaleFactor": 1, "mobile": false });
                self.ask("Emulation.setDeviceMetricsOverride", size)?;
                let went = self.ask("Page.navigate", json!({ "url": address }))?;
                ensure!(went.get("errorText").is_none(), "{address}: {}", went["errorText"]);
            }
            _ => {
                let context = json!(self.page);
                let size = json!({ "context": context, "viewport": { "width": width, "height": height } });
                self.ask("browsingContext.setViewport", size)?;
                let to = json!({ "context": context, "url": address, "wait": "complete" });
                self.ask("browsingContext.navigate", to)?;
            }
        }
        Ok(())
    }

    /// What an expression of JavaScript gives in the page: a string, for which it waits where it is a promise.
    pub fn evaluate(&mut self, expression: &str) -> Result<String> {
        let answer = match self.kind {
            Kind::Chromium => {
                let of = json!({ "expression": expression, "awaitPromise": true, "returnByValue": true });
                self.ask("Runtime.evaluate", of)?
            }
            _ => {
                let of = json!({ "expression": expression, "awaitPromise": true, "target": { "context": self.page } });
                self.ask("script.evaluate", of)?
            }
        };
        if let Some(why) = answer.get("exceptionDetails") {
            bail!(
                "the page threw {}",
                why.get("exception").and_then(|own| own.get("description")).unwrap_or(&why["text"])
            );
        }
        text(&answer["result"], "value")
    }

    /// The same in the page of Chromium's viewer of PDF, which is an extension's and has the document at this address in a frame of its own. It is there some time after the document is
    /// opened, and that of the one before is still there then.
    pub fn evaluate_in_viewer(&mut self, address: &str, expression: &str) -> Result<String> {
        ensure!(self.kind == Kind::Chromium, "only Chromium has its viewer in a page of its own");
        let until = Instant::now() + TIME;
        loop {
            let all = self.socket.ask("Target.getTargets", json!({}), None)?;
            let all = all["targetInfos"].as_array().map(Vec::as_slice).unwrap_or_default();
            let of_document = all
                .iter()
                .find(|own| own["type"] == "iframe" && own["url"] == address)
                .map(|own| &own["parentId"]);
            if let Some(own) = of_document.and_then(|id| all.iter().find(|own| own["targetId"] == *id)) {
                let of = json!({ "targetId": own["targetId"], "flatten": true });
                let session = text(&self.socket.ask("Target.attachToTarget", of, None)?, "sessionId")?;
                let page = std::mem::replace(&mut self.page, session);
                let said = self.evaluate(expression);
                self.page = page;
                return said;
            }
            ensure!(Instant::now() < until, "Chromium's viewer doesn't come");
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    /// What the page looks like now: a PNG file in base64.
    pub fn picture(&mut self) -> Result<String> {
        let answer = match self.kind {
            Kind::Chromium => self.ask("Page.captureScreenshot", json!({ "format": "png" }))?,
            _ => {
                let context = json!({ "context": self.page });
                self.ask("browsingContext.captureScreenshot", context)?
            }
        };
        text(&answer, "data")
    }
}

/// Where a browser listens, as it writes it into its profile once it does.
fn address(kind: Kind, file: &PathBuf, until: Instant) -> Result<(u16, String)> {
    loop {
        let said = std::fs::read_to_string(file).unwrap_or_default();
        let found = match kind {
            // The port, and below it the path.
            Kind::Chromium => {
                said.split_once('\n').map(|(port, path)| (port.parse().ok(), path.trim().to_string()))
            }
            _ => serde_json::from_str::<Value>(&said).ok().map(|own| {
                (own["ws_port"].as_u64().and_then(|port| u16::try_from(port).ok()), "/session".to_string())
            }),
        };
        if let Some((Some(port), path)) = found {
            return Ok((port, path));
        }
        ensure!(Instant::now() < until, "the browser says no port in {}", file.display());
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn text(answer: &Value, name: &str) -> Result<String> {
    Ok(answer[name].as_str().with_context(|| format!("no `{name}` in {answer}"))?.to_string())
}

/// Files that a browser on this machine can open, each by its path.
pub struct Files(Server);

impl Files {
    /// What is at a path, `/`, `/1.pdf`, by this function; what it has nothing for isn't there.
    pub fn start(of: impl Fn(&str) -> Option<(String, Vec<u8>)> + Send + Sync + 'static) -> Result<Files> {
        let answers = move |request: &crate::Request| match of(&request.path) {
            Some((kind, bytes)) => Response::new(&kind, bytes),
            None => Response::status(404),
        };
        Ok(Files(Server::start(std::sync::Arc::new(answers))?))
    }

    /// `http://127.0.0.1:<port>`.
    pub fn address(&self) -> String {
        self.0.address()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A stream whose other end reads back what is written: a frame of a browser, which has no mask.
    struct Echo(Vec<u8>, usize);

    impl Read for Echo {
        fn read(&mut self, into: &mut [u8]) -> std::io::Result<usize> {
            let size = into.len().min(self.0.len() - self.1);
            into[..size].copy_from_slice(&self.0[self.1..self.1 + size]);
            self.1 += size;
            Ok(size)
        }
    }

    impl Write for Echo {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            // A whole frame comes at once: its mask goes, and so does the bit that says that there is one.
            let more = match bytes[1] & 127 {
                126 => 4,
                127 => 10,
                _ => 2,
            };
            assert_eq!(bytes[more..more + 4], MASK);
            self.0.extend([bytes[0], bytes[1] & 127]);
            self.0.extend(&bytes[2..more]);
            self.0.extend(
                bytes[more + 4..].iter().zip(MASK.into_iter().cycle()).map(|(byte, mask)| byte ^ mask),
            );
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    fn socket(bytes: Vec<u8>) -> Socket<Echo> {
        Socket { stream: BufReader::new(Echo(bytes, 0)), last: 0 }
    }

    /// spec 004 FR6: a message has its length in one, two or eight bytes (RFC 6455 §5.2), on either side of where that changes.
    #[test]
    fn messages_have_any_length() {
        for size in [0, 1, 125, 126, 127, 0xFFFF, 0x1_0000, 200_000] {
            let mut own = socket(Vec::new());
            own.send(&"a".repeat(size)).unwrap();
            let head = [2, 4, 10][usize::from(size > 125) + usize::from(size > 0xFFFF)];
            assert_eq!(own.stream.get_ref().0.len(), head + size);
            assert_eq!(own.message().unwrap().len(), size);
        }
    }

    /// spec 004 FR6: a message can come in parts, with a ping between them (RFC 6455 §5.4, and §5.5), and a socket that is closed gives none.
    #[test]
    fn messages_come_in_parts() {
        let parts = [&[0x01, 2][..], b"{\"", &[0x89, 1], b"?", &[0x80, 1], b"}"].concat();
        assert_eq!(socket(parts).message().unwrap(), "{\"}");
        assert!(socket(vec![0x88, 0]).message().is_err());
    }

    /// spec 004 FR6: an answer is that to the question with its number, and what the browser tells by itself is none.
    #[test]
    fn answers_have_the_number_of_their_question() {
        let frames = |all: &[&str]| -> Vec<u8> {
            all.iter().flat_map(|own| [&[0x81, own.len() as u8][..], own.as_bytes()].concat()).collect()
        };
        let all = frames(&[
            r#"{"method":"told"}"#,
            r#"{"id":1,"result":{"a":"b"}}"#,
            r#"{"id":2,"error":"no","message":"why"}"#,
        ]);
        let mut own = socket(all);
        // What was written comes behind what is there already, and nobody reads it.
        assert_eq!(text(&own.ask("x", json!({}), None).unwrap(), "a").unwrap(), "b");
        let why = own.ask("y", json!({}), Some("s")).unwrap_err().to_string();
        assert!(why.starts_with("y: \"no\" why"), "{why}");
        assert!(text(&json!({}), "a").is_err());
    }

    /// spec 004 FR6: a browser says where it listens in a file of its profile, and until it does there is no port.
    #[test]
    fn a_browser_says_where_it_listens() {
        let profile = Profile::new().unwrap();
        let file = profile.0.join("port");
        assert!(address(Kind::Chromium, &file, Instant::now()).is_err());
        std::fs::write(&file, "81\n/devtools/browser/1").unwrap();
        assert_eq!(
            address(Kind::Chromium, &file, Instant::now()).unwrap(),
            (81, "/devtools/browser/1".into())
        );
        std::fs::write(&file, r#"{"ws_host":"127.0.0.1","ws_port":82}"#).unwrap();
        assert_eq!(address(Kind::Firefox, &file, Instant::now()).unwrap(), (82, "/session".into()));
    }
}
