//! The model of the suite's server beside that server (spec 004 FR2): what both answer to the address of every file of a checkout and of every document that is made for one.

use std::collections::BTreeMap;
use std::io::{Read as _, Write as _};
use std::net::TcpStream;
use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use processors::in_parallel;

use crate::server::{Answer, Server, walk};

/// What one of the two gives: the status, the headers by their names in small letters and in order, and the body.
#[derive(Debug, PartialEq, Eq)]
struct Given {
    status: u16,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
}

/// What a server says of itself and of the connection, and not of what is asked for.
const OF_THE_CONNECTION: [&str; 5] = ["server", "date", "connection", "content-length", "transfer-encoding"];

/// The suite's `{{uuid()}}` is another one each time. Here all of them are one.
fn without_uuids(bytes: &[u8]) -> Vec<u8> {
    let is_one = |bytes: &[u8]| {
        bytes.iter().enumerate().all(|(i, byte)| match i {
            8 | 13 | 18 | 23 => *byte == b'-',
            14 => *byte == b'4',
            _ => byte.is_ascii_hexdigit(),
        })
    };
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        match bytes.get(at..at + 36).is_some_and(is_one) {
            true => {
                found.extend(b"uuid");
                at += 36;
            }
            false => {
                found.push(bytes[at]);
                at += 1;
            }
        }
    }
    found
}

/// Each byte as the character with its number, as `Headers` has them.
fn isomorphic(bytes: &[u8]) -> String {
    bytes.iter().copied().map(char::from).collect()
}

fn sorted(headers: impl Iterator<Item = (String, String)>) -> Vec<(String, String)> {
    let bytes =
        |value: &str| -> Vec<u8> { value.trim().chars().map(|c| u8::try_from(c).unwrap_or(b'?')).collect() };
    let small =
        headers.map(|(name, value)| (name.to_ascii_lowercase(), isomorphic(&without_uuids(&bytes(&value)))));
    let mut all: Vec<(String, String)> =
        small.filter(|(name, _)| !OF_THE_CONNECTION.contains(&name.as_str())).collect();
    all.sort();
    all
}

/// The parts of what came over a connection that the server has closed.
fn read(bytes: &[u8]) -> Result<Given> {
    let end = bytes.windows(4).position(|four| four == b"\r\n\r\n").context("the headers have no end")?;
    let head = isomorphic(&bytes[..end]);
    let mut lines = head.split("\r\n");
    let status = lines.next().and_then(|line| line.split(' ').nth(1)).context("no status")?;
    let pairs = lines.map(|line| line.split_once(':').with_context(|| format!("no header: {line}")));
    let pairs: Vec<(String, String)> = pairs
        .map(|pair| pair.map(|(name, value)| (name.to_string(), value.to_string())))
        .collect::<Result<_>>()?;
    Ok(Given {
        status: status.parse()?,
        headers: sorted(pairs.into_iter()),
        body: without_uuids(&bytes[end + 4..]),
    })
}

/// What the server that runs at `at` gives for an address of the suite's first host.
fn of_the_server(at: &str, host: &str, path: &str) -> Result<Given> {
    let mut stream = TcpStream::connect(at).with_context(|| format!("no server at {at}"))?;
    stream.set_read_timeout(Some(Duration::from_secs(60)))?;
    write!(stream, "GET {path} HTTP/1.1\r\nHost: {host}\r\nAccept: */*\r\nConnection: close\r\n\r\n")?;
    let mut bytes = Vec::new();
    stream.read_to_end(&mut bytes)?;
    read(&bytes)
}

fn of_the_model(server: &Server, host: &str, path: &str) -> Result<Result<Given, String>> {
    Ok(match server.answer("GET", &format!("http://{host}{path}"), &mut 0) {
        Answer::Stops(why) => Err(why),
        Answer::NetworkError => bail!("{path}: the model has nobody at {host}"),
        Answer::Response(response) => {
            let headers =
                sorted(response.headers.all().map(|(name, value)| (name.to_string(), value.to_string())));
            let body = response.bytes().map_err(|why| anyhow::anyhow!("{path}: {why:?}"))?;
            Ok(Given { status: response.status, headers, body: without_uuids(&body) })
        }
    })
}

/// The addresses to ask for: each file, and the documents that may be made for a script, whether its first lines name them or not.
fn addresses(files: &[String]) -> Vec<String> {
    const MADE: [(&str, &[&str]); 4] = [
        (".any.js", &[".any.html", ".any.worker.html", ".any.worker.js", ".any.sharedworker.html"]),
        (".window.js", &[".window.html"]),
        (".worker.js", &[".worker.html"]),
        (".extension.js", &[".extension.html"]),
    ];
    let of = |path: &String| {
        let address: String = path
            .bytes()
            .map(|byte| match byte {
                b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'.' | b'-' | b'_' | b'~' => {
                    char::from(byte).to_string()
                }
                _ => format!("%{byte:02X}"),
            })
            .collect();
        let made = MADE.iter().filter_map(|(ending, all)| Some((address.strip_suffix(ending)?, all)));
        let made: Vec<String> =
            made.flat_map(|(stem, all)| all.iter().map(move |ending| format!("/{stem}{ending}"))).collect();
        [format!("/{address}")].into_iter().chain(made)
    };
    files.iter().flat_map(of).collect()
}

/// What is different, in a few words.
fn difference(model: &Given, real: &Given) -> Option<String> {
    if model.status != real.status {
        return Some(format!("{} here, {} there", model.status, real.status));
    }
    if model.headers != real.headers {
        let only = |one: &Given, other: &Given| -> Vec<String> {
            let own = one.headers.iter().filter(|header| !other.headers.contains(header));
            own.map(|(name, value)| format!("{name}: {value}")).collect()
        };
        return Some(format!("{:?} here, {:?} there", only(model, real), only(real, model)));
    }
    if model.body == real.body {
        return None;
    }
    let at = model.body.iter().zip(&real.body).take_while(|(a, b)| a == b).count();
    let shown = |body: &[u8]| {
        let part = &body[at.saturating_sub(20)..body.len().min(at + 40)];
        String::from_utf8_lossy(part).into_owned()
    };
    Some(format!("from byte {at} on {:?} here, {:?} there", shown(&model.body), shown(&real.body)))
}

/// Ask both for everything below `within` in a checkout of the suite, whose server runs at `at`. How many answers are different.
pub fn compare(at: &str, root: &Path, within: &str) -> Result<usize> {
    let server = Server { roots: vec![root.to_path_buf()], own: Vec::new() };
    let host = format!("web-platform.test:{}", at.rsplit_once(':').context("no port")?.1);
    let mut files = walk(root).with_context(|| format!("reading {}", root.display()))?;
    files.retain(|path| conformance::is_in(path, within) || within.is_empty());
    ensure!(!files.is_empty(), "{}: nothing in {within}", root.display());
    let all = addresses(&files);
    let answers = in_parallel(&all, |path| -> Result<Result<Option<String>, String>> {
        let model = match of_the_model(&server, &host, path)? {
            Ok(given) => given,
            Err(why) => return Ok(Err(why)),
        };
        let real = of_the_server(at, &host, path).with_context(|| format!("asking for {path}"))?;
        Ok(Ok(difference(&model, &real)))
    });
    let (mut different, mut stops): (Vec<String>, BTreeMap<String, usize>) = Default::default();
    for (path, answer) in all.iter().zip(answers) {
        match answer? {
            Ok(None) => {}
            Ok(Some(how)) => different.push(format!("{path}: {how}")),
            // One that is called by its program is one of a kind.
            Err(why) => *stops.entry(why.split(" /").next().unwrap_or(&why).to_string()).or_default() += 1,
        }
    }
    different.iter().for_each(|line| println!("{line}"));
    stops.iter().for_each(|(why, count)| println!("not asked, {count}: {why}"));
    let stops: usize = stops.values().sum();
    println!(
        "{} addresses: {} the same, {} different, {stops} not asked",
        all.len(),
        all.len() - different.len() - stops,
        different.len()
    );
    Ok(different.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR2: what comes over a connection has its parts, and what a server says of itself is no difference.
    #[test]
    fn answers_of_a_server_are_read() {
        let real = read(b"HTTP/1.1 200 OK\r\nServer: a\r\nB: 2 \r\nContent-Type: text/html\r\nDate: now\r\n\r\n<p>\r\n\r\n").unwrap();
        let headers =
            [("b".to_string(), "2".to_string()), ("content-type".into(), "text/html".into())].to_vec();
        assert_eq!(real, Given { status: 200, headers: headers.clone(), body: b"<p>\r\n\r\n".to_vec() });
        assert!(read(b"HTTP/1.1 200 OK\r\n").is_err());
        let uuid = "9dba35a2-d464-4dee-bdc4-8d3757ca8bc2";
        let with_one =
            read(format!("HTTP/1.1 200 OK\r\nA: {uuid}é\r\n\r\n{uuid}-{uuid}").as_bytes()).unwrap();
        assert_eq!(with_one.headers, [("a".to_string(), "uuid\u{c3}\u{a9}".to_string())]);
        assert_eq!(with_one.body, b"uuid-uuid");
        let with = |status, body: &[u8]| Given { status, headers: headers.clone(), body: body.to_vec() };
        assert_eq!(difference(&real, &with(200, b"<p>\r\n\r\n")), None);
        assert_eq!(difference(&real, &with(404, b"")).unwrap(), "200 here, 404 there");
        assert_eq!(
            difference(&with(200, b"abc"), &with(200, b"abd")).unwrap(),
            "from byte 2 on \"abc\" here, \"abd\" there"
        );
        let other = Given { headers: Vec::new(), ..with(200, b"") };
        assert_eq!(
            difference(&real, &other).unwrap(),
            "[\"b: 2\", \"content-type: text/html\"] here, [] there"
        );
    }

    /// spec 004 FR2: each file is asked for by its address, and a script also by the documents that the server makes for it.
    #[test]
    fn files_have_the_addresses_to_ask_for() {
        let files = ["a/b c.html".to_string(), "a/é.any.js".to_string(), "x.window.js".to_string()];
        let expected = [
            "/a/b%20c.html",
            "/a/%C3%A9.any.js",
            "/a/%C3%A9.any.html",
            "/a/%C3%A9.any.worker.html",
            "/a/%C3%A9.any.worker.js",
            "/a/%C3%A9.any.sharedworker.html",
            "/x.window.js",
            "/x.window.html",
        ];
        assert_eq!(addresses(&files), expected);
    }
}
