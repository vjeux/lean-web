//! What WPT's server does to a response before it goes out (`tools/wptserve/wptserve/pipes.py` at the pinned commit): it fills the templates of `.sub.` files, and it does what `?pipe=` asks for.

use std::collections::BTreeMap;
use std::path::PathBuf;

use crate::hosts;

/// Why there is no response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fails {
    /// The server answers with this status, and with this message in its body.
    Status(u16, String),
    /// It does something that this model has not.
    Stops(String),
}

/// The headers of a response, in the order in which their names were set first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Headers(Vec<(String, Vec<String>)>);

impl Headers {
    fn own(&mut self, name: &str) -> Option<&mut (String, Vec<String>)> {
        self.0.iter_mut().find(|(own, _)| own.eq_ignore_ascii_case(name))
    }

    pub fn set(&mut self, name: &str, value: &str) {
        let new = (name.to_string(), vec![value.to_string()]);
        match self.own(name) {
            Some(own) => *own = new,
            None => self.0.push(new),
        }
    }

    pub fn append(&mut self, name: &str, value: &str) {
        match self.own(name) {
            Some((_, values)) => values.push(value.to_string()),
            None => self.set(name, value),
        }
    }

    pub fn first(&self, name: &str) -> Option<&str> {
        let own = self.0.iter().find(|(own, _)| own.eq_ignore_ascii_case(name));
        own.and_then(|(_, values)| values.first()).map(String::as_str)
    }

    pub fn all(&self) -> impl Iterator<Item = (&str, &str)> {
        self.0
            .iter()
            .flat_map(|(name, values)| values.iter().map(move |value| (name.as_str(), value.as_str())))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    File(PathBuf),
    Bytes(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    pub status: u16,
    pub headers: Headers,
    pub body: Body,
}

impl Response {
    pub fn bytes(&self) -> Result<Vec<u8>, Fails> {
        match &self.body {
            Body::Bytes(bytes) => Ok(bytes.clone()),
            Body::File(path) => std::fs::read(path).map_err(|_| Fails::Status(404, "404".to_string())),
        }
    }
}

/// A request, by the parts of its address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub method: String,
    pub scheme: String,
    pub host: String,
    pub port: u16,
    /// As the address has it, with its `%`.
    pub path: String,
    /// Without the `?`.
    pub query: String,
}

/// The bytes of a text with its `%` taken away.
pub fn unquoted(text: &str) -> Vec<u8> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let digits = bytes.get(at + 1..at + 3).and_then(|two| std::str::from_utf8(two).ok());
        let byte = digits.filter(|two| two.bytes().all(|b| b.is_ascii_hexdigit()));
        match byte.and_then(|two| u8::from_str_radix(two, 16).ok()).filter(|_| bytes[at] == b'%') {
            Some(byte) => {
                found.push(byte);
                at += 3;
            }
            None => {
                found.push(bytes[at]);
                at += 1;
            }
        }
    }
    found
}

impl Request {
    /// The values of the query with a name, without their `%` and with a space for each `+`.
    pub fn values(&self, name: &str) -> Vec<String> {
        let plain = |text: &str| String::from_utf8_lossy(&unquoted(&text.replace('+', " "))).into_owned();
        let pairs = self.query.split('&').map(|pair| pair.split_once('=').unwrap_or((pair, "")));
        pairs.filter(|(own, _)| plain(own) == name).map(|(_, value)| plain(value)).collect()
    }
}

/// The functions of a `?pipe=`, each with its arguments: `status(201)|header(a,b)`. A backslash takes what is special from a character.
fn functions(pipe: &str) -> Vec<(String, Vec<String>)> {
    let mut found: Vec<(String, Vec<String>)> = Vec::new();
    let mut name = String::new();
    let mut characters = pipe.chars();
    while let Some(c) = characters.next() {
        match c {
            '(' => {
                let mut arguments = vec![String::new()];
                while let Some(c) = characters.next() {
                    let last = arguments.len() - 1;
                    match c {
                        ')' => break,
                        ',' => arguments.push(String::new()),
                        '\\' => arguments[last].extend(characters.next().map(|c| match c {
                            'n' => '\n',
                            'r' => '\r',
                            't' => '\t',
                            other => other,
                        })),
                        other => arguments[last].push(other),
                    }
                }
                found.push((std::mem::take(&mut name), arguments));
            }
            '|' if name.is_empty() => {}
            '|' => found.push((std::mem::take(&mut name), Vec::new())),
            other => name.push(other),
        }
    }
    if !name.is_empty() {
        found.push((name, Vec::new()));
    }
    found
}

/// How a value goes into a template.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Escape {
    Html,
    None,
}

/// The endings of the files whose templates are markup.
const MARKUP: [&str; 6] = [".html", ".htm", ".xht", ".xhtml", ".xml", ".svg"];

/// A response after the pipes that the name of its file and its address ask for. `made` counts the numbers that no other template has.
pub fn through(
    path: &str,
    request: &Request,
    mut response: Response,
    made: &mut u32,
) -> Result<Response, Fails> {
    let mut all = Vec::new();
    if path.contains(".sub.") {
        let is_markup = MARKUP.iter().any(|ending| path.ends_with(ending));
        all.push(("sub".to_string(), vec![if is_markup { "html" } else { "none" }.to_string()]));
    }
    if let Some(pipe) = request.values("pipe").iter().rfind(|pipe| !pipe.is_empty()) {
        all.extend(functions(pipe));
    }
    for (name, arguments) in all {
        let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
        response = one(&name, &arguments, request, response, made)?;
    }
    Ok(response)
}

fn one(
    name: &str,
    arguments: &[&str],
    request: &Request,
    mut response: Response,
    made: &mut u32,
) -> Result<Response, Fails> {
    let wrong = || Fails::Stops(format!("?pipe={name}({})", arguments.join(",")));
    match (name, arguments) {
        ("sub", [] | ["html" | "none"]) => {
            let escape = if arguments == ["none"] { Escape::None } else { Escape::Html };
            response.body = Body::Bytes(filled(&response.bytes()?, request, escape, made)?);
        }
        ("status", [code]) => response.status = code.parse().map_err(|_| wrong())?,
        ("header", [name, value]) => response.headers.set(name, value),
        ("header", [name, value, appends]) => match appends.to_ascii_lowercase().as_str() {
            "true" | "1" => response.headers.append(name, value),
            "false" | "0" => response.headers.set(name, value),
            _ => return Err(wrong()),
        },
        ("slice", [start] | [start, _]) => {
            let bytes = response.bytes()?;
            // As Python counts: from the end when it is negative.
            let place = |text: &str, otherwise: usize| -> Result<usize, Fails> {
                if text.eq_ignore_ascii_case("null") {
                    return Ok(otherwise);
                }
                let at: i64 = text.parse().map_err(|_| wrong())?;
                let length = bytes.len() as i64;
                Ok(usize::try_from(if at < 0 { at + length } else { at }.clamp(0, length)).unwrap_or(0))
            };
            let (start, end) = (place(start, 0)?, place(arguments.get(1).unwrap_or(&"null"), bytes.len())?);
            let part = bytes.get(start..end).unwrap_or_default().to_vec();
            response.headers.set("Content-Length", &part.len().to_string());
            response.body = Body::Bytes(part);
        }
        ("gzip", []) => {
            use std::io::Write as _;
            let mut encoder = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::new(9));
            let packed = encoder.write_all(&response.bytes()?).and_then(|()| encoder.finish());
            let packed = packed.map_err(|_| wrong())?;
            response.headers.set("Content-Encoding", "gzip");
            response.headers.set("Content-Length", &packed.len().to_string());
            response.body = Body::Bytes(packed);
        }
        // The response comes in parts, with time between them.
        _ => return Err(wrong()),
    }
    Ok(response)
}

/// A template with its values: `{{host}}`, `{{ports[http][1]}}`, `{{$id:uuid()}}` and then `{{$id}}`.
pub fn filled(template: &[u8], request: &Request, escape: Escape, made: &mut u32) -> Result<Vec<u8>, Fails> {
    let mut text = Vec::new();
    let mut variables = BTreeMap::new();
    let mut rest = template;
    let find = |bytes: &[u8], what: &[u8]| bytes.windows(what.len()).position(|own| own == what);
    while let Some(at) = find(rest, b"{{") {
        // No brace may be in one.
        let inside = &rest[at + 2..];
        let end = inside.iter().position(|byte| *byte == b'}');
        let Some(end) = end.filter(|end| inside[*end..].starts_with(b"}}")) else {
            text.extend(&rest[..at + 1]);
            rest = &rest[at + 1..];
            continue;
        };
        text.extend(&rest[..at]);
        let asked = String::from_utf8_lossy(&inside[..end]).into_owned();
        let value = value(&asked, request, &mut variables, made);
        let value = value.ok_or_else(|| Fails::Stops(format!("{{{{{asked}}}}} in a file")))?;
        text.extend(match escape {
            Escape::None => value.into_bytes(),
            Escape::Html => escaped(&value).into_bytes(),
        });
        rest = &inside[end + 2..];
    }
    text.extend(rest);
    Ok(text)
}

fn escaped(text: &str) -> String {
    let all = [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#x27;")];
    all.iter().fold(text.to_string(), |text, (c, with)| text.replace(*c, with))
}

/// The value of what stands between the braces, if this model has one for it.
fn value(
    asked: &str,
    request: &Request,
    variables: &mut BTreeMap<String, String>,
    made: &mut u32,
) -> Option<String> {
    let (variable, asked) = match asked.split_once(':') {
        Some((name, asked)) if name.starts_with('$') => (Some(name), asked),
        _ => (None, asked),
    };
    let is_of_word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '$';
    let (field, mut rest) = asked.split_at(asked.find(|c| !is_of_word(c)).unwrap_or(asked.len()));
    let mut places = Vec::new();
    while let Some(inside) = rest.strip_prefix('[') {
        let (place, after) = inside.split_once(']')?;
        places.push(place);
        rest = after;
    }
    let value = match (field, &places[..], rest) {
        ("uuid", [], "()") => {
            *made += 1;
            format!("00000000-0000-4000-8000-{made:012x}")
        }
        (_, _, rest) if !rest.is_empty() => return None,
        ("host", [], _) => hosts::HOST.to_string(),
        ("hosts", [of, domain], _) => hosts::domain(of, domain)?,
        ("domains", [domain], _) => hosts::domain("", domain)?,
        ("ports", [scheme, at], _) => hosts::port(scheme, at.parse().ok()?)?.to_string(),
        ("url_base", [], _) => "/".to_string(),
        ("GET", [name], _) => request.values(name).into_iter().next().unwrap_or_default(),
        ("location", [part], _) => match *part {
            "server" => format!("{}://{}:{}", request.scheme, request.host, request.port),
            "scheme" => request.scheme.clone(),
            "host" => format!("{}:{}", request.host, request.port),
            "hostname" => request.host.clone(),
            "port" => request.port.to_string(),
            "path" | "pathname" => request.path.clone(),
            "query" => format!("?{}", request.query),
            _ => return None,
        },
        (name, [], _) => variables.get(name)?.clone(),
        _ => return None,
    };
    if let Some(name) = variable {
        variables.insert(name.to_string(), value.clone());
    }
    Some(value)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn request(path: &str, query: &str) -> Request {
        Request {
            method: "GET".into(),
            scheme: "http".into(),
            host: "www.web-platform.test".into(),
            port: 8001,
            path: path.into(),
            query: query.into(),
        }
    }

    fn piped(path: &str, query: &str, body: &str) -> Result<Response, Fails> {
        let mut headers = Headers::default();
        headers.append("Content-Type", "text/plain");
        let response = Response { status: 200, headers, body: Body::Bytes(body.as_bytes().to_vec()) };
        through(path, &request(path, query), response, &mut 0)
    }

    /// spec 004 FR2: `?pipe=` changes a response as the suite's documentation says, each function after the one before it, and one that this model has not is named.
    #[test]
    fn pipes_change_a_response() {
        let of = |query: &str| {
            let response = piped("/a.txt", query, "0123456789").unwrap();
            let headers: Vec<String> =
                response.headers.all().map(|(name, value)| format!("{name}: {value}")).collect();
            (response.status, headers, String::from_utf8_lossy(&response.bytes().unwrap()).into_owned())
        };
        let plain = "Content-Type: text/plain".to_string();
        assert_eq!(of(""), (200, vec![plain.clone()], "0123456789".into()));
        assert_eq!(
            of("x=1&pipe=status(201)%7Cheader(A,b+c\\,d)|header(a,e,True)|slice(-4,null)"),
            (
                201,
                vec![plain.clone(), "A: b c,d".into(), "A: e".into(), "Content-Length: 4".into()],
                "6789".into()
            )
        );
        assert_eq!(of("pipe=header(content-type,x)|slice(2,-6)").1, ["content-type: x", "Content-Length: 2"]);
        assert_eq!(of("pipe=slice(8,2)").2, "");
        let packed = piped("/a.txt", "pipe=gzip", "0123456789").unwrap();
        assert_eq!(
            (packed.headers.first("content-encoding"), &packed.bytes().unwrap()[..2]),
            (Some("gzip"), &[0x1F, 0x8B][..])
        );
        for query in ["pipe=trickle(d1:3)", "pipe=status(x)", "pipe=header(a)", "pipe=nothing"] {
            let Err(Fails::Stops(why)) = piped("/a.txt", query, "") else { panic!("{query} was accepted") };
            assert!(why.starts_with("?pipe="), "{why}");
        }
    }

    /// spec 004 FR2: a `.sub.` file gets the hosts and ports of the suite's default configuration and the parts of the request, in markup with what is special there escaped.
    #[test]
    fn templates_are_filled() {
        let text = "{{host}} {{hosts[alt][www]}} {{domains[天気の良い日]}} {{hosts[][]}} {{ports[https][1]}} {{location[server]}}{{location[path]}}{{location[query]}} {{GET[a]}}{{GET[b]}} {x} {{{x";
        let of = |path: &str| {
            let response = piped(path, "a=%3Cb%3E+c", text);
            String::from_utf8(response.unwrap().bytes().unwrap()).unwrap()
        };
        let start = "web-platform.test www.not-web-platform.test xn--n8j6ds53lwwkrqhv28a.web-platform.test web-platform.test 8444 http://www.web-platform.test:8001";
        assert_eq!(of("/a.sub.js"), format!("{start}/a.sub.js?a=%3Cb%3E+c <b> c {{x}} {{{{{{x"));
        assert_eq!(of("/a.sub.html"), format!("{start}/a.sub.html?a=%3Cb%3E+c &lt;b&gt; c {{x}} {{{{{{x"));
        assert_eq!(of("/a.js"), text);
        let ids = piped("/a.sub.js", "", "{{$id:uuid()}} {{$id}} {{uuid()}}").unwrap().bytes().unwrap();
        let ids = String::from_utf8(ids).unwrap();
        let ids: Vec<&str> = ids.split(' ').collect();
        assert!(ids[0] == ids[1] && ids[0] != ids[2] && ids[0].len() == 36, "{ids:?}");
        for (wrong, why) in [("{{headers[a]}}", "{{headers[a]}} in a file"), ("{{$x}}", "{{$x}} in a file")] {
            assert_eq!(piped("/a.sub.js", "", wrong), Err(Fails::Stops(why.into())));
        }
    }
}
