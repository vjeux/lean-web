//! A model of the suite's own server (spec 004 FR2): what `./wpt serve` answers to an address with its default configuration, from the files of the inputs. Nothing here runs a server.
//!
//! The rules are those of [`tools/serve/serve.py`][serve] and [`tools/wptserve/wptserve/handlers.py`][handlers] at the pinned commit: which address is which file, what type and which headers that has, and the
//! documents that the server makes for scripts such as `.any.js`. What a program in Python would answer, this model has not: such a request stops by the program's name.
//!
//! [serve]: https://github.com/web-platform-tests/wpt/blob/66e15b9aa6c1b32b58fcc693237ea83a25262b27/tools/serve/serve.py
//! [handlers]: https://github.com/web-platform-tests/wpt/blob/66e15b9aa6c1b32b58fcc693237ea83a25262b27/tools/wptserve/wptserve/handlers.py

use std::path::{Path, PathBuf};

use crate::files;
use crate::hosts;
use crate::pipes::{Body, Escape, Fails, Headers, Request, Response, filled, through, unquoted};

/// What comes of a request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Response(Response),
    /// Nobody is at that address.
    NetworkError,
    /// The server would do something that this model has not.
    Stops(String),
}

/// The types by the ending of a file.
const TYPES: [(&str, &[&str]); 26] = [
    ("application/json", &["json"]),
    ("application/wasm", &["wasm"]),
    ("application/xhtml+xml", &["xht", "xhtm", "xhtml"]),
    ("application/xml", &["xml"]),
    ("application/x-xpinstall", &["xpi"]),
    ("audio/mp4", &["m4a"]),
    ("audio/mpeg", &["mp3"]),
    ("audio/ogg", &["oga"]),
    ("audio/webm", &["weba"]),
    ("audio/x-wav", &["wav"]),
    ("image/avif", &["avif"]),
    ("image/bmp", &["bmp"]),
    ("image/gif", &["gif"]),
    ("image/jpeg", &["jpg", "jpeg"]),
    ("image/jxl", &["jxl"]),
    ("image/png", &["png"]),
    ("image/svg+xml", &["svg"]),
    ("text/cache-manifest", &["manifest"]),
    ("text/css", &["css"]),
    ("text/event-stream", &["event_stream"]),
    ("text/html", &["htm", "html"]),
    ("text/javascript", &["js", "mjs"]),
    ("text/plain", &["txt", "md"]),
    ("text/vtt", &["vtt"]),
    ("video/mp4", &["mp4", "m4v"]),
    ("video/webm", &["webm"]),
];

fn type_of(path: &str) -> &'static str {
    let file = path.rsplit('/').next().unwrap_or_default();
    let ending = file.rfind('.').filter(|at| *at > 0).map_or("", |at| &file[at + 1..]);
    let known = TYPES.iter().find(|(_, endings)| endings.contains(&ending));
    known.map_or("application/octet-stream", |(name, _)| name)
}

/// What a status is called (`tools/wptserve/wptserve/constants.py`); nothing for one that the table has not.
pub fn reason(status: u16) -> &'static str {
    const ALL: [(u16, &str); 40] = [
        (100, "Continue"),
        (101, "Switching Protocols"),
        (200, "OK"),
        (201, "Created"),
        (202, "Accepted"),
        (203, "Non-Authoritative Information"),
        (204, "No Content"),
        (205, "Reset Content"),
        (206, "Partial Content"),
        (300, "Multiple Choices"),
        (301, "Moved Permanently"),
        (302, "Found"),
        (303, "See Other"),
        (304, "Not Modified"),
        (305, "Use Proxy"),
        (307, "Temporary Redirect"),
        (400, "Bad Request"),
        (401, "Unauthorized"),
        (402, "Payment Required"),
        (403, "Forbidden"),
        (404, "Not Found"),
        (405, "Method Not Allowed"),
        (406, "Not Acceptable"),
        (407, "Proxy Authentication Required"),
        (408, "Request Timeout"),
        (409, "Conflict"),
        (410, "Gone"),
        (411, "Length Required"),
        (412, "Precondition Failed"),
        (413, "Request Entity Too Large"),
        (414, "Request-URI Too Long"),
        (415, "Unsupported Media Type"),
        (416, "Requested Range Not Satisfiable"),
        (417, "Expectation Failed"),
        (500, "Internal Server Error"),
        (501, "Not Implemented"),
        (502, "Bad Gateway"),
        (503, "Service Unavailable"),
        (504, "Gateway Timeout"),
        (505, "HTTP Version Not Supported"),
    ];
    ALL.iter().find(|(code, _)| *code == status).map_or("", |(_, reason)| reason)
}

/// The parts of an address of `http` or `https`; nothing for another one.
pub fn request(method: &str, address: &str) -> Option<Request> {
    let (scheme, rest) =
        address.split_once("://").filter(|(scheme, _)| ["http", "https"].contains(scheme))?;
    let (place, rest) = rest.split_at(rest.find('/').unwrap_or(rest.len()));
    let place = place.rsplit_once('@').map_or(place, |(_, place)| place);
    let (host, port) = match place.rsplit_once(':') {
        Some((host, port)) => (host, port.parse().ok()?),
        None => (place, if scheme == "http" { 80 } else { 443 }),
    };
    let rest = rest.split('#').next().unwrap_or_default();
    let (path, query) = rest.split_once('?').unwrap_or((rest, ""));
    Some(Request {
        method: method.to_string(),
        scheme: scheme.to_string(),
        host: host.to_string(),
        port,
        path: path.to_string(),
        query: query.to_string(),
    })
}

/// A document or a script that the server makes around a file.
struct Made {
    /// How the path ends that is asked for, and how that of the file does.
    asked: &'static str,
    file: &'static str,
    /// How the path ends that the document loads.
    loads: &'static str,
    /// The scope that the file has to name, for an `.any.js`.
    scope: Option<&'static str>,
    shape: Shape,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    /// A page with the script, which may be told that it runs in a window, and may be a module.
    Page { says_where: bool, is_module: bool },
    /// A page that gets the results of a worker, which this makes.
    Worker(&'static str),
    /// The script of a worker, which loads the file as a module or not.
    Inside { is_module: bool },
    /// None that this model makes.
    Other(&'static str),
}

const MADE: [Made; 12] = {
    const fn any(asked: &'static str, loads: &'static str, scope: &'static str, shape: Shape) -> Made {
        Made { asked, file: ".any.js", loads, scope: Some(scope), shape }
    }
    const CLASSIC: &str = ".any.worker.js";
    const MODULE: &str = ".any.worker-module.js";
    [
        any(".any.html", ".any.js", "window", Shape::Page { says_where: true, is_module: false }),
        any(
            ".any.window-module.html",
            ".any.js",
            "window-module",
            Shape::Page { says_where: false, is_module: true },
        ),
        any(".any.worker.html", CLASSIC, "dedicatedworker", Shape::Worker("new Worker(%)")),
        any(
            ".any.worker-module.html",
            MODULE,
            "dedicatedworker-module",
            Shape::Worker("new Worker(%, { type: \"module\" })"),
        ),
        any(".any.sharedworker.html", CLASSIC, "sharedworker", Shape::Worker("new SharedWorker(%)")),
        any(
            ".any.sharedworker-module.html",
            MODULE,
            "sharedworker-module",
            Shape::Worker("new SharedWorker(%, { type: \"module\" })"),
        ),
        any(".any.serviceworker.html", CLASSIC, "serviceworker", Shape::Other("a page for a service worker")),
        any(
            ".any.serviceworker-module.html",
            MODULE,
            "serviceworker-module",
            Shape::Other("a page for a service worker"),
        ),
        Made {
            asked: CLASSIC,
            file: ".any.js",
            loads: ".any.js",
            scope: None,
            shape: Shape::Inside { is_module: false },
        },
        Made {
            asked: MODULE,
            file: ".any.js",
            loads: ".any.js",
            scope: None,
            shape: Shape::Inside { is_module: true },
        },
        Made {
            asked: ".worker.html",
            file: ".worker.js",
            loads: ".worker.js",
            scope: None,
            shape: Shape::Worker("new Worker(%)"),
        },
        Made {
            asked: ".window.html",
            file: ".window.js",
            loads: ".window.js",
            scope: None,
            shape: Shape::Page { says_where: false, is_module: false },
        },
    ]
};

/// The endings of what the server makes besides: nobody here has written these.
const NOT_MADE: [(&str, &str); 4] = [
    (".extension.html", "a page for an extension of a browser"),
    (".test262.html", "a page for a test of test262"),
    (".asis", "a response that a file has word for word"),
    ("shadowrealm.js", "a script for a ShadowRealm"),
];

/// The server, with the files that it has.
pub struct Server {
    /// Each has a part of the suite, and what two of them have is the same.
    pub roots: Vec<PathBuf>,
    /// What stands here in the place of files that the suite leaves to whoever runs it, by their paths.
    pub own: Vec<(&'static str, PathBuf)>,
}

fn error(status: u16, message: &str) -> Response {
    let text = serde_json::json!(message);
    let body = format!("{{\"error\": {{\"code\": {status}, \"message\": {text}}}}}");
    let mut headers = Headers::default();
    headers.set("Content-Type", "application/json");
    headers.set("Content-Length", &body.len().to_string());
    Response { status, headers, body: Body::Bytes(body.into_bytes()) }
}

impl Server {
    /// What the server answers to an address. `made` counts what has a number that nothing else has (`{{uuid()}}`).
    pub fn answer(&self, method: &str, address: &str, made: &mut u32) -> Answer {
        let Some(request) = request(method, address) else {
            return Answer::Stops(format!("Fetch of {}:", address.split(':').next().unwrap_or_default()));
        };
        if !hosts::is_served(&request.scheme, &request.host, request.port) {
            return Answer::NetworkError;
        }
        let mut response = match self.respond(&request, made) {
            Ok(response) => response,
            Err(Fails::Status(status, message)) => error(status, &message),
            Err(Fails::Stops(why)) => return Answer::Stops(format!("WPT's server: {why}")),
        };
        // What every response has that says nothing of it. The day is that of a page's clock.
        for (name, value) in
            [("Server", "BaseHTTP/0.6 Python/3.12.16"), ("Date", "Fri, 01 Jan 2027 12:00:00 GMT")]
        {
            if response.headers.first(name).is_none() {
                response.headers.set(name, value);
            }
        }
        if let (Body::Bytes(bytes), None) = (&response.body, response.headers.first("Content-Length")) {
            let length = bytes.len().to_string();
            response.headers.set("Content-Length", &length);
        }
        if request.method == "HEAD" {
            response.body = Body::Bytes(Vec::new());
        }
        Answer::Response(response)
    }

    /// Where a file is, by its path from the root of the suite.
    pub fn find(&self, path: &str) -> Option<PathBuf> {
        let own = self.own.iter().find(|(known, _)| *known == path).map(|(_, own)| own.clone());
        own.or_else(|| self.roots.iter().map(|root| root.join(path)).find(|file| file.exists()))
    }

    /// The same for one that has to be there. Where no input has its directory either, nobody can say whether the suite has the file.
    fn file(&self, path: &str) -> Result<PathBuf, Fails> {
        let none = || Fails::Status(404, "404".to_string());
        if path.contains("..") {
            return Err(none());
        }
        let directory = path.rsplit_once('/').map_or("", |(directory, _)| directory);
        self.find(path).ok_or_else(|| match self.roots.iter().any(|root| root.join(directory).is_dir()) {
            true => none(),
            false => Fails::Stops(format!("no input has /{directory}/")),
        })
    }

    fn respond(&self, request: &Request, made: &mut u32) -> Result<Response, Fails> {
        let asked = String::from_utf8_lossy(&unquoted(&request.path)).into_owned();
        let is_for_files = ["GET", "HEAD"].contains(&request.method.as_str());
        let path = match asked.as_str() {
            "/resources/WebIDLParser.js" if request.method == "GET" => "/resources/webidl2/lib/webidl2.js",
            path => path,
        };
        let second = path.split('/').nth(2);
        let is_forbidden = ["/_certs/", "/tools/"].iter().any(|start| path.starts_with(start))
            || second == Some("tools") && path.split('/').count() > 3
            || path == "/results/";
        if is_forbidden && !path.starts_with("/tools/runner/") {
            return Err(Fails::Status(404, String::new()));
        }
        if path.ends_with(".py") || path.starts_with("/.well-known/") {
            return Err(Fails::Stops(format!("the program {path}")));
        }
        if !is_for_files {
            return Err(Fails::Status(404, String::new()));
        }
        if let Some((_, what)) = NOT_MADE.iter().find(|(ending, _)| path.ends_with(ending)) {
            return Err(Fails::Stops((*what).to_string()));
        }
        if let Some(known) = path.split(".any.shadowrealm-in-").nth(1).filter(|rest| rest.ends_with(".html"))
        {
            return Err(Fails::Stops(format!(
                "a page for the scope shadowrealm-in-{}",
                known.trim_end_matches(".html")
            )));
        }
        if let Some(own) = MADE.iter().find(|own| path.ends_with(own.asked)) {
            return self.make(own, path, request, made);
        }
        let file = self.file(&path[1..])?;
        if file.is_dir() {
            if path.ends_with('/') {
                return Err(Fails::Stops("the list of a directory".to_string()));
            }
            let mut headers = Headers::default();
            let query = if request.query.is_empty() { String::new() } else { format!("?{}", request.query) };
            let Request { scheme, host, port, path, .. } = request;
            headers.set("Location", &format!("{scheme}://{host}:{port}{path}{query}/"));
            return Ok(Response { status: 301, headers, body: Body::Bytes(Vec::new()) });
        }
        let mut headers = Headers::default();
        let own = self.headers(path, request, made)?;
        if !own.iter().any(|(name, _)| name.eq_ignore_ascii_case("content-type")) {
            headers.append("Content-Type", type_of(path));
        }
        own.iter().for_each(|(name, value)| headers.append(name, value));
        through(path, request, Response { status: 200, headers, body: Body::File(file) }, made)
    }

    /// The headers that stand beside a file, in `<file>.headers` and in the `__dir__.headers` of its directory, or with `.sub.headers` as templates.
    fn headers(&self, path: &str, request: &Request, made: &mut u32) -> Result<Vec<(String, String)>, Fails> {
        let directory = path.rsplit_once('/').map_or("", |(directory, _)| directory);
        let mut found = Vec::new();
        for of in [format!("{directory}/__dir__"), path.to_string()] {
            let read = |ending: &str| {
                let file = self.roots.iter().map(|root| root.join(format!("{}{ending}", &of[1..])));
                file.filter(|file| file.is_file()).find_map(|file| std::fs::read(file).ok())
            };
            let text = match read(".sub.headers") {
                Some(template) => filled(&template, request, Escape::None, made)?,
                None => read(".headers").unwrap_or_default(),
            };
            // A character for each byte, as a header is one.
            let text: String = text.iter().map(|byte| char::from(*byte)).collect();
            for line in text.split(['\n', '\r']).filter(|line| !line.is_empty()) {
                let (name, value) =
                    line.split_once(':').ok_or_else(|| Fails::Stops(format!("the headers of {path}")))?;
                found.push((name.trim().to_string(), value.trim().to_string()));
            }
        }
        Ok(found)
    }

    /// What the server makes around a file.
    fn make(&self, own: &Made, path: &str, request: &Request, made: &mut u32) -> Result<Response, Fails> {
        let whole = &path[..path.len() - own.asked.len()];
        let script = self.file(&format!("{whole}{}", own.file)[1..])?;
        let script = std::fs::read(&script).map_err(|_| Fails::Status(404, "404".to_string()))?;
        let metadata = files::metadata(&script).map_err(|why| Fails::Status(500, why.to_string()))?;
        if let Some(scope) = own.scope
            && !files::scopes(files::first(&metadata, "global")).contains(scope)
        {
            let why = format!("(404, 'This test cannot be loaded in {scope} mode')");
            return Err(Fails::Status(404, why));
        }
        let query = if request.query.is_empty() { String::new() } else { format!("?{}", request.query) };
        // The path that the document loads begins as the one that was asked for, with its `%`.
        let start = request.path.strip_suffix(own.asked).unwrap_or(whole);
        let loads = format!("{start}{}", own.loads);
        let body = match own.shape {
            Shape::Other(what) => return Err(Fails::Stops(what.to_string())),
            Shape::Inside { is_module } => inside(&metadata, &loads, is_module),
            shape => page(&metadata, &loads, &query, shape),
        };
        let mut headers = Headers::default();
        let kind = if matches!(own.shape, Shape::Inside { .. }) { "text/javascript" } else { "text/html" };
        headers.set("Content-Type", kind);
        for (name, value) in self.headers(&format!("{whole}{}", own.file), request, made)? {
            headers.set(&name, &value);
        }
        let response = Response { status: 200, headers, body: Body::Bytes(body.into_bytes()) };
        through(&format!("{whole}{}", own.loads), request, response, made)
    }
}

/// Where a script is, for the scripts of the suite: `GLOBAL.isWorker()`.
fn says_where(is_worker: bool) -> String {
    let (window, worker) = (!is_worker, is_worker);
    format!(
        "self.GLOBAL = {{\n  isWindow: function() {{ return {window}; }},\n  isWorker: function() {{ return {worker}; }},\n  isShadowRealm: function() {{ return false; }},\n}};\n"
    )
}

/// The document around a script.
fn page(metadata: &[(String, String)], loads: &str, query: &str, shape: Shape) -> String {
    let of = |f: &dyn Fn(&str, &str) -> Option<String>| -> String {
        let lines: Vec<String> = metadata.iter().filter_map(|(name, value)| f(name, value)).collect();
        lines.join("\n")
    };
    let heads = of(&|name, value| match (name, value) {
        ("timeout", "long") => Some("<meta name=\"timeout\" content=\"long\">".to_string()),
        ("title", title) => {
            Some(format!("<title>{}</title>", title.replace('&', "&amp;").replace('<', "&lt;")))
        }
        _ => None,
    });
    let scripts = of(&|name, value| {
        let address = value.replace('&', "&amp;").replace('"', "&quot;");
        (name == "script").then(|| format!("<script src=\"{address}\"></script>"))
    });
    let start = format!("<!doctype html>\n<meta charset=utf-8>\n{heads}\n");
    let harness = "<script src=\"/resources/testharness.js\"></script>\n<script src=\"/resources/testharnessreport.js\"></script>\n";
    match shape {
        Shape::Page { says_where: is_told, is_module } => {
            let told =
                if is_told { format!("<script>\n{}</script>\n", says_where(false)) } else { String::new() };
            let kind = if is_module { " type=module" } else { "" };
            format!(
                "{start}{told}{harness}{scripts}\n<div id=log></div>\n<script{kind} src=\"{loads}\"></script>\n"
            )
        }
        Shape::Worker(makes) => {
            let worker = makes.replace('%', &format!("\"{loads}{query}\""));
            format!(
                "{start}{harness}<div id=log></div>\n<script>\nfetch_tests_from_worker({worker});\n</script>\n"
            )
        }
        Shape::Inside { .. } | Shape::Other(_) => String::new(),
    }
}

/// The script of a worker around a script.
fn inside(metadata: &[(String, String)], loads: &str, is_module: bool) -> String {
    let quoted = |text: &str| text.replace('\\', "\\\\").replace('"', "\\\"");
    let import = |address: &str| match is_module {
        true => format!("import \"{address}\";"),
        false => format!("importScripts(\"{address}\")"),
    };
    let scripts: Vec<String> = metadata
        .iter()
        .filter_map(|(name, value)| match name.as_str() {
            "script" => Some(import(&quoted(value))),
            "title" => Some(format!("self.META_TITLE = \"{}\";", quoted(value))),
            _ => None,
        })
        .collect();
    let end = if is_module { "" } else { ";" };
    format!(
        "\n{}{}{end}\n{}\n{}{end}\ndone();\n",
        says_where(true),
        import("/resources/testharness.js"),
        scripts.join("\n"),
        import(loads)
    )
}

/// The address of a test, whose name says how it has to be loaded.
pub fn address(test: &str) -> String {
    let path = test.split(['?', '#']).next().unwrap_or_default();
    let file = path.rsplit('/').next().unwrap_or_default();
    // The address can have it too: `?wpt_flags=https`.
    let has = |flag: &str| {
        file.split('.').skip(1).any(|part| part == flag) || test.contains(&format!("wpt_flags={flag}"))
    };
    let host = hosts::domain("", if has("www") { "www" } else { "" }).unwrap_or_default();
    let (scheme, of) = match () {
        () if has("h2") => ("https", "h2"),
        () if has("https") || has("serviceworker") || has("serviceworker-module") => ("https", "https"),
        () => ("http", "http"),
    };
    format!("{scheme}://{host}:{}/{}", hosts::port(of, 0).unwrap_or_default(), test.replace(' ', "%20"))
}

/// The files of a directory, by their paths from the root.
pub fn walk(root: &Path) -> std::io::Result<Vec<String>> {
    let mut found = Vec::new();
    let mut open = vec![String::new()];
    while let Some(directory) = open.pop() {
        for entry in std::fs::read_dir(root.join(&directory))? {
            let entry = entry?;
            let Some(name) = entry.file_name().to_str().map(str::to_string) else { continue };
            let path = if directory.is_empty() { name } else { format!("{directory}/{name}") };
            if entry.file_type()?.is_dir() { open.push(path) } else { found.push(path) }
        }
    }
    found.sort();
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Place(PathBuf);

    impl Place {
        /// A small suite: its files with what is in them.
        fn new(name: &str, files: &[(&str, &str)]) -> (Place, Server) {
            let root = std::env::temp_dir().join(format!("lean-web-wpt-{name}-{}", std::process::id()));
            for (path, text) in files {
                let file = root.join(path);
                std::fs::create_dir_all(file.parent().unwrap()).unwrap();
                std::fs::write(file, text).unwrap();
            }
            let server =
                Server { roots: vec![root.clone()], own: vec![("resources/r.js", root.join("own.js"))] };
            (Place(root), server)
        }
    }

    impl Drop for Place {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// The status, the headers that say something, and the body.
    fn get(server: &Server, address: &str) -> (u16, String, String) {
        let Answer::Response(response) = server.answer("GET", address, &mut 0) else { panic!("{address}") };
        let says = |(name, _): &(&str, &str)| !["Server", "Date", "Content-Length"].contains(name);
        let headers = response.headers.all().filter(says).map(|(name, value)| format!("{name}: {value}"));
        let body = String::from_utf8(response.bytes().unwrap()).unwrap();
        (response.status, headers.collect::<Vec<_>>().join("; "), body)
    }

    /// spec 004 FR2: the model answers as the suite's server does: a file with its type, the headers that stand beside it and beside its directory, its templates and pipes; what is not there is not found, nobody is at
    /// another host, and a program in Python stops by its name.
    #[test]
    fn wpt_server_model_replays() {
        let (_place, server) = Place::new(
            "files",
            &[
                ("dom/a.html", "<p>é"),
                ("dom/a.html.headers", "Content-Type: text/html; charset=x\nX: 1\r\n"),
                ("dom/b.sub.js", "{{host}}"),
                ("dom/__dir__.headers", "Y: 2"),
                ("dom/c.nothing", "c"),
                ("dom/d.txt", "d"),
                ("dom/d.txt.sub.headers", "Z: {{location[port]}}"),
                ("resources/webidl2/lib/webidl2.js", "idl"),
                ("resources/r.js", "theirs"),
                ("own.js", "ours"),
            ],
        );
        let of = |path: &str| get(&server, &format!("http://web-platform.test:8000{path}"));
        assert_eq!(
            of("/dom/a.html"),
            (200, "Y: 2; Content-Type: text/html; charset=x; X: 1".into(), "<p>é".into())
        );
        assert_eq!(
            of("/dom/b.sub.js?x#y"),
            (200, "Content-Type: text/javascript; Y: 2".into(), "web-platform.test".into())
        );
        assert_eq!(of("/dom/c%2Enothing").1, "Content-Type: application/octet-stream; Y: 2");
        assert_eq!(
            of("/dom/d.txt?pipe=status(404)"),
            (404, "Content-Type: text/plain; Y: 2; Z: 8000".into(), "d".into())
        );
        assert_eq!(of("/resources/WebIDLParser.js").2, "idl");
        assert_eq!(of("/resources/r.js").2, "ours");
        let none = r#"{"error": {"code": 404, "message": "404"}}"#;
        assert_eq!(of("/dom/none.html"), (404, "Content-Type: application/json".into(), none.into()));
        assert_eq!(of("/dom/../dom/a.html").0, 404);
        assert_eq!(
            of("/dom?a"),
            (301, "Location: http://web-platform.test:8000/dom?a/".into(), String::new())
        );
        assert_eq!(of("/tools/x").2, r#"{"error": {"code": 404, "message": ""}}"#);
        let stops = |method: &str, address: &str| match server.answer(method, address, &mut 0) {
            Answer::Stops(why) => why,
            other => panic!("{address}: {other:?}"),
        };
        assert_eq!(
            stops("POST", "http://web-platform.test:8000/a/b.py?c"),
            "WPT's server: the program /a/b.py"
        );
        assert_eq!(
            stops("GET", "http://web-platform.test:8000/images/a.png"),
            "WPT's server: no input has /images/"
        );
        assert_eq!(
            stops("GET", "http://web-platform.test:8000/dom/"),
            "WPT's server: the list of a directory"
        );
        assert_eq!(stops("GET", "data:text/css,"), "Fetch of data:");
        assert_eq!(
            server.answer("GET", "http://nonexistent.web-platform.test:8000/dom/a.html", &mut 0),
            Answer::NetworkError
        );
        let Answer::Response(head) = server.answer("HEAD", "http://web-platform.test:8000/dom/d.txt", &mut 0)
        else {
            panic!()
        };
        assert_eq!((head.status, head.bytes().unwrap()), (200, vec![]));
        let Answer::Response(post) = server.answer("POST", "http://web-platform.test:8000/dom/d.txt", &mut 0)
        else {
            panic!()
        };
        assert_eq!(post.status, 404);
    }

    /// spec 004 FR2: the server makes the documents and the scripts around a file by its first lines, in the scopes that these name and in no other.
    #[test]
    fn documents_are_made_around_scripts() {
        let script = "// META: title=a<b\n// META: script=/x.js?a&\"b\n// META: timeout=long\n// META: global=window,worker\ntest();\n";
        let (_place, server) = Place::new(
            "made",
            &[
                ("dom/a.any.js", script),
                ("dom/b.window.js", ""),
                ("dom/b.window.js.headers", "X: 1"),
                ("dom/c.worker.js", ""),
            ],
        );
        let of = |path: &str| get(&server, &format!("http://web-platform.test:8000{path}"));
        let (status, headers, page) = of("/dom/a.any.html?q");
        assert_eq!((status, &*headers), (200, "Content-Type: text/html"));
        let parts = [
            "<meta name=\"timeout\" content=\"long\">",
            "<title>a&lt;b</title>",
            "isWindow: function() { return true; }",
            "<script src=\"/resources/testharness.js\"></script>",
            "<script src=\"/x.js?a&amp;&quot;b\"></script>",
            "<script src=\"/dom/a.any.js\"></script>",
        ];
        let at: Vec<Option<usize>> = parts.iter().map(|part| page.find(part)).collect();
        assert!(at.iter().all(Option::is_some) && at[2..].is_sorted(), "{at:?} in {page}");
        assert!(
            of("/dom/a.any.worker.html?q")
                .2
                .contains("fetch_tests_from_worker(new Worker(\"/dom/a.any.worker.js?q\"));")
        );
        let (_, headers, inside) = of("/dom/a.any.worker.js");
        assert_eq!(headers, "Content-Type: text/javascript");
        assert!(
            inside.contains("isWorker: function() { return true; }")
                && inside.contains("importScripts(\"/x.js?a&\\\"b\")\nimportScripts(\"/dom/a.any.js\");"),
            "{inside}"
        );
        assert!(inside.contains("self.META_TITLE = \"a<b\";") && inside.ends_with("done();\n"));
        assert!(of("/dom/a.any.sharedworker.html").2.contains("new SharedWorker("));
        assert_eq!(of("/dom/a.any.window-module.html").0, 404);
        assert_eq!(
            of("/dom/b.window.html"),
            (200, "Content-Type: text/html; X: 1".into(), of("/dom/b.window.html").2)
        );
        assert!(
            of("/dom/b.window.html")
                .2
                .ends_with("<div id=log></div>\n<script src=\"/dom/b.window.js\"></script>\n")
        );
        assert!(of("/dom/c.worker.html").2.contains("new Worker(\"/dom/c.worker.js\")"));
        assert_eq!(of("/dom/d.any.html").0, 404);
        let stops =
            server.answer("GET", "http://web-platform.test:8000/dom/a.any.serviceworker.html", &mut 0);
        assert_eq!(stops, Answer::Stops("WPT's server: a page for a service worker".into()));
    }

    /// spec 004 FR2: the name of a test says at which host and how it is loaded.
    #[test]
    fn tests_have_their_addresses() {
        for (test, expected) in [
            ("dom/a.html?b c#d", "http://web-platform.test:8000/dom/a.html?b%20c#d"),
            ("dom/a.https.html", "https://web-platform.test:8443/dom/a.https.html"),
            ("dom/a.any.serviceworker.html", "https://web-platform.test:8443/dom/a.any.serviceworker.html"),
            ("dom/a.www.sub.html", "http://www.web-platform.test:8000/dom/a.www.sub.html"),
            ("dom/a.h2.html", "https://web-platform.test:9000/dom/a.h2.html"),
            ("dom/https.html", "http://web-platform.test:8000/dom/https.html"),
        ] {
            assert_eq!(address(test), expected);
        }
    }
}
