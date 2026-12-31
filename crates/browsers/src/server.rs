//! A server for one browser on this machine: HTTP/1.1, as much of it as a browser needs to get what a comparison gives out,
//! byte for byte as it says.

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::{Ipv4Addr, Shutdown, TcpListener, TcpStream};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use anyhow::{Context as _, Result, ensure};

/// What a browser asks for.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Request {
    pub method: String,
    /// With what comes after a `?`.
    pub path: String,
    /// In their order, with their names in lower case.
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
}

impl Request {
    /// The value of a header.
    pub fn header(&self, name: &str) -> Option<&str> {
        self.headers.iter().find(|(header, _)| header == name).map(|(_, value)| value.as_str())
    }
}

/// What it gets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    pub status: u16,
    /// Besides `Content-Length` and `Connection`, and `Cache-Control` when it is not here.
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
    /// What `Content-Length` says when that is not how long the body is. The connection is closed after the body then, so with a
    /// larger number the body is cut short.
    pub length: Option<usize>,
}

impl Response {
    pub fn new(content_type: &str, body: impl Into<Vec<u8>>) -> Response {
        let headers = vec![("Content-Type".to_string(), content_type.to_string())];
        Response { status: 200, headers, body: body.into(), length: None }
    }

    pub fn status(status: u16) -> Response {
        Response { status, headers: Vec::new(), body: Vec::new(), length: None }
    }

    pub fn with(mut self, name: &str, value: impl Into<String>) -> Response {
        self.headers.push((name.to_string(), value.into()));
        self
    }

    /// What stands before the body.
    pub fn head(&self) -> String {
        let length = self.length.unwrap_or(self.body.len());
        let connection = if self.length.is_some() { "close" } else { "keep-alive" };
        let mut head = format!("HTTP/1.1 {} {}\r\n", self.status, reason(self.status));
        for (name, value) in &self.headers {
            head += &format!("{name}: {value}\r\n");
        }
        // Nothing is kept unless a comparison says so: the same path may give something else the next time.
        if !self.headers.iter().any(|(name, _)| name == "Cache-Control") {
            head += "Cache-Control: no-store\r\n";
        }
        head + &format!("Content-Length: {length}\r\nConnection: {connection}\r\n\r\n")
    }
}

/// The words after a status that is used here; browsers read only the number.
fn reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        404 => "Not Found",
        _ => "-",
    }
}

/// Says what is at each path. It is asked from as many threads as there are connections.
pub type Answers = dyn Fn(&Request) -> Response + Send + Sync;

/// A server that runs until it is dropped.
pub struct Server {
    port: u16,
    is_over: Arc<AtomicBool>,
}

impl Server {
    pub fn start(answers: Arc<Answers>) -> Result<Server> {
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).context("listening on 127.0.0.1")?;
        let port = listener.local_addr()?.port();
        let is_over = Arc::new(AtomicBool::new(false));
        let over = Arc::clone(&is_over);
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                if over.load(Ordering::Relaxed) {
                    return;
                }
                let answers = Arc::clone(&answers);
                // A connection that breaks is the browser's, which asks again or is ended.
                std::thread::spawn(move || drop(serve(&stream, &*answers)));
            }
        });
        Ok(Server { port, is_over })
    }

    /// `http://127.0.0.1:<port>`.
    pub fn address(&self) -> String {
        format!("http://{}:{}", Ipv4Addr::LOCALHOST, self.port)
    }

    pub fn port(&self) -> u16 {
        self.port
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        self.is_over.store(true, Ordering::Relaxed);
        // The thread waits for a connection, and this is one.
        let _ = TcpStream::connect((Ipv4Addr::LOCALHOST, self.port));
    }
}

/// Answer the requests of a connection, one after the other, until it ends.
fn serve(stream: &TcpStream, answers: &Answers) -> Result<()> {
    stream.set_nodelay(true)?;
    let mut input = BufReader::new(stream);
    let mut output = stream;
    while let Some(request) = read(&mut input)? {
        let response = answers(&request);
        // In one go, so that how much of the body comes with the head is always the same.
        let mut all = response.head().into_bytes();
        if request.method != "HEAD" {
            all.extend(&response.body);
        }
        output.write_all(&all)?;
        if response.length.is_some() {
            output.shutdown(Shutdown::Both)?;
            return Ok(());
        }
    }
    Ok(())
}

/// The next request, or nothing at the end of the connection.
fn read(input: &mut impl std::io::BufRead) -> Result<Option<Request>> {
    let mut line = || -> Result<Option<String>> {
        let mut line = String::new();
        let size = input.by_ref().take(1 << 16).read_line(&mut line)?;
        ensure!(size == 0 || line.ends_with('\n'), "a line without an end");
        Ok((size > 0).then(|| line.trim_end_matches(['\r', '\n']).to_string()))
    };
    let Some(first) = line()? else { return Ok(None) };
    let mut words = first.split(' ');
    let (method, path) =
        (words.next().unwrap_or_default(), words.next().context("a request without a path")?);
    let mut request = Request { method: method.into(), path: path.into(), ..Request::default() };
    loop {
        let header = line()?.context("the connection ends inside of the headers")?;
        if header.is_empty() {
            break;
        }
        let (name, value) = header.split_once(':').context("a header without a colon")?;
        request.headers.push((name.to_ascii_lowercase(), value.trim().to_string()));
    }
    let length = request.header("content-length").map_or(Ok(0), str::parse::<u64>)?;
    input.by_ref().take(length).read_to_end(&mut request.body)?;
    ensure!(request.body.len() as u64 == length, "the connection ends inside of the body");
    Ok(Some(request))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a connection gives back for these bytes, until it ends or this side does.
    fn exchange(server: &Server, bytes: &str) -> String {
        let mut stream = TcpStream::connect((Ipv4Addr::LOCALHOST, server.port)).unwrap();
        stream.write_all(bytes.as_bytes()).unwrap();
        stream.shutdown(Shutdown::Write).unwrap();
        let mut answer = String::new();
        let _ = stream.read_to_string(&mut answer);
        answer
    }

    /// spec 004 FR6: the server gives what it is told to, one request after the other on a connection, and says what a
    /// request has.
    #[test]
    fn requests_are_answered_in_order() {
        let echo = |request: &Request| {
            let body = String::from_utf8(request.body.clone()).unwrap();
            let host = request.header("host").unwrap_or("nobody").to_string();
            Response::new("text/plain", format!("{} {} {host} {body}", request.method, request.path))
                .with("X-A", "b")
        };
        let server = Server::start(Arc::new(echo)).unwrap();
        assert!(server.address().starts_with("http://127.0.0.1:"));
        let answer = exchange(
            &server,
            "GET /a?b HTTP/1.1\r\nHost: here\r\n\r\nPOST /c HTTP/1.1\r\nCONTENT-LENGTH: 2\r\n\r\nhiHEAD /d HTTP/1.1\r\n\r\n",
        );
        let one = |length: usize, body: &str| {
            format!(
                "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nX-A: b\r\nCache-Control: no-store\r\n\
                 Content-Length: {length}\r\nConnection: keep-alive\r\n\r\n{body}"
            )
        };
        assert_eq!(answer, one(14, "GET /a?b here ") + &one(17, "POST /c nobody hi") + &one(15, ""));
        assert_eq!(exchange(&server, ""), "");
    }

    /// spec 062 FR16: a body can be shorter than its header says, and the connection ends with it.
    #[test]
    fn a_body_can_be_cut_short() {
        let cut = |_: &Request| Response { length: Some(9), ..Response::new("text/plain", "abc") };
        let server = Server::start(Arc::new(cut)).unwrap();
        let answer = exchange(&server, "GET / HTTP/1.1\r\n\r\nGET / HTTP/1.1\r\n\r\n");
        assert!(
            answer.contains("Content-Length: 9\r\n") && answer.ends_with("Connection: close\r\n\r\nabc"),
            "{answer}"
        );
        assert_eq!(answer.matches("HTTP/1.1").count(), 1);
    }

    /// spec 004 FR6: what is no request gets no answer, and the server goes on.
    #[test]
    fn a_broken_request_ends_its_connection() {
        let server = Server::start(Arc::new(|_: &Request| Response::status(404))).unwrap();
        for broken in
            ["nothing\r\n\r\n", "GET / HTTP/1.1\r\nHost", "POST / HTTP/1.1\r\nContent-Length: 9\r\n\r\nabc"]
        {
            assert_eq!(exchange(&server, broken), "", "{broken}");
        }
        assert!(exchange(&server, "GET / HTTP/1.1\r\n\r\n").starts_with("HTTP/1.1 404 Not Found\r\n"));
    }
}
