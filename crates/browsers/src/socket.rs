//! A WebSocket to a browser on this machine (RFC 6455), as much of one as its remote protocols need: whole messages of text, one after the other.

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::{Ipv4Addr, TcpStream};
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};

/// How long a browser may take for an answer.
pub const PATIENCE: Duration = Duration::from_secs(30);

/// Any mask will do, but for zeros: Firefox takes these for none, and closes the connection (§5.1).
const MASK: [u8; 4] = [0x37, 0xFA, 0x21, 0x3D];

/// What a frame holds (§5.2).
const CONTINUED: u8 = 0;
const TEXT: u8 = 1;
const CLOSE: u8 = 8;

pub struct Socket {
    stream: TcpStream,
    reader: BufReader<TcpStream>,
}

impl Socket {
    /// Open one at `ws://127.0.0.1:<port><path>`.
    pub fn open(port: u16, path: &str) -> Result<Socket> {
        let mut stream = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).context("opening a WebSocket")?;
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(PATIENCE))?;
        write!(
            stream,
            "GET {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n"
        )?;
        let mut reader = BufReader::new(stream.try_clone()?);
        let mut line = String::new();
        reader.read_line(&mut line)?;
        ensure!(line.contains(" 101 "), "no WebSocket at {path}: {}", line.trim());
        while !line.trim().is_empty() {
            line.clear();
            reader.read_line(&mut line)?;
        }
        Ok(Socket { stream, reader })
    }

    pub fn send(&mut self, text: &str) -> Result<()> {
        Ok(self.stream.write_all(&frame(text.as_bytes()))?)
    }

    /// The next message. Whatever is no text, such as a ping, is passed over: a browser that gets no answer to one waits longer than any run here.
    pub fn receive(&mut self) -> Result<String> {
        let mut all = Vec::new();
        loop {
            let mut head = [0; 2];
            self.reader.read_exact(&mut head).context("waiting for a browser")?;
            let length = match head[1] & 0x7F {
                126 => u64::from(u16::from_be_bytes(self.bytes()?)),
                127 => u64::from_be_bytes(self.bytes()?),
                short => u64::from(short),
            };
            let mut part = vec![0; usize::try_from(length)?];
            self.reader.read_exact(&mut part)?;
            match head[0] & 0x0F {
                CONTINUED | TEXT => all.extend(part),
                CLOSE => bail!("the browser has closed the connection"),
                _ => continue,
            }
            if head[0] & 0x80 != 0 {
                return Ok(String::from_utf8(all)?);
            }
        }
    }

    fn bytes<const N: usize>(&mut self) -> Result<[u8; N]> {
        let mut all = [0; N];
        self.reader.read_exact(&mut all)?;
        Ok(all)
    }
}

/// A message of text in one frame, as a client sends it: with a mask.
fn frame(text: &[u8]) -> Vec<u8> {
    let mut out = vec![0x80 | TEXT];
    match (u8::try_from(text.len()), u16::try_from(text.len())) {
        (Ok(short), _) if short < 126 => out.push(0x80 | short),
        (_, Ok(length)) => {
            out.push(0x80 | 126);
            out.extend(length.to_be_bytes());
        }
        _ => {
            out.push(0x80 | 127);
            out.extend((text.len() as u64).to_be_bytes());
        }
    }
    out.extend(MASK);
    out.extend(text.iter().zip(MASK.iter().cycle()).map(|(byte, mask)| byte ^ mask));
    out
}

#[cfg(test)]
mod tests {
    use std::net::TcpListener;

    use super::*;

    /// spec 004 FR6: a message goes to a browser with its length in the shortest form and a mask that is not zero, and one that comes in several frames is one.
    #[test]
    fn messages_go_in_frames() {
        let unmasked = |out: &[u8], head: usize| -> Vec<u8> {
            out[head + 4..]
                .iter()
                .zip(out[head..head + 4].iter().cycle())
                .map(|(byte, mask)| byte ^ mask)
                .collect()
        };
        for (length, head) in [
            (5, vec![0x85]),
            (125, vec![0xFD]),
            (126, vec![0xFE, 0, 126]),
            (70_000, vec![0xFF, 0, 0, 0, 0, 0, 1, 0x11, 0x70]),
        ] {
            let text = vec![b'a'; length];
            let out = frame(&text);
            assert_eq!((out[0], &out[1..=head.len()]), (0x81, &head[..]));
            assert_eq!(unmasked(&out, 1 + head.len()), text);
        }
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let server = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            while line != "\r\n" {
                line.clear();
                reader.read_line(&mut line).unwrap();
            }
            // A ping between two parts of a message.
            stream.write_all(b"HTTP/1.1 101 Switching\r\nUpgrade: websocket\r\n\r\n\x01\x02ab\x89\x00\x80\x01c\x88\x00").unwrap();
        });
        let mut socket = Socket::open(port, "/").unwrap();
        assert_eq!(socket.receive().unwrap(), "abc");
        assert!(socket.receive().is_err());
        server.join().unwrap();
    }
}
