//! A server of WebSocket that says what the steps of a script have, right or wrong, and writes down in words what its client sends.

use std::io::{BufRead as _, BufReader, Write as _};
use std::net::{Ipv4Addr, Shutdown, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use serde_json::json;

/// How long a step waits for the connection that it is for.
const PATIENCE: Duration = Duration::from_secs(5);

/// The bytes of a step: `8105 48656c6c6f`, and `00*126` for the same byte many times.
pub fn bytes_of(words: &str) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    for word in words.split_whitespace() {
        let (digits, times) = word.split_once('*').map_or((word, Ok(1)), |(own, times)| (own, times.parse()));
        let byte = |at: usize| u8::from_str_radix(digits.get(at..at + 2)?, 16).ok();
        let own: Option<Vec<u8>> = (0..digits.len()).step_by(2).map(byte).collect();
        let own = own.with_context(|| format!("`{word}` is no bytes"))?;
        let times: usize = times.with_context(|| format!("`{word}` has no number"))?;
        out.extend(own.repeat(times));
    }
    Ok(out)
}

/// Bytes in words: many of the same one are `00*126`.
pub fn words_of(own: &[u8]) -> String {
    match own {
        [first, rest @ ..] if rest.len() >= 32 && rest.iter().all(|byte| byte == first) => {
            format!("{first:02x}*{}", own.len())
        }
        _ => own.iter().map(|byte| format!("{byte:02x}")).collect(),
    }
}

/// SHA-1 (FIPS 180-4), for the answer to a key.
fn sha1(message: &[u8]) -> [u8; 20] {
    let mut state: [u32; 5] = [0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0];
    let mut padded = message.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend((message.len() as u64 * 8).to_be_bytes());
    for block in padded.as_chunks::<64>().0 {
        let mut words: Vec<u32> =
            block.as_chunks::<4>().0.iter().map(|own| u32::from_be_bytes(*own)).collect();
        for t in 16..80 {
            words.push((words[t - 3] ^ words[t - 8] ^ words[t - 14] ^ words[t - 16]).rotate_left(1));
        }
        let [mut a, mut b, mut c, mut d, mut e] = state;
        for (t, word) in words.iter().enumerate() {
            let (mixed, constant) = match t / 20 {
                0 => (b & c | !b & d, 0x5a82_7999),
                1 => (b ^ c ^ d, 0x6ed9_eba1),
                2 => (b & c | b & d | c & d, 0x8f1b_bcdc),
                _ => (b ^ c ^ d, 0xca62_c1d6),
            };
            let next = a.rotate_left(5).wrapping_add(mixed).wrapping_add(e).wrapping_add(constant);
            (e, d, c, b, a) = (d, c, b.rotate_left(30), a, next.wrapping_add(*word));
        }
        for (own, new) in state.iter_mut().zip([a, b, c, d, e]) {
            *own = own.wrapping_add(new);
        }
    }
    let mut out = [0; 20];
    for (place, own) in out.iter_mut().zip(state.iter().flat_map(|own| own.to_be_bytes())) {
        *place = own;
    }
    out
}

fn base64(own: &[u8]) -> String {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for three in own.chunks(3) {
        let bits =
            three.iter().enumerate().fold(0, |bits, (i, byte)| bits | u32::from(*byte) << (16 - 8 * i));
        for i in 0..4 {
            let digit = char::from(DIGITS[(bits >> (18 - 6 * i) & 63) as usize]);
            out.push(if i <= three.len() { digit } else { '=' });
        }
    }
    out
}

/// What goes into `Sec-WebSocket-Accept` for a key (RFC 6455, 4.2.2).
pub fn accept(key: &str) -> String {
    base64(&sha1(format!("{key}258EAFA5-E914-47DA-95CA-C5AB0DC85B11").as_bytes()))
}

/// What the server does in a step.
#[derive(Debug, PartialEq, Eq)]
pub enum Does {
    Sends(Vec<u8>),
    Ends,
}

/// What a step of the server is for a client with this handshake: `accept` is a right answer, with more fields behind it or others, `head` the lines of any answer, with `{accept}` for what the key asks for, `end` the end of
/// the connection, and all else bytes.
pub fn does(head: &[String], step: &str) -> Result<Does> {
    let (word, rest) = step.split_once(' ').unwrap_or((step, ""));
    let lines =
        |own: &str| own.split(" | ").filter(|own| !own.is_empty()).map(str::to_string).collect::<Vec<_>>();
    let lines = match word {
        "accept" => {
            let more = lines(rest);
            let mut all = vec!["HTTP/1.1 101 Switching Protocols".to_string()];
            for own in ["Upgrade: websocket", "Connection: Upgrade", "Sec-WebSocket-Accept: {accept}"] {
                let name = own.split(':').next().unwrap_or("").to_ascii_lowercase();
                if !more.iter().any(|line| line.to_ascii_lowercase().starts_with(&format!("{name}:"))) {
                    all.push(own.to_string());
                }
            }
            all.extend(more);
            all
        }
        "head" => lines(rest),
        "end" => return Ok(Does::Ends),
        _ => return Ok(Does::Sends(bytes_of(step)?)),
    };
    let key = head.iter().find_map(|line| {
        let (name, value) = line.split_once(':')?;
        name.eq_ignore_ascii_case("Sec-WebSocket-Key").then(|| value.trim().to_string())
    });
    let right = accept(&key.unwrap_or_default());
    let text: String = lines.iter().map(|line| format!("{}\r\n", line.replace("{accept}", &right))).collect();
    Ok(Does::Sends(format!("{text}\r\n").chars().map(|own| own as u8).collect()))
}

/// The next frame of a client, in words, and how many bytes it has: `text Hello`, `more+ 6c` for a part that is not the last, `close 1000 bye`. One that is not masked is called so. None when it is not whole.
pub fn frame(bytes: &[u8]) -> Option<(String, usize)> {
    let [first, second, ..] = *bytes else { return None };
    let number = |from: usize, count: usize| -> Option<usize> {
        Some(bytes.get(from..from + count)?.iter().fold(0, |n, byte| n << 8 | usize::from(*byte)))
    };
    let (length, at) = match second & 0x7f {
        126 => (number(2, 2)?, 4),
        127 => (number(2, 8)?, 10),
        own => (usize::from(own), 2),
    };
    let is_masked = second & 0x80 != 0;
    let (mask, at) = if is_masked { (bytes.get(at..at + 4)?, at + 4) } else { (&[0; 4][..], at) };
    let data: Vec<u8> =
        bytes.get(at..at + length)?.iter().zip(mask.iter().cycle()).map(|(own, mask)| own ^ mask).collect();
    let text = |own: &[u8]| String::from_utf8_lossy(own).into_owned();
    let plus = if first & 0x80 == 0 { "+" } else { "" };
    let word = match (first & 0xf, &data[..]) {
        (0, own) => format!("more{plus} {}", words_of(own)),
        (1, own) if own.len() > 32 && own.iter().all(|byte| *byte == own[0]) => {
            format!("text{plus} {}*{}", char::from(own[0]), own.len())
        }
        (1, own) => format!("text{plus} {}", text(own)),
        (2, own) => format!("binary{plus} {}", words_of(own)),
        (8, []) => "close".to_string(),
        (8, [a, b, reason @ ..]) => format!("close {} {}", u16::from_be_bytes([*a, *b]), text(reason)),
        (9, own) => format!("ping{plus} {}", words_of(own)),
        (10, own) => format!("pong{plus} {}", words_of(own)),
        (other, own) => format!("{other}{plus} {}", words_of(own)),
    };
    let strange = first >> 4 & 7;
    let strange = if strange == 0 { String::new() } else { format!("rsv{strange} ") };
    Some((format!("{}{strange}{}", if is_masked { "" } else { "unmasked " }, word.trim_end()), at + length))
}

/// What is there of the client's connection.
#[derive(Default)]
struct Seen {
    stream: Option<TcpStream>,
    /// The first line and the fields of the client's request.
    head: Vec<String>,
    frames: Vec<String>,
    /// The server has closed the connection itself.
    has_ended: bool,
}

/// A server for one script.
pub struct Server {
    pub port: u16,
    seen: Arc<(Mutex<Seen>, Condvar)>,
}

impl Server {
    pub fn start(steps: Vec<String>) -> Result<Server> {
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).context("listening on 127.0.0.1")?;
        let port = listener.local_addr()?.port();
        let seen: Arc<(Mutex<Seen>, Condvar)> = Arc::default();
        let (of, steps) = (Arc::clone(&seen), Arc::new(steps));
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let (of, steps) = (Arc::clone(&of), Arc::clone(&steps));
                // A connection on which nobody asks for anything must not keep the others waiting. What goes wrong on one is the client's, which sees it.
                std::thread::spawn(move || drop(serve(stream, &of, &steps)));
            }
        });
        Ok(Server { port, seen })
    }

    /// The first line of the client's request, and its fields.
    pub fn head(&self) -> Vec<String> {
        self.seen.0.lock().unwrap_or_else(PoisonError::into_inner).head.clone()
    }
}

/// One connection: the client's, or a question of the page.
fn serve(mut stream: TcpStream, seen: &Arc<(Mutex<Seen>, Condvar)>, steps: &[String]) -> Result<()> {
    let mut reader = BufReader::new(stream.try_clone()?);
    let mut head = Vec::new();
    loop {
        let mut line = Vec::new();
        reader.read_until(b'\n', &mut line)?;
        let line: String = line.iter().copied().map(char::from).collect();
        match line.trim_end() {
            "" => break,
            own => head.push(own.to_string()),
        }
    }
    // A browser opens a connection before it knows what for.
    let Some(path) = head.first().and_then(|line| line.split(' ').nth(1)).map(str::to_string) else {
        return Ok(());
    };
    let Some(asked) = path.strip_prefix("/-/") else {
        let mut all = seen.0.lock().unwrap_or_else(PoisonError::into_inner);
        (all.stream, all.head) = (Some(stream), head);
        seen.1.notify_all();
        drop(all);
        read(&mut reader, seen);
        return Ok(());
    };
    let said = match asked.split_once('/') {
        Some(("step", number)) => {
            let all = seen.0.lock().unwrap_or_else(PoisonError::into_inner);
            let waits = |own: &mut Seen| own.stream.is_none();
            let (mut all, _) =
                seen.1.wait_timeout_while(all, PATIENCE, waits).unwrap_or_else(PoisonError::into_inner);
            let step = steps.get(number.parse::<usize>()?).context("no such step")?;
            let does = does(&all.head, step.strip_prefix("< ").unwrap_or(step))?;
            all.has_ended |= does == Does::Ends;
            let stream = all.stream.as_mut().context("the client has not come")?;
            match does {
                // A client that has gone has seen enough.
                Does::Sends(bytes) => drop(stream.write_all(&bytes)),
                Does::Ends => drop(stream.shutdown(Shutdown::Both)),
            }
            String::new()
        }
        _ => json!({ "server": seen.0.lock().unwrap_or_else(PoisonError::into_inner).frames }).to_string(),
    };
    let head = format!(
        "HTTP/1.1 200 OK\r\nAccess-Control-Allow-Origin: *\r\nCache-Control: no-store\r\nConnection: close\r\nContent-Length: {}\r\n\r\n",
        said.len()
    );
    stream.write_all(head.as_bytes())?;
    Ok(stream.write_all(said.as_bytes())?)
}

/// What the client sends, frame by frame, until it ends the connection.
fn read(reader: &mut impl std::io::Read, seen: &(Mutex<Seen>, Condvar)) {
    let (mut all, mut piece) = (Vec::new(), vec![0; 1 << 16]);
    loop {
        let count = reader.read(&mut piece).unwrap_or(0);
        all.extend_from_slice(&piece[..count]);
        let mut seen = seen.0.lock().unwrap_or_else(PoisonError::into_inner);
        while let Some((word, size)) = frame(&all) {
            seen.frames.push(word);
            all.drain(..size);
        }
        if count == 0 {
            if !seen.has_ended {
                seen.frames.push("end".to_string());
            }
            return;
        }
    }
}

/// A reason that a client gives of its own accord is its own business: only one that stands in the script is left in what it has sent.
pub fn without_own_reasons(frames: Vec<String>, steps: &[String]) -> Result<Vec<String>> {
    let mut known = Vec::new();
    for step in steps {
        if let Some(own) = step.strip_prefix("> close ") {
            known.push(own.split_once(' ').map_or(String::new(), |(_, reason)| reason.to_string()));
        } else if let Some(own) = step.strip_prefix("< 88")
            && let Ok(bytes) = bytes_of(&format!("88{own}"))
        {
            known.push(String::from_utf8_lossy(bytes.get(4..).unwrap_or_default()).into_owned());
        }
    }
    let one = |frame: String| match frame.strip_prefix("close ").and_then(|own| own.split_once(' ')) {
        Some((code, reason)) if !known.iter().any(|own| own == reason) => format!("close {code}"),
        _ => frame,
    };
    if steps.iter().any(|step| !step.starts_with("< ") && !step.starts_with("> ")) {
        bail!("a step begins with `<` or `>`: {steps:?}");
    }
    Ok(frames.into_iter().map(one).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR14: the answer to the key of RFC 6455, 1.3, and bytes in words and back.
    #[test]
    fn a_key_has_its_answer() {
        assert_eq!(accept("dGhlIHNhbXBsZSBub25jZQ=="), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
        assert_eq!(bytes_of("81 05 48656c6c6f").unwrap(), b"\x81\x05Hello");
        assert_eq!(words_of(&bytes_of("00*126").unwrap()), "00*126");
        assert_eq!(words_of(b"\x01\x02"), "0102");
    }

    /// spec 069 FR14: a reason that nobody in the script gave is left out.
    #[test]
    fn a_reason_of_ones_own_is_left_out() {
        let steps = ["< accept".to_string(), "> close 1000 bye".to_string()];
        let frames = vec!["close 1000 bye".to_string(), "close 1002 why".to_string(), "text a b".to_string()];
        assert_eq!(
            without_own_reasons(frames, &steps).unwrap(),
            ["close 1000 bye", "close 1002", "text a b"]
        );
    }
}
