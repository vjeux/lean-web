//! The objects of a PDF (ISO 32000-1, 7.3) and how they are written.

use std::collections::BTreeMap;

use anyhow::{Result, bail, ensure};

#[derive(Clone, Debug, PartialEq)]
pub enum Object {
    Null,
    Bool(bool),
    Integer(i64),
    Real(f64),
    /// `(…)` or `<…>`.
    String(Vec<u8>),
    /// Without its `/`, and with what `#xx` stands for.
    Name(String),
    Array(Vec<Object>),
    Dictionary(Dictionary),
    Stream(Stream),
    /// `12 0 R`, by the number of the object.
    Reference(u32),
    /// A word that is no object: an operator in the contents of a page.
    Word(String),
}

pub type Dictionary = BTreeMap<String, Object>;

#[derive(Clone, Debug, PartialEq)]
pub struct Stream {
    pub dictionary: Dictionary,
    /// Where its bytes begin in the file.
    pub at: usize,
    /// The number and the generation of its object, by which it is encrypted.
    pub of: (u32, u16),
}

impl Object {
    pub fn integer(&self) -> Option<i64> {
        match self {
            Object::Integer(n) => Some(*n),
            // Some writers give `612.0`.
            Object::Real(x) if x.fract() == 0.0 && x.abs() < 1e15 => Some(*x as i64),
            _ => None,
        }
    }

    pub fn number(&self) -> Option<f64> {
        match self {
            Object::Integer(n) => Some(*n as f64),
            Object::Real(x) => Some(*x),
            _ => None,
        }
    }

    pub fn name(&self) -> Option<&str> {
        match self {
            Object::Name(name) => Some(name),
            _ => None,
        }
    }

    pub fn string(&self) -> Option<&[u8]> {
        match self {
            Object::String(bytes) => Some(bytes),
            _ => None,
        }
    }

    pub fn array(&self) -> Option<&[Object]> {
        match self {
            Object::Array(all) => Some(all),
            _ => None,
        }
    }

    /// The entries of a dictionary, or those of a stream.
    pub fn dictionary(&self) -> Option<&Dictionary> {
        match self {
            Object::Dictionary(entries) => Some(entries),
            Object::Stream(stream) => Some(&stream.dictionary),
            _ => None,
        }
    }
}

/// White space (7.2.2, table 1).
pub fn is_space(b: u8) -> bool {
    matches!(b, 0 | b'\t' | b'\n' | 0x0C | b'\r' | b' ')
}

/// What ends a word besides white space (7.2.2, table 2).
fn is_delimiter(b: u8) -> bool {
    matches!(b, b'(' | b')' | b'<' | b'>' | b'[' | b']' | b'{' | b'}' | b'/' | b'%')
}

/// A position in bytes that are written as PDF has them.
#[derive(Clone)]
pub struct Reader<'a> {
    pub bytes: &'a [u8],
    pub at: usize,
}

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8], at: usize) -> Reader<'a> {
        Reader { bytes, at }
    }

    pub fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    /// Go over white space and comments.
    pub fn space(&mut self) {
        while let Some(b) = self.peek() {
            if is_space(b) {
                self.at += 1;
            } else if b == b'%' {
                while self.peek().is_some_and(|b| b != b'\n' && b != b'\r') {
                    self.at += 1;
                }
            } else {
                break;
            }
        }
    }

    /// The letters up to the next white space or delimiter.
    fn word(&mut self) -> &'a [u8] {
        let start = self.at;
        while self.peek().is_some_and(|b| !is_space(b) && !is_delimiter(b)) {
            self.at += 1;
        }
        &self.bytes[start..self.at]
    }

    /// Go over `word`, if it is what comes next.
    pub fn eat(&mut self, word: &str) -> bool {
        self.space();
        let is_here = self.bytes[self.at.min(self.bytes.len())..].starts_with(word.as_bytes());
        self.at += if is_here { word.len() } else { 0 };
        is_here
    }

    /// The next object, or nothing at the end.
    pub fn next(&mut self) -> Result<Option<Object>> {
        self.space();
        let Some(first) = self.peek() else { return Ok(None) };
        Ok(Some(match first {
            b'/' => Object::Name(self.name()?),
            b'(' => Object::String(self.literal()?),
            b'<' if self.bytes.get(self.at + 1) == Some(&b'<') => {
                self.at += 2;
                Object::Dictionary(self.entries()?)
            }
            b'<' => Object::String(self.hexadecimal()?),
            b'[' => {
                self.at += 1;
                let mut all = Vec::new();
                loop {
                    self.space();
                    if self.peek() == Some(b']') {
                        self.at += 1;
                        break;
                    }
                    let start = self.at;
                    let Some(object) = self.next()? else { bail!("an array without an end at {start}") };
                    all.push(object);
                }
                Object::Array(all)
            }
            b'{' | b'}' => {
                self.at += 1;
                Object::Word(char::from(first).to_string())
            }
            b')' | b'>' | b']' => bail!("`{}` with nothing before it, at {}", char::from(first), self.at),
            _ => self.number_or_word()?,
        }))
    }

    fn entries(&mut self) -> Result<Dictionary> {
        let mut entries = Dictionary::new();
        loop {
            if self.eat(">>") {
                return Ok(entries);
            }
            let at = self.at;
            let key = self.next()?;
            let Some(Object::Name(key)) = key else { bail!("no name in a dictionary at {at}: {key:?}") };
            let Some(value) = self.next()? else { bail!("`{key}` without a value at {at}") };
            // An entry with `null` is none (7.3.7).
            if value != Object::Null {
                entries.insert(key, value);
            }
        }
    }

    fn name(&mut self) -> Result<String> {
        self.at += 1;
        let word = self.word();
        let mut bytes = Vec::with_capacity(word.len());
        let mut i = 0;
        while i < word.len() {
            let code = word
                .get(i + 1..i + 3)
                .filter(|_| word[i] == b'#')
                .and_then(|two| Some(digit(two[0])? << 4 | digit(two[1])?));
            bytes.push(code.unwrap_or(word[i]));
            i += if code.is_some() { 3 } else { 1 };
        }
        // Names of fonts can have letters of an old code.
        Ok(String::from_utf8(bytes).unwrap_or_else(|e| e.into_bytes().into_iter().map(char::from).collect()))
    }

    /// `(…)`: brackets inside of it are there in pairs, or behind a backslash (7.3.4.2).
    fn literal(&mut self) -> Result<Vec<u8>> {
        let start = self.at;
        self.at += 1;
        let mut out = Vec::new();
        let mut depth = 1;
        loop {
            let Some(b) = self.peek() else { bail!("a string without an end at {start}") };
            self.at += 1;
            match b {
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(out);
                    }
                }
                b'\\' => {
                    let Some(next) = self.peek() else { bail!("a string without an end at {start}") };
                    self.at += 1;
                    match next {
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'b' => out.push(8),
                        b'f' => out.push(12),
                        b'0'..=b'7' => {
                            let mut code = u32::from(next - b'0');
                            for _ in 0..2 {
                                let Some(more @ b'0'..=b'7') = self.peek() else { break };
                                code = code * 8 + u32::from(more - b'0');
                                self.at += 1;
                            }
                            // Three digits can be more than a byte: only the lower eight bits count (7.3.4.2, table 3).
                            out.push((code & 0xFF) as u8);
                        }
                        b'\r' => self.at += usize::from(self.peek() == Some(b'\n')),
                        b'\n' => {}
                        other => out.push(other),
                    }
                    continue;
                }
                // However a line ends, it is one 0x0A in the string (7.3.4.2).
                b'\r' => {
                    self.at += usize::from(self.peek() == Some(b'\n'));
                    out.push(b'\n');
                    continue;
                }
                _ => {}
            }
            out.push(b);
        }
    }

    fn hexadecimal(&mut self) -> Result<Vec<u8>> {
        let start = self.at;
        self.at += 1;
        let mut digits = Vec::new();
        loop {
            let Some(b) = self.peek() else { bail!("a string without an end at {start}") };
            self.at += 1;
            if b == b'>' {
                break;
            }
            if !is_space(b) {
                let Some(value) = digit(b) else { bail!("no hexadecimal digit at {}", self.at - 1) };
                digits.push(value);
            }
        }
        // Where a digit is missing at the end, it is 0 (7.3.4.3).
        Ok(digits.chunks(2).map(|two| two[0] << 4 | two.get(1).copied().unwrap_or(0)).collect())
    }

    fn number_or_word(&mut self) -> Result<Object> {
        let word = String::from_utf8_lossy(self.word()).into_owned();
        ensure!(!word.is_empty(), "nothing that is known at {}", self.at);
        if word.bytes().all(|b| matches!(b, b'0'..=b'9' | b'+' | b'-' | b'.')) {
            if let Ok(n) = word.parse::<i64>() {
                return Ok(self.reference(n).unwrap_or(Object::Integer(n)));
            }
            if let Ok(x) = word.parse::<f64>() {
                return Ok(Object::Real(x));
            }
        }
        Ok(match word.as_str() {
            "true" => Object::Bool(true),
            "false" => Object::Bool(false),
            "null" => Object::Null,
            _ => Object::Word(word),
        })
    }

    /// `12 0 R`, where `12` was read.
    fn reference(&mut self, number: i64) -> Option<Object> {
        let start = self.at;
        let mut generation = || {
            self.space();
            let digits = self.word();
            (!digits.is_empty() && digits.len() < 6 && digits.iter().all(u8::is_ascii_digit)).then_some(())?;
            self.space();
            (self.word() == b"R").then_some(())
        };
        let is_one = generation().is_some();
        if !is_one {
            self.at = start;
        }
        is_one.then(|| u32::try_from(number).ok().map(Object::Reference)).flatten()
    }
}

fn digit(b: u8) -> Option<u8> {
    char::from(b).to_digit(16).map(|value| value as u8)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(text: &str) -> Vec<Object> {
        let mut reader = Reader::new(text.as_bytes(), 0);
        std::iter::from_fn(|| reader.next().unwrap()).collect()
    }

    /// spec 004 FR25: every kind of object is read, as ISO 32000-1 writes it.
    #[test]
    fn objects_are_read() {
        use Object::{Array, Bool, Integer, Name, Null, Real, Reference, String, Word};
        assert_eq!(
            all("true null 12 -3 +17 4. -.002 /Name1 /A#20B#C3#A9 % a comment\n 12 0 R 12 0 Rx"),
            [
                Bool(true),
                Null,
                Integer(12),
                Integer(-3),
                Integer(17),
                Real(4.0),
                Real(-0.002),
                Name("Name1".into()),
                Name("A Bé".into()),
                Reference(12),
                Integer(12),
                Integer(0),
                Word("Rx".into()),
            ]
        );
        assert_eq!(
            all(r"(a(b)c\)\\\n\101\1015\7) <48 65 6C6> (a\
b)"),
            [String(b"a(b)c)\\\nAA5\x07".to_vec()), String(b"Hel`".to_vec()), String(b"ab".to_vec())]
        );
        let entries = [("K".to_string(), Array(vec![Integer(1), Name("X".into())]))];
        assert_eq!(all("<</K [1/X] /Gone null>>"), [Object::Dictionary(entries.into())]);
    }

    /// spec 004 FR25: what is cut short is an error, and no object that somebody has to guess.
    #[test]
    fn what_has_no_end_is_refused() {
        for text in ["(a(b)", "<48", "[1 2", "<</K 1", "<</K>>", "<<1 2>>", ")", "<4G>"] {
            assert!(Reader::new(text.as_bytes(), 0).next().is_err(), "{text}");
        }
    }
}
