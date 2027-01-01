//! The notation in which RFC 9881 and RFC 9935 print their keys and certificates a second time: the elements of DER by the names of their types, `SEQUENCE { INTEGER { 0 } … }`, with their contents as numbers, strings, or octets in
//! hexadecimal digits between two backquotes. What is made of it here knows nothing of the library, so that it can be held to the block in PEM above it.

use anyhow::{Context as _, Result, bail, ensure};

/// The types by their names with their tags.
const TYPES: [(&str, u8); 10] = [
    ("BOOLEAN", 0x01),
    ("INTEGER", 0x02),
    ("BIT_STRING", 0x03),
    ("OCTET_STRING", 0x04),
    ("OBJECT_IDENTIFIER", 0x06),
    ("PrintableString", 0x13),
    ("UTCTime", 0x17),
    ("SEQUENCE", 0x30),
    ("SET", 0x31),
    ("[0 PRIMITIVE]", 0x80),
];

/// The octets that a text in this notation stands for. Its lines are those of a document: a string of octets can go on in the next one.
pub fn octets(own: &str) -> Result<Vec<u8>> {
    let mut reader = Reader { rest: own };
    let all = reader.elements(0)?;
    reader.space();
    ensure!(reader.rest.is_empty(), "`{}` is left", reader.rest.chars().take(20).collect::<String>());
    Ok(all)
}

/// An element of DER with its tag and its length, and what is inside of it.
pub struct Element<'a> {
    pub whole: &'a [u8],
    pub inside: &'a [u8],
}

/// The elements that stand behind each other in some octets, or `None` where a length doesn't fit.
fn elements(mut own: &[u8]) -> Option<Vec<Element<'_>>> {
    let mut all = Vec::new();
    while !own.is_empty() {
        let first = usize::from(*own.get(1)?);
        let more = first.saturating_sub(128);
        let size = if first < 128 {
            first
        } else {
            own.get(2..2 + more)?.iter().fold(0, |n, octet| n << 8 | usize::from(*octet))
        };
        let end = 2 + more + size;
        all.push(Element { whole: own.get(..end)?, inside: own.get(2 + more..end)? });
        own = &own[end..];
    }
    Some(all)
}

/// The element at a place: the number of one among those that stand behind each other, then of one inside of that, and so on.
pub fn at<'a>(own: &'a [u8], path: &[usize]) -> Option<Element<'a>> {
    let (first, rest) = path.split_first()?;
    let one = elements(own)?.into_iter().nth(*first)?;
    if rest.is_empty() { Some(one) } else { at(one.inside, rest) }
}

struct Reader<'a> {
    rest: &'a str,
}

impl<'a> Reader<'a> {
    /// Past spaces, lines and remarks.
    fn space(&mut self) {
        loop {
            self.rest = self.rest.trim_start();
            match self.rest.strip_prefix('#') {
                Some(remark) => self.rest = remark.find('\n').map_or("", |end| &remark[end..]),
                None => return,
            }
        }
    }

    /// Up to a sign, which is read, too.
    fn until(&mut self, end: char) -> Result<&'a str> {
        let (own, rest) = self.rest.split_once(end).with_context(|| format!("no `{end}`"))?;
        self.rest = rest;
        Ok(own)
    }

    /// What stands up to a closing brace, or to the end. `tag` is that of the element around it, which says what a number is.
    fn elements(&mut self, tag: u8) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        loop {
            self.space();
            if self.rest.is_empty() || self.rest.starts_with('}') {
                return Ok(out);
            }
            if let Some(rest) = self.rest.strip_prefix("b`") {
                self.rest = rest;
                out.extend(bits(self.until('`')?)?);
            } else if let Some(rest) = self.rest.strip_prefix('`') {
                self.rest = rest;
                out.extend(hexadecimal(self.until('`')?)?);
            } else if let Some(rest) = self.rest.strip_prefix('"') {
                self.rest = rest;
                out.extend(self.until('"')?.as_bytes());
            } else if let Some(rest) = self.rest.strip_prefix("TRUE") {
                self.rest = rest;
                out.push(0xff);
            } else if self.rest.starts_with(|sign: char| sign.is_ascii_digit()) {
                let end = self
                    .rest
                    .find(|sign: char| !sign.is_ascii_digit() && sign != '.')
                    .unwrap_or(self.rest.len());
                let (number, rest) = self.rest.split_at(end);
                self.rest = rest;
                out.extend(numbers(number, tag)?);
            } else {
                let name = self.until('{')?.trim();
                let tag = match TYPES.iter().find(|(own, _)| *own == name) {
                    Some((_, tag)) => *tag,
                    // `[3]` has elements in it, but for who says otherwise.
                    None => 0xa0 | context(name)?,
                };
                let inside = self.elements(tag)?;
                self.until('}')?;
                out.push(tag);
                out.extend(length(inside.len()));
                out.extend(inside);
            }
        }
    }
}

/// The number of a tag such as `[3]`.
fn context(name: &str) -> Result<u8> {
    let number =
        name.strip_prefix('[').and_then(|name| name.strip_suffix(']')).and_then(|own| own.parse::<u8>().ok());
    number.filter(|number| *number < 31).with_context(|| format!("no type `{name}`"))
}

/// The length of contents, in the shortest form.
fn length(size: usize) -> Vec<u8> {
    if size < 128 {
        return vec![size as u8];
    }
    let own: Vec<u8> = size.to_be_bytes().into_iter().skip_while(|octet| *octet == 0).collect();
    [vec![0x80 | own.len() as u8], own].concat()
}

/// The bits of a string, whose first octet says how many of the last one are none of it.
fn bits(own: &str) -> Result<Vec<u8>> {
    ensure!(own.bytes().all(|bit| bit == b'0' || bit == b'1'), "the bits `{own}`");
    let unused = (8 - own.len() % 8) % 8;
    let padded = format!("{own}{}", "0".repeat(unused));
    let octets = (0..padded.len() / 8).map(|i| Ok(u8::from_str_radix(&padded[8 * i..8 * i + 8], 2)?));
    Ok([vec![unused as u8], octets.collect::<Result<Vec<u8>>>()?].concat())
}

fn hexadecimal(own: &str) -> Result<Vec<u8>> {
    let digits: String = own.split_whitespace().collect();
    ensure!(digits.len() % 2 == 0, "half an octet");
    (0..digits.len() / 2).map(|i| Ok(u8::from_str_radix(&digits[2 * i..2 * i + 2], 16)?)).collect()
}

/// A number of an INTEGER below 128, or those of an object identifier.
fn numbers(own: &str, tag: u8) -> Result<Vec<u8>> {
    let all = own.split('.').map(|one| Ok(one.parse::<u32>()?)).collect::<Result<Vec<u32>>>()?;
    match (tag, &all[..]) {
        (0x02, [one]) if *one < 128 => Ok(vec![*one as u8]),
        (0x06, [first, second, rest @ ..]) => {
            let mut out = Vec::new();
            for number in [first * 40 + second].iter().chain(rest) {
                let groups: Vec<u8> = (0..5)
                    .rev()
                    .map(|i| (number >> (7 * i) & 0x7f) as u8)
                    .skip_while(|group| *group == 0)
                    .collect();
                let last = groups.len().saturating_sub(1);
                out.extend(
                    groups.iter().enumerate().map(|(i, group)| if i < last { group | 0x80 } else { *group }),
                );
                out.extend(groups.is_empty().then_some(0));
            }
            Ok(out)
        }
        _ => bail!("the number {own} in an element with the tag {tag:02x}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(own: &str) -> String {
        octets(own).unwrap().iter().map(|octet| format!("{octet:02x}")).collect()
    }

    /// spec 063 FR8: the notation by what X.690 says of each element, and what is none of it.
    #[test]
    fn elements_become_octets() {
        assert_eq!(
            hex("SEQUENCE { INTEGER { 0 } OBJECT_IDENTIFIER { 2.16.840.1.101.3.4.3.17 } }"),
            "300e020100060960864801650304 0311".replace(' ', "")
        );
        assert_eq!(
            hex("OCTET_STRING {\n  # a remark {\n  [0 PRIMITIVE] { `00 01\n 0203` }\n}"),
            "0406800400010203"
        );
        assert_eq!(hex("[3] { BOOLEAN { TRUE } }"), "a3030101ff");
        assert_eq!(hex("BIT_STRING { b`1000011` }"), "03020186");
        assert_eq!(hex("BIT_STRING { `00` `ff` }"), "030200ff");
        assert_eq!(hex("UTCTime { \"200203043210Z\" }"), "170d3230303230333034333231305a");
        assert_eq!(hex("OBJECT_IDENTIFIER { 1.2.840.0 }"), "06042a864800");
        assert_eq!(&hex(&format!("OCTET_STRING {{ `{}` }}", "ab".repeat(300)))[..10], "0482012cab");
        let own = octets("SEQUENCE { INTEGER { 7 } SEQUENCE { BOOLEAN { TRUE } } }").unwrap();
        assert_eq!(at(&own, &[0, 1, 0]).unwrap().inside, [0xff]);
        assert_eq!(at(&own, &[0, 1]).unwrap().whole, [0x30, 3, 1, 1, 0xff]);
        assert!(at(&own, &[0, 2]).is_none() && at(&own[..5], &[0]).is_none());
        for wrong in [
            "SEQUENCE {",
            "}",
            "NOTHING { }",
            "INTEGER { 300 }",
            "OCTET_STRING { `0` }",
            "SEQUENCE { 1 }",
            "[31] { }",
        ] {
            assert!(octets(wrong).is_err(), "{wrong}");
        }
    }
}
