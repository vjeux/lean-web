//! The diagnostic notation of CBOR (RFC 8949, 8), in which texts write data items: read, and put into octets without the library, so that what the library makes of the octets has something to be held against.

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

/// A data item. What an underscore says of its encoding is not in it.
#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Integer(i128),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Item>),
    Map(Vec<(Item, Item)>),
    Tag(u64, Box<Item>),
    Simple(u8),
    Float(f64),
}

/// An item from its notation, all of it.
pub fn read(text: &str) -> Result<Item> {
    let mut reader = Reader { left: text };
    let item = reader.item()?;
    reader.skip();
    ensure!(reader.left.is_empty(), "`{}` stands behind the item", reader.left);
    Ok(item)
}

pub fn hex(octets: &[u8]) -> String {
    octets.iter().map(|octet| format!("{octet:02x}")).collect()
}

/// Octets from pairs of hexadecimal digits with white space between them.
pub fn octets(digits: &str) -> Result<Vec<u8>> {
    let digits: String = digits.chars().filter(|c| !c.is_whitespace()).collect();
    ensure!(digits.len() % 2 == 0, "half an octet in `{digits}`");
    (0..digits.len())
        .step_by(2)
        .map(|at| {
            let pair = digits.get(at..at + 2).context("no digits")?;
            u8::from_str_radix(pair, 16).with_context(|| format!("`{pair}` is no octet"))
        })
        .collect()
}

struct Reader<'a> {
    left: &'a str,
}

impl<'a> Reader<'a> {
    fn skip(&mut self) {
        self.left = self.left.trim_start();
    }

    /// Whether this stands here, which is taken then.
    fn has(&mut self, sign: &str) -> bool {
        self.skip();
        match self.left.strip_prefix(sign) {
            Some(rest) => {
                self.left = rest;
                true
            }
            None => false,
        }
    }

    fn needs(&mut self, sign: &str) -> Result<()> {
        ensure!(self.has(sign), "no `{sign}` before `{}`", self.left);
        Ok(())
    }

    /// What is before a sign, which is taken as well.
    fn until(&mut self, sign: char) -> Result<&'a str> {
        let (before, rest) =
            self.left.split_once(sign).with_context(|| format!("no `{sign}` in `{}`", self.left))?;
        self.left = rest;
        Ok(before)
    }

    /// Items with commas between them, up to a sign.
    fn items(&mut self, end: &str) -> Result<Vec<Item>> {
        let mut all = Vec::new();
        self.has("_");
        while !self.has(end) {
            if !all.is_empty() {
                self.needs(",")?;
            }
            all.push(self.item()?);
        }
        Ok(all)
    }

    fn item(&mut self) -> Result<Item> {
        self.skip();
        if self.has("[") {
            return Ok(Item::Array(self.items("]")?));
        }
        if self.has("{") {
            self.has("_");
            let mut all = Vec::new();
            while !self.has("}") {
                if !all.is_empty() {
                    self.needs(",")?;
                }
                let key = self.item()?;
                self.needs(":")?;
                all.push((key, self.item()?));
            }
            return Ok(Item::Map(all));
        }
        // A string in pieces, `(_ "a", "b")`.
        if self.has("(") {
            let all = self.items(")")?;
            return all
                .into_iter()
                .try_fold(None, |before, piece| {
                    Ok(Some(match (before, piece) {
                        (None, piece @ (Item::Bytes(_) | Item::Text(_))) => piece,
                        (Some(Item::Bytes(mut all)), Item::Bytes(more)) => {
                            all.extend(more);
                            Item::Bytes(all)
                        }
                        (Some(Item::Text(all)), Item::Text(more)) => Item::Text(all + &more),
                        (_, piece) => bail!("{piece:?} is no piece of a string"),
                    }))
                })?
                .context("a string without a piece");
        }
        if self.has("h'") {
            return Ok(Item::Bytes(octets(self.until('\'')?)?));
        }
        if self.has("'") {
            return Ok(Item::Bytes(self.until('\'')?.as_bytes().to_vec()));
        }
        if self.left.starts_with('"') {
            // The escapes are those of JSON.
            let mut values = serde_json::Deserializer::from_str(self.left).into_iter::<String>();
            let own = values.next().context("no string")??;
            self.left = &self.left[values.byte_offset()..];
            return Ok(Item::Text(own));
        }
        let end = self.left.find([',', ']', '}', ')', '(', ':', ' ']).unwrap_or(self.left.len());
        let (word, rest) = self.left.split_at(end);
        self.left = rest;
        if self.left.starts_with('(') {
            self.needs("(")?;
            let inside = self.item()?;
            self.needs(")")?;
            return match (word, inside) {
                ("simple", Item::Integer(own)) => Ok(Item::Simple(u8::try_from(own)?)),
                (number, own) => Ok(Item::Tag(
                    number.parse().with_context(|| format!("the tag `{number}`"))?,
                    Box::new(own),
                )),
            };
        }
        Ok(match word {
            "false" => Item::Simple(20),
            "true" => Item::Simple(21),
            "null" => Item::Simple(22),
            "undefined" => Item::Simple(23),
            "Infinity" => Item::Float(f64::INFINITY),
            "-Infinity" => Item::Float(f64::NEG_INFINITY),
            "NaN" => Item::Float(f64::NAN),
            _ if word.contains(['.', 'e']) => {
                Item::Float(word.parse().with_context(|| format!("the number `{word}`"))?)
            }
            _ => Item::Integer(word.parse().with_context(|| format!("the number `{word}`"))?),
        })
    }
}

/// The octets of a whole number beyond those of CBOR's own types, as the tags 2 and 3 have them (RFC 8949, 3.4.3).
fn big(own: i128) -> Option<(u64, Vec<u8>)> {
    let magnitude = if own < 0 { -1 - own } else { own };
    (magnitude >= 1 << 64).then(|| {
        let all = magnitude.to_be_bytes();
        let first = all.iter().position(|octet| *octet != 0).unwrap_or(all.len());
        (if own < 0 { 3 } else { 2 }, all[first..].to_vec())
    })
}

impl Item {
    /// The same as `lean-web-crypto` says it.
    pub fn value(&self) -> Value {
        match self {
            Item::Integer(own) => match big(*own) {
                Some((tag, octets)) => json!({ "tag": tag, "content": { "bytes": hex(&octets) } }),
                None => json!({ "integer": own.to_string() }),
            },
            Item::Bytes(own) => json!({ "bytes": hex(own) }),
            Item::Text(own) => json!(own),
            Item::Array(all) => all.iter().map(Item::value).collect(),
            Item::Map(all) => {
                let pairs: Vec<Value> =
                    all.iter().map(|(key, value)| json!([key.value(), value.value()])).collect();
                json!({ "map": pairs })
            }
            Item::Tag(number, own) => json!({ "tag": number, "content": own.value() }),
            Item::Simple(own) => {
                let names = ["false", "true", "null", "undefined"];
                match own.checked_sub(20).and_then(|at| names.get(usize::from(at))) {
                    Some(name) => json!({ "simple": own, "means": name }),
                    None => json!({ "simple": own }),
                }
            }
            Item::Float(own) => json!({ "float": format!("{:016x}", own.to_bits()) }),
        }
    }

    /// The octets with the shortest heads and with lengths (RFC 8949, 4.1), the pairs of a map as they stand. Numbers with a point have none here: in how many octets they stand, a text says itself.
    pub fn encode(&self) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        match self {
            Item::Integer(own) => match big(*own) {
                Some((tag, octets)) => return Item::Tag(tag, Box::new(Item::Bytes(octets))).encode(),
                None if *own < 0 => head(1, u64::try_from(-1 - own)?, &mut out),
                None => head(0, u64::try_from(*own)?, &mut out),
            },
            Item::Bytes(own) => {
                head(2, own.len() as u64, &mut out);
                out.extend(own);
            }
            Item::Text(own) => {
                head(3, own.len() as u64, &mut out);
                out.extend(own.as_bytes());
            }
            Item::Array(all) => {
                head(4, all.len() as u64, &mut out);
                for one in all {
                    out.extend(one.encode()?);
                }
            }
            Item::Map(all) => {
                head(5, all.len() as u64, &mut out);
                for (key, value) in all {
                    out.extend(key.encode()?);
                    out.extend(value.encode()?);
                }
            }
            Item::Tag(number, own) => {
                head(6, *number, &mut out);
                out.extend(own.encode()?);
            }
            Item::Simple(own) if *own < 24 => out.push(0xe0 + own),
            Item::Simple(own) => out.extend([0xf8, *own]),
            Item::Float(own) => bail!("nothing says in how many octets {own} stands"),
        }
        Ok(out)
    }
}

/// The head of an item: its major type, and its argument in the fewest octets (RFC 8949, 3).
fn head(major: u8, argument: u64, out: &mut Vec<u8>) {
    let (info, size) = match argument {
        0..24 => (argument as u8, 0),
        24..0x100 => (24, 1),
        0x100..0x1_0000 => (25, 2),
        0x1_0000..0x1_0000_0000 => (26, 4),
        _ => (27, 8),
    };
    out.push(major << 5 | info);
    out.extend(&argument.to_be_bytes()[8 - size..]);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR6: the notation is read and put into octets as RFC 8949, 8 and 3 say, with the limits of the heads on both sides.
    #[test]
    fn notation_becomes_octets() {
        let of = |text: &str| hex(&read(text).unwrap().encode().unwrap());
        assert_eq!(of("23"), "17");
        assert_eq!(of("24"), "1818");
        assert_eq!(of("-256"), "38ff");
        assert_eq!(of("-257"), "390100");
        assert_eq!(of("18446744073709551615"), "1bffffffffffffffff");
        assert_eq!(of("18446744073709551616"), "c249010000000000000000");
        assert_eq!(of("-18446744073709551617"), "c349010000000000000000");
        assert_eq!(of("{1: 'a', -1: [h'01 02', \"\\u00fc\"]}"), "a2014161208242010262c3bc");
        assert_eq!(of("(_ h'01', h'0203')"), "43010203");
        assert_eq!(of("24(simple(255))"), "d818f8ff");
        assert_eq!(
            read("[_ 1, {_ \"a\": 1.5}]").unwrap().value(),
            json!([{ "integer": "1" }, { "map": [["a", { "float": "3ff8000000000000" }]] }])
        );
        for wrong in ["[1", "1 2", "(_ 1)", "h'0'", "simple(256)", "x"] {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }
}
