//! What a browser writes of QPACK (RFC 9204) to a server whose table has no room: literals, and places of the static table.

use anyhow::{Context as _, Result, bail, ensure};

/// The static table (RFC 9204, A), a field in each line.
const STATIC: &str = include_str!("static.txt");

/// How many bits each byte has in the code of HPACK's strings, and the end of a string at last, as digits to the base of 36. The bits follow from that: those of one size are in the order of the bytes, and behind those of a smaller size (RFC 7541, B).
const SIZES: &str = "dnsssssssoussussssssssusssssssss6aacd68baa8b8666555666666678f6cad67777777777777777777777878djde6f56565666577666567655677777fbedskmkkmmmnmnnnnnonoomnonnnnlmnmnnomlkmmnnlnmmolmnnllmlnmnnkmmmnmmnqqkjmnmpqqqrrqopjlqrrqrollqqsrrrkoklmllnmmppooqnqrqqrrrrrsrrrrrqu";

/// The static table, and the code of HPACK's strings: for each byte, and at last the end of a string, its bits and how many they are.
pub struct Strings {
    table: Vec<(String, String)>,
    code: Vec<(u32, u32)>,
}

impl Strings {
    pub fn new() -> Result<Strings> {
        let field = |line: &str| {
            let (name, value) = line[1..].split_once(':').with_context(|| format!("`{line}`"))?;
            Ok((format!("{}{name}", &line[..1]), value.trim_start().to_string()))
        };
        let sizes: Vec<u32> = SIZES.chars().filter_map(|own| own.to_digit(36)).collect();
        let (mut next, mut code) = (0, vec![(0, 0); sizes.len()]);
        for size in 1..=30 {
            next <<= 1;
            for (own, _) in code.iter_mut().zip(&sizes).filter(|(_, own)| **own == size) {
                *own = (next, size);
                next += 1;
            }
        }
        Ok(Strings { table: STATIC.lines().map(field).collect::<Result<_>>()?, code })
    }

    fn unpacked(&self, own: &[u8]) -> Result<Vec<u8>> {
        let (mut out, mut bits, mut size) = (Vec::new(), 0u32, 0u32);
        for byte in own {
            for at in (0..8).rev() {
                (bits, size) = (bits << 1 | u32::from(byte >> at & 1), size + 1);
                if let Some(symbol) = self.code.iter().position(|code| *code == (bits, size)) {
                    out.push(u8::try_from(symbol).context("the end of a string")?);
                    (bits, size) = (0, 0);
                }
            }
        }
        ensure!(size < 8 && bits + 1 == 1 << size, "no padding");
        Ok(out)
    }

    /// The fields of a section.
    pub fn section(&self, own: &[u8]) -> Result<Vec<(String, String)>> {
        let mut rest = own;
        let (required, _) = (number(&mut rest, 8)?, number(&mut rest, 7)?);
        ensure!(required == 0, "the section needs the dynamic table");
        let mut out = Vec::new();
        while let Some(first) = rest.first().copied() {
            let of = |index: usize| self.table.get(index).cloned().context("a place of the static table");
            out.push(match first {
                0xc0.. => of(number(&mut rest, 6)?)?,
                0x50..0x60 | 0x70..0x80 => (of(number(&mut rest, 4)?)?.0, self.string(&mut rest, 7)?),
                0x20..0x40 => (self.string(&mut rest, 3)?, self.string(&mut rest, 7)?),
                _ => bail!("the section names the dynamic table"),
            });
        }
        Ok(out)
    }

    /// A string whose length has `bits` bits in its first byte, behind the one that says whether it is in the code.
    fn string(&self, rest: &mut &[u8], bits: u32) -> Result<String> {
        let is_packed = rest.first().context("a string")? >> bits & 1 == 1;
        let size = number(rest, bits)?;
        let data = rest.get(..size).context("a whole string")?;
        *rest = &rest[size..];
        let bytes = if is_packed { self.unpacked(data)? } else { data.to_vec() };
        Ok(String::from_utf8_lossy(&bytes).into_owned())
    }
}

/// What a decoder says on its stream (RFC 9204, 4.4), but for its Insert Count Increments: when it says these is its own.
pub fn answers(mut rest: &[u8]) -> Result<Vec<String>> {
    let mut out = Vec::new();
    while let Some(first) = rest.first().copied() {
        match first {
            0x80.. => out.push(format!("section {}", number(&mut rest, 7)?)),
            0x40.. => out.push(format!("cancelled {}", number(&mut rest, 6)?)),
            _ => _ = number(&mut rest, 6)?,
        }
    }
    Ok(out)
}

/// A number in the last bits of a byte and behind it (RFC 7541, 5.1).
fn number(rest: &mut &[u8], bits: u32) -> Result<usize> {
    let mut next = || -> Result<usize> {
        let (first, behind) = rest.split_first().context("a number")?;
        *rest = behind;
        Ok(usize::from(*first))
    };
    let most = (1 << bits) - 1;
    let mut n = next()? & most;
    if n < most {
        return Ok(n);
    }
    for far in (0..56).step_by(7) {
        let byte = next()?;
        n += (byte & 127) << far;
        if byte < 128 {
            return Ok(n);
        }
    }
    bail!("a number is too long")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR9: the two tables are those that the generator has read from the texts.
    #[test]
    fn tables_are_those_of_the_texts() {
        let (qpack, hpack) = (
            include_str!("../../../../lean/Net/Gen/Registries/Qpack.lean"),
            include_str!("../../../../lean/Net/Gen/Registries/Hpack.lean"),
        );
        let list = |text: &str, head: &str| {
            text.split_once(head).unwrap().1.split_once("]\n").unwrap().0.to_string()
        };
        let own = Strings::new().unwrap();
        let rows: String =
            own.table.iter().map(|(name, value)| format!("\n  ({name:?}, {value:?}),")).collect();
        let given = list(qpack, "def staticTable : List (String × String) := [");
        assert_eq!(
            rows.split_whitespace().collect::<String>().trim_end_matches(','),
            given.split_whitespace().collect::<String>()
        );
        let code: String = own.code.iter().map(|(bits, size)| format!("(0x{bits:x},{size}),")).collect();
        let given: String =
            list(hpack, "def huffmanCode : Array (Nat × Nat) := #[").split_whitespace().collect();
        assert_eq!(code.trim_end_matches(','), given);
    }
    use crate::sides::unhex;

    /// A section that Chromium has sent: names and values in the code, and places of the static table.
    #[test]
    fn a_section_is_read() {
        let own = Strings::new().unwrap();
        let block = unhex("0000d1508ba0e41d139d09b8cb2fb41fd751042f783f79").unwrap();
        let fields = own.section(&block).unwrap();
        assert_eq!(fields[0], (":method".to_string(), "GET".to_string()));
        assert!(fields[1].0 == ":authority" && fields[1].1.starts_with("localhost:"), "{fields:?}");
        assert_eq!(own.unpacked(&unhex("f1e3c2e5f23a6ba0ab90f4ff").unwrap()).unwrap(), b"www.example.com");
    }
}
