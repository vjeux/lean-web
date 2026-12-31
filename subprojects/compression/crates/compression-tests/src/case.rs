//! What both sides are asked, and what they answer: a line of JSON each.

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Outcome, Worker};
use serde::{Deserialize, Serialize};

/// A compressed format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Format {
    Deflate,
    Zlib,
    /// One member of a gzip file.
    Gzip,
    Brotli,
    /// With the large windows of RFC 9841 §6, as far as the reference decoder takes them.
    BrotliLarge,
    /// One frame.
    Zstd,
    /// All the frames of a file.
    ZstdFile,
}

impl Format {
    pub fn is_zstd(self) -> bool {
        matches!(self, Format::Zstd | Format::ZstdFile)
    }
}

/// Bytes, in hexadecimal digits.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub struct Hex(pub Vec<u8>);

impl std::fmt::Debug for Hex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl Serialize for Hex {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.0.iter().map(|byte| format!("{byte:02x}")).collect::<String>())
    }
}

impl<'de> Deserialize<'de> for Hex {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Hex, D::Error> {
        let digits = String::deserialize(deserializer)?;
        read_hex(&digits).map(Hex).map_err(serde::de::Error::custom)
    }
}

/// The bytes that pairs of hexadecimal digits stand for.
pub fn read_hex(digits: &str) -> Result<Vec<u8>> {
    ensure!(
        digits.is_ascii() && digits.len().is_multiple_of(2),
        "`{digits}` is no pairs of hexadecimal digits"
    );
    let pairs = (0..digits.len()).step_by(2).map(|i| u8::from_str_radix(&digits[i..i + 2], 16));
    pairs.collect::<Result<_, _>>().with_context(|| format!("`{digits}` is no hexadecimal digits"))
}

/// Something to decode.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub format: Format,
    pub data: Hex,
    /// What both sides know before the output (RFC 1950 §2.2). For Zstandard it is a dictionary if it begins like one, and raw
    /// content otherwise (RFC 8878 §5).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dictionary: Option<Hex>,
}

/// The longest output that is shown, and not only its size and its CRC-32.
pub const SHOWN: usize = 64;

/// What a decoder makes of it.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct Decoded {
    /// `done`, `needsInput`, or `error.` and its name.
    pub ended: String,
    /// The bytes that belong to the stream, when it is done.
    pub used: usize,
    /// How many bytes it takes to see how it ends.
    pub seen: usize,
    /// What came out: how much, and its CRC-32.
    pub size: usize,
    pub crc32: u32,
    /// All of it, when it was to be shown and is short enough.
    #[serde(default)]
    pub output: Option<Hex>,
}

/// The rules that the Lean side has to follow, so that it does what the other one does.
#[derive(Serialize)]
struct Asked<'a> {
    #[serde(flatten)]
    case: &'a Case,
    rules: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    window: Option<usize>,
}

/// The largest window that Zstandard's reference decoder takes when nothing else is said.
pub const WINDOW: usize = (1 << 27) + 1;

/// Ask the Lean program, with the rules of a reference.
pub fn ask(lean: &mut Worker, case: &Case, rules: &str) -> Result<Decoded> {
    answer(lean.ask(&Asked { case, rules, window: case.format.is_zstd().then_some(WINDOW) })?)
}

pub fn answer<A>(outcome: Outcome<A>) -> Result<A> {
    match outcome {
        Outcome::Answer(answer) => Ok(answer),
        Outcome::OutOfTime => bail!("no answer in time"),
        Outcome::OutOfMemory(size) => bail!("no answer: {size} MB of memory"),
        Outcome::Broken(why) => bail!("no answer: {why}"),
    }
}

/// The check value of RFC 1952 §8, one bit after the other.
pub fn crc32(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(!0, |crc, byte| {
        (0..8).fold(crc ^ u32::from(*byte), |crc, _| crc >> 1 ^ (0xedb8_8320 * (crc & 1)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: the check value that the catalogues of checksums give for these digits.
    #[test]
    fn check_values_are_those_of_gzip() {
        assert_eq!((crc32(b"123456789"), crc32(b"")), (0xcbf4_3926, 0));
    }
}
