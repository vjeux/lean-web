//! xxHash: the digests that its reference implementation's own tests ask for, and that implementation itself on what nobody wrote (spec 062 FR5,
//! FR15, FR18).

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict, Worker};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::case::{Hex, answer};
use crate::compare::{self, Compared, Difference, Options};
use crate::driver::{Driver, XXHASH, word};
use crate::node::LIMITS;
use crate::random::{Random, text};
use crate::vectors::read;

/// What `tests/sanity_test.c` in the reference implementation begins with: `PRIME32`, `PRIME64`, and how many bytes it makes with them.
const PRIME32: u64 = 2_654_435_761;
const PRIME64: u64 = 11_400_714_785_074_694_797;
const BUFFER: usize = 4096 + 64 + 1;
/// Where its secret is in these bytes, and how long: `XXH3_SECRET_SIZE_MIN + 11`.
const SECRET: std::ops::Range<usize> = 7..7 + 136 + 11;

/// Its tables of digests, each with the function that it is about and whether that has the secret.
const TABLES: [(&str, &str, bool); 6] = [
    ("XSUM_XXH32_testdata", "xxh32", false),
    ("XSUM_XXH64_testdata", "xxh64", false),
    ("XSUM_XXH3_testdata", "xxh3", false),
    ("XSUM_XXH3_withSecret_testdata", "xxh3", true),
    ("XSUM_XXH128_testdata", "xxh128", false),
    ("XSUM_XXH128_withSecret_testdata", "xxh128", true),
];

/// The table that is about a function which the text does not have, `XXH3_generateSecret`, and how many lines it has.
const NOT_OF_THE_TEXT: (&str, usize) = ("XSUM_XXH3_generateSecret_testdata", 16);

/// How many digests one case asks for.
const PART: usize = 64;

pub struct Digests;

impl Suite for Digests {
    fn name(&self) -> &str {
        "xxhash"
    }

    /// A case has some lines of a table: there are 45,771, and each is a digest.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let source = read(&inputs.directory("xxhash-source")?.join("tests/sanity_test_vectors.h"))?;
        let buffer = buffer();
        let mut cases = Vec::new();
        for (table, digest, has_secret) in TABLES {
            let rows = rows(&source, table)?;
            for (i, part) in rows.chunks(PART).enumerate() {
                let of = |row: &Row| -> Result<Value> {
                    let data = buffer.get(..row.size).context("more bytes than there are")?;
                    let mut request =
                        json!({ "format": "xxhash", "digest": digest, "data": Hex(data.to_vec()) });
                    if has_secret {
                        ensure!(row.seed == 0, "a secret with a seed");
                        request["secret"] = json!(Hex(buffer[SECRET].to_vec()));
                    } else {
                        request["seed"] = json!(row.seed);
                    }
                    Ok(request)
                };
                cases.push(Case {
                    id: format!("{}/{i:03}", table.trim_start_matches("XSUM_").trim_end_matches("_testdata")),
                    request: Value::Array(part.iter().map(of).collect::<Result<_>>()?),
                    expected: json!(part.iter().map(|row| &row.digest).collect::<Vec<_>>()),
                });
            }
        }
        ensure!(rows(&source, NOT_OF_THE_TEXT.0)?.len() == NOT_OF_THE_TEXT.1, "another table of secrets");
        Ok(cases)
    }

    fn converse(
        &self,
        case: &Case,
        program: &mut conformance::Asked<'_>,
    ) -> Result<Verdict, conformance::Over> {
        let requests = case.request.as_array().map_or(&[][..], Vec::as_slice);
        for (request, expected) in requests.iter().zip(case.expected.as_array().into_iter().flatten()) {
            let answer = program.ask(request)?;
            if answer["digest"] != *expected {
                return Ok(Verdict::fail(format!("gives {}, not {expected}", answer["digest"])));
            }
        }
        Ok(Verdict::pass())
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

/// The bytes that all digests are of: `fillTestBuffer`.
fn buffer() -> Vec<u8> {
    let mut next = PRIME32;
    let mut byte = || {
        let byte = next.to_be_bytes()[0];
        next = next.wrapping_mul(PRIME64);
        byte
    };
    (0..BUFFER).map(|_| byte()).collect()
}

/// A line of a table: `{ 4, 0x9E3779B1U, 0x2BAAFE83U }`, and for 128 bits `{ 4, 0x…ULL, { <low half>, <high half> } }`.
#[derive(Debug, PartialEq)]
struct Row {
    size: usize,
    seed: u64,
    digest: String,
}

fn rows(source: &str, table: &str) -> Result<Vec<Row>> {
    let (_, lines) =
        source.split_once(&format!(" {table}[] = {{\n")).with_context(|| format!("no table {table}"))?;
    let (lines, _) = lines.split_once("\n};").with_context(|| format!("no end of {table}"))?;
    let row = |line: &str| -> Result<Row> {
        let values = line.split("/*").next().unwrap_or_default();
        let mut values = values.split(|c: char| !c.is_ascii_alphanumeric()).filter(|value| !value.is_empty());
        let mut value = || -> Result<(u64, usize)> {
            let text = values.next().with_context(|| format!("not enough numbers in `{line}`"))?;
            let Some(digits) = text.strip_prefix("0x") else { return Ok((text.parse()?, 0)) };
            let digits = digits.trim_end_matches(['U', 'L']);
            Ok((u64::from_str_radix(digits, 16)?, digits.len()))
        };
        let (size, seed, (low, digits)) = (value()?.0, value()?.0, value()?);
        let high = value().ok().map(|(high, _)| format!("{high:016x}")).unwrap_or_default();
        Ok(Row { size: usize::try_from(size)?, seed, digest: format!("{high}{low:0digits$x}") })
    };
    let rows: Vec<Row> =
        lines.lines().filter(|line| !line.trim().is_empty()).map(row).collect::<Result<_>>()?;
    ensure!(rows.len() >= NOT_OF_THE_TEXT.1, "only {} lines in {table}", rows.len());
    Ok(rows)
}

/// Something to digest.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    digest: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    seed: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    secret: Option<Hex>,
    data: Hex,
}

struct Sides {
    ours: Worker,
    theirs: Driver,
}

pub fn run(options: &Options) -> Result<bool> {
    let reference = XXHASH.build(options.input("xxhash-source")?)?;
    compare::run(options, || {
        Ok(Sides { ours: Worker::new(options.runner(), LIMITS), theirs: Driver::new(reference.clone()) })
    })
}

fn judged(ours: String, theirs: String) -> Compared {
    if ours == theirs {
        Compared::Alike("the same".to_string())
    } else {
        Compared::Different(Difference { what: "digest".to_string(), ours, theirs })
    }
}

impl compare::Sides for Sides {
    type Case = Input;

    /// Inputs of every size at which the algorithms go another way, most of them small, and some large ones; and a seed or a secret or both.
    fn fresh(&mut self, random: &mut Random) -> Result<(Input, Compared)> {
        let digest = *random.pick(&["xxh32", "xxh64", "xxh3", "xxh3", "xxh128", "xxh128"]);
        let edges = [0, 3, 8, 16, 128, 240, 1024, 2048, 4096, 16 * 1024];
        let size = match random.below(4) {
            0 => random.below(20),
            1 => random.below(300),
            2 => (*random.pick(&edges) + random.below(9)).saturating_sub(4),
            _ => random.below(9_000),
        };
        let mut data = text(random);
        while data.len() < size {
            data.push(random.byte());
        }
        data.truncate(size);
        let is_xxh3 = matches!(digest, "xxh3" | "xxh128");
        let secret = (is_xxh3 && random.percent(40)).then(|| {
            let size = 136 + *random.pick(&[0, 1, 11, 56, 57, 64, 200]);
            Hex((0..size).map(|_| random.byte()).collect())
        });
        let seed = match random.below(4) {
            0 if secret.is_some() => None,
            1 => Some(0),
            2 => Some(random.next() >> random.below(64)),
            _ => Some(random.next()),
        };
        let seed = seed.map(|seed| if digest == "xxh32" { seed & 0xffff_ffff } else { seed });
        let input = Input { digest: digest.to_string(), seed, secret, data: Hex(data) };
        let compared = self.compare(&input)?;
        Ok((input, compared))
    }

    fn compare(&mut self, input: &Input) -> Result<Compared> {
        #[derive(Deserialize)]
        struct Digest {
            digest: String,
        }
        let mut request = json!(input);
        request["format"] = json!("xxhash");
        let ours: Digest = answer(self.ours.ask(&request)?)?;
        let key = match (&input.secret, input.seed) {
            (None, _) => "seed",
            (Some(_), None) => "secret",
            (Some(_), Some(_)) => "both",
        };
        let secret = input.secret.as_ref().map_or(&[][..], |Hex(secret)| secret);
        let question =
            [&input.digest, key, &input.seed.unwrap_or(0).to_string(), &word(secret), &word(&input.data.0)];
        let theirs = self.theirs.ask(&question.join(" "))?;
        Ok(judged(ours.digest, theirs))
    }

    /// The function, how it is keyed, and which way it goes for so many bytes.
    fn kind(input: &Input) -> String {
        let key = match (&input.secret, input.seed) {
            (None, Some(0) | None) => "",
            (None, Some(_)) => " with a seed",
            (Some(_), None) => " with a secret",
            (Some(_), Some(_)) => " with both",
        };
        let size = input.data.0.len();
        let most = [0, 3, 8, 16, 128, 240].into_iter().find(|most| size <= *most);
        let size = most.map_or("more".to_string(), |most| format!("up to {most}"));
        format!("{}{key}, {size} bytes", input.digest)
    }

    fn bytes(input: &mut Input) -> &mut Vec<u8> {
        &mut input.data.0
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    /// The published digests, if they are there.
    fn published() -> Option<String> {
        let versions = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../external/xxhash-source");
        let version = std::fs::read_dir(versions).ok()?.flatten().find(|entry| entry.path().is_dir())?;
        std::fs::read_to_string(version.path().join("tests/sanity_test_vectors.h")).ok()
    }

    /// spec 004 FR6, spec 062 FR5, FR18: a digest with another digit is another one, and so is one with fewer.
    #[test]
    fn wrong_digests_are_refused() {
        let is_one =
            |theirs: &str| matches!(judged("0baafe83".to_string(), theirs.to_string()), Compared::Alike(_));
        assert!(is_one("0baafe83"));
        for theirs in ["0baafe84", "1baafe83", "baafe83", "0baafe830", "", "error"] {
            assert!(!is_one(theirs), "{theirs}");
        }
    }

    /// spec 062 FR15, FR18: a line of a table is read as C has it, a digest of 128 bits with its high half first.
    #[test]
    fn digests_are_read_as_c_has_them() {
        let source = "static const XSUM_testdata32_t XSUM_XXH32_testdata[] = {\n    {    4, 0x9E3779B1U, 0x0BAAFE83U }, /* XSUM_XXH32_testdata[9] */\n"
            .to_string()
            + &"    {    0, 0x00000000U, 0x02CC5D05U }, /* a[0] */\n".repeat(16)
            + "};\nstatic const XSUM_testdata128_t XSUM_XXH128_testdata[] = {\n"
            + &"    {    1, 0x0000000000000002ULL, { 0x00000000000000ABULL, 0x0000000000000001ULL } }, /* b */\n".repeat(16)
            + "};\n";
        let first = &rows(&source, "XSUM_XXH32_testdata").unwrap()[0];
        assert_eq!(*first, Row { size: 4, seed: PRIME32, digest: "0baafe83".into() });
        let wide = &rows(&source, "XSUM_XXH128_testdata").unwrap()[0];
        assert_eq!(*wide, Row { size: 1, seed: 2, digest: "000000000000000100000000000000ab".into() });
        assert!(rows(&source, "XSUM_XXH64_testdata").is_err());
    }

    /// spec 062 FR15: the bytes that are digested are those that the published tests make: the highest byte of a number, and of its next multiples.
    #[test]
    fn bytes_are_those_of_the_published_tests() {
        let next = PRIME32.wrapping_mul(PRIME64);
        let after = next.wrapping_mul(PRIME64);
        assert_eq!(buffer()[..3], [0, next.to_be_bytes()[0], after.to_be_bytes()[0]]);
        assert_eq!(buffer().len(), 4_161);
    }

    /// spec 062 FR15: all of the published digests are asked for, but for those of the function that the text does not have.
    #[test]
    fn every_published_digest_is_asked_for() {
        let Some(source) = published() else { return };
        let counts = TABLES.map(|(table, ..)| rows(&source, table).unwrap().len());
        assert_eq!((counts.iter().sum::<usize>(), counts[0]), (45_771, 8_322));
    }
}
