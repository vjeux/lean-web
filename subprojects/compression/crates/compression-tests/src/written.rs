//! What Firefox's Brotli writes, held to what the pinned one wrote (spec 062 FR17): whole streams, and two steps of it by themselves, blocks of symbols and clusters of histograms.
//!
//! `tests/written-by-brotli.txt` has what it gave and says how it was asked. These were `#guard`s of the library's tests, and took stock Lean's interpreter two minutes of each build; this program is compiled.

use anyhow::{Context as _, Result, bail};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde::Serialize;
use serde_json::{Value, json};

use crate::case::{Hex, crc32, read_hex};
use crate::vectors::read;

/// Where it is, in the own `tests/`.
const WRITTEN: &str = "written-by-brotli.txt";

/// The longest output that an answer shows: no text is longer.
const MOST: usize = 1 << 19;

pub struct Written;

impl Suite for Written {
    fn name(&self) -> &str {
        "written"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let text = read(&inputs.own().join(WRITTEN))?;
        let lines = text.lines().zip(1..).filter(|(line, _)| !line.is_empty() && !line.starts_with('#'));
        lines
            .map(|(line, n)| {
                let (request, expected) = case(line).with_context(|| format!("{WRITTEN}:{n}"))?;
                let (kind, _) = line.split_once(' ').context("a line has a kind")?;
                Ok(Case { id: format!("{kind}/{n:03}"), request, expected })
            })
            .collect()
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let answer = program.ask(&case.request)?;
        let expected = &case.expected;
        // A stream decodes, and what it decodes to is compressed to it again.
        if let Some(stream) = expected["stream"].as_str() {
            if answer["ended"] != "done" || answer["used"] != stream.len() / 2 {
                return Ok(Verdict::fail(format!(
                    "ends with {} after {} bytes",
                    answer["ended"], answer["used"]
                )));
            }
            let again = program.ask(&compress(&[&answer["output"]]))?;
            let all = digits(&again["pieces"]);
            return Ok(if stream == all { Verdict::pass() } else { Verdict::fail(format!("writes {all}")) });
        }
        // What comes of a text is as long as it has to be in each piece, has the same checksum, and decodes to the text.
        if expected["pieces"].is_array() {
            let all = digits(&answer["pieces"]);
            let bytes = read_hex(&all)?;
            let found = json!([sizes(&answer["pieces"]), crc32(&bytes)]);
            if found != json!([expected["pieces"], expected["stream32"]]) {
                return Ok(Verdict::fail(format!(
                    "writes pieces with these sizes and this checksum: {found}"
                )));
            }
            let decoded = program.ask(&json!({ "format": "brotli", "data": all }))?;
            let found = json!([decoded["ended"], decoded["used"], decoded["size"], decoded["crc32"]]);
            let is_right = found == json!(["done", bytes.len(), expected["size"], expected["crc32"]]);
            return Ok(if is_right { Verdict::pass() } else { Verdict::fail(format!("decodes to {found}")) });
        }
        Ok(self.judge(case, &answer))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let found = if case.id.starts_with("clusters/") { of_clusters(answer) } else { answer.clone() };
        match found == case.expected {
            true => Verdict::pass(),
            false => Verdict::fail(format!("gives {found}, not {}", case.expected)),
        }
    }
}

/// What Firefox makes of some chunks for `CompressionStream("brotli")`.
fn compress(chunks: &[impl Serialize]) -> Value {
    json!({ "format": "compress", "rules": "firefox", "to": "brotli", "chunks": chunks })
}

/// The bytes of all pieces, one behind the other, as digits.
fn digits(pieces: &Value) -> String {
    pieces
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|all| all.as_array().into_iter().flatten())
        .filter_map(Value::as_str)
        .collect()
}

/// How long each piece is.
fn sizes(pieces: &Value) -> Vec<Vec<usize>> {
    let size = |piece: &Value| piece.as_str().map_or(0, str::len) / 2;
    pieces
        .as_array()
        .into_iter()
        .flatten()
        .map(|all| all.as_array().into_iter().flatten().map(size).collect())
        .collect()
}

/// How many clusters are left; the sum of which one each histogram has, by its place; and what all counts of the clusters make in base 31, modulo 2⁶⁴.
fn of_clusters(answer: &Value) -> Value {
    let list = |value: &Value| -> Vec<u64> {
        value.as_array().into_iter().flatten().filter_map(Value::as_u64).collect()
    };
    let which: u64 = (1..).zip(list(&answer["which"])).map(|(i, s)| i * s).sum();
    let clusters = answer["clusters"].as_array().map_or(&[][..], Vec::as_slice);
    let counts =
        clusters.iter().flat_map(list).fold(0_u64, |all, count| all.wrapping_mul(31).wrapping_add(count));
    json!({ "clusters": clusters.len(), "which": which, "counts": counts })
}

/// What is asked of a line, and what has to come.
fn case(line: &str) -> Result<(Value, Value)> {
    let (kind, rest) = line.split_once(' ').context("a line has a kind")?;
    if kind == "stream" {
        return Ok((json!({ "format": "brotli", "data": rest, "show": MOST }), json!({ "stream": rest })));
    }
    let (asked, given) = rest.split_once(" = ").context("no answer")?;
    let (asked, given): (Vec<&str>, Vec<&str>) = (asked.split(' ').collect(), given.split(' ').collect());
    match (kind, &asked[..], &given[..]) {
        ("text" | "cycle", [seed, by, others, chunks], [pieces, stream32]) => {
            let lengths = if *chunks == "-" { Vec::new() } else { numbers(chunks)? };
            let (size, seed, by): (u64, u64, u64) = (lengths.iter().sum(), seed.parse()?, by.parse()?);
            let text = match kind {
                "text" => noise(seed, by, size, others.parse()?)?,
                _ => cycle(seed, by, size, others)?,
            };
            let mut rest = &text[..];
            let mut chunks = Vec::new();
            for length in lengths {
                let (chunk, behind) = rest.split_at(usize::try_from(length)?);
                chunks.push(Hex(chunk.to_vec()));
                rest = behind;
            }
            // Nothing comes out before the end.
            let pieces: Vec<Vec<u64>> =
                chunks.iter().map(|_| Ok(vec![])).chain([numbers(pieces)]).collect::<Result<_>>()?;
            Ok((
                compress(&chunks),
                json!({ "pieces": pieces, "stream32": stream32.parse::<u32>()?, "size": size, "crc32": crc32(&text) }),
            ))
        }
        ("blocks", [of, seed, parts @ ..], [types, blocks @ ..]) => {
            let seed: u64 = seed.parse()?;
            let mut symbols = Vec::new();
            for (i, part) in (1..).zip(parts) {
                let [count, most, more] = numbers(part)?[..] else { bail!("`{part}` is no part") };
                symbols.extend(park(seed + i, count, most).map(|n| n + more));
            }
            let blocks: Vec<Vec<u64>> = blocks.iter().map(|one| numbers(one)).collect::<Result<_>>()?;
            Ok((
                json!({ "format": "blocks", "of": of, "symbols": symbols }),
                json!({ "types": types.parse::<u64>()?, "blocks": blocks }),
            ))
        }
        ("clusters", all, [clusters, which, counts]) => {
            let [seed, count, symbols, most, step, kinds] =
                all.iter().map(|n| Ok(n.parse()?)).collect::<Result<Vec<u64>>>()?[..]
            else {
                bail!("six numbers make the histograms")
            };
            Ok((
                json!({ "format": "clusters", "histograms": histograms(seed, count, symbols, most, step, kinds)? }),
                json!({ "clusters": clusters.parse::<u64>()?, "which": which.parse::<u64>()?, "counts": u64::from_str_radix(counts, 16)? }),
            ))
        }
        _ => bail!("`{kind}` is no kind of line, or has other parts"),
    }
}

/// `1,2,3`
fn numbers(list: &str) -> Result<Vec<u64>> {
    list.split(',').map(|n| n.parse().with_context(|| format!("`{n}` is no number"))).collect()
}

/// `count` numbers below `most`, by the generator of Park and Miller.
fn park(seed: u64, count: u64, most: u64) -> impl Iterator<Item = u64> {
    let mut x = seed;
    (0..count).map(move |_| {
        x = x * 48_271 % 2_147_483_647;
        x / 256 % most
    })
}

/// So many numbers below `most`, of which the last ones are the first ones again.
fn noise(seed: u64, most: u64, size: u64, again: u64) -> Result<Vec<u8>> {
    let mut text: Vec<u8> = park(seed, size - again, most).map(u8::try_from).collect::<Result<_, _>>()?;
    text.extend_from_within(..usize::try_from(again)?);
    Ok(text)
}

/// A word of `period` small letters again and again, with others from some places on: `<place>,<length>;…`.
fn cycle(seed: u64, period: u64, size: u64, others: &str) -> Result<Vec<u8>> {
    let others: Vec<Vec<u64>> = others.split(';').map(numbers).collect::<Result<_>>()?;
    let mut letters = park(seed, u64::MAX, 26).map(|n| u8::try_from(97 + n));
    let word: Vec<u8> = letters.by_ref().take(usize::try_from(period)?).collect::<Result<_, _>>()?;
    let mut text: Vec<u8> = word.iter().copied().cycle().take(usize::try_from(size)?).collect();
    for other in others {
        let [at, length] = other[..] else { bail!("a place and a length") };
        for (letter, place) in letters.by_ref().take(usize::try_from(length)?).zip(usize::try_from(at)?..) {
            let letter = letter?;
            text.get_mut(place).into_iter().for_each(|old| *old = letter);
        }
    }
    Ok(text)
}

/// `count` histograms of 256 symbols, of which the first 48 come up: each has `symbols` numbers below `most`, `step` places behind those of the one before it, and as many as the one that `kinds` before it has.
fn histograms(
    seed: u64,
    count: u64,
    symbols: u64,
    most: u64,
    step: u64,
    kinds: u64,
) -> Result<Vec<Vec<u64>>> {
    let one = |i: u64| -> Result<Vec<u64>> {
        let mut counts = vec![0; 256];
        for (j, v) in (0..).zip(park(seed + i % kinds + 1, symbols, most)) {
            counts[usize::try_from((i * step + j * (1 + i % 3)) % 48)?] += v;
        }
        Ok(counts)
    };
    (0..count).map(one).collect()
}
