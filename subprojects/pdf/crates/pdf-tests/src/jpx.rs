//! `pdf/jpx`: the codestreams that ISO gives out with ITU-T T.803, each with the picture of every component and how far a decoder of class 1 may be from it
//! (annex C), its files of JP2 (annex G), and those streams and files of annex H that are for T.801 (spec 070 FR7, FR21).
//!
//! Which pictures belong to a codestream, how many steps of the transform they leave out, and how far off a decoder may be, is read from the tables of that
//! text. A file is held to a picture in sRGB, also where it says its colors by a profile.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Given, Inputs, Suite, Verdict};
use pdf_text::tables::Table;
use pdf_text::{Document, Names, tables};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::profiles;

pub struct Jpx;

const INPUT: &str = "t803-files";
const TEXT: &str = "t803";

/// The cases about T.800, from the root of a checkout, the decoder that both browsers have, and what stands for its refusal and for a component without samples.
pub const PROFILES: &str = "tests/profiles/t800";
pub const OPENJPEG: &str = "openjpeg";
pub const REFUSED: &str = "refused";
const NONE: &str = "none";

/// A codestream that OpenJPEG reads otherwise than the text says.
pub struct Stream {
    pub components: usize,
    /// Hexadecimal digits.
    pub data: String,
    /// By the profiles the samples of each component, or nothing from one that refuses the stream.
    pub gives: BTreeMap<String, Option<Vec<Vec<i64>>>>,
}

/// The cases of a folder by their names: `jpx <components> <codestream>`, and for each profile a line of samples for each component, `none` where it has none, or
/// `refused`.
pub fn given(folder: &Path) -> Result<Vec<(String, Stream)>> {
    let of = |(name, own): (String, Given)| {
        let stream = of_given(&own).with_context(|| name.clone())?;
        Ok((name, stream))
    };
    profiles::given(folder, OPENJPEG)?.into_iter().map(of).collect()
}

fn of_given(given: &Given) -> Result<Stream> {
    let words: Vec<&str> = given.input.split(' ').collect();
    let ["jpx", components, data] = words[..] else {
        bail!("`{}` is not `jpx <components> <codestream>`", given.input)
    };
    let components: usize = components.parse()?;
    let samples = |line: &String| -> Result<Vec<i64>> {
        let words = line.split(' ').filter(|_| line != NONE);
        words.map(|word| word.parse().with_context(|| format!("`{word}` is no sample"))).collect()
    };
    let mut gives = BTreeMap::new();
    for (profile, lines) in &given.gives {
        let all = if lines == &[REFUSED] {
            None
        } else {
            ensure!(
                lines.len() == components,
                "`{profile}` gives {} components of {components}",
                lines.len()
            );
            Some(lines.iter().map(samples).collect::<Result<_>>()?)
        };
        gives.insert(profile.clone(), all);
    }
    Ok(Stream { components, data: data.to_string(), gives })
}

/// Whether the answer about a case has the samples that a profile gives, which it must not where `Pdf` doesn't have that profile yet.
fn is_as_given(case: &Case, answer: &Answer) -> Result<bool> {
    let components: Vec<Component> = serde_json::from_value(answer.components.clone())?;
    let of = |own: &Component| whole_of(own);
    let ours: Vec<Vec<i64>> = components.iter().map(of).collect::<Result<_>>()?;
    Ok(answer.wrong.is_empty() && answer.faults.is_empty() && json!(ours) == case.expected["samples"])
}

/// The samples of a component as the Lean program gives them.
pub fn whole_of(own: &Component) -> Result<Vec<i64>> {
    Ok(whole(&bytes(&own.samples)?, if own.bits <= 16 { 2 } else { 5 }, own.signed))
}

/// A picture of the text's tables: its name, and what the row says behind it, as numbers.
struct Allowed {
    name: String,
    numbers: Vec<f64>,
}

/// The rows of a table that begin with the name of a picture, wherever the lines of its cells are: many rows can stand in one cell. A table that says
/// something else of its pictures than numbers has none.
fn rows(table: &Table, end: &str) -> Result<Vec<Allowed>> {
    let column = |i: usize| -> Vec<String> {
        let own = (1..table.rows).flat_map(|row| table.row(row)).filter(|cell| cell.column == i);
        own.flat_map(|cell| cell.lines.iter().map(|line| line.text().trim().to_string())).collect()
    };
    let columns: Vec<Vec<String>> = (0..table.columns).map(column).collect();
    let Some(at) = columns.iter().position(|own| own.first().is_some_and(|name| name.ends_with(end))) else {
        return Ok(Vec::new());
    };
    let number =
        |word: &String| if ["+", "–"].contains(&word.as_str()) { Some(0.0) } else { word.parse().ok() };
    let behind: Option<Vec<Vec<f64>>> =
        columns[at + 1..].iter().map(|own| own.iter().map(number).collect()).collect();
    let Some(behind) = behind.filter(|all| !all.is_empty()) else { return Ok(Vec::new()) };
    let names = &columns[at];
    ensure!(
        behind.iter().all(|own| own.len() == names.len()),
        "the columns of the table with {} are not as long as each other",
        names[0]
    );
    let row = |(i, name): (usize, &String)| Allowed {
        name: name.clone(),
        numbers: behind.iter().map(|own| own[i]).collect(),
    };
    Ok(names.iter().enumerate().map(row).collect())
}

/// The streams of annex H, for which the text has no bounds. A picture can be one step away from ours, for nothing says how samples are rounded; behind the curve of `nlt1`, which makes
/// up to 1.8 steps of one, two. The first two need what only T.801 has and not the baseline of JPX, and have to say so.
const EXTENDED: [(&str, Result<i64, &str>); 4] = [
    ("mct1", Err("wavelets across the components (J.3.2)")),
    ("mct2", Err("wavelets across the components (J.3.2)")),
    ("mct3o", Ok(1)),
    ("nlt1", Ok(2)),
];

/// Its files of JPX, each with the picture of its first layer and the sections of T.801 that it doesn't keep to itself. The third one, `float.jpx`, is none of the baseline: its samples
/// are no whole numbers.
const LAYERED: [(&str, &str, &[&str]); 2] = [
    ("multi_img", "multi_img-0.tif", &["T.801 M.8"]),
    ("reboxing", "reboxing.tif", &["T.801 M.9.2.7", "T.801 M.9.2.5", "T.801 M.8"]),
];

/// What the text allows: for each stream the pictures of its components, with how many steps are left out, the peak error and the mean square error, and for
/// each file its peak error.
type Bounds = (BTreeMap<String, Vec<(String, u64, i64, f64)>>, BTreeMap<String, i64>);

fn bounds(inputs: &Inputs) -> Result<Bounds> {
    use pdf_text::names::{ENCODINGS, GLYPHS, METRICS};
    let names =
        Names::read(inputs.directory(GLYPHS)?, inputs.directory(METRICS)?, inputs.directory(ENCODINGS)?)?;
    let path = inputs.directory(TEXT)?.join("t803.pdf");
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    let mut all = Vec::new();
    Document::read_without(bytes, &names, |_, shown| {
        all.extend(tables::take(shown)?);
        Ok(())
    })?;
    let (mut streams, mut files): Bounds = Default::default();
    for table in &all {
        for Allowed { name, numbers } in rows(table, ".pgx")? {
            // `c1p0_04-2.pgx` is of the component 2 of `p0_04`. The last picture of a kind stands there twice: for a stream of T.800, and for one of T.814.
            let (stream, _) = name.trim_end_matches(".pgx").rsplit_once('-').unwrap_or((&name, ""));
            let stream = match (stream.strip_prefix("c1"), stream.strip_prefix("hifi_")) {
                (Some(own), _) => own.to_string(),
                (_, Some(own)) => format!("hifi_p1_{own}"),
                // Class 0 has a decoder that does less than ours.
                _ => continue,
            };
            let ([reduction, ..], [.., peak, mean]) = (&numbers[..], &numbers[..]) else {
                bail!("{name} has {numbers:?}")
            };
            let own: &mut Vec<_> = streams.entry(stream).or_default();
            if own.iter().all(|(other, ..)| *other != name) {
                own.push((name, *reduction as u64, *peak as i64, *mean));
            }
        }
        for Allowed { name, numbers } in rows(table, ".tif")? {
            files.insert(name, *numbers.last().context("no error is allowed")? as i64);
        }
    }
    ensure!(!streams.is_empty() && !files.is_empty(), "the tables of errors are not in {}", path.display());
    Ok((streams, files))
}

/// Samples from the top row on, from the left in each. Those of an image stand next to each other for each point.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Samples {
    width: usize,
    height: usize,
    values: Vec<i64>,
}

/// Bytes from hexadecimal digits.
pub fn bytes(text: &str) -> Result<Vec<u8>> {
    ensure!(text.len().is_multiple_of(2) && text.is_ascii(), "an odd number of digits");
    (0..text.len()).step_by(2).map(|i| Ok(u8::from_str_radix(&text[i..i + 2], 16)?)).collect()
}

/// Whole numbers of so many bytes, the highest first, which can have a sign.
pub fn whole(bytes: &[u8], size: usize, is_signed: bool) -> Vec<i64> {
    let of = |own: &[u8]| {
        let value = own.iter().fold(0i64, |all, byte| all << 8 | i64::from(*byte));
        if is_signed && value >> (8 * size - 1) == 1 { value - (1 << (8 * size)) } else { value }
    };
    bytes.chunks_exact(size).map(of).collect()
}

/// A picture of PGX (T.803, B.2.6): a line such as `PG ML +8 128 128`, and the samples, with the highest byte first or, for `LM`, the lowest.
fn pgx(data: &[u8]) -> Result<Samples> {
    let end = data.iter().position(|byte| *byte == b'\n').context("no first line")?;
    let head = std::str::from_utf8(&data[..end])?.trim_end().to_string();
    let is_signed = head.contains('-');
    let words: Vec<String> = head.replace(['+', '-'], " ").split_whitespace().map(str::to_string).collect();
    let [mark, order, bits, width, height] = &words[..] else { bail!("`{head}` is no head of PGX") };
    ensure!(mark == "PG" && ["ML", "LM"].contains(&order.as_str()), "`{head}` is another PGX");
    let (bits, width, height): (usize, usize, usize) = (bits.parse()?, width.parse()?, height.parse()?);
    let size = if bits <= 8 { 1 } else { 2 };
    let mut samples = data[end + 1..].to_vec();
    if order == "LM" {
        samples.chunks_mut(size).for_each(<[u8]>::reverse);
    }
    let values = whole(&samples, size, is_signed);
    ensure!(values.len() == width * height, "{} samples, and not {width} by {height}", values.len());
    Ok(Samples { width, height, values })
}

/// The codes of LZW as TIFF has them, the highest bit first, whose width grows one code early.
fn unpacked(data: &[u8]) -> Result<Vec<u8>> {
    const CLEAR: usize = 256;
    const END: usize = 257;
    let mut out: Vec<u8> = Vec::new();
    // Each word as a place in what came out, and its length.
    let mut words: Vec<(usize, usize)> = Vec::new();
    let mut last: Option<(usize, usize)> = None;
    let (mut width, mut held, mut count) = (9, 0u32, 0);
    let mut input = data.iter();
    loop {
        while count < width {
            let Some(byte) = input.next() else { return Ok(out) };
            held = held << 8 | u32::from(*byte);
            count += 8;
        }
        count -= width;
        let code = (held >> count) as usize & ((1 << width) - 1);
        held &= (1 << count) - 1;
        if code == END {
            return Ok(out);
        }
        if code == CLEAR {
            (words, last, width) = (Vec::new(), None, 9);
            continue;
        }
        let at = out.len();
        if code < CLEAR {
            out.push(code as u8);
        } else {
            // The word that is made now is the last one with its own first byte behind it.
            let (from, length) = match words.get(code - END - 1) {
                Some(own) => *own,
                None => last.map(|(from, length)| (from, length + 1)).context("a code without a word")?,
            };
            for i in 0..length {
                out.push(out[from + i]);
            }
        }
        if let Some((from, length)) = last {
            words.push((from, length + 1));
        }
        last = Some((at, out.len() - at));
        width = match words.len() + END + 1 {
            0..511 => 9,
            511..1023 => 10,
            1023..2047 => 11,
            _ => 12,
        };
    }
}

/// A picture of an image: how many components it has next to each other, and how many bits each sample.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Picture {
    components: usize,
    bits: usize,
    width: usize,
    height: usize,
    values: Vec<i64>,
}

/// A TIFF of whole samples next to each other, as T.803 has them. What a sample has beside the colors (tag 338) is left out.
fn tiff(data: &[u8]) -> Result<Picture> {
    let is_little = data.starts_with(b"II*\0");
    ensure!(is_little || data.starts_with(b"MM\0*"), "it is no TIFF");
    let number = |at: usize, size: usize| -> Result<usize> {
        let mut own = data.get(at..at + size).context("it ends too early")?.to_vec();
        if is_little {
            own.reverse();
        }
        Ok(own.iter().fold(0, |all, byte| all << 8 | usize::from(*byte)))
    };
    let start = number(4, 4)?;
    let field = |tag: usize| -> Result<Option<Vec<usize>>> {
        for i in 0..number(start, 2)? {
            let at = start + 2 + 12 * i;
            if number(at, 2)? != tag {
                continue;
            }
            let size = match number(at + 2, 2)? {
                3 => 2,
                4 => 4,
                kind => bail!("the field {tag} has the type {kind}"),
            };
            let count = number(at + 4, 4)?;
            let from = if count * size <= 4 { at + 8 } else { number(at + 8, 4)? };
            return Ok(Some((0..count).map(|k| number(from + k * size, size)).collect::<Result<_>>()?));
        }
        Ok(None)
    };
    let one = |tag: usize, without: usize| -> Result<usize> {
        Ok(field(tag)?.map_or(Some(without), |all| all.first().copied()).unwrap_or(without))
    };
    let (width, height) = (one(256, 0)?, one(257, 0)?);
    let (bits, components) = (one(258, 1)?, one(277, 1)?);
    ensure!(bits == 8 || bits == 16, "{bits} bits");
    ensure!(one(284, 1)? == 1, "its components stand apart");
    let (offsets, counts) = (field(273)?.context("no strips")?, field(279)?.context("no strips")?);
    let mut all = Vec::new();
    for (offset, count) in offsets.iter().zip(&counts) {
        let strip = data.get(*offset..offset + count).context("a strip behind the end")?;
        all.extend(match one(259, 1)? {
            1 => strip.to_vec(),
            5 => unpacked(strip)?,
            other => bail!("the compression {other}"),
        });
    }
    let size = bits / 8;
    let row = width * components * size;
    ensure!(all.len() >= row * height, "{} bytes, and not {}", all.len(), row * height);
    all.truncate(row * height);
    if is_little {
        all.chunks_mut(size).for_each(<[u8]>::reverse);
    }
    let mut values = whole(&all, size, false);
    // Each sample can stand there as what it is more than the one before it.
    if one(317, 1)? == 2 {
        for own in values.chunks_mut(width * components) {
            for i in components..own.len() {
                own[i] = (own[i] + own[i - components]) % (1 << bits);
            }
        }
    }
    let colors = components - field(338)?.map_or(0, |beside| beside.len());
    let values = values.chunks(components).flat_map(|point| point[..colors].to_vec()).collect();
    Ok(Picture { components: colors, bits, width, height, values })
}

/// The largest difference and the mean of all squared ones.
fn errors(ours: &[i64], theirs: &[i64]) -> (i64, f64) {
    let all = ours.iter().zip(theirs).map(|(a, b)| (a - b).abs());
    let (peak, sum) = all.fold((0, 0.0), |(peak, sum), own| (peak.max(own), sum + (own * own) as f64));
    (peak, sum / ours.len().max(1) as f64)
}

/// A component as the Lean program gives it.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Component {
    pub bits: usize,
    pub signed: bool,
    pub width: usize,
    pub height: usize,
    pub samples: String,
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
struct Answer {
    components: Value,
    bits: usize,
    width: usize,
    height: usize,
    space: String,
    samples: String,
    faults: Vec<String>,
    wrong: String,
}

fn files(inputs: &Inputs) -> Result<PathBuf> {
    Ok(inputs.directory(INPUT)?.join("insert/files"))
}

/// The picture of an image as another program shows it: gray three times, and as many bits as the picture has.
fn shown(own: &[i64], components: usize, bits: usize, theirs: &Picture) -> Vec<i64> {
    let times = if components == 1 { theirs.components } else { 1 };
    let (most, of) = ((1 << theirs.bits) - 1, (1 << bits) - 1);
    own.iter().flat_map(|value| std::iter::repeat_n((2 * value * most + of) / (2 * of), times)).collect()
}

fn judged(case: &Case, answer: &Answer) -> Result<Vec<String>> {
    let read = |path: &str| std::fs::read(path).with_context(|| format!("reading {path}"));
    let mut found = Vec::new();
    if let Some(all) = case.expected["components"].as_array() {
        let components: Vec<Component> = serde_json::from_value(answer.components.clone())?;
        for (i, one) in all.iter().enumerate() {
            let theirs = pgx(&read(one["picture"].as_str().context("no picture")?)?)?;
            let (most, mean) = (one["peak"].as_i64().unwrap_or(0), one["mse"].as_f64().unwrap_or(0.0));
            let Some(own) = components.get(i) else {
                found.push(format!("the component {i} is missing"));
                continue;
            };
            if (own.width, own.height) != (theirs.width, theirs.height) {
                let size =
                    format!("{} by {}, and not {} by {}", own.width, own.height, theirs.width, theirs.height);
                found.push(format!("the component {i} is {size}"));
                continue;
            }
            let ours = whole_of(own)?;
            let (peak, square) = errors(&ours, &theirs.values);
            if peak > most || square > mean {
                found.push(format!(
                    "the component {i}: {peak} and {square:.3}, and {most} and {mean} are allowed"
                ));
            }
        }
    } else {
        let theirs = tiff(&read(case.expected["picture"].as_str().context("no picture")?)?)?;
        let components = answer.components.as_u64().unwrap_or(0) as usize;
        ensure!(answer.bits > 0 && components > 0, "no samples");
        let own = whole(&bytes(&answer.samples)?, answer.bits.div_ceil(8), false);
        let ours = shown(&own, components, answer.bits, &theirs);
        let most = case.expected["peak"].as_i64().context("no error is allowed")?;
        if (answer.width, answer.height, ours.len()) != (theirs.width, theirs.height, theirs.values.len()) {
            found.push(format!("{components} components of {} by {}", answer.width, answer.height));
        } else {
            let (peak, _) = errors(&ours, &theirs.values);
            if peak > most {
                found.push(format!("a difference of {peak}, and {most} is allowed"));
            }
        }
    }
    let known =
        |part: &&String| case.expected["faults"].as_array().is_some_and(|all| all.contains(&json!(part)));
    found
        .extend(answer.faults.iter().filter(|part| !known(part)).map(|part| format!("said to break {part}")));
    Ok(found)
}

impl Suite for Jpx {
    fn name(&self) -> &str {
        "jpx"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let files = files(inputs)?;
        let path = |own: String| -> Result<String> {
            let path = files.join(&own);
            ensure!(path.is_file(), "{} is missing", path.display());
            Ok(path.to_string_lossy().into_owned())
        };
        // The notice that has to stay with these files.
        path("COPYRIGHT.txt".into())?;
        let (streams, pictures) = bounds(inputs)?;
        let mut cases = Vec::new();
        for (name, components) in &streams {
            let (stream, folder) = match name.split_once('_') {
                Some(("hifi", _)) => {
                    (format!("codestreams_hifi/{name}.j2k"), "reference_class1HF_profile1".to_string())
                }
                Some((profile, _)) => {
                    let number = profile.trim_start_matches('p');
                    (
                        format!("codestreams_profile{number}/{name}.j2k"),
                        format!("reference_class1_profile{number}"),
                    )
                }
                None => bail!("`{name}` is no stream"),
            };
            // The same steps are left out of all components.
            let reduction = components.iter().map(|(_, reduction, ..)| *reduction).max().unwrap_or(0);
            let expected = |(picture, _, peak, mse): &(String, u64, i64, f64)| -> Result<Value> {
                Ok(json!({ "picture": path(format!("{folder}/{picture}"))?, "peak": peak, "mse": mse }))
            };
            let components = components.iter().map(expected).collect::<Result<Vec<_>>>()?;
            cases.push(Case {
                id: format!("codestreams/{name}"),
                request: json!({ "jpx": { "file": path(stream)?, "reduction": reduction } }),
                expected: json!({ "components": components }),
            });
        }
        for (picture, peak) in &pictures {
            let number = picture.trim_start_matches("jp2_").trim_end_matches(".tif");
            cases.push(Case {
                id: format!("files/{number}"),
                request: json!({ "jpx": { "image": path(format!("testfiles_jp2/file{number}.jp2"))? } }),
                expected: json!({ "picture": path(format!("reference_jp2/{picture}"))?, "peak": peak }),
            });
        }
        for (name, bound) in &EXTENDED {
            let expected = match bound {
                Err(what) => json!({ "stops": format!("JPEG 2000 with {what} of ITU-T T.801") }),
                Ok(peak) => {
                    let of = |i: usize| path(format!("reference_extended/{name}-{i}.pgx"));
                    let all: Vec<Value> = (0..3)
                        .map(|i| Ok(json!({ "picture": of(i)?, "peak": peak, "mse": peak * peak })))
                        .collect::<Result<_>>()?;
                    json!({ "components": all })
                }
            };
            let request = json!({ "jpx": { "file": path(format!("codestreams_extended/{name}.j2k"))? } });
            cases.push(Case { id: format!("extended/{name}"), request, expected });
        }
        for (name, picture, faults) in &LAYERED {
            let picture = path(format!("reference_jpx/{picture}"))?;
            cases.push(Case {
                id: format!("files/{name}"),
                request: json!({ "jpx": { "image": path(format!("testfiles_jpx/{name}.jpx"))? } }),
                expected: json!({ "picture": picture, "peak": 1, "faults": faults }),
            });
        }
        for (name, stream) in given(&inputs.own().join(profiles::FROM_OWN).join(PROFILES))? {
            cases.extend(stream.gives.iter().map(|(profile, samples)| Case {
                id: format!("{}/{name}/{profile}", profiles::CASES),
                request: json!({ "jpx": { "data": stream.data } }),
                expected: json!({ "samples": samples, "notYet": profiles::is_not_yet(profile) }),
            }));
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let answer = match Answer::deserialize(answer) {
            Ok(answer) => answer,
            Err(why) => return Verdict::fail(format!("no answer about a picture: {why}")),
        };
        if let Some(is_not_yet) = case.expected["notYet"].as_bool() {
            return match is_as_given(case, &answer) {
                Ok(is_same) if is_same != is_not_yet => Verdict::pass(),
                Ok(true) => Verdict::fail("does what is said not to be there yet"),
                Ok(false) => Verdict::fail("other samples"),
                Err(why) => Verdict::fail(format!("{why:#}")),
            };
        }
        if let Some(what) = case.expected["stops"].as_str() {
            let is_said = answer.wrong == format!("unsupported \"{what}\"");
            return if is_said { Verdict::pass() } else { Verdict::fail(format!("`{}`", answer.wrong)) };
        }
        if !answer.wrong.is_empty() {
            return Verdict::fail(answer.wrong);
        }
        match judged(case, &answer) {
            Ok(found) if found.is_empty() => Verdict::pass(),
            Ok(found) => Verdict::fail(found.join("; ")),
            Err(why) => Verdict::fail(format!("{why:#}")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR21: a picture of PGX has samples of one byte or two, with a sign or without one.
    #[test]
    fn pictures_of_pgx_are_read() {
        let one = pgx(b"PG ML +8 2 1\n\x01\xff").unwrap();
        assert_eq!((one.width, one.height, one.values), (2, 1, vec![1, 255]));
        assert_eq!(pgx(b"PG ML -4 1 2\r\n\xff\x07").unwrap().values, [-1, 7]);
        assert_eq!(pgx(b"PG ML 12 1 1\n\x0f\xff").unwrap().values, [4095]);
        assert_eq!(pgx(b"PG LM 12 1 1\n\xfe\x0f").unwrap().values, [4094]);
        assert!(pgx(b"PG MM 12 1 1\n\x0f\xff").is_err());
        assert!(pgx(b"PG ML 12 1 2\n\x0f\xff").is_err());
    }

    /// Codes of nine bits, one behind the other.
    fn codes(all: &[u32]) -> Vec<u8> {
        let bits: String = all.iter().map(|code| format!("{code:09b}")).collect();
        let padded = format!("{bits:0<width$}", width = bits.len().div_ceil(8) * 8);
        (0..padded.len()).step_by(8).map(|i| u8::from_str_radix(&padded[i..i + 8], 2).unwrap()).collect()
    }

    /// A TIFF of one strip, of the fields of 16 bits `(tag, value)` beside that, in either order of bytes.
    fn tiff_of(is_little: bool, fields: &[(u16, u16)], samples: &[u8]) -> Vec<u8> {
        let two = |n: u16| if is_little { n.to_le_bytes() } else { n.to_be_bytes() };
        let four = |n: u32| if is_little { n.to_le_bytes() } else { n.to_be_bytes() };
        let strip = [(273, 8), (279, u16::try_from(samples.len()).unwrap())];
        let all: Vec<(u16, u16)> = fields.iter().copied().chain(strip).collect();
        let mut out = if is_little { b"II*\0".to_vec() } else { b"MM\0*".to_vec() };
        out.extend(four(8 + samples.len() as u32));
        out.extend(samples);
        out.extend(two(all.len() as u16));
        for (tag, value) in all {
            out.extend([two(tag), two(3)].concat());
            out.extend(four(1));
            out.extend([two(value), [0, 0]].concat());
        }
        out
    }

    /// spec 070 FR21: a TIFF can have either byte of a sample first, and a component beside the colors, which is left out.
    #[test]
    fn pictures_of_tiff_are_read() {
        let of = |is_little: bool, components: u16, beside: &[(u16, u16)], bits: u16, samples: &[u8]| {
            let fields = [&[(256, 2), (257, 1), (258, bits), (277, components)], beside].concat();
            tiff(&tiff_of(is_little, &fields, samples)).unwrap()
        };
        assert_eq!(of(false, 1, &[], 16, &[1, 2, 3, 4]).values, [258, 772]);
        assert_eq!(of(true, 1, &[], 16, &[1, 2, 3, 4]).values, [513, 1027]);
        let beside = of(true, 2, &[(338, 1)], 8, &[1, 255, 3, 254]);
        assert_eq!((beside.components, beside.values), (1, vec![1, 3]));
        assert!(tiff(b"GIF89a").is_err());
    }

    /// spec 070 FR21: a word of LZW can be the one that is made by it.
    #[test]
    fn lzw_is_unpacked() {
        assert_eq!(unpacked(&codes(&[256, 7, 258, 258, 8, 257])).unwrap(), [7, 7, 7, 7, 7, 8]);
        assert_eq!(unpacked(&codes(&[256, 7, 8, 258, 257])).unwrap(), [7, 8, 7, 8]);
        assert!(unpacked(&codes(&[256, 258])).is_err());
    }

    /// spec 070 FR21: a component is within what the text allows by its largest difference and by the mean of their squares.
    #[test]
    fn errors_are_measured() {
        assert_eq!(errors(&[1, 2, 3, 4], &[1, 4, 3, 3]), (2, 1.25));
        assert_eq!(errors(&[], &[]), (0, 0.0));
        assert_eq!(whole(&[0xff, 0xfe, 0, 1], 2, true), [-2, 1]);
        assert_eq!(whole(&[0xff, 0xfe], 2, false), [0xfffe]);
    }

    /// spec 070 FR21: another picture, one of another size, and what is said to be wrong with the stream are each told.
    #[test]
    fn answers_are_judged() {
        let folder = std::env::temp_dir().join(format!("lean-web-jpx-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join("a.pgx");
        std::fs::write(&path, b"PG ML +8 2 1\n\x05\x06").unwrap();
        let expected =
            json!({ "components": [{ "picture": path.to_string_lossy(), "peak": 1, "mse": 0.5 }] });
        let case = Case { id: "a".into(), request: json!({}), expected };
        let answer = |samples: &str, width: usize, faults: &[&str]| json!({ "components": [{ "bits": 8, "signed": false, "width": width, "height": 1, "samples": samples }], "faults": faults });
        assert_eq!(Jpx.judge(&case, &answer("00050006", 2, &[])), Verdict::pass());
        assert_eq!(Jpx.judge(&case, &answer("00060006", 2, &[])), Verdict::pass());
        assert_ne!(Jpx.judge(&case, &answer("00060007", 2, &[])), Verdict::pass());
        assert_ne!(Jpx.judge(&case, &answer("00050006", 1, &[])), Verdict::pass());
        assert_ne!(Jpx.judge(&case, &answer("00050006", 2, &["B.11"])), Verdict::pass());
        assert_eq!(Jpx.judge(&case, &json!({ "wrong": "A.5" })), Verdict::fail("A.5"));
        // A file can break something itself, and one that needs what isn't built has to say what.
        let mut broken = case.clone();
        broken.expected["faults"] = json!(["B.11"]);
        assert_eq!(Jpx.judge(&broken, &answer("00050006", 2, &["B.11"])), Verdict::pass());
        assert_ne!(Jpx.judge(&broken, &answer("00050006", 2, &["B.12"])), Verdict::pass());
        let stops = Case { expected: json!({ "stops": "curves" }), ..case.clone() };
        assert_eq!(Jpx.judge(&stops, &json!({ "wrong": "unsupported \"curves\"" })), Verdict::pass());
        assert_ne!(Jpx.judge(&stops, &json!({ "wrong": "unsupported \"arrays\"" })), Verdict::pass());
        assert_ne!(Jpx.judge(&stops, &answer("00050006", 2, &[])), Verdict::pass());
        std::fs::remove_dir_all(&folder).unwrap();
    }

    /// spec 004 FR20: a case has the samples of each component by each profile, none where it has none, and one that is not there yet has to come out otherwise.
    #[test]
    fn cases_have_the_samples_of_each_profile() {
        let text = "# not yet: openjpeg\n# Why.\n\njpx 2 ff4f\n\nstandard:\n1 2\nnone\nopenjpeg:\nrefused\n";
        let own = of_given(&Given::read(text).unwrap()).unwrap();
        assert_eq!((own.components, own.data.as_str()), (2, "ff4f"));
        assert_eq!(own.gives["standard"], Some(vec![vec![1, 2], vec![]]));
        assert_eq!(own.gives["openjpeg"], None);
        for (from, to) in [("jpx", "gif"), ("jpx 2", "jpx 3"), ("1 2", "1 a"), ("none\n", "")] {
            let given = Given::read(&text.replace(from, to));
            assert!(given.and_then(|given| of_given(&given)).is_err(), "{to}");
        }
        let judged = |samples: Value, not_yet: bool, answer: &Value| {
            let case = Case {
                id: "a".into(),
                request: json!({}),
                expected: json!({ "samples": samples, "notYet": not_yet }),
            };
            Jpx.judge(&case, answer) == Verdict::pass()
        };
        let one = json!({ "components": [{ "bits": 8, "signed": false, "width": 2, "height": 1, "samples": "00010002" }] });
        let stopped = json!({ "wrong": "A.5" });
        assert!(
            judged(json!([[1, 2]]), false, &one)
                && !judged(json!([[1, 3]]), false, &one)
                && !judged(json!([[1, 2]]), false, &stopped)
        );
        assert!(
            judged(json!(null), true, &one)
                && judged(json!([[1, 3]]), true, &one)
                && !judged(json!([[1, 2]]), true, &one)
        );
    }
}
