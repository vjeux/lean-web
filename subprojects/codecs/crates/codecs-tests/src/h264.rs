//! `codecs/h264`: the bitstreams of ITU-T H.264.1 as the ITU's server has them (spec 068 FR9, FR19), each picture beside the samples that are published with them.
//!
//! An archive has a stream, or three, and most have the samples that it decodes to, one picture after the other. All of them are 33 GB when they are unpacked, for most have a list
//! of every element, too: so a stream and its samples are taken out of their archive when it is their turn. Where there are no samples, `h264-sums.txt` has a sum of what two other
//! decoders give alike, or of what one gives where the other can't decode the stream.
//!
//! The archives name no license, so nothing of them is in this repository but their names, a hash and these sums.
//!
//! `codecs/held` asks the same streams another question: whether each keeps to everything that the text asks of whoever makes a stream. No decoder asks that, and the ITU says of none of its streams
//! that it does not. So its answers are compared with another program, the JM reference software 19.1, in two steps. What limits are about is counted by both, and these numbers have to be the same as they
//! are, before any limit is held to them (`h264-counted.txt`): an exception that both had made would be seen there. Then the places that a stream does not keep to have to be those which JM's numbers
//! and the limits of the text give, or the bytes of the stream by themselves (`h264-held.txt`). One that keeps to everything by these has to keep to everything here.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{Cursor, Read as _};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Asked, Case, GIVEN, Given, Inputs, Over, Suite, Verdict};
use serde_json::{Value as Json, json};
use sha2::{Digest as _, Sha256};
use zip::ZipArchive;

use crate::frames::files;
use crate::ivf::hexadecimal;

pub struct H264;

/// What the streams keep to, beside the numbers of the JM reference software.
pub struct Held;

const STREAMS: &str = "h264-conformance";

/// The cases of the whole project about its text, from the directory of this sub-project's tests: streams on which decoders and the text are of two minds.
const PROFILES: &str = "../../../tests/profiles/h264";

/// What a stream has of all that limits are about, as another program counts it.
const COUNTED: &str = include_str!("h264-counted.txt");

/// The places that a stream does not keep to, each with the number of another program that says so.
const BROKEN: &str = include_str!("h264-held.txt");

/// The sums of streams without samples.
const SUMS: &str = include_str!("h264-sums.txt");

/// How the name of a stream ends, in an archive or by itself, and that of a file with samples.
const OF_STREAMS: [&str; 8] = ["264", "264patched", "26l", "avc", "bits", "h264", "jsv", "jvt"];
const OF_SAMPLES: [&str; 2] = ["qcif", "yuv"];

/// Files with something else than the pictures that come out of a decoder: gray where the sequence cuts its pictures off, and pictures that come again as their timing says, which
/// is for a display. Another file beside each of them has the pictures themselves.
const OTHER_SAMPLES: [&str; 4] =
    ["CVFC1_Sony_C.yuv", "CVSE2_Sony_B.yuv", "CVSE3_Sony_H.yuv", "CVSEFDFT3_Sony_E.yuv"];

/// Streams whose pictures have no color, and whose files with samples have two planes of gray behind each all the same, a quarter of its size each.
const WITH_GRAY: [&str; 3] = ["itu/HPCAMOLQ_BRCM_B", "itu/HPCVMOLQ_BRCM_B", "itu/alphaconformanceG/test7a43"];

/// An archive whose samples are beside two of its three streams, by their names. The third one has a sum.
const OF_THREE: &str = "alphaconformanceG";

impl Suite for H264 {
    fn name(&self) -> &str {
        "h264"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = bitstreams(inputs)?;
        for (name, path) in files(&inputs.own().join(PROFILES), GIVEN)? {
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
            all.extend(of_given(&name, &given).with_context(|| name)?);
        }
        Ok(all)
    }

    /// The stream and the samples beside it are taken out of their archive here, and are gone behind the answer.
    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        if case.request["pictures"].is_string() {
            return Ok(as_given(&program.ask(&case.request)?, &case.expected));
        }
        let text = |own: &Json| own.as_str().unwrap_or_default().to_string();
        let (file, stream) = (text(&case.request["file"]), text(&case.request["stream"]));
        if stream.is_empty() {
            let answer = program.ask(&json!({ "codec": "h264", "of": file }))?;
            return Ok(judged(&answer, None, &case.expected));
        }
        let mut archive = archive(Path::new(&file))?;
        let own = Unpacked::of(&case.id, &taken(&mut archive, &stream)?)?;
        let answer = program.ask(&json!({ "codec": "h264", "of": own.0 }))?;
        drop(own);
        let samples = case.expected["samples"].as_str();
        let mut samples = samples.map(|name| taken(&mut archive, name)).transpose()?;
        if WITH_GRAY.contains(&&*case.id) {
            let sizes = answer["bytes"].as_array().into_iter().flatten().filter_map(Json::as_u64);
            samples = samples.and_then(|all| without_gray(&all, sizes));
            if samples.is_none() {
                return Ok(Verdict::fail("no gray behind a picture"));
            }
        }
        Ok(judged(&answer, samples.as_deref(), &case.expected))
    }

    fn judge(&self, _: &Case, _: &Json) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

/// The bitstreams of the ITU, each with the file that has its samples or the sum of them.
fn bitstreams(inputs: &Inputs) -> Result<Vec<Case>> {
    let directory = inputs.directory(STREAMS)?;
    let mut sums = sums(SUMS)?;
    let mut all = Vec::new();
    let files = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in files {
        let path = entry?.path();
        let file = path.to_str().context("not UTF-8")?;
        let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
        let names = match &*ending(file) {
            "zip" => archive(&path)?.file_names().map(|own| Ok(own?.into_owned())).collect::<Result<_>>()?,
            _ => vec![],
        };
        for (stream, samples) in streams(name, &names).with_context(|| file.to_string())? {
            let id = if name == OF_THREE { format!("{name}/{}", stem(&stream)) } else { name.into() };
            // Whose streams they are: all of them together are one slice.
            let id = format!("itu/{id}");
            let expected = match (samples, sums.remove(id.trim_start_matches("itu/"))) {
                (Some(samples), None) => json!({ "samples": samples }),
                (None, Some(sum)) => sum,
                (None, None) => bail!("nobody says what {id} decodes to"),
                (Some(_), Some(_)) => bail!("{id} has its samples, and a sum too"),
            };
            all.push(Case { id, request: json!({ "file": file, "stream": stream }), expected });
        }
    }
    ensure!(sums.is_empty(), "there is no stream {:?}", sums.keys().next());
    Ok(all)
}

/// A stream of `tests/profiles/`, `h264 <hexadecimal digits>`, once for each profile: `done` and the sum of all its samples.
fn of_given(name: &str, given: &Given) -> Result<Vec<Case>> {
    let stream = given.input.strip_prefix("h264 ").context("no stream")?;
    let mut all = Vec::new();
    for (profile, gives) in &given.gives {
        let is_not_yet = given.not_yet.contains(profile);
        ensure!(
            is_not_yet || profile == "standard",
            "there is no profile `{profile}`, and it does not say so"
        );
        let [line] = &gives[..] else { bail!("{profile} gives more than a line") };
        let sum = line.strip_prefix("done ").with_context(|| format!("`{line}` has no sum"))?;
        all.push(Case {
            id: format!("profiles/{name}/{profile}"),
            request: json!({ "pictures": "h264", "stream": stream }),
            expected: json!({ "md5": sum, "notYet": is_not_yet }),
        });
    }
    Ok(all)
}

/// Hold an answer to what a profile gives. One that is not there yet gives something else, or it would not be missing.
fn as_given(answer: &Json, expected: &Json) -> Verdict {
    let Some(sum) = answer["md5"].as_str() else { return Verdict::fail("no pictures") };
    match (expected["md5"] == sum, expected["notYet"] == true) {
        (true, false) | (false, true) => Verdict::pass(),
        (true, true) => Verdict::fail("does what is said not to be there yet"),
        (false, false) => Verdict::fail("other samples"),
    }
}

impl Suite for Held {
    fn name(&self) -> &str {
        "held"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let (mut counted, mut broken) = (counted(COUNTED)?, broken(BROKEN)?);
        let mut all = bitstreams(inputs)?;
        for case in &mut all {
            let stream = case.id.trim_start_matches("itu/");
            let numbers = counted.remove(stream).with_context(|| format!("nobody counted {stream}"))?;
            case.expected =
                json!({ "counted": numbers, "broken": broken.remove(stream).unwrap_or_default() });
        }
        let left = counted.keys().chain(broken.keys()).next();
        ensure!(left.is_none(), "there is no stream {left:?}");
        Ok(all)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let text = |own: &Json| own.as_str().unwrap_or_default().to_string();
        let (file, stream) = (text(&case.request["file"]), text(&case.request["stream"]));
        let (path, unpacked) = if stream.is_empty() {
            (PathBuf::from(file), None)
        } else {
            let own = Unpacked::of(&case.id, &taken(&mut archive(Path::new(&file))?, &stream)?)?;
            (own.0.clone(), Some(own))
        };
        let answer = program.ask(&json!({ "held": "h264", "counted": true, "of": path }))?;
        drop(unpacked);
        Ok(held(&answer, &case.expected))
    }

    fn judge(&self, _: &Case, _: &Json) -> Verdict {
        Verdict::fail("is asked in `converse`")
    }
}

/// Hold what our program counts to what another one does, and the places that it names to those that the others' numbers give. Both are said without the stream and its numbers, so that streams
/// with the same difference stand together.
fn held(answer: &Json, expected: &Json) -> Verdict {
    let (Some(ended), Some(own), Some(numbers)) =
        (answer["ended"].as_str(), answer["broken"].as_array(), answer["counted"].as_object())
    else {
        return Verdict::fail("no answer");
    };
    if ended != "done" {
        return Verdict::fail(format!("ends with {ended}"));
    }
    let empty = serde_json::Map::new();
    let others = expected["counted"].as_object().unwrap_or(&empty);
    let names: BTreeSet<&String> = numbers.keys().chain(others.keys()).collect();
    let other: Vec<&str> = names
        .into_iter()
        .filter(|name| numbers.get(*name) != others.get(*name))
        .map(String::as_str)
        .collect();
    if !other.is_empty() {
        return Verdict::fail(format!("counts other {}", other.join(" and ")));
    }
    let of = |all: &[Json]| -> BTreeSet<String> {
        all.iter().filter_map(|place| place.as_str().map(str::to_string)).collect()
    };
    let (own, theirs) = (of(own), of(expected["broken"].as_array().map_or(&[], Vec::as_slice)));
    let more: Vec<&str> = own.difference(&theirs).map(String::as_str).collect();
    let less: Vec<&str> = theirs.difference(&own).map(String::as_str).collect();
    match (more.is_empty(), less.is_empty()) {
        (true, true) => Verdict::pass(),
        (false, _) => {
            Verdict::fail(format!("does not keep to {}, and by the others it does", more.join(" and ")))
        }
        (true, false) => {
            Verdict::fail(format!("keeps to {}, and by the others it does not", less.join(" and ")))
        }
    }
}

/// The lines of `h264-counted.txt`: the names of the numbers, and then for each stream its own.
fn counted(source: &str) -> Result<BTreeMap<String, Json>> {
    let mut lines = source.lines().filter(|line| !line.starts_with('#')).map(|line| line.split(' '));
    let names: Vec<&str> = lines.next().context("no names")?.skip(1).collect();
    let mut all = BTreeMap::new();
    for mut line in lines {
        let stream = line.next().unwrap_or_default();
        let numbers: Vec<i64> =
            line.map(str::parse).collect::<Result<_, _>>().with_context(|| stream.to_string())?;
        ensure!(numbers.len() == names.len(), "{stream} has {} numbers", numbers.len());
        let own: serde_json::Map<String, Json> =
            names.iter().zip(numbers).map(|(name, number)| (name.to_string(), number.into())).collect();
        ensure!(all.insert(stream.to_string(), own.into()).is_none(), "{stream} is there twice");
    }
    Ok(all)
}

/// The lines of `h264-held.txt`: a stream, a place as the program names it, and what another program says about it.
fn broken(source: &str) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let mut all: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for line in source.lines().filter(|line| !line.starts_with('#')) {
        let read = line.split_once(": ").and_then(|(place, why)| Some((place.split_once(' ')?, why)));
        let Some(((stream, place), why)) = read else { bail!("`{line}` is no line") };
        ensure!(!why.is_empty() && !place.contains(' '), "`{line}` is no line");
        let is_new = all.entry(stream.to_string()).or_default().insert(place.to_string());
        ensure!(is_new, "{stream} has {place} twice");
    }
    Ok(all)
}

/// A stream that was taken out of its archive, in a file that goes away, however its case ends.
struct Unpacked(PathBuf);

impl Unpacked {
    fn of(id: &str, data: &[u8]) -> Result<Unpacked> {
        // A program has one case at a time.
        let own = format!("lean-web-h264-{}-{}", std::process::id(), id.replace('/', "-"));
        let own = Unpacked(std::env::temp_dir().join(own));
        std::fs::write(&own.0, data).context("writing a stream")?;
        Ok(own)
    }
}

impl Drop for Unpacked {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Samples without the two gray planes behind each picture of these sizes; none when something else stands there.
fn without_gray(samples: &[u8], sizes: impl Iterator<Item = u64>) -> Option<Vec<u8>> {
    let (mut all, mut rest) = (Vec::new(), samples);
    for size in sizes {
        let (own, behind) = rest.split_at_checked(size as usize)?;
        let (gray, behind) = behind.split_at_checked(own.len() / 2)?;
        all.extend(own);
        rest = gray.iter().all(|sample| *sample == 128).then_some(behind)?;
    }
    all.extend(rest);
    Some(all)
}

/// Hold an answer to samples, picture by picture, or to a sum of the sums of all pictures.
fn judged(answer: &Json, samples: Option<&[u8]>, expected: &Json) -> Verdict {
    let list = |name: &str| answer[name].as_array();
    let (Some(ended), Some(sizes), Some(each)) = (answer["ended"].as_str(), list("bytes"), list("each"))
    else {
        return Verdict::fail("no answer");
    };
    if ended != "done" {
        return Verdict::fail(format!("ends with {ended}"));
    }
    let sizes = sizes.iter().map(|own| own.as_u64().unwrap_or_default() as usize);
    let each: Vec<&str> = each.iter().filter_map(Json::as_str).collect();
    let is_right = match samples {
        Some(mut rest) => {
            let mut is_right = true;
            for (size, sum) in sizes.zip(&each) {
                let Some((own, behind)) = rest.split_at_checked(size) else {
                    return Verdict::fail("more pictures");
                };
                is_right &= sha256(own) == **sum;
                rest = behind;
            }
            if !rest.is_empty() {
                return Verdict::fail("fewer pictures");
            }
            is_right
        }
        None => {
            if expected["pictures"] != each.len() {
                return Verdict::fail(if expected["pictures"].as_u64() < Some(each.len() as u64) {
                    "more pictures"
                } else {
                    "fewer pictures"
                });
            }
            let all: String = each.iter().map(|sum| format!("{sum}\n")).collect();
            expected["sum"] == sha256(all.as_bytes())
        }
    };
    if is_right && !each.is_empty() { Verdict::pass() } else { Verdict::fail("other samples") }
}

/// The streams of a file, each with the file that has its samples. One that is no archive is the stream itself, without a name in it.
fn streams(name: &str, names: &[String]) -> Result<Vec<(String, Option<String>)>> {
    if names.is_empty() {
        return Ok(vec![(String::new(), None)]);
    }
    // What a Macintosh leaves in an archive is no stream.
    let of = |ends: &[&str]| -> Vec<&String> {
        let mut own: Vec<&String> = names
            .iter()
            .filter(|own| ends.contains(&&*ending(own)) && !own.starts_with("__MACOSX/"))
            .collect();
        own.retain(|own| !OTHER_SAMPLES.contains(&own.rsplit('/').next().unwrap_or_default()));
        own.sort();
        own
    };
    let (streams, samples) = (of(&OF_STREAMS), of(&OF_SAMPLES));
    if name == OF_THREE {
        let beside = |own: &str| samples.iter().find(|one| stem(one) == stem(own)).map(|own| own.to_string());
        return Ok(streams.into_iter().map(|own| (own.clone(), beside(own))).collect());
    }
    ensure!(
        streams.len() == 1 && samples.len() < 2,
        "{} streams and {} files with samples",
        streams.len(),
        samples.len()
    );
    Ok(vec![(streams[0].clone(), samples.first().map(|own| own.to_string()))])
}

/// The lines of `h264-sums.txt`: a stream, how many pictures it has, and the SHA-256 of the lines with the SHA-256 of each picture in hexadecimal digits.
fn sums(source: &str) -> Result<BTreeMap<String, Json>> {
    let mut all = BTreeMap::new();
    for line in source.lines().filter(|line| !line.starts_with('#')) {
        let [name, pictures, sum] = line.split(' ').collect::<Vec<_>>()[..] else {
            bail!("`{line}` is no line")
        };
        let pictures: u64 = pictures.parse().with_context(|| line.to_string())?;
        ensure!(sum.len() == 64, "`{line}` has no SHA-256");
        let old = all.insert(name.to_string(), json!({ "pictures": pictures, "sum": sum }));
        ensure!(old.is_none(), "{name} is there twice");
    }
    Ok(all)
}

fn archive(path: &Path) -> Result<ZipArchive<Cursor<Vec<u8>>>> {
    let data = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    ZipArchive::new(Cursor::new(data)).with_context(|| path.display().to_string())
}

fn taken(archive: &mut ZipArchive<Cursor<Vec<u8>>>, name: &str) -> Result<Vec<u8>> {
    let mut all = Vec::new();
    archive.by_name(name).with_context(|| name.to_string())?.read_to_end(&mut all)?;
    Ok(all)
}

/// What stands behind the last dot of a name, in small letters, and what stands between the last slash and that dot.
fn ending(name: &str) -> String {
    name.rsplit_once('.').map(|(_, end)| end.to_lowercase()).unwrap_or_default()
}

fn stem(name: &str) -> &str {
    let own = name.rsplit('/').next().unwrap_or_default();
    own.rsplit_once('.').map_or(own, |(stem, _)| stem)
}

fn sha256(data: &[u8]) -> String {
    hexadecimal(&Sha256::digest(data))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR19: an archive of H.264.1 has one stream and its samples, whatever else is in it; of two files with samples one has the pictures of the decoder.
    #[test]
    fn archives_have_a_stream_and_its_samples() {
        let of = |name: &str, names: &[&str]| {
            streams(name, &names.iter().map(|own| own.to_string()).collect::<Vec<_>>())
        };
        let one = of(
            "Wool_A",
            &["Wool_A/Wool_A.264", "Wool_A/Wool_A.YUV", "Wool_A/Wool_A.trc", "__MACOSX/Wool_A.264"],
        );
        assert_eq!(one.unwrap(), [("Wool_A/Wool_A.264".into(), Some("Wool_A/Wool_A.YUV".into()))]);
        assert_eq!(of("Wool_A", &["a.jsv", "a.txt"]).unwrap(), [("a.jsv".into(), None)]);
        assert_eq!(of("Wool_A", &[]).unwrap(), [(String::new(), None)], "the file is the stream");
        let two = of("CVSE2_Sony_B", &["CVSE2_Sony_B-norpt.yuv", "CVSE2_Sony_B.jsv", "CVSE2_Sony_B.yuv"]);
        assert_eq!(two.unwrap(), [("CVSE2_Sony_B.jsv".into(), Some("CVSE2_Sony_B-norpt.yuv".into()))]);
        assert!(of("Wool_A", &["a.264", "b.264"]).is_err());
        assert!(of("Wool_A", &["a.264", "a.yuv", "b.yuv"]).is_err());
        let three = of(OF_THREE, &["x/a.264", "x/b.264patched", "x/b.yuv"]).unwrap();
        assert_eq!(three, [("x/a.264".into(), None), ("x/b.264patched".into(), Some("x/b.yuv".into()))]);
    }

    /// spec 068 FR19: what a stream has is counted alike, each number by its name, before any limit is held to it; and what it does not keep to is held to what other programs say, place by place, in
    /// both directions. A list with a line that says nothing is none.
    #[test]
    fn streams_are_held_to_what_others_say() {
        let count = |own: Json, others: Json| {
            let answer = json!({ "counted": own, "broken": ["A.3.3/8"], "ended": "done" });
            held(&answer, &json!({ "counted": others, "broken": ["A.3.3/8"] })).why
        };
        assert_eq!(count(json!({ "bits": 7, "slices": 2 }), json!({ "slices": 2, "bits": 7 })), "");
        assert_eq!(
            count(json!({ "bits": 7, "slices": 2 }), json!({ "slices": 3, "bits": 7 })),
            "counts other slices"
        );
        assert_eq!(count(json!({ "bits": 7 }), json!({ "slices": 2 })), "counts other bits and slices");
        let list = "# What others count.\nstream bits slices\nWool_A 7 2\nWool_B 9 -1\n";
        let all = counted(list).unwrap();
        assert_eq!(
            (&all["Wool_A"], &all["Wool_B"]["slices"]),
            (&json!({ "bits": 7, "slices": 2 }), &json!(-1))
        );
        assert!(counted(&format!("{list}Wool_B 9 -1\n")).is_err(), "a stream twice");
        assert!(counted("stream bits slices\nWool_A 7\n").is_err(), "a number less");
        let why = |own: &[&str], others: &[&str]| {
            let answer = json!({ "counted": {}, "broken": own, "ended": "done" });
            held(&answer, &json!({ "counted": {}, "broken": others })).why
        };
        assert_eq!(why(&[], &[]), "");
        assert_eq!(why(&["A.3.3/7", "B.1.2/8"], &["B.1.2/8", "A.3.3/7"]), "");
        assert_eq!(why(&["A.3.3/7"], &[]), "does not keep to A.3.3/7, and by the others it does");
        assert_eq!(
            why(&["A.3.3/8"], &["A.3.3/7", "A.3.3/8"]),
            "keeps to A.3.3/7, and by the others it does not"
        );
        assert_eq!(
            held(&json!({ "counted": {}, "broken": [], "ended": "error.undefined.lid" }), &json!({})).why,
            "ends with error.undefined.lid"
        );
        assert_eq!(held(&json!({}), &json!({})).why, "no answer");
        let list = "# What others say.\nWool_A A.3.2/14,15: 28 vectors, 16 are the most\nWool_A B.1.2/8: 29 pictures\n";
        assert_eq!(broken(list).unwrap()["Wool_A"], BTreeSet::from(["A.3.2/14,15".into(), "B.1.2/8".into()]));
        assert!(broken(&format!("{list}{}", list.lines().last().unwrap())).is_err(), "a place twice");
        assert!(broken("Wool_A A.3.2/14\n").is_err(), "no number stands against it");
    }

    /// spec 068 FR19: a case for the profiles is asked once for each, and one that is not there yet has to give something else than the text (spec 004 FR20).
    #[test]
    fn a_stream_has_what_each_profile_gives() {
        let text = "# not yet: jm\n# A stream.\n\nh264 00000127\n\nstandard:\ndone ab\njm:\ndone cd\n";
        let all = of_given("x", &Given::read(text).unwrap()).unwrap();
        let why = |sum: Json| -> Vec<String> {
            all.iter().map(|case| as_given(&json!({ "md5": sum }), &case.expected).why).collect()
        };
        let ids: Vec<&str> = all.iter().map(|case| &*case.id).collect();
        assert_eq!(ids, ["profiles/x/jm", "profiles/x/standard"]);
        assert_eq!(all[0].request, json!({ "pictures": "h264", "stream": "00000127" }));
        assert_eq!(why(json!("ab")), ["", ""]);
        assert_eq!(why(json!("cd")), ["does what is said not to be there yet", "other samples"]);
        assert_eq!(why(json!("ef")), ["", "other samples"]);
        assert_eq!(why(Json::Null), ["no pictures"; 2]);
        let other = Given::read(&text.replace("# not yet: jm\n", "")).unwrap();
        assert!(of_given("x", &other).is_err(), "nobody is there that does as JM does");
    }

    /// spec 068 FR19: each picture is held to the samples at its place, and a stream with more or fewer is told from one with others.
    #[test]
    fn pictures_are_judged_by_their_samples() {
        let answer = |ended: &str, own: &[&[u8]]| {
            let sizes: Vec<usize> = own.iter().map(|own| own.len()).collect();
            json!({ "ended": ended, "bytes": sizes, "each": own.iter().map(|own| sha256(own)).collect::<Vec<_>>() })
        };
        let why = |answer: &Json, samples: &[u8]| judged(answer, Some(samples), &Json::Null).why;
        let own = answer("done", &[b"ab", b"cde"]);
        assert_eq!(why(&own, b"abcde"), "");
        assert_eq!(why(&own, b"abcdf"), "other samples");
        assert_eq!(why(&own, b"abcd"), "more pictures");
        assert_eq!(why(&own, b"abcdef"), "fewer pictures");
        assert_eq!(why(&answer("error.refused.7.4.3/1", &[b"ab"]), b"ab"), "ends with error.refused.7.4.3/1");
        assert_eq!(why(&answer("done", &[]), b""), "other samples");
        assert_eq!(why(&json!({}), b""), "no answer");
        // Gray planes behind a picture without color are no samples of it, and nothing else may stand there.
        let gray = |own: &[u8], sizes: &[u64]| without_gray(own, sizes.iter().copied());
        assert_eq!(gray(b"abcd\x80\x80ef\x80", &[4, 2]).unwrap(), b"abcdef");
        assert_eq!(gray(b"abcd\x80\x80ef\x80", &[4]).unwrap(), b"abcdef\x80", "one picture too few");
        assert_eq!(gray(b"abcd\x80\x81", &[4]), None);
        assert_eq!(gray(b"abcd\x80", &[4]), None);
        // By a sum of sums, where there are no samples.
        let lines = format!("{}\n{}\n", sha256(b"ab"), sha256(b"cde"));
        let list = format!("# What others give.\nWool_A 2 {}\n", sha256(lines.as_bytes()));
        let expected = &sums(&list).unwrap()["Wool_A"];
        let why = |own: &[&[u8]]| judged(&answer("done", own), None, expected).why;
        assert_eq!(why(&[b"ab", b"cde"]), "");
        assert_eq!(why(&[b"ab", b"cdf"]), "other samples");
        assert_eq!(why(&[b"ab"]), "fewer pictures");
        assert_eq!(why(&[b"ab", b"cde", b"f"]), "more pictures");
        assert!(sums(&format!("{list}{}", list.lines().last().unwrap())).is_err(), "a stream twice");
        assert!(sums("Wool_A 2 abc\n").is_err());
    }
}
