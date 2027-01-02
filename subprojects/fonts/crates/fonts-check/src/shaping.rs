//! `fonts/shaping`: the shaping tests that HarfBuzz has, its own, Adobe's `aots` and Unicode's `text-rendering-tests` (spec 064 FR6, FR9); and the cases of `tests/profiles/apple-truetype/`, which are
//! small fonts with which HarfBuzz does something else than Apple's manual says. Each of these has the font in hexadecimal digits, and what comes of its text for the manual and for HarfBuzz.
//!
//! A line of a `.tests` file is a font, the options of HarfBuzz's program, a text and what it makes of it: `[A=0+500|B=1@10,20+600]`, each glyph with its name, its
//! cluster, how far it is moved and how far the pen goes on. The Lean program gives numbers of the font's units as they are, and HarfBuzz whole numbers at the size of
//! the test. So a number is right when it is the exact one, and where something is scaled or varied when it is as near as rounding every part of it can bring it.

use std::io::{BufRead as _, Write as _};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, GIVEN, Given, Inputs, Suite, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::engines::worker;
use crate::rows::OURS;

pub struct Shaping;

const DIRECTORY: &str = "test/shape/data";
/// Adobe's tests are of the lookups of OpenType, and Unicode's of what a font looks like; HarfBuzz's own, `in-house`, are of what its engine does where the text says something else or nothing.
const PARTS: [&str; 3] = ["aots", "in-house", "text-rendering-tests"];

/// Where our own cases are, from the root of the checkout, and the directories of texts in it.
const PROFILES: &str = "tests/profiles";
const TEXTS: [&str; 1] = ["apple-truetype"];

/// What a test expects, and what is needed to compare it.
#[derive(Debug, Default, Serialize, Deserialize)]
struct Expected {
    glyphs: String,
    has_names: bool,
    has_clusters: bool,
    has_positions: bool,
    /// Without advances the places are those on the line.
    has_advances: bool,
    /// The size of the test, for x and y; without one it is that of the font's units.
    size: Option<(i64, i64)>,
    is_varied: bool,
}

/// Two numbers as a fraction, and a glyph as the Lean program has it: its number, its name, its cluster, where it is moved to, and how far the pen goes on.
pub type Fraction = (i64, i64);
pub type Placed = (u32, String, u32, Fraction, Fraction, Fraction);

/// What the Lean program says.
#[derive(Debug, Deserialize)]
pub struct Answer {
    direction: String,
    #[serde(rename = "unitsPerEm")]
    units_per_em: i64,
    pub glyphs: Vec<Placed>,
}

/// A glyph as a test has it.
#[derive(Debug, PartialEq)]
struct Glyph<'a> {
    name: &'a str,
    cluster: Option<u32>,
    offset: (i64, i64),
    advance: (i64, i64),
}

impl Suite for Shaping {
    fn name(&self) -> &str {
        "shaping"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = read(inputs.directory("harfbuzz")?)?.0;
        for text in TEXTS {
            all.extend(given(&inputs.own().join("../../..").join(PROFILES).join(text), text)?);
        }
        Ok(all)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let found = read(inputs.directory("harfbuzz")?)?.1;
        Ok(found.into_iter().map(|(id, why)| (id, Cause::left_out(why, None))).collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if answer.get("ended").is_some() {
            return Verdict::pass();
        }
        if let Some(fault) = answer.get("fault").and_then(Value::as_str) {
            return Verdict::fail(format!("the font cannot be read: {fault}"));
        }
        let read = Answer::deserialize(answer).context("no answer about a text").and_then(|answer| {
            let expected = Expected::deserialize(&case.expected)?;
            let glyphs = glyphs(&expected)?;
            Ok(judged(&answer, &expected, &glyphs))
        });
        match read {
            Ok(None) => Verdict::pass(),
            Ok(Some(why)) => Verdict::fail(why),
            Err(why) => Verdict::fail(format!("{why:#}")),
        }
    }
}

/// The cases of a directory, one for each profile that a file has an answer for: `standard`, which is the text, and `harfbuzz`.
fn given(directory: &Path, text: &str) -> Result<Vec<Case>> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut paths = entries.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
    paths.retain(|path| path.extension().is_some_and(|end| end == GIVEN));
    paths.sort();
    let mut all = Vec::new();
    for path in paths {
        let name = path.file_stem().unwrap_or_default().to_string_lossy().to_string();
        let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
        let asked: Value = serde_json::from_str(&given.input).with_context(|| name.clone())?;
        for (profile, lines) in &given.gives {
            ensure!(matches!(&profile[..], "standard" | "harfbuzz"), "{name}: nobody is called {profile}");
            let [line] = &lines[..] else { bail!("{name}: {lines:?} are not one line") };
            let mut request = asked.clone();
            request["client"] = json!(profile);
            let expected = Expected {
                glyphs: line.clone(),
                has_clusters: true,
                has_positions: true,
                has_advances: true,
                ..Expected::default()
            };
            glyphs(&expected).with_context(|| name.clone())?;
            let slice = if profile == "standard" { OURS } else { "profiles" };
            all.push(Case {
                id: format!("{slice}/{text}/{name}/{profile}"),
                request,
                expected: serde_json::to_value(expected)?,
            });
        }
    }
    Ok(all)
}

/// The cases of all files, and what is none with why.
type Found = (Vec<Case>, Vec<(String, String)>);

fn read(root: &Path) -> Result<Found> {
    let (mut cases, mut left_out) = (Vec::new(), Vec::new());
    for part in PARTS {
        let directory = root.join(DIRECTORY).join(part).join("tests");
        let entries =
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
        let mut files: Vec<_> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
        files.sort();
        for path in files.iter().filter(|path| path.extension().is_some_and(|end| end == "tests")) {
            let name = path.file_stem().unwrap_or_default().to_string_lossy().into_owned();
            let text =
                std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
            // Which shapers a file is for, when not for all.
            let mut shapers: Option<String> = None;
            for (at, line) in text.lines().enumerate() {
                let line = line.trim_end();
                if let Some(rule) = line.strip_prefix('@') {
                    if let Some((name, names)) = rule.split_once('=')
                        && matches!(name, "shapers" | "shaper")
                    {
                        shapers = Some(names.split('#').next().unwrap_or_default().trim().to_string());
                    }
                    continue;
                }
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                let id = format!("{part}/{name}/{}", at + 1);
                let is_ours = |names: &str| names.split(',').any(|name| name == "ot");
                if let Some(names) = shapers.as_deref().filter(|names| !is_ours(names)) {
                    left_out.push((id, format!("it is about the shaper {names}")));
                    continue;
                }
                match case(&directory, line).with_context(|| format!("{}:{}", path.display(), at + 1))? {
                    Ok((request, expected)) => {
                        cases.push(Case { id, request, expected: serde_json::to_value(expected)? })
                    }
                    Err(why) => left_out.push((id, why)),
                }
            }
        }
    }
    Ok((cases, left_out))
}

/// The words of a line of options, as a shell takes them apart.
fn split(options: &str) -> Vec<String> {
    let (mut out, mut word, mut quote) = (Vec::new(), None::<String>, None);
    for c in options.chars() {
        match quote {
            Some(mark) if c == mark => quote = None,
            Some(_) => word.get_or_insert_default().push(c),
            None if c == '"' || c == '\'' => {
                quote = Some(c);
                word.get_or_insert_default();
            }
            None if c.is_whitespace() => out.extend(word.take()),
            None => word.get_or_insert_default().push(c),
        }
    }
    out.extend(word);
    out
}

/// A list of characters, `U+0061,U+0062` or without the `U+`.
fn characters(text: &str) -> Result<Vec<u32>> {
    let one = |c: &str| {
        u32::from_str_radix(
            c.trim().trim_start_matches("U+").trim_start_matches("u+").trim_start_matches("0x"),
            16,
        )
    };
    text.split([',', ' '])
        .filter(|c| !c.is_empty())
        .map(|c| one(c).with_context(|| format!("`{c}` is no character")))
        .collect()
}

/// A feature as HarfBuzz's program takes it: `kern`, `-kern`, `aalt=2`, `kern[1:5]=0`.
fn feature(text: &str) -> Result<Value> {
    let (is_off, rest) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.strip_prefix('+').unwrap_or(text)),
    };
    let rest = rest.replace(['"', '\''], "");
    let (rest, value) = match rest.split_once('=') {
        Some((rest, "on" | "true")) => (rest.to_string(), 1),
        Some((rest, "off" | "false")) => (rest.to_string(), 0),
        Some((rest, value)) => {
            (rest.to_string(), value.parse().with_context(|| format!("`{value}` is no value"))?)
        }
        None => (rest, u32::from(!is_off)),
    };
    let number = |text: &str| text.parse::<u32>().with_context(|| format!("`{text}` is no place"));
    let (tag, first, last) = match rest.split_once('[') {
        None => (rest.as_str(), 0, None),
        Some((tag, part)) => {
            let part = part.trim_end_matches(']');
            match part.split_once([':', ';']) {
                Some((first, last)) => {
                    let first = if first.is_empty() { 0 } else { number(first)? };
                    (tag, first, if last.is_empty() { None } else { Some(number(last)?) })
                }
                None if part.is_empty() => (tag, 0, None),
                None => (tag, number(part)?, Some(number(part)? + 1)),
            }
        }
    };
    Ok(json!([format!("{tag:<4}"), value, first, last]))
}

/// A value of an axis in 1/65536.
fn axis(text: &str) -> Result<Value> {
    let (tag, value) = text.split_once('=').with_context(|| format!("`{text}` is no value of an axis"))?;
    let value: f64 = value.parse().with_context(|| format!("`{value}` is no number"))?;
    Ok(json!([format!("{tag:<4}"), (value * 65536.0).round() as i64]))
}

/// What is asked for a line, and what is expected; or why it is no case.
fn case(directory: &Path, line: &str) -> Result<Result<(Value, Expected), String>> {
    let parts: Vec<&str> = line.splitn(4, ';').collect();
    let [font, options, text, glyphs] = parts[..] else { bail!("a test without its four parts: {line}") };
    // A font of the system says how its file begins behind an `@`.
    let font = font.split('@').next().unwrap_or_default();
    let path = directory.join(font);
    if font.starts_with('/') || !path.is_file() {
        return Ok(Err(format!("the font {font} is not there")));
    }
    let mut request = json!({ "of": path, "shape": characters(text)? });
    let mut expected = Expected {
        glyphs: glyphs.trim().to_string(),
        has_names: true,
        has_clusters: true,
        has_positions: true,
        has_advances: true,
        ..Expected::default()
    };
    let (mut features, mut axes, mut needs) = (Vec::new(), Vec::new(), Vec::<String>::new());
    let mut words = split(options).into_iter();
    while let Some(word) = words.next() {
        let (name, mut value) = match word.split_once('=') {
            Some((name, value)) => (name.to_string(), Some(value.to_string())),
            None => (word.clone(), None),
        };
        let mut value = || -> Result<String> {
            value.take().or_else(|| words.next()).with_context(|| format!("`{name}` without a value"))
        };
        match name.as_str() {
            "--font-funcs" | "--face-loader" => drop(value()?),
            "--shapers" | "--shaper" => {
                let names = value()?;
                if !names.split(',').any(|name| name == "ot") {
                    return Ok(Err(format!("it is about the shaper {names}")));
                }
            }
            "--no-glyph-names" => expected.has_names = false,
            "--no-clusters" => expected.has_clusters = false,
            "--no-positions" => expected.has_positions = false,
            "--ned" => (expected.has_advances, expected.has_clusters) = (false, false),
            "--font-size" => {
                let sizes = value()?;
                let (x, y) = sizes.split_once(',').unwrap_or((&sizes, &sizes));
                expected.size = Some((x.parse()?, y.parse()?));
            }
            "--features" => {
                for text in value()?.split(',') {
                    features.push(feature(text)?);
                }
            }
            "--variations" => {
                expected.is_varied = true;
                for text in value()?.split(',') {
                    axes.push(axis(text)?);
                }
            }
            "--direction" => {
                let given = value()?.to_lowercase();
                let full = ["ltr", "rtl", "ttb", "btt"].into_iter().find(|name| name[..1] == given[..1]);
                request["direction"] = json!(full.with_context(|| format!("`{given}` is no direction"))?);
            }
            "--script" => {
                let given = value()?.to_lowercase();
                ensure!(given.len() == 4 && given.is_ascii(), "`{given}` is no script");
                request["script"] = json!(format!("{}{}", given[..1].to_uppercase(), &given[1..]));
            }
            "--language" => request["language"] = json!(value()?),
            "--face-index" => request["index"] = json!(value()?.parse::<u32>()?),
            // HarfBuzz's own flags of where a line can be broken, which stand behind a `#`.
            "--single-par"
            | "--show-flags"
            | "--unsafe-to-concat"
            | "--safe-to-insert-tatweel"
            | "--verify" => {}
            "--unicodes-before" => request["before"] = json!(characters(&value()?)?),
            "--unicodes-after" => request["after"] = json!(characters(&value()?)?),
            "--cluster-level" => request["clusters"] = json!(value()?.parse::<u32>()?),
            "--remove-default-ignorables" => request["ignorables"] = json!("remove"),
            "--preserve-default-ignorables" => request["ignorables"] = json!("keep"),
            "--bot" => request["begins"] = json!(true),
            "--eot" => request["ends"] = json!(true),
            "--font-ppem" => request["size"] = json!(value()?.parse::<u32>()?),
            // In 1/65536 of a point.
            "--font-ptem" => request["points"] = json!((value()?.parse::<f64>()? * 65536.0).round() as i64),
            "--show-extents" => {}
            "--font-slant" | "--font-bold" | "--not-found-variation-selector-glyph" => {
                needs.push(format!("the option {name}={}", value()?))
            }
            other => return Ok(Err(format!("the option {other}"))),
        }
    }
    if !features.is_empty() {
        request["features"] = json!(features);
    }
    if !axes.is_empty() {
        request["axes"] = json!(axes);
    }
    if !needs.is_empty() {
        request["needs"] = json!(needs);
    }
    // Adobe's own program for its tests has all of its texts in Latin and English (`hb-aots-tester.cpp`), which the lines don't say.
    if directory.parent().is_some_and(|part| part.ends_with("aots")) {
        request["script"] = json!("Latn");
        request["language"] = json!("en");
    }
    // Any glyphs are right here, and the test is whether it comes to an end.
    if expected.glyphs == "*" && !directory.as_os_str().is_empty() {
        request["whether"] = json!("ends");
    }
    Ok(Ok((request, expected)))
}

/// The glyphs of a test. What stands behind a `#` or in `<…>` is not of shaping: HarfBuzz's flags, and the size of the glyph's box.
fn glyphs(expected: &Expected) -> Result<Vec<Glyph<'_>>> {
    let inner = expected
        .glyphs
        .strip_prefix('[')
        .and_then(|text| text.strip_suffix(']'))
        .with_context(|| format!("`{}` are no glyphs", expected.glyphs))?;
    let pair = |text: &str| -> Result<(i64, i64)> {
        let (x, y) = text.split_once(',').unwrap_or((text, "0"));
        Ok((
            x.parse().with_context(|| format!("`{text}` is no place"))?,
            y.parse().with_context(|| format!("`{text}` is no place"))?,
        ))
    };
    let one = |text| -> Result<Glyph<'_>> {
        let text: &str = text;
        let text = text.split_once('<').map_or(text, |(text, _)| text);
        let text = text.split_once('#').map_or(text, |(text, _)| text);
        let (text, advance) = match (expected.has_positions && expected.has_advances)
            .then(|| text.rsplit_once('+'))
            .flatten()
        {
            Some((text, advance)) => (text, pair(advance)?),
            None => (text, (0, 0)),
        };
        let (text, offset) = match expected.has_positions.then(|| text.rsplit_once('@')).flatten() {
            Some((text, offset)) => (text, pair(offset)?),
            None => (text, (0, 0)),
        };
        let (name, cluster) = match expected.has_clusters.then(|| text.rsplit_once('=')).flatten() {
            Some((name, cluster)) => {
                (name, Some(cluster.parse().with_context(|| format!("`{cluster}` is no cluster"))?))
            }
            None => (text, None),
        };
        Ok(Glyph { name, cluster, offset, advance })
    };
    if inner.is_empty() { Ok(Vec::new()) } else { inner.split('|').map(one).collect() }
}

/// What is wrong with an answer, if anything is.
fn judged(answer: &Answer, expected: &Expected, glyphs: &[Glyph]) -> Option<String> {
    let name = |glyph: &Placed| {
        if !expected.has_names {
            glyph.0.to_string()
        } else if glyph.1.is_empty() {
            format!("gid{}", glyph.0)
        } else {
            glyph.1.clone()
        }
    };
    let names: Vec<String> = answer.glyphs.iter().map(name).collect();
    if names.len() != glyphs.len() {
        return Some(
            if names.len() < glyphs.len() { "glyphs are missing" } else { "there are too many glyphs" }
                .to_string(),
        );
    }
    if names.iter().zip(glyphs).any(|(name, glyph)| name != glyph.name) {
        let mut own: Vec<&str> = names.iter().map(String::as_str).collect();
        let mut theirs: Vec<&str> = glyphs.iter().map(|glyph| glyph.name).collect();
        own.sort_unstable();
        theirs.sort_unstable();
        let is_order = own == theirs;
        return Some(if is_order { "the glyphs are in another order" } else { "other glyphs" }.to_string());
    }
    if expected.has_clusters
        && answer
            .glyphs
            .iter()
            .zip(glyphs)
            .any(|(own, glyph)| glyph.cluster.is_some_and(|cluster| cluster != own.2))
    {
        return Some("other clusters".to_string());
    }
    if !expected.has_positions {
        return None;
    }
    let size = expected.size.unwrap_or((answer.units_per_em, answer.units_per_em));
    let is_vertical = matches!(answer.direction.as_str(), "ttb" | "btt");
    let at = |(numerator, denominator): (i64, i64), size: i64| {
        numerator as f64 * size as f64 / (denominator as f64 * answer.units_per_em as f64)
    };
    // Without a scale and without a design space there is nothing to round.
    let is_exact =
        !expected.is_varied && size.0 % answer.units_per_em == 0 && size.1 % answer.units_per_em == 0;
    let (mut pen, mut wrong) = ((0.0, 0.0), Vec::new());
    for (k, (own, glyph)) in answer.glyphs.iter().zip(glyphs).enumerate() {
        let place = (at(own.3, size.0), at(own.4, size.1));
        let advance = if is_vertical { (0.0, -at(own.5, size.1)) } else { (at(own.5, size.0), 0.0) };
        let near = |a: f64, b: i64, parts: usize| {
            (a - b as f64).abs() <= if is_exact { 0.0001 } else { 0.5001 * (parts + 1) as f64 }
        };
        let offset = if expected.has_advances { (place.0 - pen.0, place.1 - pen.1) } else { place };
        // On the line every glyph before this one has been rounded.
        let parts = if expected.has_advances { 2 } else { 2 + k };
        if !near(offset.0, glyph.offset.0, parts) || !near(offset.1, glyph.offset.1, parts) {
            wrong.push("other places");
        }
        if expected.has_advances
            && (!near(advance.0, glyph.advance.0, 1) || !near(advance.1, glyph.advance.1, 1))
        {
            wrong.push("other advances");
        }
        pen = (pen.0 + advance.0, pen.1 + advance.1);
    }
    wrong.sort_unstable();
    wrong.dedup();
    (!wrong.is_empty())
        .then(|| format!("{}{}", wrong.join(" and "), if is_vertical { ", in vertical text" } else { "" }))
}

/// The question about a text to HarfBuzz itself (`harfbuzz_driver.cc`), for a font that stands at its path and at the size that is expected.
pub fn question(request: &Value, size: Option<(i64, i64)>) -> String {
    let list = |name: &str| {
        let all = request[name].as_array().into_iter().flatten();
        all.map(Value::to_string).collect::<Vec<_>>().join(",")
    };
    let word = |name: &str| request[name].as_str().unwrap_or_default().to_string();
    let number = |name: &str| request[name].as_i64().unwrap_or_default();
    let parts = |name: &str| -> Vec<String> {
        let all = request[name].as_array().into_iter().flatten();
        let one = |own: &Value| {
            let own = own.as_array().into_iter().flatten();
            let own = own.map(|part| part.as_str().map_or_else(|| part.to_string(), str::to_string));
            own.map(|part| if part == "null" { "-1".to_string() } else { part }).collect::<Vec<_>>().join(":")
        };
        all.map(one).collect()
    };
    let mut flags = 0;
    flags |= i64::from(request["begins"] == true) | (2 * i64::from(request["ends"] == true));
    flags |= match request["ignorables"].as_str() {
        Some("keep") => 4,
        Some("remove") => 8,
        _ => 0,
    };
    let (width, height) = size.unwrap_or_default();
    [
        "shape".to_string(),
        word("of"),
        number("index").to_string(),
        list("before"),
        list("shape"),
        list("after"),
        word("direction"),
        word("script"),
        word("language"),
        parts("features").join(","),
        parts("axes").join(","),
        number("clusters").to_string(),
        flags.to_string(),
        number("size").to_string(),
        number("points").to_string(),
        width.to_string(),
        height.to_string(),
    ]
    .join("|")
}

/// What HarfBuzz gives, in the form of our program: each glyph has its place on the line, as a fraction of an em.
pub fn theirs(answer: &Value, size: Option<(i64, i64)>) -> Result<Answer> {
    let direction = answer["direction"].as_str().context("HarfBuzz has laid out nothing")?.to_string();
    let units_per_em = answer["unitsPerEm"].as_i64().context("no units")?;
    let size = size.unwrap_or((units_per_em, units_per_em));
    let is_vertical = matches!(direction.as_str(), "ttb" | "btt");
    let (mut pen, mut glyphs) = ((0, 0), Vec::new());
    for own in answer["glyphs"].as_array().context("no glyphs")? {
        let n = |k: usize| own[k].as_i64().with_context(|| format!("no number in {own}"));
        let (x, y) = (pen.0 + n(3)?, pen.1 + n(4)?);
        let advance =
            if is_vertical { (-n(6)? * units_per_em, size.1) } else { (n(5)? * units_per_em, size.0) };
        let name = own[1].as_str().unwrap_or_default();
        let name = if name.starts_with("gid") { String::new() } else { name.to_string() };
        glyphs.push((
            u32::try_from(n(0)?)?,
            name,
            u32::try_from(n(2)?)?,
            (x * units_per_em, size.0),
            (y * units_per_em, size.1),
            advance,
        ));
        pen = (pen.0 + n(5)?, pen.1 + n(6)?);
    }
    Ok(Answer { direction, units_per_em, glyphs })
}

/// `shape`: the tests whose names begin so, with what the library makes of each beside what is expected. `--all` shows those that pass, too, `--harfbuzz` what HarfBuzz itself makes of each, and
/// `--standard` what the texts say. `--lines` takes its tests from the input in place of those of HarfBuzz, one on each line, with `*` for glyphs that nobody expects; its fonts are there from the
/// root of the checkout.
pub fn show(arguments: &[String]) -> Result<()> {
    let has_lines = arguments.iter().any(|word| word == "--lines");
    let is_all = has_lines || arguments.iter().any(|word| word == "--all");
    let names: Vec<&String> = arguments.iter().filter(|word| !word.starts_with("--")).collect();
    let root = Path::new("external/harfbuzz")
        .read_dir()?
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| path.is_dir())
        .max()
        .context("no HarfBuzz in external")?;
    let mut cases = Vec::new();
    if has_lines {
        for (at, line) in std::io::stdin().lines().enumerate() {
            let line = line?;
            if line.trim().is_empty() || line.starts_with('#') {
                continue;
            }
            match case(Path::new(""), &line)? {
                Ok((request, expected)) => {
                    cases.push(Case {
                        id: format!("line {}", at + 1),
                        request,
                        expected: serde_json::to_value(expected)?,
                    });
                }
                Err(why) => println!("line {}: {why}", at + 1),
            }
        }
    } else {
        cases = read(&root.canonicalize()?)?.0;
        for text in TEXTS {
            cases.extend(given(&Path::new(PROFILES).join(text), text)?);
        }
    }
    let cases: Vec<Case> = cases
        .into_iter()
        .filter(|case| names.is_empty() || names.iter().any(|name| case.id.starts_with(name.as_str())))
        .collect();
    let mut child = std::process::Command::new(".lake/build/bin/lean-web-fonts")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .context("the program is built with `lake build lean-web-fonts`")?;
    let mut input = child.stdin.take().context("no input")?;
    let has_standard = arguments.iter().any(|word| word == "--standard");
    let mut requests: Vec<String> = cases.iter().map(|case| case.request.to_string()).collect();
    if has_standard {
        // behind them the same of the texts
        requests.extend(cases.iter().map(|case| {
            let mut request = case.request.clone();
            request["client"] = json!("standard");
            request.to_string()
        }));
    }
    let writer = std::thread::spawn(move || requests.iter().try_for_each(|line| writeln!(input, "{line}")));
    let output = std::io::BufReader::new(child.stdout.take().context("no output")?);
    let answers: Vec<Value> =
        output.lines().map(|line| Ok(serde_json::from_str(&line?)?)).collect::<Result<_>>()?;
    let _ = writer.join();
    child.wait()?;
    let has_harfbuzz = arguments.iter().any(|word| word == "--harfbuzz");
    let mut harfbuzz = if has_harfbuzz { Some(worker(crate::engines::harfbuzz(&root)?)) } else { None };
    let mut kinds: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    let (mut passed, mut failed) = (0, 0);
    for (k, case) in cases.iter().enumerate() {
        let answer = answers.get(k).cloned().unwrap_or(Value::Null);
        let why = if has_lines { String::new() } else { Shaping.judge(case, &answer).why };
        if why.is_empty() {
            passed += 1
        } else {
            failed += 1
        }
        if why.is_empty() && !is_all {
            continue;
        }
        let text: Vec<String> = case.request["shape"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_u64)
            .map(|c| format!("{c:04X}"))
            .collect();
        let options: Vec<String> = case
            .request
            .as_object()
            .into_iter()
            .flatten()
            .filter(|(name, _)| !matches!(name.as_str(), "of" | "shape"))
            .map(|(name, value)| format!("{name}={value}"))
            .collect();
        let font = case.request["of"].as_str().and_then(|path| path.rsplit('/').next()).unwrap_or_default();
        let shown = |own: &Answer| {
            let glyphs = own.glyphs.iter().map(|g| {
                let at = |(a, b): (i64, i64)| (a as f64 / b as f64 * 100.0).round() / 100.0;
                format!(
                    "{}={}@{},{}+{}",
                    if g.1.is_empty() { format!("gid{}", g.0) } else { g.1.clone() },
                    g.2,
                    at(g.3),
                    at(g.4),
                    at(g.5)
                )
            });
            glyphs.collect::<Vec<_>>().join("|")
        };
        let ours = Answer::deserialize(&answer);
        let own = ours.as_ref().map(shown);
        let standard = answers.get(cases.len() + k).filter(|_| has_standard).map(|answer| {
            let own = Answer::deserialize(answer).map(|own| shown(&own));
            own.unwrap_or_else(|_| answer.to_string())
        });
        println!(
            "{}: {}\n  {font} {} {}\n  - {}\n  + [{}]",
            case.id,
            if why.is_empty() { "passes" } else { &why },
            text.join(" "),
            options.join(" "),
            case.expected["glyphs"].as_str().unwrap_or_default(),
            own.unwrap_or_else(|_| answer.to_string())
        );
        if let Some(standard) = standard {
            println!("  s [{standard}]");
        }
        let Some(harfbuzz) = &mut harfbuzz else { continue };
        let expected = Expected::deserialize(&case.expected)?;
        // such a test only asks whether it comes to an end
        if expected.glyphs == "*" && !has_lines {
            continue;
        }
        let mut asked = case.request.clone();
        // our own cases have their font in digits
        if let Some(digits) = asked["font"].as_str() {
            let bytes: Vec<u8> = (0..digits.len() / 2)
                .map(|k| u8::from_str_radix(&digits[2 * k..2 * k + 2], 16))
                .collect::<Result<_, _>>()
                .with_context(|| format!("{}: no digits", case.id))?;
            let path = Path::new("target").join(format!("shape-{}.ttf", std::process::id()));
            std::fs::write(&path, bytes)?;
            asked["of"] = json!(path);
        }
        let line = question(&asked, expected.size);
        let their: Value = crate::engines::answer(harfbuzz.ask(&line)?)?;
        let kind = match theirs(&their, expected.size) {
            Err(why) => {
                println!("  h {why:#}");
                "HarfBuzz lays out nothing"
            }
            Ok(their) => {
                println!("  h [{}]", shown(&their));
                if has_lines {
                    continue;
                }
                let is_expected = judged(&their, &expected, &glyphs(&expected)?).is_none();
                // the same glyphs, each within a unit of the size that is asked for
                let is_ours = ours.is_ok_and(|ours| {
                    let near = |a: Fraction, b: Fraction| {
                        let of = |(n, d): Fraction| n as f64 / d as f64;
                        let unit = expected.size.map_or(1.0, |(x, _)| ours.units_per_em as f64 / x as f64);
                        (of(a) - of(b)).abs() <= 1.01 * unit * ours.glyphs.len().max(1) as f64
                    };
                    ours.glyphs.len() == their.glyphs.len()
                        && ours.glyphs.iter().zip(&their.glyphs).all(|(a, b)| {
                            (a.0, a.2) == (b.0, b.2) && near(a.3, b.3) && near(a.4, b.4) && near(a.5, b.5)
                        })
                });
                match (is_expected, is_ours) {
                    (true, _) => "HarfBuzz gives what the test expects",
                    (false, true) => "HarfBuzz gives our glyphs, and not what the test expects",
                    (false, false) => "HarfBuzz gives neither",
                }
            }
        };
        println!("  = {kind}");
        *kinds.entry(kind).or_default() += 1;
    }
    println!("{passed} pass, {failed} do not");
    kinds.iter().for_each(|(kind, count)| println!("{count:>5}  {kind}"));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR9: a line of a test, with its options, its text and its glyphs.
    #[test]
    fn a_test_is_read() {
        let expected = Expected {
            glyphs: "[a.alt=0@-3,4+500|b=2+600,-7#1<1,2,3,4>]".into(),
            has_names: true,
            has_clusters: true,
            has_positions: true,
            has_advances: true,
            ..Expected::default()
        };
        let found = glyphs(&expected).unwrap();
        assert_eq!(found[0], Glyph { name: "a.alt", cluster: Some(0), offset: (-3, 4), advance: (500, 0) });
        assert_eq!(found[1], Glyph { name: "b", cluster: Some(2), offset: (0, 0), advance: (600, -7) });
        assert_eq!(split("--ned  --features=\"a b\" x"), ["--ned", "--features=a b", "x"]);
        assert_eq!(characters("U+0061,0627").unwrap(), [0x61, 0x627]);
        let all: Vec<Value> = ["kern", "-kern", "aalt=2", "kern[1:5]=0", "a[3]", "b[:2]"]
            .iter()
            .map(|text| feature(text).unwrap())
            .collect();
        let of = |tag: &str, value: u32, first: u32, last: Option<u32>| json!([tag, value, first, last]);
        assert_eq!(
            all,
            [
                of("kern", 1, 0, None),
                of("kern", 0, 0, None),
                of("aalt", 2, 0, None),
                of("kern", 0, 1, Some(5)),
                of("a   ", 1, 3, Some(4)),
                of("b   ", 1, 0, Some(2))
            ]
        );
        assert_eq!(axis("wght=0.5").unwrap(), json!(["wght", 32768]));
    }
}
