//! The suite `cldr`: the tests that Unicode's locale data bring themselves, `common/testData/`, and the samples of the plural rules (spec 017 FR25). `lean-web-locales` answers them with the data of the same release, read by the text of UTS #35 and not as ICU
//! reads them, for that is what these files are about.
//!
//! The cases, by the directories of the data:
//!
//! * `localeIdentifiers/likely/<identifier>`, `localeIdentifiers/canonical/<identifier>` and `localeIdentifiers/names/<locale>/<display>/<identifier>`: one line each. Names with keys of `-u-` and `-t-` are below `localeIdentifiers/names-with-keys/`, which
//!   nothing asks for;
//! * `rbnf/<locale>/<kind>/<set>`: all numbers of a set of rules;
//! * `decimal/<locale>/<style>`: all numbers of a style, or of a compact form, as `decimal-short`;
//! * `datetime/patterns/<locale>/<calendar>`: the patterns for all skeletons of a calendar, `datetime/patterns-with-allowed-hours/<locale>/<calendar>`: those for skeletons with `C`, `datetime/patterns-without-a-period/<locale>/<calendar>`: those with `J`, and `datetime/dates/<locale>/<n>`: a date
//!   as a style or a skeleton has it, in the order of the file;
//! * `segmentation/<script>/<n>`: a text with its grapheme clusters;
//! * `samples/<kind>/<locale>`: the samples of the plural rules of this locale and of all that share them;
//! * `lists/<locale>`: whether all patterns for lists of this locale are of the form that the text says, which makes a list the same from its front and from its back.
//!
//! What is there for the versions that the profiles have comes once more, below `profiles/` and `profiles-2/`. Only the newest releases have all of these directories.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use cldr::data;
use conformance::{Case, Cause, Inputs, Status, Suite, Verdict, excerpt};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::locales::{below, written};

pub struct Released;

/// Where the tests are in a release.
const TESTS: &str = "data/common/testData";

/// The kinds of rules for numbers, by the word of the files and by the name that the data have.
const KINDS: [(&str, &str); 3] =
    [("spell", "SpelloutRules"), ("digits", "OrdinalRules"), ("number", "NumberingSystemRules")];

/// Why nothing asks for the name of an identifier with keys.
const WITH_KEYS: &str =
    "nothing that a browser or Node does reaches it: `Intl.DisplayNames` takes no identifier with keys";

/// The lines of a file that say something, each without the spaces around it.
fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.trim_start_matches('\u{FEFF}')
        .lines()
        .map(|line| line.trim_end_matches('\r'))
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// The files of a directory with an ending, in their order; none where the release has no such directory.
fn files(directory: &Path, ending: &str) -> Result<Vec<(String, PathBuf)>> {
    if !directory.is_dir() {
        return Ok(Vec::new());
    }
    let mut found = Vec::new();
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        if path.extension().is_some_and(|own| own == ending) {
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
            found.push((name.to_string(), path.clone()));
        }
    }
    found.sort();
    Ok(found)
}

/// A part of a path: what has no name is `-`.
fn named(part: &str) -> &str {
    if part.is_empty() { "-" } else { part }
}

/// Whether an identifier has something behind its language, script, region and variants: a subtag of one character begins it.
fn has_keys(identifier: &str) -> bool {
    identifier.split('-').skip(1).any(|subtag| subtag.len() == 1)
}

/// A case without the part of its path for the version, as what is asked and what is right.
struct Asked {
    path: String,
    ask: Value,
    expected: Value,
}

impl Asked {
    fn new(path: String, ask: Value, expected: Value) -> Asked {
        Asked { path, ask, expected }
    }
}

/// `likelySubtags.txt`: an identifier, the same with its likely subtags, or `FAIL`, and without them where the script is rather kept, or the region. What is as the field before is empty.
fn likely(text: &str) -> Result<Vec<Asked>> {
    let one = |line: &str| {
        let fields: Vec<&str> = line.split(';').map(str::trim).collect();
        let [source, most, script, region] = fields[..] else {
            anyhow::bail!("`{line}` has not four fields");
        };
        let expected = match most {
            "FAIL" => json!({ "most": null, "script": null, "region": null }),
            _ => {
                let script = if script.is_empty() { most } else { script };
                let region = if region.is_empty() { script } else { region };
                json!({ "most": most, "script": script, "region": region })
            }
        };
        let path = format!("localeIdentifiers/likely/{source}");
        Ok(Asked::new(path, json!({ "ask": "likely", "id": source }), expected))
    };
    lines(text).map(one).collect()
}

/// `localeCanonicalization.txt`: an identifier and its canonical form, both with `_`. Some stand there twice.
fn canonical(text: &str) -> Result<Vec<Asked>> {
    let mut found: BTreeMap<String, String> = BTreeMap::new();
    for line in lines(text) {
        let (source, form) = line.split_once(';').with_context(|| format!("`{line}` has no `;`"))?;
        let (source, form) = (source.trim().to_string(), form.trim().replace('_', "-"));
        let before = found.insert(source.clone(), form.clone());
        ensure!(before.is_none_or(|before| before == form), "`{source}` has two forms");
    }
    let one = |(source, form): (String, String)| {
        let path = format!("localeIdentifiers/canonical/{source}");
        Asked::new(path, json!({ "ask": "canonical", "id": source }), json!({ "id": form }))
    };
    Ok(found.into_iter().map(one).collect())
}

/// `localeDisplayName.txt`: names of identifiers in the locale and the form that the last lines with `@` say.
fn names(text: &str) -> Result<Vec<Asked>> {
    let (mut locale, mut display) = (String::new(), String::new());
    let mut found: BTreeMap<String, Asked> = BTreeMap::new();
    for line in lines(text) {
        if let Some(own) = line.strip_prefix("@locale=") {
            locale = own.trim().to_string();
        } else if let Some(own) = line.strip_prefix("@languageDisplay=") {
            display = own.trim().to_string();
        } else {
            let (id, name) = line.split_once(';').with_context(|| format!("`{line}` has no `;`"))?;
            let (id, name) = (id.trim(), name.trim());
            ensure!(!locale.is_empty() && !display.is_empty(), "`{line}` has no locale or no form");
            let directory = if has_keys(id) { "names-with-keys" } else { "names" };
            let path = format!("localeIdentifiers/{directory}/{locale}/{display}/{id}");
            let ask = json!({ "ask": "name", "locale": locale, "display": display, "id": id });
            let asked = Asked::new(path.clone(), ask, json!({ "name": name }));
            let before = found.insert(path, asked);
            ensure!(before.is_none_or(|before| before.expected["name"] == name), "`{id}` has two names");
        }
    }
    Ok(found.into_values().collect())
}

/// Lists with what is asked and what is right, by the path of a case and by what is the same for all of it.
#[derive(Default)]
struct Lists(BTreeMap<String, (Value, Vec<String>, Vec<String>)>);

impl Lists {
    fn add(&mut self, path: String, ask: Value, one: &str, expected: &str) {
        let (_, all, right) = self.0.entry(path).or_insert_with(|| (ask, Vec::new(), Vec::new()));
        // Files name a number, and a skeleton, more than once.
        if !all.iter().zip(right.iter()).any(|(a, b)| a == one && b == expected) {
            all.push(one.to_string());
            right.push(expected.to_string());
        }
    }

    /// The cases, where the list that is asked has one name and the list of the answers another one.
    fn cases(self, asked: &str, answered: &str) -> Vec<Asked> {
        let one = |(path, (mut ask, all, right)): (String, (Value, Vec<String>, Vec<String>))| {
            ask[asked] = json!(all);
            Asked::new(path, ask, json!({ answered: right, "of": all }))
        };
        self.0.into_iter().map(one).collect()
    }
}

/// `rbnf/<locale>.ssv`: the kind of rules, the name of a set or nothing, a number and how it reads.
fn words(directory: &Path) -> Result<Vec<Asked>> {
    let mut found = Lists::default();
    for (locale, path) in files(directory, "ssv")? {
        let text = read(&path)?;
        for line in lines(&text) {
            // Some lines of CLDR 49 begin with a `;` that separates nothing from nothing.
            let fields: Vec<&str> = line.strip_prefix(';').unwrap_or(line).splitn(4, ';').collect();
            let [word, set, number, expected] = fields[..] else {
                anyhow::bail!("{locale}: `{line}` has not four fields");
            };
            let kind = KINDS.iter().find(|(own, _)| *own == word);
            let (_, kind) = kind.with_context(|| format!("{locale}: the kind `{word}` is not known"))?;
            let mut ask = json!({ "ask": "words", "locale": locale, "kind": kind });
            if !set.is_empty() {
                ask["set"] = json!(set);
            }
            found.add(format!("rbnf/{locale}/{word}/{}", named(set)), ask, number, expected);
        }
    }
    Ok(found.cases("numbers", "texts"))
}

/// A table whose first line names its columns, which have a tab between them.
fn table<'a>(path: &Path, text: &'a str, columns: &[&str]) -> Result<Vec<Vec<&'a str>>> {
    let mut all = text.trim_start_matches('\u{FEFF}').lines();
    let first: Vec<&str> = all.next().unwrap_or_default().split('\t').collect();
    ensure!(first == columns, "{} has other columns: {first:?}", path.display());
    let row = |line: &'a str| {
        let fields: Vec<&str> = line.split('\t').collect();
        ensure!(fields.len() == columns.len(), "{}: `{line}`", path.display());
        Ok(fields)
    };
    all.filter(|line| !line.is_empty()).map(row).collect()
}

/// `decimal/*.tsv`: a locale, a style, the length of a compact form or nothing, a number and how it is written.
fn numbers(directory: &Path) -> Result<Vec<Asked>> {
    let mut found = Lists::default();
    for (_, path) in files(directory, "tsv")? {
        let text = read(&path)?;
        for row in table(&path, &text, &["locale", "number_format", "format_length", "input", "expected"])? {
            let (locale, style, length) = (row[0], row[1], row[2]);
            // The files have six digits behind the point at most, whatever the pattern of the locale says.
            let mut ask = json!({ "ask": "number", "locale": locale, "style": style, "most": 6 });
            let mut name = style.to_string();
            if !length.is_empty() {
                ask["compact"] = json!(length);
                name = format!("{style}-{length}");
            }
            found.add(format!("decimal/{locale}/{name}"), ask, row[3], row[4]);
        }
    }
    Ok(found.cases("numbers", "texts"))
}

/// A pattern of a date with quotation marks around letters of ASCII alone that stand for themselves, since the files have them around more: `'г'. y` is `г. y`, and `'de 'y` is `'de' y`.
pub fn plain(pattern: &str) -> String {
    let (mut said, mut is_in, mut is_open) = (String::new(), false, false);
    let mut rest = pattern.chars().peekable();
    while let Some(c) = rest.next() {
        let c = match c {
            '\'' if rest.next_if_eq(&'\'').is_some() => "''".to_string(),
            '\'' => {
                is_in = !is_in;
                continue;
            }
            c => c.to_string(),
        };
        let is_letter = is_in && c.starts_with(|c: char| c.is_ascii_alphabetic());
        if is_letter != is_open {
            said.push('\'');
            is_open = is_letter;
        }
        said.push_str(&c);
    }
    if is_open {
        said.push('\'');
    }
    said
}

/// `datetime/skeletons*.tsv`: a locale, a calendar, a skeleton and its pattern.
fn patterns(directory: &Path) -> Result<Vec<Asked>> {
    let mut found = Lists::default();
    for (_, path) in files(directory, "tsv")? {
        let text = read(&path)?;
        for row in table(&path, &text, &["locale", "calendar", "skeleton", "pattern"])? {
            let (locale, calendar, skeleton) = (row[0], row[1], row[2]);
            let ask = json!({ "ask": "pattern", "locale": locale, "calendar": calendar });
            // The makers of the files have overlooked where a language of India has hours of its own, so what asks for them is a case of its own.
            // And hours without a period are those up to 24 with another letter there, where the text has those of the locale.
            let kind = match skeleton {
                one if one.contains('C') => "patterns-with-allowed-hours",
                one if one.contains('J') => "patterns-without-a-period",
                _ => "patterns",
            };
            found.add(format!("datetime/{kind}/{locale}/{calendar}"), ask, skeleton, &plain(row[3]));
        }
    }
    Ok(found.cases("skeletons", "patterns"))
}

/// An entry of `datetime/datetime.json`. What a semantic skeleton says is there as a classical one, too.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Dated {
    date_length: Option<String>,
    time_length: Option<String>,
    date_time_format_type: Option<String>,
    classical_skeleton: Option<String>,
    #[serde(rename = "semanticSkeleton")]
    _semantic_skeleton: Option<String>,
    #[serde(rename = "semanticSkeletonLength")]
    _semantic_skeleton_length: Option<String>,
    #[serde(rename = "hourCycle")]
    _hour_cycle: Option<String>,
    #[serde(rename = "zoneStyle")]
    _zone_style: Option<String>,
    #[serde(rename = "yearStyle")]
    _year_style: Option<String>,
    calendar: String,
    locale: String,
    input: String,
    expected: String,
}

/// `2000-01-01T00:00+10:30[Australia/Adelaide]` as the local time, its offset and the zone.
fn moment(input: &str) -> Option<(String, &str, &str)> {
    let (time, zone) = input.strip_suffix(']')?.split_once('[')?;
    let (day, clock) = time.split_once('T')?;
    let at = clock.find(['Z', '+', '-'])?;
    let (clock, offset) = clock.split_at(at);
    Some((format!("{day} {clock}"), if offset == "Z" { "+0" } else { offset }, zone))
}

fn dates(text: &str) -> Result<Vec<Asked>> {
    let all: Vec<Dated> = serde_json::from_str(text)?;
    let one = |(n, own): (usize, Dated)| {
        let (time, offset, zone) = moment(&own.input).with_context(|| own.input.clone())?;
        let locale = own.locale.replace('-', "_");
        let mut ask = json!({
            "ask": "date", "locale": locale, "calendar": own.calendar, "time": time, "offset": offset, "zone": zone,
        });
        for (name, value) in [
            ("skeleton", own.classical_skeleton),
            ("date", own.date_length),
            ("time style", own.time_length),
            ("joined", own.date_time_format_type),
        ] {
            if let Some(value) = value {
                ask[name] = json!(value);
            }
        }
        Ok(Asked::new(format!("datetime/dates/{locale}/{n}"), ask, json!({ "text": own.expected })))
    };
    all.into_iter().enumerate().map(one).collect()
}

/// `segmentation/graphemeCluster/TestSegmenter-<script>.txt`: a text, and the same with `÷` between its clusters.
fn clusters(directory: &Path) -> Result<Vec<Asked>> {
    let mut found = Vec::new();
    for (name, path) in files(directory, "txt")? {
        // Beside them is a note for readers.
        if name == "_readme" {
            continue;
        }
        let script = name.strip_prefix("TestSegmenter-").with_context(|| format!("a file `{name}`"))?;
        let text = read(&path)?;
        for (n, line) in lines(&text).enumerate() {
            let (text, pieces) = line.split_once(';').with_context(|| format!("{script}: `{line}`"))?;
            // Two lines of 49.1 have a mark at the end, too.
            let pieces = pieces.trim();
            let pieces: Vec<&str> = pieces.strip_suffix('÷').unwrap_or(pieces).split('÷').collect();
            // The text stands there twice, and can have a space at its end.
            ensure!(pieces.concat().trim() == text.trim(), "{script}: `{line}` has two texts");
            let text = pieces.concat();
            found.push(Asked::new(
                format!("segmentation/{script}/{n}"),
                json!({ "ask": "clusters", "locale": "root", "text": text }),
                json!({ "pieces": pieces }),
            ));
        }
    }
    Ok(found)
}

/// The plural rules of the data themselves, by the first locale of each set.
fn samples(files: &BTreeMap<String, String>) -> Result<Vec<Asked>> {
    let mut found = Vec::new();
    for (file, kind) in [("supplemental/plurals", "cardinal"), ("supplemental/ordinals", "ordinal")] {
        let lines = files.get(file).with_context(|| format!("no {file}"))?;
        for line in lines.lines() {
            let mut fields = line.split('\t').skip(1);
            if fields.next() != Some("pluralRules") {
                continue;
            }
            let locales = fields.find_map(|field| field.strip_prefix("@locales="));
            let locale = locales.and_then(|all| all.split(' ').next());
            let locale = locale.with_context(|| format!("{file}: rules for no locale"))?;
            found.push(Asked::new(
                format!("samples/{kind}/{locale}"),
                json!({ "ask": "samples", "locale": locale, "ordinal": kind == "ordinal" }),
                json!({ "wrong": [] }),
            ));
        }
    }
    ensure!(!found.is_empty(), "the data have no plural rules");
    Ok(found)
}

/// The patterns for lists, by each locale of the data.
fn lists(files: &BTreeMap<String, String>) -> Result<Vec<Asked>> {
    let locales: Vec<&str> = files.keys().filter_map(|path| path.strip_prefix("main/")).collect();
    ensure!(!locales.is_empty(), "the data have no locales");
    let ask = |locale: &str| {
        let ask = json!({ "ask": "lists of", "locale": locale });
        Asked::new(format!("lists/{locale}"), ask, json!({ "wrong": [] }))
    };
    Ok(locales.into_iter().map(ask).collect())
}

/// Every test of a release, whose locale data are those of `files`.
fn tests(release: &Path, files: &BTreeMap<String, String>) -> Result<Vec<Asked>> {
    let all = release.join(TESTS);
    let of = |name: &str| read(&all.join("localeIdentifiers").join(name));
    let mut found = likely(&of("likelySubtags.txt")?)?;
    found.extend(canonical(&of("localeCanonicalization.txt")?)?);
    found.extend(names(&of("localeDisplayName.txt")?)?);
    found.extend(words(&all.join("rbnf"))?);
    found.extend(numbers(&all.join("decimal"))?);
    found.extend(patterns(&all.join("datetime"))?);
    found.extend(dates(&read(&all.join("datetime/datetime.json"))?)?);
    found.extend(clusters(&all.join("segmentation/graphemeCluster"))?);
    found.extend(samples(files)?);
    found.extend(lists(files)?);
    Ok(found)
}

/// How two lists differ: how many of them do, and the first one that does.
fn differs(of: &[Value], right: &[Value], ours: &[Value]) -> Option<String> {
    let others: Vec<usize> = (0..right.len()).filter(|i| ours.get(*i) != right.get(*i)).collect();
    let first = *others.first()?;
    let shown =
        |all: &[Value]| all.get(first).unwrap_or(&Value::Null).as_str().unwrap_or("nothing").to_string();
    Some(format!(
        "{} of {} are others, such as {}: `{}`, and the file has `{}`",
        others.len(),
        right.len(),
        shown(of),
        shown(ours),
        shown(right)
    ))
}

impl Suite for Released {
    fn name(&self) -> &str {
        "cldr"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (i, (version, release)) in inputs.versions("cldr")?.into_iter().enumerate() {
            let files = data::read(release).with_context(|| format!("version {version}"))?;
            let file = written(version, &data::write(version, &files)?)?;
            for asked in tests(release, &files).with_context(|| format!("the tests of version {version}"))? {
                if asked.path.contains("/names-with-keys/") {
                    continue;
                }
                let mut request = asked.ask;
                request["file"] = json!(file);
                request["by"] = json!("the text");
                let id = format!("{}{}", below(i), asked.path);
                cases.push(Case { id, request, expected: asked.expected });
            }
        }
        Ok(cases)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let mut all = Vec::new();
        for (i, (_, release)) in inputs.versions("cldr")?.into_iter().enumerate() {
            let text = read(&release.join(TESTS).join("localeIdentifiers/localeDisplayName.txt"))?;
            for asked in names(&text)?.into_iter().filter(|asked| asked.path.contains("/names-with-keys/")) {
                let cause = Cause::left_out(WITH_KEYS, Some("spec 017 DEC-4"));
                all.push((format!("{}{}", below(i), asked.path), cause));
            }
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let crash =
            || Verdict { status: Status::Crash, why: format!("no answer: {}", excerpt(&answer.to_string())) };
        let list = |of: &Value, name: &str| of[name].as_array().cloned();
        for name in ["texts", "patterns", "pieces"] {
            let Some(right) = list(&case.expected, name) else { continue };
            let Some(mut ours) = list(answer, name) else { return crash() };
            if name == "patterns" {
                for pattern in &mut ours {
                    *pattern = pattern.as_str().map_or(Value::Null, |own| json!(plain(own)));
                }
            }
            let of = list(&case.expected, "of").unwrap_or_else(|| right.clone());
            return match differs(&of, &right, &ours) {
                None if ours.len() == right.len() => Verdict::pass(),
                None => Verdict::fail(format!("{} and not {}", ours.len(), right.len())),
                Some(why) => Verdict::fail(excerpt(&why)),
            };
        }
        if let Some(wrong) = list(answer, "wrong") {
            // Rules without a sample would hold whatever they say, and so would a locale without lists.
            let asked = answer["samples"].as_u64().or(answer["lists"].as_u64());
            return match (wrong.first().and_then(Value::as_str), asked) {
                (Some(first), _) => Verdict::fail(excerpt(&format!("{} are wrong: {first}", wrong.len()))),
                (None, Some(1..)) => Verdict::pass(),
                (None, _) => Verdict::fail("there is nothing that could be wrong"),
            };
        }
        let Some(right) = case.expected.as_object() else { return crash() };
        for (name, value) in right {
            let Some(ours) = answer.get(name) else { return crash() };
            if ours != value {
                let shown = |value: &Value| value.as_str().unwrap_or("nothing").to_string();
                let why = format!("{name}: `{}`, and the file has `{}`", shown(ours), shown(value));
                return Verdict::fail(excerpt(&why));
            }
        }
        Verdict::pass()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR25: two patterns are the same when they say the same, wherever their quotation marks stand; what is a letter of a date in one of them and a letter of a word in the other is not.
    #[test]
    fn patterns_by_what_they_say() {
        for (ours, theirs) in [
            ("d MMMM y г.", "d MMMM y 'г'."),
            ("d' de 'MMMM", "d 'de' MMMM"),
            ("y'(e)ko 'MMMM", "y('e')'ko' MMMM"),
            ("h 'o''clock'", "h 'o''clock'"),
        ] {
            assert_eq!(plain(ours), plain(theirs), "{ours}");
        }
        assert_eq!(plain("'zeg. 'HH"), "'zeg'. HH");
        for (one, other) in [("'d' M", "d M"), ("y 'a'", "y a"), ("''y", "y"), ("'y''", "'y'")] {
            assert_ne!(plain(one), plain(other));
        }
    }

    /// spec 017 FR25: an identifier that fails has no likely subtags, and a field that is empty is as the one before.
    #[test]
    fn lines_of_likely_subtags() {
        let all = likely("# a comment\n\nxx-Latn ;\txx-Latn-AA ;\txx ;\t\nyy ;\tFAIL ;\t ;\t\n").unwrap();
        let expected: Vec<&Value> = all.iter().map(|asked| &asked.expected).collect();
        assert_eq!(
            expected,
            [
                &json!({ "most": "xx-Latn-AA", "script": "xx", "region": "xx" }),
                &json!({ "most": null, "script": null, "region": null })
            ]
        );
        assert!(likely("xx ; xx-Latn-AA").is_err());
    }

    /// spec 017 FR25, spec 002 FR13: names with keys are apart, and a name that stands twice is one case, unless the two differ.
    #[test]
    fn names_have_a_locale_and_a_form() {
        let text = "@locale=aa\n@languageDisplay=dialect\nxx-AA; X (A)\nxx-u-ca-roc; X (C)\nxx-AA; X (A)\n";
        let paths: Vec<String> = names(text).unwrap().into_iter().map(|asked| asked.path).collect();
        assert_eq!(
            paths,
            [
                "localeIdentifiers/names-with-keys/aa/dialect/xx-u-ca-roc",
                "localeIdentifiers/names/aa/dialect/xx-AA"
            ]
        );
        assert!(names("@locale=aa\n@languageDisplay=dialect\nxx; X\nxx; Y\n").is_err());
        assert!(names("xx; X\n").is_err(), "nothing says whose name it is");
    }

    /// spec 017 FR25: a time with its offset and its zone.
    #[test]
    fn moments_have_an_offset_and_a_zone() {
        assert_eq!(moment("2014-07-15T12:00+09:30[A/B]"), Some(("2014-07-15 12:00".into(), "+09:30", "A/B")));
        assert_eq!(moment("2014-07-15T12:00:01Z[A/B]"), Some(("2014-07-15 12:00:01".into(), "+0", "A/B")));
        assert_eq!(moment("2014-07-15T12:00Z"), None);
    }

    /// spec 017 FR25: what differs is said with the first of it, and lists of two lengths are not the same.
    #[test]
    fn lists_are_held_to_the_file() {
        let case = Case {
            id: "rbnf/aa/spell/-".into(),
            request: Value::Null,
            expected: json!({ "texts": ["one", "two"], "of": ["1", "2"] }),
        };
        let judge = |answer: Value| {
            let verdict = Released.judge(&case, &answer);
            (verdict.status, verdict.why)
        };
        assert_eq!(judge(json!({ "texts": ["one", "two"] })), (Status::Pass, String::new()));
        let why = "1 of 2 are others, such as 2: `nothing`, and the file has `two`";
        assert_eq!(judge(json!({ "texts": ["one", null] })), (Status::Fail, why.to_string()));
        assert_eq!(judge(json!({ "texts": ["one", "two", "three"] })).0, Status::Fail);
        assert_eq!(judge(json!({ "wrong": [] })).0, Status::Crash);
    }

    /// spec 017 FR25: each locale of the data is asked for its lists, and data without one are refused.
    #[test]
    fn every_locale_has_lists() {
        let files = |paths: &[&str]| paths.iter().map(|path| (path.to_string(), String::new())).collect();
        let found = lists(&files(&["main/de", "main/de_AT", "supplemental/plurals"])).unwrap();
        let paths: Vec<&str> = found.iter().map(|asked| asked.path.as_str()).collect();
        assert_eq!(paths, ["lists/de", "lists/de_AT"]);
        assert_eq!(found[1].ask, json!({ "ask": "lists of", "locale": "de_AT" }));
        assert!(lists(&files(&["supplemental/plurals"])).is_err());
    }

    /// spec 017 FR25: rules without a sample hold nothing to anything.
    #[test]
    fn rules_need_samples() {
        let case =
            Case { id: "samples/cardinal/aa".into(), request: Value::Null, expected: json!({ "wrong": [] }) };
        let status = |answer: Value| Released.judge(&case, &answer).status;
        assert_eq!(status(json!({ "wrong": [], "samples": 3 })), Status::Pass);
        assert_eq!(status(json!({ "wrong": [], "samples": 0 })), Status::Fail);
        assert_eq!(status(json!({ "wrong": [], "lists": 9 })), Status::Pass);
        assert_eq!(status(json!({ "wrong": [], "lists": 0 })), Status::Fail);
        assert_eq!(status(json!({ "wrong": [] })), Status::Fail);
        assert_eq!(status(json!({ "wrong": ["1 is other"], "samples": 3 })), Status::Fail);
    }
}
