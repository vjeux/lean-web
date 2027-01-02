//! `unicode/database`: every property of every code point, and what the other files say, as the Lean functions answer it, against
//! Unicode's own edition of the database in XML and against the files that are not in there (spec 061 FR1, FR17).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Cause, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Files, Points, points, range};
use crate::xml::{Runs, Ucd, hex};

pub struct Database;

/// What is not in the library, by the long names of the properties, and why (spec 061 FR18).
const LEFT_OUT: [(&str, &[&str]); 2] = [
    (
        "nothing in a browser reads the names of characters",
        &["Name", "Unicode_1_Name", "Name_Alias", "Jamo_Short_Name"],
    ),
    (
        "it is deprecated (UAX #44, table 1)",
        &[
            "Grapheme_Link",
            "Hyphen",
            "ISO_Comment",
            "Expands_On_NFC",
            "Expands_On_NFD",
            "Expands_On_NFKC",
            "Expands_On_NFKD",
            "FC_NFKC_Closure",
        ],
    ),
];

/// Why a property is left out, if it is.
fn is_left_out(long: &str) -> Option<&'static str> {
    // `kCantonese`: of the Unihan database, and of the sources of the other ideographic scripts.
    let is_of_ideographs = long.strip_prefix('k').is_some_and(|rest| rest.starts_with(char::is_uppercase));
    let known = LEFT_OUT.iter().find(|(_, names)| names.contains(&long)).map(|(why, _)| *why);
    known.or(is_of_ideographs.then_some("nothing in a browser reads what the sources of ideographs say"))
}

/// What of a name counts in loose matching, but for a first `is`, which these files never have.
fn loose(name: &str) -> String {
    name.to_lowercase().replace(['_', '-', ' '], "")
}

/// `2/12` as `1/6`: the XML has some numbers in lowest terms and others not.
fn lowest_terms(number: &str) -> Result<String> {
    let Some((above, below)) = number.split_once('/') else { return Ok(number.to_string()) };
    let (above, below): (i64, i64) = (above.parse()?, below.parse()?);
    let (mut a, mut b) = (above.abs(), below);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    ensure!(a > 0, "`{number}` is no number");
    Ok(if below == a { format!("{}", above / a) } else { format!("{}/{}", above / a, below / a) })
}

/// The values of a property in the XML, as the program writes them: by their short names.
fn values(short: &str, runs: &Runs, names: &BTreeMap<String, Vec<Vec<String>>>) -> Result<Runs> {
    let name = |property: &str, value: &str| -> Result<String> {
        let is_it = |names: &&Vec<String>| names.iter().any(|name| loose(name) == loose(value));
        let found = names.get(property).and_then(|all| all.iter().find(is_it));
        found.map(|names| names[0].clone()).with_context(|| format!("{property} has no value `{value}`"))
    };
    let mut found = Runs::new();
    for (c, value) in runs {
        let value = match short {
            // A combining class is written as its number, and these have no names.
            "ccc" => value.clone(),
            "nv" => lowest_terms(value)?,
            "scx" => {
                let all =
                    value.split(' ').map(|script| name("sc", script)).collect::<Result<BTreeSet<_>>>()?;
                all.into_iter().collect::<Vec<_>>().join(" ")
            }
            // `#` is the code point itself, and there is none: `<none>` in BidiBrackets.txt.
            "bpb" if value == "#" => String::new(),
            _ if names.contains_key(short) => name(short, value)?,
            _ => value.clone(),
        };
        if found.last().is_none_or(|(_, last)| *last != value) {
            found.push((*c, value));
        }
    }
    Ok(found)
}

/// What is asked about strings, and what is right: every string that a file has, and to see that nothing more is found, the
/// beginnings of each and it with its last code point once more.
fn of_strings(
    ask: &str,
    version: &str,
    all: &BTreeMap<Points, String>,
    is_in_tree: fn(&Points) -> bool,
) -> Case {
    let one = all.iter().filter(|(string, _)| string.len() == 1);
    let several = all.keys().filter(|string| string.len() > 1);
    let mut strings: BTreeSet<Points> = BTreeSet::new();
    for string in several {
        strings.extend((2..=string.len()).map(|n| string[..n].to_vec()));
        strings.insert(string.iter().chain(string.last()).copied().collect());
    }
    let says = |string: &Points| all.get(string).cloned().unwrap_or_default();
    Case {
        id: format!("{ask}/{version}"),
        request: json!({ "version": version, "ask": ask, "strings": strings }),
        expected: json!({
            "of": one.map(|(string, says)| json!([string[0], says])).collect::<Vec<_>>(),
            "strings": strings.iter().map(says).collect::<Vec<_>>(),
            "count": all.keys().filter(|string| is_in_tree(string)).count(),
        }),
    }
}

/// `IdnaMappingTable.txt`: the status, the mapping, and what is said of IDNA2008.
pub fn domains(files: &Files) -> Result<Runs> {
    let (mut found, mut next) = (Runs::new(), 0);
    for fields in files.lines("IdnaMappingTable.txt")? {
        let (first, last) = range(&fields[0])?;
        ensure!(first == next, "IdnaMappingTable.txt has nothing for U+{next:04X}");
        next = last + 1;
        let field = |i: usize| fields.get(i).map_or("", String::as_str);
        let value = [field(1), field(2), field(3)].join(";");
        if found.last().is_none_or(|(_, last)| *last != value) {
            found.push((first, value));
        }
    }
    ensure!(next == 0x11_0000, "IdnaMappingTable.txt ends at U+{next:04X}");
    Ok(found)
}

/// The lines of files that are not about all characters, but for those that properties say already.
fn lists(files: &Files) -> Result<Value> {
    let with = |lines: Vec<Vec<String>>, wanted: &dyn Fn(&[String]) -> bool| -> Vec<String> {
        lines.into_iter().filter(|fields| wanted(fields)).map(|fields| fields.join("; ")).collect()
    };
    // `<code>; <lower>; <title>; <upper>; (<condition_list>;)?`
    let without_the_end = |fields: Vec<String>| match fields.split_last() {
        Some((last, rest)) if last.is_empty() => rest.to_vec(),
        _ => fields,
    };
    let special = files.lines("SpecialCasing.txt")?.into_iter().map(without_the_end).collect();
    let folding = files.lines("CaseFolding.txt")?.into_iter().map(without_the_end).collect();
    let mirroring = files.text("BidiMirroring.txt")?;
    let best = mirroring.lines().filter(|line| !line.starts_with('#') && line.contains("[BEST FIT]"));
    let best: Vec<&str> = best.filter_map(|line| line.split(';').next()).collect();
    let keys = files.text("allkeys.txt")?;
    let implicit = keys.lines().filter_map(|line| line.strip_prefix("@implicitweights "));
    let implicit: Vec<&str> = implicit.filter_map(|line| line.split('#').next()).map(str::trim).collect();
    Ok(json!({
        "SpecialCasing": with(special, &|fields| fields.len() == 5),
        "CaseFolding": with(folding, &|fields| fields[1] == "T"),
        "BidiMirroring": best,
        "NormalizationCorrections": with(files.lines("NormalizationCorrections.txt")?, &|_| true),
        "allkeys": implicit,
    }))
}

/// The recommended emoji: the strings of both files, by the names of their lists.
fn emoji(files: &Files) -> Result<BTreeMap<Points, String>> {
    let mut all = files.strings("emoji-sequences.txt", |fields| fields[1].clone())?;
    for (string, list) in files.strings("emoji-zwj-sequences.txt", |fields| fields[1].clone())? {
        ensure!(all.insert(string, list).is_none(), "a string is in two lists");
    }
    Ok(all)
}

/// The variation sequences: those of emoji by their styles, and other ones by the shapes that they are for.
fn variations(ucd: &Ucd) -> Result<BTreeMap<Points, String>> {
    let mut all = BTreeMap::new();
    for (sequence, what, shapes) in &ucd.variants {
        let is_of_emoji = ["text style", "emoji style"].contains(&&what[..]);
        ensure!(!is_of_emoji || shapes.is_empty(), "{sequence} is an emoji for some shapes only");
        let says = if is_of_emoji { what.clone() } else { format!("glyph {shapes}").trim().to_string() };
        ensure!(all.insert(points(sequence)?, says).is_none(), "{sequence} is there twice");
    }
    Ok(all)
}

/// The names of the properties, each with those of its values: what a version has, and what any of them has.
fn names(files: &Files) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let values = files.values()?;
    let own = files.properties()?.into_iter().filter(|names| is_left_out(&names[1]).is_none());
    Ok(own
        .map(|names| {
            // The values of Script_Extensions are sets of those of Script, and the file names them once.
            let property = if names[0] == "scx" { "sc" } else { &names[0] };
            let of_values = values.get(property).into_iter().flatten();
            (names.join("; "), of_values.map(|names| names.join("; ")).collect())
        })
        .collect())
}

/// Whether the sets of `ages` are those that the files give, each under its name.
fn ages_are_right(expected: &Value, answer: &Value) -> Verdict {
    for part in ["groups", "ages"] {
        let own: BTreeMap<&str, &Value> = answer[part]
            .as_array()
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .filter_map(|row| Some((row[0].as_str()?, &row[1]["runs"])))
            .collect();
        let right = expected[part].as_object().cloned().unwrap_or_default();
        if own.len() != right.len() {
            return Verdict::fail(format!("{} {part}, and not {}", own.len(), right.len()));
        }
        for (name, runs) in &right {
            if own.get(name.as_str()).copied() != Some(runs) {
                return Verdict::fail(format!("the code points of `{name}` are others"));
            }
        }
    }
    Verdict::pass()
}

/// Runs of yes and no, by what some other runs have.
fn runs_of(runs: &Runs, is_in: impl Fn(&str) -> bool) -> Runs {
    let mut found = Runs::new();
    for (c, value) in runs {
        let own = if is_in(value) { "Y" } else { "N" };
        if found.last().is_none_or(|(_, last)| last != own) {
            found.push((*c, own.to_string()));
        }
    }
    found
}

/// The eight groups of General_Category in the order of the file, each with its members: `gc ; LC ; Cased_Letter # Ll | Lt | Lu`.
fn groups(files: &Files, gc: &Runs) -> Result<BTreeMap<String, Runs>> {
    let text = files.text("PropertyValueAliases.txt")?;
    let lines = text.lines().filter(|line| line.split(';').next().is_some_and(|name| name.trim() == "gc"));
    let found: BTreeMap<String, Runs> = lines
        .filter_map(|line| line.split_once('#'))
        .filter_map(|(fields, members)| {
            let members: Vec<&str> = members.split('|').map(str::trim).collect();
            Some((
                fields.split(';').nth(1)?.trim().to_string(),
                runs_of(gc, |value| members.contains(&value)),
            ))
        })
        .collect();
    ensure!(found.len() == 8, "{} groups of categories, and not 8", found.len());
    Ok(found)
}

/// What was assigned in each version: whatever has its age or an older one, and nothing for `NA`, by the numbers of the versions.
fn ages(of_values: &BTreeMap<String, Vec<Vec<String>>>, age: &Runs) -> Result<BTreeMap<String, Runs>> {
    let number = |name: &str| -> Option<(u32, u32)> {
        let (major, minor) = name.split_once('.')?;
        Some((major.parse().ok()?, minor.parse().ok()?))
    };
    let names = of_values.get("age").context("no values of Age")?;
    let of = |names: &Vec<String>| {
        let asked = number(&names[0]);
        let is_in = |own: &str| asked.zip(number(own)).is_some_and(|(asked, own)| own <= asked);
        (names[0].clone(), runs_of(age, is_in))
    };
    Ok(names.iter().map(of).collect())
}

impl Suite for Database {
    fn name(&self) -> &str {
        "database"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let versions = inputs.versions("unicode")?;
        let xml: BTreeMap<&str, _> = inputs.versions("unicode-xml")?.into_iter().collect();
        let mut all_values: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (_, directory) in &versions {
            for (property, values) in names(&Files { directory })? {
                all_values.entry(property).or_default().extend(values);
            }
        }
        // A version has the values of the later ones too: what was there in 18.0 is, by the data of 17.0.0, all that this has.
        let (_, directory) = versions.iter().max_by_key(|(version, _)| *version).context("no version")?;
        let newest = Files { directory }.values()?;
        let mut cases = Vec::new();
        for (version, directory) in &versions {
            let files = Files { directory };
            let xml = xml.get(version).with_context(|| format!("no XML of version {version}"))?;
            let text = std::fs::read_to_string(xml.join("ucd/ucd.nounihan.grouped.xml"))?;
            let ucd = Ucd::read(&text).with_context(|| format!("the XML of version {version}"))?;
            let of_values = files.values()?;
            for names in files.properties()?.iter().filter(|names| is_left_out(&names[1]).is_none()) {
                let short = &names[0];
                let runs = ucd.attributes.get(short).with_context(|| format!("no {short} in the XML"))?;
                let own: BTreeMap<_, _> = of_values
                    .iter()
                    .filter(|(property, _)| {
                        *property == short && !is_binary(&of_values, short) || *property == "sc"
                    })
                    .map(|(property, values)| (property.clone(), values.clone()))
                    .collect();
                let expected = values(short, runs, &own).with_context(|| format!("{short} of {version}"))?;
                cases.push(Case {
                    id: format!("property/{version}/{short}"),
                    request: json!({ "version": version, "ask": "property", "name": short }),
                    expected: json!({ "runs": expected }),
                });
            }
            let ask = |ask: &str, expected: Value| Case {
                id: format!("{ask}/{version}"),
                request: json!({ "version": version, "ask": ask }),
                expected,
            };
            cases.push(ask("domains", json!({ "runs": domains(&files)? })));
            cases.push(ask("lists", lists(&files)?));
            cases.push(ask("names", json!({ "own": names(&files)?, "all": all_values })));
            let keys = files.strings("allkeys.txt", |fields| fields[1].clone())?;
            cases.push(of_strings("collation", version, &keys, |string| string.len() > 1));
            cases.push(of_strings("emoji", version, &emoji(&files)?, |_| true));
            cases.push(of_strings("variations", version, &variations(&ucd)?, |_| true));
            // spec 061 FR1: the kinds of characters of chapter 3 and UAX #15, each from the XML's own properties.
            cases.push(Case {
                id: format!("kinds/{version}"),
                request: json!({ "version": version, "ask": "kinds" }),
                expected: json!({ "runs": crate::kinds::expected(&ucd)?, "derived": true }),
            });
            // spec 061 FR1, FR12: what is in a group of categories, by the members that `PropertyValueAliases.txt` names behind each, and what was there in a version.
            cases.push(Case {
                id: format!("ages/{version}"),
                request: json!({ "version": version, "ask": "ages" }),
                expected: json!({
                    "groups": groups(&files, &ucd.attributes["gc"])?,
                    "ages": ages(&newest, &ucd.attributes["age"])?,
                }),
            });
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.expected["own"].is_object() {
            return names_are_right(&case.expected, answer);
        }
        if case.request["ask"] == "ages" {
            return ages_are_right(&case.expected, answer);
        }
        if *answer == case.expected {
            return Verdict::pass();
        }
        Verdict::fail(match (runs(&case.expected), runs(answer)) {
            (Some(right), Some(given)) => first_difference(&right, &given),
            _ => {
                let right = case.expected.as_object().into_iter().flatten();
                let other = right.filter(|(name, says)| answer[name.as_str()] != **says);
                let other = other.map(|(name, says)| in_lists(name, says, &answer[name.as_str()]));
                other.collect::<Vec<_>>().join("; ")
            }
        })
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let mut found = Vec::new();
        for (version, directory) in inputs.versions("unicode")? {
            for names in (Files { directory }).properties()? {
                let cause = is_left_out(&names[1]).map(|why| Cause::left_out(why, Some("spec 061 FR18")));
                found.extend(cause.map(|cause| (format!("property/{version}/{}", names[0]), cause)));
            }
        }
        Ok(found)
    }
}

/// Whether the values of a property are yes and no.
fn is_binary(values: &BTreeMap<String, Vec<Vec<String>>>, short: &str) -> bool {
    values.get(short).is_some_and(|all| all.iter().all(|names| ["Y", "N"].contains(&&names[0][..])))
}

/// The names of a version's properties and of their values are there, and none that no version has.
fn names_are_right(expected: &Value, answer: &Value) -> Verdict {
    let read = |value: &Value| -> Option<BTreeMap<String, BTreeSet<String>>> {
        serde_json::from_value(value.clone()).ok()
    };
    let given: Option<BTreeMap<String, BTreeSet<String>>> =
        serde_json::from_value::<Vec<_>>(answer["of"].clone())
            .ok()
            .map(|all: Vec<(String, BTreeSet<String>)>| all.into_iter().collect());
    let (Some(own), Some(all), Some(given)) = (read(&expected["own"]), read(&expected["all"]), given) else {
        return Verdict::fail("the answer has another form");
    };
    // spec 061 FR1: each name of a value leads to that value (UAX #44, 5.8.2).
    if let Some(lost) = answer["found"].as_array().and_then(|all| all.first()) {
        return Verdict::fail(format!("a name of a value of {lost} does not lead to it"));
    }
    if let Some(other) = own.keys().find(|name| !given.contains_key(*name)) {
        return Verdict::fail(format!("no property {other}"));
    }
    for (property, values) in &given {
        let none = BTreeSet::new();
        if let Some(more) = values.difference(all.get(property).unwrap_or(&none)).next() {
            return Verdict::fail(format!("no version has the value {more} of {property}"));
        }
        if let Some(less) = own.get(property).unwrap_or(&none).difference(values).next() {
            return Verdict::fail(format!("no value {less} of {property}"));
        }
        if !all.contains_key(property) {
            return Verdict::fail(format!("no version has the property {property}"));
        }
    }
    Verdict::pass()
}

pub fn runs(value: &Value) -> Option<Runs> {
    serde_json::from_value(value["runs"].clone()).ok()
}

/// The first code point whose value is another one.
pub fn first_difference(right: &Runs, given: &Runs) -> String {
    let at = |runs: &Runs, c: u32| {
        let after = runs.partition_point(|(first, _)| *first <= c);
        after.checked_sub(1).map_or("nothing".to_string(), |i| runs[i].1.clone())
    };
    let starts: BTreeSet<u32> = right.iter().chain(given).map(|(c, _)| *c).collect();
    let other = starts.iter().filter(|c| at(right, **c) != at(given, **c)).collect::<Vec<_>>();
    match other.first() {
        Some(c) => format!("U+{} has `{}` and not `{}`", hex(**c), at(given, **c), at(right, **c)),
        None => "the same values, and not in the fewest runs".to_string(),
    }
}

/// Where two lists part.
fn in_lists(name: &str, right: &Value, given: &Value) -> String {
    let (Some(ours), Some(theirs)) = (given.as_array(), right.as_array()) else {
        return format!("{name} is {}, and not {}", excerpt(&given.to_string()), excerpt(&right.to_string()));
    };
    let place =
        theirs.iter().zip(ours).position(|(one, other)| one != other).unwrap_or(ours.len().min(theirs.len()));
    let shown = |list: &[Value]| list.get(place).map_or("nothing".to_string(), Value::to_string);
    format!("{name} has {} at {place}, and not {}", excerpt(&shown(ours)), excerpt(&shown(theirs)))
}
