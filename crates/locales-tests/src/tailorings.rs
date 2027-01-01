//! The suite `tailorings`: ICU's own tests of collation with rules (`collationtest.txt`), which spec 061 FR17 names. Each of its sections builds a collator, by rules or for a locale, changes its settings, and lists strings in their order, each with the
//! level that tells it from the one before. `lean-web-locales` says how each string stands to the one before it, and at which level.
//!
//! A case is a section, by the number of its first line: `icu/78.3/101`.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use cldr::data;
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::locales::written;

pub struct Tailorings;

/// The input whose versions have the file.
const INPUT: &str = "icu";

/// Where the file is in ICU's repository.
const FILE: &str = "icu4c/source/test/testdata/collationtest.txt";

/// Where a release of ICU says which version of the locale data it has.
const VERSION: &str = "icu4c/source/data/misc/icuver.txt";

/// The release of the locale data, of those that are here, with the version that ICU's file names: `CLDRVersion{"48"}`. It is the newest of them.
fn data_of<'a>(text: &str, known: &[(&'a str, &'a Path)]) -> Result<(&'a str, &'a Path)> {
    let own = text.split("CLDRVersion{\"").nth(1).and_then(|own| own.split('"').next());
    let own = own.context("no version of the locale data is named")?;
    let all = known.iter().filter(|(version, _)| *version == own || version.starts_with(&format!("{own}-")));
    let newest = all.max_by_key(|(version, _)| *version);
    Ok(*newest.with_context(|| format!("no locale data here are those of CLDR {own}"))?)
}

/// A section: where its first string stands, what makes the collator, and its strings, each with its relation.
#[derive(Debug, PartialEq, Eq)]
struct Section {
    line: usize,
    collator: Collator,
    settings: Vec<String>,
    strings: Vec<(String, Vec<u32>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Collator {
    Rules(String),
    /// A locale by its tag, with `-u-co-` at its end if a type is asked for.
    Locale(String),
}

/// The characters that a string has: `\uXXXX`, `\UXXXXXXXX`, `\xXX`, `\t` and `\r` stand for others. Two halves of a surrogate pair beside each other are one character, and a half alone stays as it is.
fn points(text: &str) -> Result<Vec<u32>> {
    let (mut found, mut rest): (Vec<u32>, _) = (Vec::new(), text);
    while let Some(c) = rest.chars().next() {
        rest = &rest[c.len_utf8()..];
        if c != '\\' {
            found.push(c.into());
            continue;
        }
        let digits = match rest.chars().next() {
            Some('u') => 4,
            Some('U') => 8,
            Some('x') => 2,
            Some(own @ ('t' | 'r')) => {
                found.push(if own == 't' { 9 } else { 0xD });
                rest = &rest[1..];
                continue;
            }
            _ => bail!("`{text}` has an escape that is not known"),
        };
        let own = rest.get(1..=digits).with_context(|| format!("`{text}` ends in an escape"))?;
        let own = u32::from_str_radix(own, 16).with_context(|| text.to_string())?;
        match found.last_mut() {
            Some(high @ 0xD800..0xDC00) if (0xDC00..0xE000).contains(&own) => {
                *high = 0x10000 + ((*high - 0xD800) << 10) + (own - 0xDC00);
            }
            _ => found.push(own),
        }
        rest = &rest[1 + digits..];
    }
    Ok(found)
}

/// A line without its comment, which begins with `#` at the beginning or behind a space, and without the spaces around it.
fn without_comment(line: &str) -> &str {
    let end = line
        .char_indices()
        .find(|&(i, c)| c == '#' && line[..i].chars().last().is_none_or(char::is_whitespace));
    line[..end.map_or(line.len(), |(i, _)| i)].trim()
}

/// The settings of a tag as rules have them (UTS #35 Part 5, `#Setting_Options`), from the key and its value in small letters, by both names that they have.
fn setting(key: &str, value: &str) -> Result<Option<String>> {
    let on = match value {
        "true" | "yes" | "on" | "" => "on",
        _ => "off",
    };
    Ok(Some(match key {
        "ks" | "colstrength" => format!(
            "strength {}",
            match value {
                "level1" | "primary" => "1",
                "level2" | "secondary" => "2",
                "level3" | "tertiary" => "3",
                "level4" | "quaternary" => "4",
                "identic" | "identical" => "I",
                _ => bail!("no strength is `{value}`"),
            }
        ),
        "ka" | "colalternate" | "alternate" => {
            format!("alternate {}", if value == "noignore" { "non-ignorable" } else { value })
        }
        "kb" | "colbackwards" | "backwards" if on == "on" => "backwards 2".to_string(),
        "kc" | "colcaselevel" | "caselevel" => format!("caseLevel {on}"),
        "kf" | "colcasefirst" | "casefirst" => {
            format!("caseFirst {}", if value == "false" || value == "no" { "off" } else { value })
        }
        "kk" | "colnormalization" | "normalization" => format!("normalization {on}"),
        "kn" | "colnumeric" | "numeric" => format!("numericOrdering {on}"),
        "kv" | "maxvariable" => format!("maxVariable {value}"),
        "strength" => return setting("ks", value),
        "kr" | "colreorder" | "reorder" => match value.replace('-', " ").as_str() {
            // ICU's word for the order that the rules have. None of the collators that are set so has one.
            "default" => return Ok(None),
            own => format!("reorder {own}"),
        },
        _ => bail!("no setting is called `{key}`"),
    }))
}

/// A locale of `@ locale`, with the settings that its keys have: `de-u-kn-ks-level2`, or `de@collation=phonebook;colStrength=secondary`.
fn locale(text: &str) -> Result<(String, Vec<String>)> {
    let (mut settings, mut own) = (Vec::new(), None);
    let (name, keys): (&str, Vec<(String, String)>) = match (text.split_once('@'), text.split_once("-u-")) {
        (Some((name, keys)), _) => {
            let pair = |one: &str| {
                one.split_once('=').map(|(key, value)| (key.to_lowercase(), value.to_lowercase()))
            };
            (name, keys.split(';').map(pair).collect::<Option<_>>().with_context(|| text.to_string())?)
        }
        (None, Some((name, keys))) => {
            let mut all: Vec<(String, String)> = Vec::new();
            for subtag in keys.split('-').map(str::to_lowercase) {
                match all.last_mut() {
                    _ if subtag.len() == 2 => all.push((subtag, String::new())),
                    Some((_, value)) if value.is_empty() => *value = subtag,
                    Some((_, value)) => *value = format!("{value}-{subtag}"),
                    None => bail!("`{text}` has a value without a key"),
                }
            }
            (name, all)
        }
        (None, None) => (text, Vec::new()),
    };
    for (key, value) in keys {
        match key.as_str() {
            "co" => own = Some(value),
            "collation" => own = Some(if value == "phonebook" { "phonebk".to_string() } else { value }),
            _ => settings.extend(setting(&key, &value)?),
        }
    }
    let own = own.map_or(String::new(), |own| format!("-u-co-{own}"));
    Ok((format!("{name}{own}"), settings))
}

/// The sections of the file.
fn read(text: &str) -> Result<Vec<Section>> {
    let (mut found, mut collator, mut settings) = (Vec::new(), None, Vec::<(String, String)>::new());
    let mut rules: Option<String> = None;
    for (n, line) in text.trim_start_matches('\u{FEFF}').lines().enumerate() {
        // Rules have comments of their own, and the collation reads them: they go to the next line that begins like one of this file.
        let begins = line.starts_with(['@', '%', '*']);
        if let Some(own) = &mut rules {
            if !begins {
                *own += line;
                own.push('\n');
                continue;
            }
            collator = Some(Collator::Rules(rules.take().unwrap_or_default()));
        }
        let line = without_comment(line);
        let why = || format!("line {}: `{line}`", n + 1);
        if line.is_empty() || line.starts_with("**") {
            continue;
        }
        if let Some(own) = line.strip_prefix('@') {
            settings.clear();
            match own.trim().split_once(' ').unwrap_or((own.trim(), "")) {
                ("rules", "") => rules = Some(String::new()),
                ("root", "") => collator = Some(Collator::Locale("und".to_string())),
                ("locale", tag) => {
                    let (tag, own) = locale(tag.trim()).with_context(why)?;
                    collator = Some(Collator::Locale(tag));
                    settings = own.into_iter().map(|own| (String::new(), own)).collect();
                }
                _ => bail!("{}", why()),
            }
        } else if let Some(own) = line.strip_prefix('%') {
            let (key, value) = own.trim().split_once([' ', '=']).with_context(why)?;
            // A setting that is there twice has the second value, and that of reordering can be taken back.
            settings.retain(|(before, _)| before != key);
            let own = setting(&key.to_lowercase(), &value.trim().to_lowercase()).with_context(why)?;
            settings.extend(own.map(|own| (key.to_string(), own)));
        } else if line == "* compare" {
            found.push(Section {
                line: n + 1,
                collator: collator.clone().with_context(why)?,
                settings: settings.iter().map(|(_, own)| own.clone()).collect(),
                strings: Vec::new(),
            });
        } else {
            let (relation, string) = line.split_once(char::is_whitespace).with_context(why)?;
            ensure!(["=", "<", "<1", "<2", "<c", "<3", "<4", "<i"].contains(&relation), "{}", why());
            let section = found.last_mut().with_context(why)?;
            section.strings.push((relation.to_string(), points(string.trim()).with_context(why)?));
        }
    }
    ensure!(!found.is_empty() && found.iter().all(|own| !own.strings.is_empty()), "a section has no strings");
    Ok(found)
}

impl Suite for Tailorings {
    fn name(&self) -> &str {
        "tailorings"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (release, directory) in inputs.versions(INPUT)? {
            let path = directory.join(VERSION);
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let (version, data) = data_of(&text, &inputs.versions("cldr")?)?;
            let files = data::read(data).with_context(|| format!("version {version}"))?;
            let file = written(version, &data::write(version, &files)?)?;
            let path = directory.join(FILE);
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            for section in read(&text).with_context(|| path.display().to_string())? {
                // The first string is compared with one that is empty.
                let strings: Vec<&[u32]> =
                    [&[][..]].into_iter().chain(section.strings.iter().map(|(_, own)| &own[..])).collect();
                let mut request = json!({
                    "ask": "compare", "file": file, "settings": section.settings, "strings": strings,
                });
                match &section.collator {
                    Collator::Rules(rules) => request["rules"] = json!(rules),
                    Collator::Locale(tag) => request["locale"] = json!(tag),
                }
                let relations: Vec<&str> = section.strings.iter().map(|(own, _)| own.as_str()).collect();
                cases.push(Case {
                    id: format!("icu/{release}/{}", section.line),
                    request,
                    expected: json!(relations),
                });
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if let Some(why) = answer["refused"].as_str() {
            return Verdict::fail(format!("refused: {why}"));
        }
        let (Some(own), Some(right)) = (answer["relations"].as_array(), case.expected.as_array()) else {
            return Verdict::fail(format!("no answer: {}", excerpt(&answer.to_string())));
        };
        if own.len() != right.len() {
            return Verdict::fail("not every string has an answer");
        }
        // `<` alone says nothing of the level.
        let is_right = |(own, right): (&Value, &Value)| {
            own == right || right == "<" && own.as_str().is_some_and(|own| own.starts_with('<'))
        };
        match own.iter().zip(right).enumerate().find(|(_, pair)| !is_right(*pair)) {
            None => Verdict::pass(),
            Some((i, (own, right))) => {
                Verdict::fail(format!("string {} is {} the one before it, and not {}", i + 1, own, right))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "\u{FEFF}# a remark\n** test: one\n@ rules\n&a<b  # behind a\n  <<<\\u0062\n% strength=quaternary\n* compare\n<1 a  # the first\n<3 \\x42\n=  \\U0001F600\\ud800\n% strength=primary\n* compare\n<  a b\n\
        @ locale de-u-co-phonebk-kn-ks-level2\n* compare\n<1 a\n* compare\n<1 b\n@ root\n* compare\n= c\n";

    fn points_of(text: &str) -> Vec<u32> {
        text.chars().map(u32::from).collect()
    }

    /// spec 061 FR5, FR17: a section has the collator and the settings that stand in front of it. Rules keep their own comments, a second value takes the place of the first, and a new collator has none of the settings before.
    #[test]
    fn sections_have_what_stands_in_front_of_them() {
        let found = read(FILE).unwrap();
        let rules = Collator::Rules("&a<b  # behind a\n  <<<\\u0062\n".to_string());
        let german = Collator::Locale("de-u-co-phonebk".to_string());
        let about: Vec<_> =
            found.iter().map(|own| (own.line, &own.collator, own.settings.join(";"))).collect();
        assert_eq!(
            about,
            [
                (7, &rules, "strength 4".to_string()),
                (12, &rules, "strength 1".to_string()),
                (15, &german, "numericOrdering on;strength 2".to_string()),
                (17, &german, "numericOrdering on;strength 2".to_string()),
                (20, &Collator::Locale("und".to_string()), String::new()),
            ]
        );
        let strings = [("<1", points_of("a")), ("<3", vec![0x42]), ("=", vec![0x1F600, 0xD800])];
        assert_eq!(found[0].strings, strings.map(|(own, text)| (own.to_string(), text)));
        assert_eq!(found[1].strings, [("<".to_string(), points_of("a b"))]);
    }

    /// spec 061 FR17: escapes stand for characters, and two halves of a pair for one.
    #[test]
    fn escapes_are_characters() {
        assert_eq!(points(r"a\x41\t\r\u0062\U0001F600").unwrap(), [0x61, 0x41, 9, 0xD, 0x62, 0x1F600]);
        assert_eq!(points(r"x\ud800\udc00\uDC00\uD800b").unwrap(), [0x78, 0x10000, 0xDC00, 0xD800, 0x62]);
    }

    /// spec 061 FR17: what the file would have in another form is an error, and nothing is guessed.
    #[test]
    fn another_form_is_refused() {
        for wrong in [
            "",
            "* compare\n<1 a\n",
            "@ root\n* compare\n",
            "@ root\n* compare\n<5 a\n",
            "@ root\n% high=1\n* compare\n= a\n",
            "@ root\n* compare\n= \\q\n",
            "@ root\n* compare\n= \\u12\n",
            "@ other\n",
            "@ locale de-u-ks-level9\n* compare\n= a\n",
        ] {
            assert!(read(wrong).is_err(), "{wrong:?}");
        }
    }

    /// spec 061 FR5 (UTS #35 Part 5, `#Setting_Options`): the keys of a tag and the older names say what settings in rules say.
    #[test]
    fn keys_are_settings() {
        let of = |tag: &str| locale(tag).unwrap();
        let settings = |all: &[&str]| all.iter().map(|own| own.to_string()).collect::<Vec<_>>();
        let own = [
            "maxVariable space",
            "alternate shifted",
            "numericOrdering on",
            "normalization off",
            "caseFirst upper",
            "caseLevel on",
            "strength 4",
        ];
        assert_eq!(
            of("de-u-kv-sPace-ka-shifTed-kn-kk-falsE-kf-Upper-kc-tRue-ks-leVel4"),
            ("de".to_string(), settings(&own))
        );
        let own = ["backwards 2", "strength 4", "maxVariable currency", "alternate shifted"];
        assert_eq!(
            of("fr@colbAckwards=yes;ColStrength=Quaternary;kv=currencY;colalternate=shifted"),
            ("fr".to_string(), settings(&own))
        );
        assert_eq!(
            of("el-u-kr-kana-SYMBOL-Grek"),
            ("el".to_string(), settings(&["reorder kana symbol grek"]))
        );
        assert_eq!(of("de@coLLation=PhoneBook"), ("de-u-co-phonebk".to_string(), Vec::new()));
        assert_eq!(setting("reorder", "default").unwrap(), None);
    }

    /// spec 061 FR17, spec 003 FR12: a release of ICU is held against the locale data that it has in it.
    #[test]
    fn a_release_has_its_own_locale_data() {
        let here = Path::new(".");
        let known = [("49-1", here), ("48-1", here), ("48-2", here)];
        let named = |own: &str| {
            format!(
                "icuver:table(nofallback){{\n    CLDRVersion{{\"{own}\"}}\n    DataVersion{{\"1\"}}\n}}\n"
            )
        };
        assert_eq!(data_of(&named("48"), &known).unwrap().0, "48-2");
        assert_eq!(data_of(&named("49"), &known).unwrap().0, "49-1");
        assert!(data_of(&named("4"), &known).is_err() && data_of("icuver:table{}", &known).is_err());
    }

    /// spec 061 FR17: a relation without a level holds at any, and everything else has to be the same.
    #[test]
    fn relations_are_held_to_the_file() {
        let case = Case { id: String::new(), request: Value::Null, expected: json!(["=", "<", "<3"]) };
        let judge = |answer: Value| Tailorings.judge(&case, &answer);
        assert_eq!(judge(json!({ "relations": ["=", "<2", "<3"] })), Verdict::pass());
        for wrong in [
            json!({ "relations": ["=", "=", "<3"] }),
            json!({ "relations": ["=", ">1", "<3"] }),
            json!({ "relations": ["=", "<2", "<2"] }),
            json!({ "relations": ["="] }),
            json!({ "refused": "no" }),
            json!(null),
        ] {
            assert_ne!(judge(wrong.clone()), Verdict::pass(), "{wrong}");
        }
    }
}
