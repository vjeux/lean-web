//! What the languages of a text are called: OpenType's registry has them by codes of three letters (ISO 639), and the tags that texts have, BCP 47's, by the shortest code that there is. Unicode's locale data has both codes,
//! those that stand for another language, and the script that Chinese is written in by its language and region. `spec-data/cldr/<version>/languages.txt` has these rows.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

/// The files of the locale data that have them.
pub const METADATA: &str = "data/common/supplemental/supplementalMetadata.xml";
pub const LIKELY: &str = "data/common/supplemental/likelySubtags.xml";

const HEAD: &str = "\
# The codes of languages, from supplementalMetadata.xml and likelySubtags.xml of Unicode's locale data (CLDR). `fonts-tables take` writes this file.
#   three  | <code of three letters> | <code of two>
#   other  | <code> | <the language that it stands for>: old codes, and languages of a group that has a code itself
#   script | <language and region> | <the script that Chinese has there>
";

/// The value of an attribute of an element that is on one line.
fn attribute<'a>(line: &'a str, name: &str) -> Option<&'a str> {
    line.split_once(&format!(" {name}=\""))?.1.split_once('"').map(|(value, _)| value)
}

/// The rows of the two files.
pub fn take(metadata: &str, likely: &str) -> Result<String> {
    let mut out = HEAD.to_string();
    let mut count = [0; 3];
    // The code of three letters for each of two. Where several codes stand for one, it is the one that begins like that: `ron` for `ro`, and not `mol`.
    let mut threes: std::collections::BTreeMap<&str, Vec<&str>> = Default::default();
    for line in metadata
        .lines()
        .filter(|line| line.contains("<languageAlias ") && line.contains("reason=\"overlong\""))
    {
        if let (Some(code), Some(short)) = (attribute(line, "type"), attribute(line, "replacement")) {
            threes.entry(short).or_default().push(code);
        }
    }
    let is_own = |code: &str, short: &str| {
        let all = threes.get(short).map_or(&[][..], Vec::as_slice);
        short.len() == 2 && (all.len() == 1 || code.starts_with(short))
    };
    for line in metadata.lines().filter(|line| line.contains("<languageAlias ")) {
        let of = |name: &str| attribute(line, name).with_context(|| format!("`{line}` has no {name}"));
        let (code, stands_for, why) = (of("type")?, of("replacement")?, of("reason")?);
        // One that stands for several languages, or is a whole tag, names none.
        if code.contains('_') || stands_for.contains(' ') {
            continue;
        }
        let kind = match why {
            "overlong" if is_own(code, stands_for) => 0,
            "overlong" | "deprecated" | "legacy" | "macrolanguage" => 1,
            "bibliographic" => continue,
            other => bail!("`{line}` has another reason: {other}"),
        };
        count[kind] += 1;
        let language = stands_for.split('_').next().unwrap_or_default();
        let _ = writeln!(out, "{} | {code} | {language}", ["three", "other"][kind]);
    }
    for line in likely.lines().filter(|line| line.contains("<likelySubtag ")) {
        let (Some(from), Some(to)) = (attribute(line, "from"), attribute(line, "to")) else {
            bail!("`{line}` has no `from` or no `to`");
        };
        let parts: Vec<&str> = to.split('_').collect();
        let [language, script @ ("Hans" | "Hant"), _] = parts[..] else { continue };
        if from.split('_').next() == Some(language) && !from.contains(script) {
            count[2] += 1;
            let _ = writeln!(out, "script | {from} | {script}");
        }
    }
    ensure!(count.iter().all(|found| *found > 10), "too few rows: {count:?}");
    Ok(out)
}

/// The module `Fonts.Gen.Languages`.
pub fn module(rows: &str) -> Result<String> {
    let mut lists: [Vec<String>; 3] = Default::default();
    for line in rows.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        let cells: Vec<&str> = line.split(" | ").collect();
        let [kind, from, to] = cells[..] else { bail!("`{line}` is no row") };
        let at = ["three", "other", "script"].iter().position(|name| *name == kind);
        lists[at.with_context(|| format!("`{line}` has no kind"))?].push(format!("(\"{from}\", \"{to}\")"));
    }
    let says = [
        ("threeLetters", "The languages that have a code of three letters and one of two."),
        (
            "others",
            "Codes that stand for another language: old ones, and those of a language in a group that has a code itself.",
        ),
        ("chinese", "The script that Chinese is written in, by its language and region."),
    ];
    let mut out = "\
/-! # The codes of languages

Written by `fonts-tables gen` from Unicode's locale data (`supplementalMetadata.xml` and `likelySubtags.xml`), and not by hand. -/

namespace Fonts.Languages
"
    .to_string();
    for ((name, words), list) in says.iter().zip(&lists) {
        ensure!(!list.is_empty(), "there is no row for {name}");
        let _ = write!(
            out,
            "\n/-- {words} -/\ndef {name} : List (String × String) :=\n  {}\n",
            crate::lists::filled(list)
        );
    }
    out.push_str("\nend Fonts.Languages\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR6: the rows have each language once by its two codes, and what stands for another one by that.
    #[test]
    fn languages_have_their_codes() {
        let alias = |code: &str, other: &str, why: &str| {
            format!("<languageAlias type=\"{code}\" replacement=\"{other}\" reason=\"{why}\"/>\n")
        };
        let many: String = (b'a'..=b'z')
            .map(|c| c as char)
            .map(|c| {
                alias(&format!("x{c}x"), &format!("x{c}"), "overlong")
                    + &alias(&format!("y{c}"), "ab", "deprecated")
            })
            .collect();
        let metadata = many
            + &alias("deu", "de", "overlong")
            + &alias("prs", "fa_AF", "overlong")
            + &alias("cmn", "zh", "macrolanguage")
            + &alias("sh", "sr_Latn", "legacy")
            + &alias("chi", "zh", "bibliographic")
            + &alias("zh_min", "nan_x_zh_min", "deprecated");
        let row = |from: &str, to: &str| format!("<likelySubtag from=\"{from}\" to=\"{to}\"/>\n");
        let likely: String = (b'A'..=b'Z')
            .map(|c| row(&format!("zh_X{}", c as char), &format!("zh_Hant_X{}", c as char)))
            .chain([
                row("zh_Hant", "zh_Hant_TW"),
                row("und_Hant", "zh_Hant_TW"),
                row("de", "de_Latn_DE"),
                row("yue", "yue_Hant_HK"),
            ])
            .collect();
        let taken = take(&metadata, &likely).unwrap();
        for line in [
            "three | deu | de",
            "other | prs | fa",
            "other | cmn | zh",
            "other | sh | sr",
            "script | zh_XA | Hant",
            "script | yue | Hant",
        ] {
            assert!(taken.lines().any(|own| own == line), "{line}");
        }
        for word in ["chi ", "min", "Latn", "zh_Hant", "und"] {
            assert!(!taken.lines().skip(4).any(|own| own.contains(word)), "{word}");
        }
        let lean = module(&taken).unwrap();
        assert!(
            lean.contains("(\"deu\", \"de\")") && lean.contains("def chinese : List (String × String) :=")
        );
        assert!(module("three | deu").is_err() && module("four | a | b").is_err());
        assert!(take("", "").is_err() && take(&alias("a", "b", "new"), "").is_err());
    }
}
