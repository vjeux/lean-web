//! CLDR's root collation (UTS #35 Part 5, `#Root_Collation`): what `allkeys_CLDR.txt` has otherwise than the default table of the
//! same version of Unicode, and where each group of characters begins, by `FractionalUCA.txt`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

use crate::sequences::{Element, Keys, elements_of};

/// An entry that counts only behind certain characters: these, its string and its elements.
type Prefixed = (Vec<u32>, Vec<u32>, Vec<Element>);

/// The root collation of a release.
pub struct Root {
    pub release: String,
    /// The version of Unicode that it is made of.
    pub unicode: String,
    /// The character that stands for a group in `FractionalUCA.txt`, and the lowest first weight of the group, in order.
    pub groups: Vec<(u32, u32)>,
    /// The highest first weight of a variable element.
    pub last_variable: u32,
    /// The lowest and the highest second weight of an element without a first one that stands by itself.
    pub marks: (u32, u32),
    /// From which second weight on an element without a first one tells a variant of a letter from it, and is a part of this letter.
    pub variants: u32,
    /// The strings in which such an element stands by itself all the same.
    pub apart: Vec<Vec<u32>>,
    /// The entries that the default table does not have, or has with other weights.
    pub own: BTreeMap<Vec<u32>, Vec<Element>>,
    /// The entries that count only behind certain characters, each with these, its string and its elements: the lines `006C | 00B7; …` of `FractionalUCA.txt`.
    pub prefixes: Vec<Prefixed>,
    /// The ideographs by radical and stroke: the `[radical …]` lines of `FractionalUCA.txt`.
    pub ideographs: Vec<u32>,
    /// The codes of scripts that the release has in `validity/script.xml` and no Character Database here, in small letters, without the reserved and the private ones.
    pub scripts: BTreeSet<String>,
    /// The scripts of the Character Databases here that the release has no code for: those of a newer one.
    pub without_scripts: BTreeSet<String>,
}

fn points(text: &str) -> Result<Vec<u32>> {
    text.split_whitespace()
        .map(|own| u32::from_str_radix(own, 16).with_context(|| format!("`{own}`")))
        .collect()
}

/// The version that `allkeys_CLDR.txt` is of.
fn version(text: &str) -> Result<&str> {
    text.lines()
        .find_map(|line| line.strip_prefix("@version "))
        .map(str::trim)
        .context("allkeys_CLDR.txt has no version")
}

/// Every line of `allkeys_CLDR.txt` with an entry.
fn entries(text: &str) -> Result<BTreeMap<Vec<u32>, Vec<Element>>> {
    let mut found = BTreeMap::new();
    for line in text.lines().map(|line| line.split('#').next().unwrap_or_default().trim()) {
        if line.is_empty() || line.starts_with('@') {
            continue;
        }
        let (string, elements) = line.split_once(';').with_context(|| format!("`{line}`"))?;
        let own = elements_of(elements.trim()).with_context(|| line.to_string())?;
        ensure!(found.insert(points(string)?, own).is_none(), "`{string}` has two entries");
    }
    Ok(found)
}

/// Where groups begin: a line `FDD1 263A; …` names one by a character of it, and the next line of a character that has a first weight in
/// its comment has the lowest one. Two groups that begin together are named one after the other. The last one, of what is not assigned,
/// has no such line.
fn groups(text: &str) -> Result<Vec<(u32, u32)>> {
    let (mut found, mut waiting) = (Vec::new(), Vec::new());
    for line in text.lines().filter(|line| line.starts_with(|c: char| c.is_ascii_hexdigit())) {
        let string = points(line.split([';', '|']).next().unwrap_or_default())?;
        match string[..] {
            [0xFDD1, own] => waiting.push(own),
            [0xFDD0, ..] => {}
            _ if waiting.is_empty() => {}
            _ => {
                // Only the comment has the weights of `allkeys_CLDR.txt`; U+FFFE and U+FFFF have none there.
                let comment = line.split_once('#').map_or("", |(_, comment)| comment);
                let weight = comment.split_once('[').and_then(|(_, own)| own.get(..4));
                let Some(weight) = weight else { continue };
                match u32::from_str_radix(weight, 16).with_context(|| line.to_string())? {
                    0 => {}
                    weight => found.extend(waiting.drain(..).map(|own| (own, weight))),
                }
            }
        }
    }
    ensure!(waiting.len() == 1, "{} groups have no beginning", waiting.len());
    ensure!(found.is_sorted_by_key(|(_, weight)| *weight), "the groups are not in order");
    Ok(found)
}

/// The entries behind certain characters. A line has its weights as `allkeys_CLDR.txt` has them in its comment, and there the characters in front and the string are one contraction, whose elements are those of the characters in front
/// and these.
fn prefixes(text: &str, all: &BTreeMap<Vec<u32>, Vec<Element>>) -> Result<Vec<Prefixed>> {
    let mut found = Vec::new();
    for line in text.lines().filter(|line| line.starts_with(|c: char| c.is_ascii_hexdigit())) {
        let Some((before, string)) = line.split(';').next().and_then(|own| own.split_once('|')) else {
            continue;
        };
        let (before, string) = (points(before)?, points(string)?);
        let comment = line.split_once('#').map_or("", |(_, comment)| comment);
        let weights = comment.split('\t').nth(1).with_context(|| format!("no weights: {line}"))?;
        // Without the points in front that `allkeys_CLDR.txt` has.
        let own = elements_of(&weights.replace('[', "[.")).with_context(|| line.to_string())?;
        let whole: Vec<u32> = before.iter().chain(&string).copied().collect();
        let front: Vec<&Element> = before.iter().filter_map(|c| all.get(&vec![*c])).flatten().collect();
        let there = all.get(&whole).with_context(|| format!("no contraction has both parts: {line}"))?;
        let both: Vec<[u32; 3]> = front.into_iter().chain(&own).map(|own| own.weights).collect();
        ensure!(
            there.iter().map(|own| own.weights).eq(both),
            "the contraction has other elements than both parts: {line}"
        );
        found.push((before, string, own));
    }
    Ok(found)
}

/// Which elements of `allkeys_CLDR.txt` are a part of the letter in front of them in `FractionalUCA.txt`: for U+00E6, `[2B, 70, 05][33, 05, 13]` has two elements and `[.23EC.0020.0004][.0000.011F.0004][.2453.0020.0004]` three. They are those without a first
/// weight from one second weight on, but in some strings. What is given is this weight and these strings, and every line of the file is held to both.
fn variants(text: &str, all: &BTreeMap<Vec<u32>, Vec<Element>>) -> Result<(u32, Vec<Vec<u32>>)> {
    let (mut lowest, mut whole) = (None::<u32>, Vec::new());
    for line in text.lines().filter(|line| line.starts_with(|c: char| c.is_ascii_hexdigit())) {
        let (string, own) = line.split_once(';').with_context(|| line.to_string())?;
        // Contractions with U+FDD0 and U+FDD1 are of this file alone, and what stands behind certain characters is an element by itself.
        if string.starts_with("FDD") || string.contains('|') {
            continue;
        }
        let string = points(string)?;
        let Some(there) = all.get(&string) else { continue };
        // The second element of an implicit weight is none of the file.
        let there: Vec<&Element> =
            there.iter().filter(|own| own.weights[0] == 0 || own.weights[1] > 0).collect();
        let count = own.split('#').next().unwrap_or_default().matches('[').count();
        let behind = |i: usize| i > 0 && there[i].weights[0] == 0 && there[i].weights[1] > 0;
        let last = (0..there.len()).filter(|&i| behind(i) && there[i - 1].weights[0] > 0);
        let parts: Vec<u32> = last.map(|i| there[i].weights[1]).collect();
        ensure!(count <= there.len(), "the line has more elements than `allkeys_CLDR.txt`: {line}");
        // So many of them, the highest ones, are a part of their letters.
        let mut highest = parts.clone();
        highest.sort_unstable_by(|a, b| b.cmp(a));
        highest.truncate(there.len() - count);
        ensure!(
            highest.len() == there.len() - count,
            "an element is missing that is no part of a letter: {line}"
        );
        lowest = highest.iter().copied().chain(lowest).min();
        whole.push((string, parts, highest));
    }
    let lowest = lowest.context("no element is a part of a letter")?;
    let mut apart = Vec::new();
    for (string, parts, highest) in whole {
        let of: Vec<u32> = parts.into_iter().filter(|&own| own >= lowest).collect();
        match highest.len() {
            0 if !of.is_empty() => apart.push(string),
            own => {
                ensure!(own == of.len(), "{string:X?} has a mark that is a part of a letter in other strings")
            }
        }
    }
    Ok((lowest, apart))
}

/// `[radical 5=⼄乙:乙-乛𠃉-𠃎]`: behind the colon are the characters of a radical in their order, single ones and ranges. The order of the
/// lines counts, and what stands in front of the colon is for readers. The last line ends the list.
fn ideographs(text: &str) -> Result<Vec<u32>> {
    let mut found = Vec::new();
    let mut is_ended = false;
    for line in text.lines().filter_map(|line| line.strip_prefix("[radical ")) {
        ensure!(!is_ended, "a radical behind the end");
        if line == "end]" {
            is_ended = true;
            continue;
        }
        let (_, own) =
            line.strip_suffix(']').and_then(|line| line.split_once(':')).with_context(|| line.to_string())?;
        let own: Vec<char> = own.chars().collect();
        let mut rest = &own[..];
        loop {
            rest = match rest {
                [] => break,
                [first, '-', last, rest @ ..] => {
                    ensure!(first < last, "{first}-{last} is no range");
                    found.extend(u32::from(*first)..=u32::from(*last));
                    rest
                }
                [own, rest @ ..] => {
                    ensure!(*own != '-', "a range without a beginning: {line}");
                    found.push(u32::from(*own));
                    rest
                }
            };
        }
    }
    ensure!(is_ended, "the radicals have no end");
    let all: BTreeSet<u32> = found.iter().copied().collect();
    ensure!(all.len() == found.len(), "{} ideographs are there twice", found.len() - all.len());
    Ok(found)
}

/// The codes of `<id type='script' idStatus='…'>` with the status `regular`, `special` or `deprecated`. `Brah~i` is a range of the last letter: `Brah` and `Brai`.
fn scripts(text: &str) -> Result<BTreeSet<String>> {
    let mut found = BTreeSet::new();
    for own in text.split("<id type='script' idStatus='").skip(1) {
        let (status, own) = own.split_once("'>").context("an `id` without its status")?;
        if !["regular", "special", "deprecated"].contains(&status) {
            continue;
        }
        let (own, _) = own.split_once("</id>").context("an `id` without an end")?;
        // In front of the codes, a comment says how many there are.
        let own = own.split_once("-->").map_or(own, |(_, own)| own);
        for code in own.split_whitespace() {
            let (first, last) = code.split_once('~').unwrap_or((code, &code[code.len() - 1..]));
            let (front, from) = first.split_at(first.len() - 1);
            let (from, to) =
                (from.bytes().next().context("no code")?, last.bytes().next().context("no end")?);
            ensure!(first.len() == 4 && last.len() == 1 && from <= to, "`{code}` is no code of a script");
            found.extend((from..=to).map(|letter| format!("{front}{}", letter as char).to_lowercase()));
        }
    }
    ensure!(!found.is_empty(), "no script is valid");
    Ok(found)
}

impl Root {
    /// Read a release. `keys` has the elements of the default table for each version of Unicode, and `named` the short names of the scripts of all of them.
    pub fn read(
        release: &str,
        directory: &Path,
        keys: &BTreeMap<String, Keys>,
        named: &BTreeSet<String>,
    ) -> Result<Root> {
        let read = |name: &str| {
            let path = directory.join("data/common/uca").join(name);
            std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
        };
        let table = read("allkeys_CLDR.txt")?;
        let unicode = version(&table)?.to_string();
        let default = &keys.get(&unicode).with_context(|| format!("no Unicode {unicode}"))?.elements;
        let all = entries(&table)?;
        ensure!(
            default.keys().all(|string| all.contains_key(string)),
            "an entry of the default table is missing"
        );
        let firsts = |is_variable: bool| {
            let of = all.values().flatten().filter(move |own| own.is_variable == is_variable);
            of.map(|own| own.weights[0]).filter(|&weight| weight > 0)
        };
        let last_variable = firsts(true).max().context("nothing is variable")?;
        let first_variable = firsts(true).min().context("nothing is variable")?;
        // Then whether an element is variable needs no table of its own.
        ensure!(
            firsts(false).all(|own| own < first_variable || own > last_variable),
            "variable elements are not together"
        );
        let fractional = read("FractionalUCA.txt")?;
        let (variants, apart) = variants(&fractional, &all)?;
        let marks = all.iter().flat_map(|(string, own)| own.iter().map(move |own| (string, own.weights)));
        let marks = marks.filter(|(string, own)| {
            own[0] == 0 && own[1] > 0 && (own[1] < variants || apart.contains(string))
        });
        let marks = marks.map(|(_, own)| own[1]);
        let marks = (marks.clone().min().context("no marks")?, marks.max().context("no marks")?);
        let weights = |own: &[Element]| own.iter().map(|own| own.weights).collect::<Vec<_>>();
        let own = all
            .iter()
            .filter(|(string, own)| default.get(*string).is_none_or(|old| weights(old) != weights(own)));
        let own = own.map(|(string, own)| (string.clone(), own.clone())).collect();
        let (groups, prefixes) = (groups(&fractional)?, prefixes(&fractional, &all)?);
        let ideographs = ideographs(&fractional)?;
        let path = directory.join("data/common/validity/script.xml");
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let valid = scripts(&text)?;
        Ok(Root {
            release: release.to_string(),
            unicode,
            groups,
            last_variable,
            marks,
            variants,
            apart,
            own,
            prefixes,
            ideographs,
            scripts: valid.difference(named).cloned().collect(),
            without_scripts: named.difference(&valid).cloned().collect(),
        })
    }
}

/// The name of the table with the order of the ideographs.
pub fn table_name(release: &str) -> String {
    format!("ideographs{}", release.replace(['-', '.'], "_"))
}

/// The root collations as Lean: a value of `Unicode.Collation.RootData` for each release, the oldest first.
pub fn body(roots: &[Root]) -> Result<String> {
    let mut lean = String::new();
    let name = |root: &Root| format!("root{}", root.release.replace(['-', '.'], "_"));
    let string =
        |own: &[u32]| format!("[{}]", own.iter().map(|c| format!("0x{c:X}")).collect::<Vec<_>>().join(", "));
    let numbers = |elements: &[Element]| -> Result<String> {
        let all = elements.iter().map(|own| Ok(own.number()?.to_string())).collect::<Result<Vec<_>>>()?;
        Ok(format!("[{}]", all.join(", ")))
    };
    let codes =
        |own: &BTreeSet<String>| own.iter().map(|code| format!("{code:?}")).collect::<Vec<_>>().join(", ");
    for root in roots {
        let groups: Vec<String> =
            root.groups.iter().map(|(own, weight)| format!("(0x{own:X}, 0x{weight:X})")).collect();
        let mut entries = Vec::new();
        for (own, elements) in &root.own {
            entries.push(format!("({}, {})", string(own), numbers(elements)?));
        }
        let mut prefixes = Vec::new();
        for (before, own, elements) in &root.prefixes {
            prefixes.push(format!("({}, {}, {})", string(before), string(own), numbers(elements)?));
        }
        lean += &format!(
            "/-- CLDR {}, made of Unicode {}. -/\ndef {} : RootData where\n  release := {:?}\n  unicode := {:?}\n  \
             lastVariable := 0x{:X}\n  marks := (0x{:X}, 0x{:X})\n  variants := 0x{:X}\n  apart := [{}]\n  groups := [{}]\n  own := [{}]\n  prefixes := [{}]\n  ideographs := Gen.{}\n  scripts := [{}]\n  withoutScripts := [{}]\n\n",
            root.release,
            root.unicode,
            name(root),
            root.release,
            root.unicode,
            root.last_variable,
            root.marks.0,
            root.marks.1,
            root.variants,
            root.apart.iter().map(|own| string(own)).collect::<Vec<_>>().join(", "),
            groups.join(", "),
            entries.join(", "),
            prefixes.join(", "),
            table_name(&root.release),
            codes(&root.scripts),
            codes(&root.without_scripts)
        );
    }
    let all: Vec<String> = roots.iter().map(name).collect();
    lean += &format!(
        "/-- The releases that are here, the oldest one first. -/\ndef roots : List RootData := [{}]\n",
        all.join(", ")
    );
    Ok(lean)
}

#[cfg(test)]
mod tests {
    use super::*;

    const FRACTIONAL: &str = "[UCA version = 1.0]\nFDD1 00A0;\t[03 02 02, 05, 05]\t# SPACE first primary\nFFFE;\t[02, 05, 05]\t# Special LOWEST primary, for merging\n\n0332; [, 82, 05]\t# Zinh Mn\t[0000.0021.0002]\t* LOW LINE\n0009; [03 04, 05, 05]\t# Zyyy Cc\t[0201.0020.0002]\t* TAB\nFDD1 3042;\t[7D]\t# HIRAGANA first primary\nFDD1 30A2;\t[7D]\t# KATAKANA first primary\n3041; [7D 06, 05, 03]\t# Hira Lo\t[48D6.0020.000D]\t* A\nFDD0 0034;\t[10]\t# lead byte\nFDD1 FDD0;\t[E4, 05, 05]\t# unassigned first primary\n";

    /// spec 061 FR5: a group begins at the first weight of the character behind its line, and one with nothing behind it is refused unless it
    /// is the last one.
    #[test]
    fn groups_begin_at_their_first_character() {
        assert_eq!(groups(FRACTIONAL).unwrap(), [(0xA0, 0x201), (0x3042, 0x48D6), (0x30A2, 0x48D6)]);
        assert!(groups(&FRACTIONAL.replace("3041;", "FDD0 3041;")).is_err());
        assert!(groups(&FRACTIONAL.replace("[48D6.", "[0100.")).is_err());
    }

    /// spec 061 FR5: an entry behind a character says what the contraction of both says; one that no contraction has, or that says something else, is refused.
    #[test]
    fn entries_behind_characters_are_contractions() {
        let table = "@version 1.0.0\n\n006C ; [.25DB.0020.0002]\n00B7 ; [*0298.0020.0002]\n006C 00B7 ; [.25DB.0020.0002][.0000.011F.0002]\n";
        let all = entries(table).unwrap();
        let line = "006C | 00B7; [, FB B6, 05]\t# Zyyy Po\t[0000.011F.0002]\t* MIDDLE DOT\n";
        let found = prefixes(&format!("{FRACTIONAL}{line}"), &all).unwrap();
        let elements = vec![Element { is_variable: false, weights: [0, 0x11F, 2] }];
        assert_eq!(found, [(vec![0x6C], vec![0xB7], elements)]);
        assert!(prefixes(&line.replace("011F", "0120"), &all).is_err());
        assert!(prefixes(&line.replace("006C", "006D"), &all).is_err());
    }

    /// spec 061 FR5: a variant of a letter is an element less in `FractionalUCA.txt`, by one second weight for all strings, and the strings where that is not so are named. A line that no such weight explains is refused.
    #[test]
    fn variants_are_a_part_of_their_letters() {
        let table = "@version 1.0.0\n\n0061 ; [.0100.0020.0002]\n00E1 ; [.0100.0020.0002][.0000.0024.0002]\n00E6 ; [.0100.0020.0004][.0000.011F.0004][.0200.0020.0004]\n\
            01FD ; [.0100.0020.0004][.0000.011F.0004][.0200.0020.0004][.0000.0024.0002]\n0140 ; [.0300.0020.0002][.0000.011F.0002]\n";
        let all = entries(table).unwrap();
        let lines = [
            "0061; [2B, 05, 05]\t# [0100.0020.0002]",
            "00E1; [2B, 05, 05][, 88, 05]\t# [0100.0020.0002][0000.0024.0002]",
            "00E6; [2B, 70, 05][33, 05, 13]\t# [0100.0020.0004][0000.011F.0004][0200.0020.0004]",
            "01FD; [2B, 70, 05][33, 05, 13][, 88, 05]\t# all of it",
            "006C | 00B7; [, FB B6, 05]\t# [0000.011F.0002]",
            "0140; [41, 05, 05][, FB B6, 05]\t# [0300.0020.0002][0000.011F.0002]",
        ];
        assert_eq!(variants(&lines.join("\n"), &all).unwrap(), (0x11F, vec![vec![0x140]]));
        let without = |n: usize, line: &str| {
            lines
                .iter()
                .enumerate()
                .map(|(i, own)| if i == n { line } else { own })
                .collect::<Vec<_>>()
                .join("\n")
        };
        for (n, wrong) in [
            (0, "0061; [2B, 05, 05][, 88, 05]"),
            (1, "00E1; [2B, 70, 05]"),
            (2, "00E6; [2B, 70, 05]"),
            (0, "0061;"),
        ] {
            let found = variants(&without(n, wrong), &all);
            assert!(found.is_err() || n == 1 && found.unwrap().0 == 0x24, "{wrong}");
        }
        assert!(variants(lines[0], &all).is_err());
    }

    /// spec 061 FR5: ideographs are read in the order of the lines, ranges as all that is in them, and a list that is cut off, has one twice or a
    /// range without a beginning is refused.
    #[test]
    fn ideographs_are_in_the_order_of_their_radicals() {
        let list = "[radical 1=⼀一:一𪛙丁-丂]\n[radical 2=⼁丨:丨]\n[radical end]\n";
        assert_eq!(ideographs(list).unwrap(), [0x4E00, 0x2A6D9, 0x4E01, 0x4E02, 0x4E28]);
        for wrong in [
            "[radical 1=⼀:一]\n",
            "[radical 1=⼀:一一]\n[radical end]\n",
            "[radical 1=⼀:-一]\n[radical end]\n",
            "[radical 1=⼀:丂-丁]\n[radical end]\n",
        ] {
            assert!(ideographs(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 061 FR5: the codes of scripts are those that have one of three states, with ranges of the last letter.
    #[test]
    fn scripts_are_those_in_use() {
        let list = "<id type='script' idStatus='regular'>\t\t<!-- 4 items -->\n\t\tBrah~i Latf~g\n</id>\n<id type='script' idStatus='reserved'>Qaaa~f</id>\n<id type='script' idStatus='deprecated'>\n\tQaai\n</id>";
        let own: Vec<String> = scripts(list).unwrap().into_iter().collect();
        assert_eq!(own, ["brah", "brai", "latf", "latg", "qaai"]);
        for wrong in [
            "",
            "<id type='script' idStatus='regular'>Brah",
            "<id type='script' idStatus='regular'>Brai~h</id>",
            "<id type='script' idStatus='regular'>Bra</id>",
        ] {
            assert!(scripts(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 061 FR5: a table is read with its version, and an entry is there once.
    #[test]
    fn entries_are_read_once() {
        let table = "@version 1.0.0\n\n0021 ; [*0268.0020.0002] # EXCLAMATION MARK\n006C 00B7 ; [.25DB.0020.0002][.0000.011F.0002]\n";
        assert_eq!(version(table).unwrap(), "1.0.0");
        let own = entries(table).unwrap();
        assert!(own[&vec![0x21]][0].is_variable && own[&vec![0x6C, 0xB7]].len() == 2);
        assert!(entries(&format!("{table}0021 ; [.0268.0020.0002]\n")).is_err());
        assert!(version("0021 ; [*0268.0020.0002]\n").is_err());
    }
}
