//! What the text leaves to whoever knows languages, from Unicode's Common Locale Data: the letters of each in their order, by which a list is numbered
//! (ISO 32000-2, table 382), which are the capital letters for the index of a book (`exemplarCharacters` of the type `index`), and which are read from right to left
//! (13.7.2.2.6), by the script that each is likely written in (`likelySubtags.xml`) and by what is said of that (`scriptMetadata.txt`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

/// The module with both.
pub fn module(release: &Path, version: &str) -> Result<String> {
    let read = |path: &str| {
        let path = release.join("data/common").join(path);
        std::fs::read_to_string(&path).with_context(|| path.display().to_string())
    };
    let scripts = backward_scripts(&read("properties/scriptMetadata.txt")?)?;
    let languages = backward_languages(&read("supplemental/likelySubtags.xml")?, &scripts)?;
    ensure!(languages.iter().any(|one| one == "ar") && !languages.iter().any(|one| one == "en"), "no Arabic");
    let list =
        |names: &mut dyn Iterator<Item = &String>| names.map(|one| format!("\"{one}\"")).collect::<Vec<_>>();
    Ok(format!(
        "/-!\n# What the text leaves to whoever knows languages\n\nThe capital letters of each language in their order, as CLDR {version} has them for the index of a \
         book, and which go from right to left.\nA language whose letters are those of the one without its script or its region is not there itself.\n-/\n\n\
         namespace Pdf.Adobe.Gen\n\n{}\n\n/-- The scripts that go from right to left. -/\ndef backwardScripts : List String := [\n  {}]\n\n/-- The languages that are \
         likely written in one of them, and a language with a region where it is likely so there. -/\ndef backwardLanguages : List String := [\n  {}]\n\n\
         end Pdf.Adobe.Gen\n",
        alphabets(release)?,
        crate::lines(&list(&mut scripts.iter()), ", ").join("\n  ").replace(" \n", "\n"),
        crate::lines(&list(&mut languages.iter()), ", ").join("\n  ").replace(" \n", "\n"),
    ))
}

/// The scripts that go from right to left, in small letters: a row has the script first, and the seventh of its fields says it.
fn backward_scripts(text: &str) -> Result<BTreeSet<String>> {
    let mut found = BTreeSet::new();
    for row in
        text.lines().map(|line| line.split('#').next().unwrap_or("").trim()).filter(|row| !row.is_empty())
    {
        let fields: Vec<&str> = row.split(';').map(str::trim).collect();
        let (Some(script), Some(way)) = (fields.first(), fields.get(6)) else { bail!("`{row}`") };
        match *way {
            "YES" => {
                found.insert(script.to_ascii_lowercase());
            }
            "NO" | "UNKNOWN" => {}
            _ => bail!("`{way}` in `{row}`"),
        }
    }
    Ok(found)
}

/// The tags without a script whose likely script is one of these, and those with a region only where the language alone has another one: `az-ir`.
fn backward_languages(text: &str, scripts: &BTreeSet<String>) -> Result<Vec<String>> {
    let mut likely: BTreeMap<String, String> = BTreeMap::new();
    for line in text.lines().filter(|line| line.contains("<likelySubtag ")) {
        let value = |name: &str| {
            let (_, rest) = line.split_once(&format!("{name}=\"")).with_context(|| line.to_string())?;
            Ok::<_, anyhow::Error>(
                rest.split('"').next().unwrap_or("").replace('_', "-").to_ascii_lowercase(),
            )
        };
        let (from, to) = (value("from")?, value("to")?);
        let script = to.split('-').find(|part| part.len() == 4).with_context(|| line.to_string())?;
        if !from.starts_with("und") && !from.split('-').any(|part| part.len() == 4) {
            likely.insert(from.clone(), script.to_string());
        }
    }
    let is_backward = |tag: &str| likely.get(tag).is_some_and(|script| scripts.contains(script));
    Ok(likely
        .keys()
        .filter(|tag| is_backward(tag) && !above(tag).is_some_and(is_backward))
        .cloned()
        .collect())
}

/// An entry for each language that has letters of its own. One whose letters are those of the language without its script or its region has none.
fn alphabets(release: &Path) -> Result<String> {
    let directory = release.join("data/common/main");
    let mut all: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for entry in std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        let Some(name) =
            path.file_name().and_then(|name| name.to_str()).and_then(|name| name.strip_suffix(".xml"))
        else {
            continue;
        };
        let text = std::fs::read_to_string(&path).with_context(|| path.display().to_string())?;
        if let Some(letters) = letters_of(&text).with_context(|| name.to_string())? {
            all.insert(name.replace('_', "-").to_ascii_lowercase(), letters);
        }
    }
    ensure!(all.contains_key("en") && all.contains_key("ru"), "no letters for English or Russian");
    let own: Vec<(&String, &Vec<String>)> = all
        .iter()
        .filter(|(name, letters)| above(name).and_then(|above| all.get(above)) != Some(*letters))
        .collect();
    let mut out =
        "/-- A language by its tag in small letters, and its letters with a space between each two. -/\n\
                   def alphabets : List (String × String) := ["
            .to_string();
    for (i, (name, letters)) in own.iter().enumerate() {
        out.push_str(if i > 0 { ",\n  " } else { "\n  " });
        let letters = letters.join(" ");
        ensure!(!letters.contains(['"', '\\']), "{name}: what a string can't have as it is");
        out.push_str(&format!("(\"{name}\", \"{letters}\")"));
    }
    out.push(']');
    Ok(out)
}

/// A tag without its last part.
fn above(name: &str) -> Option<&str> {
    name.rsplit_once('-').map(|(above, _)| above)
}

/// The letters of a file, if it has some: one character each, or several in braces. What an index has beside letters, such as signs that only stand on one, is
/// not taken.
fn letters_of(text: &str) -> Result<Option<Vec<String>>> {
    let Some((_, rest)) = text.split_once("<exemplarCharacters type=\"index\">") else { return Ok(None) };
    let (set, _) = rest.split_once("</exemplarCharacters>").context("no end")?;
    let set = set.trim().strip_prefix('[').and_then(|set| set.strip_suffix(']')).context("no set")?;
    let mut letters = Vec::new();
    let mut characters = set.chars().filter(|c| !c.is_whitespace());
    while let Some(c) = characters.next() {
        match c {
            '{' => {
                let several: String = characters.by_ref().take_while(|c| *c != '}').collect();
                letters.push(several);
            }
            // A character by its number, which is four digits, is one that could not be seen.
            '\\' => {
                let number: String = characters.by_ref().take(5).collect();
                let digits = number.strip_prefix('u').context("`\\` without `u`")?;
                let c = u32::from_str_radix(digits, 16).ok().and_then(char::from_u32);
                letters.push(c.with_context(|| format!("`\\{number}`"))?.to_string());
            }
            '-' | '[' | '}' | '^' | '&' => bail!("`{c}` in a set of letters"),
            _ => letters.push(c.to_string()),
        }
    }
    ensure!(letters.iter().all(|one| !one.is_empty()), "an empty letter");
    // Unicode calls a sign that stands on a letter alphabetic, too, so the set of letters that have one is asked for by their names' kind: no mark is a letter.
    letters.retain(|one| one.chars().next().is_some_and(is_letter));
    Ok((!letters.is_empty()).then_some(letters))
}

/// Whether a character can stand alone as a letter: the signs of the scripts of India that only stand on another one can't, and they are in the first four places
/// and from the 60th to the 79th of the 128 that each of these scripts has.
fn is_letter(c: char) -> bool {
    let is_sign =
        (0x0900..0x0E00).contains(&u32::from(c)) && matches!(u32::from(c) % 128, 0..=3 | 60 | 62..=79);
    c.is_alphabetic() && !is_sign
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Letters stand alone or in braces, a file without them has none, and what is no plain set is refused.
    #[test]
    fn letters_are_read_in_their_order() {
        let of =
            |set: &str| letters_of(&format!("<exemplarCharacters type=\"index\">{set}</exemplarCharacters>"));
        let letters = |all: &[&str]| Some(all.iter().map(ToString::to_string).collect::<Vec<_>>());
        assert_eq!(of("[A B {CH} D]").unwrap(), letters(&["A", "B", "CH", "D"]));
        assert_eq!(of("[Ж {Ь Ъ}]").unwrap(), letters(&["Ж", "ЬЪ"]));
        assert_eq!(of("[]").unwrap(), None);
        // A joiner and an anusvara are no letters, and avagraha (U+093D) is one.
        assert_eq!(of("[\\u200D ं अ ऽ ्]").unwrap(), letters(&["अ", "ऽ"]));
        assert_eq!(letters_of("<ldml/>").unwrap(), None);
        assert!(of("[A-Z]").is_err() && of("A B").is_err());
    }

    /// A language is read from right to left by its likely script, one with a region only where that changes it, and one with a script has that.
    #[test]
    fn languages_have_a_likely_script() {
        let scripts =
            backward_scripts("# Head\nLatn; 2; 004C; IT; 1; R; NO; NO\nArab; 8; 0628; SA; 1; R; YES; NO\n")
                .unwrap();
        let row = |from: &str, to: &str| format!("<likelySubtag from=\"{from}\" to=\"{to}\"/>\n");
        let rows = row("ar", "ar_Arab_EG")
            + &row("az", "az_Latn_AZ")
            + &row("az_IR", "az_Arab_IR")
            + &row("ar_IQ", "ar_Arab_IQ");
        let rows = rows + &row("az_Arab", "az_Arab_IR") + &row("und_IQ", "ar_Arab_IQ");
        assert_eq!(backward_languages(&rows, &scripts).unwrap(), ["ar", "az-ir"]);
        assert!(
            backward_scripts("Latn; 2; 004C\n").is_err()
                && backward_scripts("Latn; 2; 004C; IT; 1; R; MAYBE\n").is_err()
        );
    }

    /// A language is above those with a script or a region.
    #[test]
    fn a_tag_has_one_above() {
        assert_eq!((above("sr-latn-me"), above("sr")), (Some("sr-latn"), None));
    }
}
