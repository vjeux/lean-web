//! `unicode/emoji`: which texts are emoji by the grammar of UTS #51 §1.4, of which form, and with which of their selectors, against the status that `emoji-test.txt` gives to each of its emoji, and against a second reading of the grammar for texts that are
//! made of them by cutting, joining and changing (spec 061 FR10, FR17).

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Files, Points, range};

pub struct Emoji;

const FILE: &str = "emoji-test.txt";

/// How many texts one question has.
const TOGETHER: usize = 500;

/// What `emoji-data.txt` has of each of its code points.
struct Properties(BTreeMap<u32, BTreeSet<String>>);

impl Properties {
    fn read(files: &Files) -> Result<Properties> {
        let mut all: BTreeMap<u32, BTreeSet<String>> = BTreeMap::new();
        for fields in files.lines("emoji-data.txt")? {
            let (first, last) = range(&fields[0])?;
            let name = fields.get(1).with_context(|| format!("{} has no property", fields[0]))?;
            for c in first..=last {
                all.entry(c).or_default().insert(name.clone());
            }
        }
        Ok(Properties(all))
    }

    fn has(&self, c: u32, name: &str) -> bool {
        self.0.get(&c).is_some_and(|names| names.contains(name))
    }

    /// What a text can begin with by each rule of §1.4, as the lengths of what it may take, each with the name of its form. All ways are followed and not only the longest one, as the Lean function does it.
    fn elements(&self, text: &[u32]) -> Vec<(usize, &'static str)> {
        let Some(&c) = text.first() else { return Vec::new() };
        let second = text.get(1).copied();
        let is_regional = |c: u32| (0x1_F1E6..=0x1_F1FF).contains(&c);
        let is_digit = c == 0x23 || c == 0x2A || (0x30..=0x39).contains(&c);
        let mut found = Vec::new();
        if self.has(c, "Emoji") {
            found.push((1, "character"));
            found.extend((second == Some(0xFE0F)).then_some((2, "presentation")));
        }
        let is_modified =
            second.is_some_and(|d| self.has(c, "Emoji_Modifier_Base") && self.has(d, "Emoji_Modifier"));
        found.extend(is_modified.then_some((2, "modifier")));
        // `tag_base tag_spec tag_end`, whose base is one of the three above.
        for (base, _) in found.clone() {
            let tags = text[base..].iter().take_while(|c| (0xE_0020..=0xE_007E).contains(*c)).count();
            found.extend(
                (tags > 0 && text.get(base + tags) == Some(&0xE_007F)).then_some((base + tags + 1, "tag")),
            );
        }
        found.extend((is_digit && text[1..].starts_with(&[0xFE0F, 0x20E3])).then_some((3, "keycap")));
        found.extend((is_regional(c) && second.is_some_and(is_regional)).then_some((2, "flag")));
        found
    }

    /// The form of a whole text, if it is an emoji.
    fn form(&self, text: &[u32]) -> Option<&'static str> {
        let whole = self.elements(text).into_iter().find(|(length, _)| *length == text.len());
        if let Some((_, form)) = whole {
            return Some(form);
        }
        self.is_joined(text).then_some("zwj")
    }

    /// Elements with U+200D between them, two at least.
    fn is_joined(&self, text: &[u32]) -> bool {
        self.elements(text).into_iter().any(|(length, _)| {
            text.get(length) == Some(&0x200D) && {
                let rest = &text[length + 1..];
                self.elements(rest).iter().any(|(all, _)| *all == rest.len()) || self.is_joined(rest)
            }
        })
    }
}

/// The valid sequences of a character with a selector, by `emoji-variation-sequences.txt`, each with the style that it asks for.
struct Styles(BTreeMap<Points, String>);

impl Styles {
    /// Whether an emoji is shown as one by default, and where emoji or text is asked for (§4.2): a valid selector decides; where there is none a character that has both styles has the one that is asked for; and any sequence is an emoji.
    fn shown(&self, properties: &Properties, text: &[u32], form: Option<&str>) -> [bool; 3] {
        if let Some(says) = self.0.get(text) {
            return [says == "emoji style"; 3];
        }
        match form {
            None => [false; 3],
            // A selector that makes no valid sequence says nothing.
            Some("character" | "presentation") => {
                let is_by_default = properties.has(text[0], "Emoji_Presentation");
                [is_by_default, true, is_by_default && !self.0.contains_key(&vec![text[0], 0xFE0E])]
            }
            Some(_) => [true; 3],
        }
    }
}

/// What the runner is to say of a text: its form, whether it is an emoji with the one or the other selector, and how it is shown.
fn expected(properties: &Properties, styles: &Styles, text: &[u32]) -> Value {
    let form = properties.form(text);
    let is_with = |selector: u32| text.len() == 2 && text[1] == selector && properties.has(text[0], "Emoji");
    json!({ "form": form, "selected": [is_with(0xFE0E), is_with(0xFE0F)], "shown": styles.shown(properties, text, form) })
}

/// What the lines of the file say: each emoji with its status.
fn statuses(files: &Files) -> Result<BTreeMap<Points, String>> {
    files.strings(FILE, |fields| fields[1].clone())
}

/// Texts that are near to some emoji: each without one of its characters, with one of them twice, with a letter, a joiner or a selector at each place, and each two that follow on one another, with a joiner and without.
fn neighbors(emoji: &[Points]) -> BTreeSet<Points> {
    let mut found = BTreeSet::new();
    for (i, text) in emoji.iter().enumerate() {
        for place in 0..text.len() {
            let mut shorter = text.clone();
            let c = shorter.remove(place);
            found.insert(shorter);
            for more in [c, 0x61, 0x200D, 0xFE0F, 0xFE0E] {
                let mut longer = text.clone();
                longer.insert(place, more);
                found.insert(longer);
            }
        }
        if let Some(next) = emoji.get(i + 1) {
            found.insert([&text[..], next].concat());
            found.insert([&text[..], &[0x200D], next].concat());
        }
    }
    found
}

impl Suite for Emoji {
    fn name(&self) -> &str {
        "emoji"
    }

    /// A case is some texts: those of the file, which says how each of them is qualified, or texts near to them, of which the grammar says whether they are emoji at all.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let data: BTreeMap<&str, _> = inputs.versions("unicode")?.into_iter().collect();
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode-tests")? {
            let known = data.get(version).with_context(|| format!("no data of version {version}"))?;
            let properties = Properties::read(&Files { directory: known })?;
            let of_styles = Files { directory: known };
            let styles =
                Styles(of_styles.strings("emoji-variation-sequences.txt", |fields| fields[1].clone())?);
            let all: Vec<(Points, String)> = statuses(&Files { directory })?.into_iter().collect();
            let mut ask = |name: &str, rows: &[(Points, Value)]| {
                for (i, some) in rows.chunks(TOGETHER).enumerate() {
                    let texts: Vec<&Points> = some.iter().map(|(text, _)| text).collect();
                    cases.push(Case {
                        id: format!("{name}/{version}/{i:03}"),
                        request: json!({ "version": version, "ask": "emojiForms", "texts": texts }),
                        expected: some.iter().map(|(_, says)| says.clone()).collect(),
                    });
                }
            };
            let listed: Vec<(Points, Value)> =
                all.iter().map(|(text, status)| (text.clone(), json!({ "status": status }))).collect();
            ask("listed", &listed);
            // Every code point that the files have something to say of, alone and with each selector.
            let singles = properties.0.keys().flat_map(|c| [vec![*c], vec![*c, 0xFE0E], vec![*c, 0xFE0F]]);
            let shown: Vec<(Points, Value)> = singles
                .map(|text| {
                    let says = expected(&properties, &styles, &text);
                    (text, says)
                })
                .collect();
            ask("shown", &shown);
            let texts: Vec<Points> = all.into_iter().map(|(text, _)| text).collect();
            let near: Vec<(Points, Value)> = neighbors(&texts)
                .into_iter()
                .map(|text| {
                    let says = expected(&properties, &styles, &text);
                    (text, says)
                })
                .collect();
            ensure!(
                near.iter().any(|(_, says)| says["form"].is_null()),
                "every text near to an emoji is one"
            );
            ask("near", &near);
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let lines = case.expected.as_array().map_or(&[][..], Vec::as_slice);
        let given = answer["texts"].as_array().map_or(&[][..], Vec::as_slice);
        if given.len() != lines.len() {
            return Verdict::fail(format!("no answer for each text: {}", excerpt(&answer.to_string())));
        }
        let wrong = lines.iter().zip(given).enumerate().find_map(|(i, (right, own))| {
            let other = right.as_object()?.iter().find(|(name, says)| own[name.as_str()] != **says)?;
            let text = &case.request["texts"][i];
            Some(format!("{text} has the {} {} and not {}", other.0, own[other.0.as_str()], other.1))
        });
        wrong.map_or_else(Verdict::pass, Verdict::fail)
    }
}

#[cfg(test)]
mod tests {
    use conformance::Status;

    use super::*;

    fn some() -> Properties {
        let of = |names: &[&str]| names.iter().map(ToString::to_string).collect::<BTreeSet<String>>();
        Properties(BTreeMap::from([
            (0x23, of(&["Emoji", "Emoji_Component"])),
            (0x1_F468, of(&["Emoji", "Emoji_Presentation", "Emoji_Modifier_Base"])),
            (0x1_F3FD, of(&["Emoji", "Emoji_Presentation", "Emoji_Modifier", "Emoji_Component"])),
            (0x1_F3F4, of(&["Emoji", "Emoji_Presentation"])),
            (0x1_F1FA, of(&["Emoji", "Emoji_Presentation", "Emoji_Component"])),
        ]))
    }

    /// spec 061 FR10, FR17: the second reading of the grammar takes each form of UTS #51 §1.4 and refuses what is near to it.
    #[test]
    fn each_form_and_what_is_near_to_it() {
        let man = 0x1_F468;
        let (flag, tags) = (0x1_F3F4, [0xE_0067, 0xE_007F]);
        let taken: [(&[u32], &str); 8] = [
            (&[man], "character"),
            (&[man, 0xFE0F], "presentation"),
            (&[0x23, 0xFE0F, 0x20E3], "keycap"),
            (&[man, 0x1_F3FD], "modifier"),
            (&[0x1_F1FA, 0x1_F1FA], "flag"),
            (&[flag, tags[0], tags[1]], "tag"),
            (&[man, 0x200D, man], "zwj"),
            (&[man, 0x1_F3FD, 0x200D, 0x23, 0xFE0F, 0x200D, flag, tags[0], tags[1]], "zwj"),
        ];
        for (text, form) in taken {
            assert_eq!(some().form(text), Some(form), "{text:X?}");
        }
        let refused: [&[u32]; 9] = [
            &[],
            &[0x61],
            &[man, man],
            &[man, 0xFE0E],
            &[0x23, 0x20E3],
            &[flag, 0x1_F3FD],
            &[flag, tags[0]],
            &[man, 0x200D],
            &[0x1_F1FA, 0x1_F1FA, 0x1_F1FA],
        ];
        for text in refused {
            assert_eq!(some().form(text), None, "{text:X?}");
        }
    }

    /// spec 061 FR10, FR17: an answer with another status, another form, or fewer texts is refused, and it says which text.
    #[test]
    fn other_forms_of_emoji_are_refused() {
        let case = Case {
            id: "listed/1/000".to_string(),
            request: json!({ "texts": [[0x1_F468], [0x23, 0x20E3]] }),
            expected: json!([{ "status": "fully-qualified" }, { "status": "unqualified" }]),
        };
        let answer = |first: &str, second: &str| json!({ "texts": [{ "form": "character", "status": first }, { "form": null, "status": second }] });
        assert_eq!(Emoji.judge(&case, &answer("fully-qualified", "unqualified")).status, Status::Pass);
        for wrong in [
            answer("fully-qualified", "minimally-qualified"),
            answer("component", "unqualified"),
            json!({ "texts": [{ "form": "character", "status": "fully-qualified" }] }),
            json!({}),
        ] {
            assert_eq!(Emoji.judge(&case, &wrong).status, Status::Fail, "{wrong}");
        }
        let near = neighbors(&[vec![1, 2], vec![3]]);
        assert!(
            [
                vec![1],
                vec![2],
                vec![1, 1, 2],
                vec![0x61, 1, 2],
                vec![1, 0x200D, 2],
                vec![1, 2, 3],
                vec![1, 2, 0x200D, 3],
                vec![]
            ]
            .iter()
            .all(|text| near.contains(text))
        );
    }
}
