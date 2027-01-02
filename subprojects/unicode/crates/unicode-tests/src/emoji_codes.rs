//! `unicode/emoji-codes`: which flags are valid, of all pairs of two letters and of every part of a country that CLDR knows, by the files of its `validity` (UTS #51, annexes B and C), and what style a code of a script asks for (§4.3; spec 061 FR10, FR17).

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::Points;

pub struct EmojiCodes;

/// How many texts one question has.
const TOGETHER: usize = 1000;

/// The codes of a file of `validity` with one of some states, each `caqc` or `ca1~9`, which stands for nine.
fn codes(release: &Path, name: &str, states: &[&str]) -> Result<Vec<String>> {
    let path = release.join("data/common/validity").join(name);
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    // Without comments, of which one in each list says how many codes it has.
    let outside = |piece: &str| piece.split_once("-->").map_or("", |(_, behind)| behind).to_string();
    let (front, rest) = text.split_once("<!--").unwrap_or((&text, ""));
    let text = front.to_string() + &rest.split("<!--").map(outside).collect::<String>();
    let mut found = Vec::new();
    for part in text.split("<id ").skip(1) {
        let (head, rest) = part.split_once('>').context("an element without an end")?;
        let is_asked = states.iter().any(|state| {
            head.contains(&format!("idStatus='{state}'")) || head.contains(&format!("idStatus=\"{state}\""))
        });
        let inside = rest.split_once("</id>").context("an element without its end")?.0;
        for code in inside.split_whitespace().filter(|_| is_asked) {
            match code.split_once('~') {
                None => found.push(code.to_string()),
                Some((first, last)) => {
                    let (front, from) = first.split_at(first.len() - 1);
                    let (from, to) = (from.as_bytes()[0], last.as_bytes()[0]);
                    ensure!(last.len() == 1 && from <= to, "{code} is no range");
                    found.extend((from..=to).map(|end| format!("{front}{}", char::from(end))));
                }
            }
        }
    }
    ensure!(!found.is_empty(), "{} has none", path.display());
    Ok(found)
}

fn letters(code: &str) -> Points {
    code.chars().map(u32::from).collect()
}

/// A flag of two letters, and one by tags with an end.
fn flag(code: &str) -> Points {
    code.to_uppercase().chars().map(|c| u32::from(c) - 0x41 + 0x1_F1E6).collect()
}

fn tagged(base: u32, code: &str) -> Points {
    let tags = code.chars().map(|c| u32::from(c) + 0xE_0000);
    [base].into_iter().chain(tags).chain([0xE_007F]).collect()
}

impl Suite for EmojiCodes {
    fn name(&self) -> &str {
        "emoji-codes"
    }

    /// A case is some texts with the codes that are valid. Annex B takes all regions of CLDR that are regular or deprecated, and of its groups UN and EU; annex C every part of a country that isn't unknown or reserved.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let (Some((version, _)), Some((_, release))) =
            (inputs.versions("unicode")?.last().cloned(), inputs.versions("cldr")?.last().cloned())
        else {
            return Ok(Vec::new());
        };
        let mut cases = Vec::new();
        let mut ask = |name: &str, known: &[Points], rows: &[(Points, Value)]| {
            for (i, some) in rows.chunks(TOGETHER).enumerate() {
                let texts: Vec<&Points> = some.iter().map(|(text, _)| text).collect();
                cases.push(Case {
                    id: format!("{name}/{i:03}"),
                    request: json!({ "version": version, "ask": "emojiCodes", "codes": known, "texts": texts }),
                    expected: some.iter().map(|(_, says)| says.clone()).collect(),
                });
            }
        };
        let of_two = |code: &String| code.len() == 2 && code.chars().all(|c| c.is_ascii_uppercase());
        let mut regions: Vec<String> = codes(release, "region.xml", &["regular", "deprecated"])?;
        regions.extend(["UN".to_string(), "EU".to_string()]);
        regions.retain(of_two);
        let pairs = (b'A'..=b'Z')
            .flat_map(|a| (b'A'..=b'Z').map(move |b| String::from_utf8_lossy(&[a, b]).into_owned()));
        let flags: Vec<(Points, Value)> = pairs
            .map(|pair| {
                (flag(&pair), json!({ "isValidFlag": regions.contains(&pair), "isValidTagged": false }))
            })
            .collect();
        ask("flags", &regions.iter().map(|code| letters(code)).collect::<Vec<Points>>(), &flags);
        let parts = codes(release, "subdivision.xml", &["regular", "deprecated"])?;
        let known: Vec<Points> = parts.iter().map(|code| letters(code)).collect();
        let tags: Vec<(Points, Value)> = parts
            .iter()
            .flat_map(|code| {
                let of = |text: Points, is_valid: bool| {
                    (text, json!({ "isValidFlag": false, "isValidTagged": is_valid }))
                };
                let (black, hand) = (0x1_F3F4, 0x1_F44B);
                let hyphen = format!("{}-{}", &code[..2], &code[2..]);
                [
                    of(tagged(black, code), true),
                    of(tagged(hand, code), false),
                    of(tagged(black, &hyphen), false),
                    of(tagged(black, &code.to_uppercase()), code.to_uppercase() == *code),
                ]
            })
            .collect();
        for (i, some) in tags.chunks(TOGETHER).enumerate() {
            // Only the codes that these texts could have: all 6,000 with each question would be much to read.
            let near: Vec<Points> = known.chunks(TOGETHER / 4).nth(i).unwrap_or_default().to_vec();
            ask(&format!("tags/{i:02}"), &near, some);
        }
        let scripts = codes(release, "script.xml", &["regular", "special", "reserved", "unknown"])?;
        ensure!(scripts.iter().any(|code| code == "Zsye"), "no script Zsye");
        let styled: Vec<(Points, Value)> = scripts
            .iter()
            .map(|code| {
                let style = match code.as_str() {
                    "Zsye" => json!("emoji"),
                    "Zsym" => json!("text"),
                    _ => Value::Null,
                };
                (letters(code), json!({ "style": style }))
            })
            .collect();
        ask("scripts", &[], &styled);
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
            Some(format!(
                "{} has {} {} and not {}",
                case.request["texts"][i],
                other.0,
                own[other.0.as_str()],
                other.1
            ))
        });
        wrong.map_or_else(Verdict::pass, Verdict::fail)
    }
}

#[cfg(test)]
mod tests {
    use conformance::Status;

    use super::*;

    /// spec 061 FR10, FR17: the texts are those of UTS #51, annexes B and C: the flag of France, and that of Scotland by tags.
    #[test]
    fn flags_are_written_by_letters_and_by_tags() {
        assert_eq!(flag("FR"), [0x1_F1EB, 0x1_F1F7]);
        assert_eq!(
            tagged(0x1_F3F4, "gbsct"),
            [0x1_F3F4, 0xE_0067, 0xE_0062, 0xE_0073, 0xE_0063, 0xE_0074, 0xE_007F]
        );
    }

    /// spec 061 FR10, FR17: a list has as many codes as its comment says, ranges among them, and a comment is none; the codes of another state are not asked for.
    #[test]
    fn lists_have_as_many_codes_as_they_say() -> Result<()> {
        let directory = std::env::temp_dir().join(format!("emoji-codes-{}", std::process::id()));
        let inside = directory.join("data/common/validity");
        std::fs::create_dir_all(&inside)?;
        let text = "<!-- a b --><a><id type='x' idStatus='regular'>\t<!-- 4 items -->\n\tad02~4 aeaj\n</id><id type='x' idStatus='unknown'><!-- 1 item -->zzzz</id></a>";
        std::fs::write(inside.join("x.xml"), text)?;
        let read = codes(&directory, "x.xml", &["regular", "deprecated"]);
        std::fs::remove_dir_all(&directory)?;
        assert_eq!(read?, ["ad02", "ad03", "ad04", "aeaj"]);
        Ok(())
    }

    /// spec 061 FR10, FR17: another word about a flag is refused, and an answer for too few texts.
    #[test]
    fn other_codes_are_refused() {
        let case = Case {
            id: "flags/000".to_string(),
            request: json!({ "texts": [flag("FR")] }),
            expected: json!([{ "isValidFlag": true, "isValidTagged": false }]),
        };
        let answer = |is_valid: bool| json!({ "texts": [{ "isValidFlag": is_valid, "isValidTagged": false, "style": null }] });
        assert_eq!(EmojiCodes.judge(&case, &answer(true)).status, Status::Pass);
        for wrong in [answer(false), json!({ "texts": [] })] {
            assert_eq!(EmojiCodes.judge(&case, &wrong).status, Status::Fail, "{wrong}");
        }
    }
}
