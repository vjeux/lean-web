//! The cases of `tests/profiles/` that are about images (spec 004 FR20, FR26): small files of which the text, a browser or somebody who publishes files says something else than the others, each with a
//! row in `docs/disagreements.md`. Our program is held to what the text says and to what each browser does, and what others say stands beside that.
//!
//! The input is `<format> <bytes>`. What somebody gives is the picture, each pixel as red, green, blue and alpha, or `nothing`; then
//! `an element of 3 by 1`, where an element has another size than the picture; and behind that each frame of an animation with its time, `100 ms 4949496c`, and where there are more than one of these,
//! and they aren't played once, `played 3 times` or `played without end`.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, GIVEN, Given, Over, Verdict, excerpt};
use serde_json::{Value, json};

use crate::answers::{Ours, Pixels, Profile};
use crate::folders::{self, stem};
use crate::picture::Picture;

/// The folder of all such files, from that of the tests of this sub-project.
const FOLDER: &str = "../../../tests/profiles";

/// How the names of these cases begin.
pub const START: &str = "rows/";

const NOTHING: &str = "nothing";

/// Who gives an answer in such a file, and by whose rules our program is asked for it. Of the others nobody here knows all of what they do.
const PROFILES: [(&str, Option<Profile>); 7] = [
    ("standard", Some(Profile::Text)),
    ("chromium", Some(Profile::Chromium)),
    ("firefox", Some(Profile::Firefox)),
    ("webkit", Some(Profile::Webkit)),
    ("bmpsuite", None),
    ("pngsuite", None),
    ("wuffs", None),
];

/// The cases in a folder of `tests/profiles/`, each once for every profile that our program has. `own` is the folder of our tests.
pub fn cases(own: &Path, folder: &str) -> Result<Vec<Case>> {
    let mut found = Vec::new();
    for path in folders::of(&own.join(FOLDER).join(folder), &[GIVEN])? {
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        found.extend(of(&stem(&path), &text).with_context(|| format!("in {}", path.display()))?);
    }
    Ok(found)
}

fn of(name: &str, text: &str) -> Result<Vec<Case>> {
    let given = Given::read(text)?;
    let (format, data) = given.input.split_once(' ').context("no `<format> <bytes>`")?;
    let mut found = Vec::new();
    for (who, lines) in &given.gives {
        let known = PROFILES.iter().find(|(name, _)| name == who);
        let (_, profile) = known.with_context(|| format!("nobody knows `{who}`"))?;
        found.extend(profile.map(|profile| Case {
            id: format!("{START}{name}/{who}"),
            request: json!({ "format": format, "data": data, "profile": profile }),
            expected: json!(lines),
        }));
    }
    ensure!(!found.is_empty(), "nobody is asked");
    Ok(found)
}

/// What our program gives for such a file, held to what stands in it.
pub fn converse(case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
    let to = Pixels::of(case);
    let mut request = case.request.clone();
    request["to"] = json!(to.0);
    let answer = program.ask(&request)?;
    Ok(judge(case, &answer, &std::fs::read(&to.0).unwrap_or_default()))
}

fn judge(case: &Case, answer: &Value, bytes: &[u8]) -> Verdict {
    let ours = match Ours::of(answer, bytes) {
        Ok(ours) => lines(&ours),
        Err(why) => return Verdict::fail(format!("no answer: {why:#}")),
    };
    match case.expected == json!(ours) {
        true => Verdict::pass(),
        false => Verdict::fail(format!("it gives {}", excerpt(&ours.join(", ")))),
    }
}

fn lines(ours: &Ours) -> Vec<String> {
    let still = ours.pictures.first().map_or(NOTHING.to_string(), digits);
    let [width, height] = ours.element;
    let is_own = ours.pictures.first().is_none_or(|own| [own.width, own.height] == ours.element);
    let element = (!is_own).then(|| format!("an element of {width} by {height}"));
    let frames = ours
        .shown
        .iter()
        .map(|(time, picture)| format!("{time} ms {}", picture.as_ref().map_or(NOTHING.to_string(), digits)));
    let plays = match ours.plays {
        _ if ours.shown.len() < 2 => None,
        0 => Some("played without end".to_string()),
        1 => None,
        plays => Some(format!("played {plays} times")),
    };
    std::iter::once(still).chain(element).chain(frames).chain(plays).collect()
}

fn digits(picture: &Picture) -> String {
    // A sample has 16 bits here, and of 8 that are read both halves are the same.
    picture.narrow().samples.iter().map(|sample| format!("{:02x}", sample / 257)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "# About it.\n\npng 8950\n\nstandard, webkit:\n01020380\n100 ms 01020380\n50 ms nothing\nplayed 3 times\nchromium:\nnothing\npngsuite:\nffffffff\n";

    /// spec 004 FR20, FR26: each profile of our program is a case of its own, and has to give every line; what others say is no case.
    #[test]
    fn rows_are_held_to_each_profile() {
        let cases = of("a", TEXT).unwrap();
        let names: Vec<&str> = cases.iter().map(|case| case.id.as_str()).collect();
        assert_eq!(names, ["rows/a/chromium", "rows/a/standard", "rows/a/webkit"]);
        assert_eq!(cases[1].request, json!({ "format": "png", "data": "8950", "profile": "text" }));
        let film = json!({ "ended": "done", "width": 1, "height": 1, "plays": 3, "frames": [{ "milliseconds": 100 }, { "milliseconds": 50, "fails": true }] });
        let pixels = [1, 2, 3, 128, 1, 2, 3, 128];
        assert_eq!(judge(&cases[1], &film, &pixels), Verdict::pass());
        let refused = json!({ "ended": "refused" });
        assert_eq!(judge(&cases[0], &refused, &[]), Verdict::pass());
        assert_eq!(judge(&cases[1], &refused, &[]), Verdict::fail("it gives nothing"));
        let other = judge(&cases[1], &film, &[1, 2, 3, 128, 1, 2, 4, 128]);
        assert_eq!(other, Verdict::fail("it gives 01020380, 100 ms 01020480, 50 ms nothing, played 3 times"));
        assert!(judge(&cases[1], &film, &pixels[..4]).why.starts_with("no answer"));
        let wide = json!({ "ended": "done", "width": 2, "height": 1, "element": [1, 1] });
        let other = judge(&cases[1], &wide, &pixels);
        assert_eq!(other, Verdict::fail("it gives 0102038001020380, an element of 1 by 1"));
        assert!(of("a", &TEXT.replace("chromium", "somebody")).is_err());
        assert!(of("a", &TEXT.replace("png 8950", "8950")).is_err());
    }
}
