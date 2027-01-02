//! `codecs/vp8` and `codecs/vp9`: streams by the MD5 of each of their frames (spec 068 FR7, FR8, FR19). They are the test vectors of the WebM project, for VP8 so far, and
//! the cases of `tests/profiles/`, streams on which an implementation and a text could be of two minds.
//!
//! A test vector is an IVF file and a list beside it, with a line for each frame that is shown: the sum of its samples, plane after plane.

use std::borrow::Cow;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Suite, Verdict};
use serde_json::{Value as Json, json};

use crate::ivf::{self, hexadecimal};

pub struct Frames {
    /// The codec, as its suite and the runner call it.
    name: &'static str,
    /// How an IVF file calls it.
    fourcc: &'static str,
    /// The input with its test vectors.
    vectors: Option<&'static str>,
    /// The cases of the whole project about its text, from the directory of this sub-project's tests.
    profiles: &'static str,
}

pub const VP8: Frames = Frames {
    name: "vp8",
    fourcc: "VP80",
    vectors: Some("vp8-test-vectors"),
    profiles: "../../../tests/profiles/rfc6386",
};

/// Its test vectors come when it is measured (spec 006 DEC-15).
pub const VP9: Frames =
    Frames { name: "vp9", fourcc: "VP90", vectors: None, profiles: "../../../tests/profiles/vp9-bitstream" };

/// The profiles that do as the text: itself, and FFmpeg and libvpx where a case doesn't say that they are not there yet.
const AS_THE_TEXT: [&str; 3] = ["standard", "ffmpeg", "libvpx"];

impl Suite for Frames {
    fn name(&self) -> &str {
        self.name
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = Vec::new();
        let vectors = self.vectors.map(|own| files(inputs.directory(own)?, "ivf")).transpose()?;
        for (name, path) in vectors.into_iter().flatten() {
            let list = format!("{path}.md5");
            let list = std::fs::read_to_string(&list).with_context(|| format!("reading {list}"))?;
            all.push(Case {
                id: format!("webm/{name}"),
                request: json!({ "codec": self.name, "file": path }),
                expected: json!({ "each": sums(&list).with_context(|| name.clone())? }),
            });
        }
        for (name, path) in files(&inputs.own().join(self.profiles), GIVEN)? {
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
            all.extend(self.of_given(&name, &given).with_context(|| name)?);
        }
        Ok(all)
    }

    /// The stream itself, in the pieces in which its container has it.
    fn ready<'a>(&self, case: &'a Case) -> Result<Cow<'a, Case>> {
        let Some(path) = case.request["file"].as_str() else { return Ok(Cow::Borrowed(case)) };
        let data = std::fs::read(path).with_context(|| format!("reading {path}"))?;
        ensure!(ivf::codec(&data)? == self.fourcc, "{path} has another codec");
        let pieces: Vec<String> = ivf::pieces(&data)?.into_iter().map(hexadecimal).collect();
        let request = json!({ "codec": self.name, "pieces": pieces });
        Ok(Cow::Owned(Case { id: case.id.clone(), request, expected: case.expected.clone() }))
    }

    fn judge(&self, case: &Case, answer: &Json) -> Verdict {
        let (Some(ended), Some(each)) = (answer["ended"].as_str(), answer["each"].as_array()) else {
            return Verdict::fail("no answer");
        };
        // A profile that is not there yet does something else, or it would not be missing.
        let is_not_yet = case.expected["notYet"] == true;
        let own = &case.expected["each"];
        let wrong = match own.as_array() {
            Some(own) if ended == "done" && own == each => None,
            Some(_) if ended != "done" => Some(format!("ends with {ended}")),
            Some(own) => {
                let at = own.iter().zip(each).position(|(a, b)| a != b).unwrap_or(own.len().min(each.len()));
                Some(format!("another frame {} of {}", at + 1, own.len()))
            }
            None if each.is_empty() && ended != "done" => None,
            None => Some("a frame where there is none".to_string()),
        };
        match (wrong, is_not_yet) {
            (None, false) | (Some(_), true) => Verdict::pass(),
            (None, true) => Verdict::fail("does what is said not to be there yet"),
            (Some(why), false) => Verdict::fail(why),
        }
    }
}

/// The files of a directory with this ending, by their names without it.
pub fn files(directory: &Path, ending: &str) -> Result<Vec<(String, String)>> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        if path.extension().is_some_and(|own| own == ending) {
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
            all.push((name.to_string(), path.to_str().context("not UTF-8")?.to_string()));
        }
    }
    ensure!(!all.is_empty(), "{} has no file that ends in .{ending}", directory.display());
    all.sort();
    Ok(all)
}

/// The sums of a list: `<sum>  <name>-<width>x<height>-0001.i420`, with the number of the frame. One that is not shown has no line, and its number is left out.
fn sums(list: &str) -> Result<Vec<String>> {
    let mut all = Vec::new();
    let mut before = 0;
    for line in list.lines() {
        let (sum, name) = line.split_once("  ").with_context(|| format!("`{line}` is no line of sums"))?;
        let number = name.trim_end().strip_suffix(".i420").and_then(|name| name.rsplit_once('-'));
        let number: usize = number.context("no number of a frame")?.1.parse()?;
        ensure!(sum.len() == 32 && number > before, "`{line}` comes after frame {before}");
        before = number;
        all.push(sum.to_string());
    }
    ensure!(!all.is_empty(), "no frame");
    Ok(all)
}

impl Frames {
    /// Frames, `vp8 <hexadecimal digits> …`, and what each profile makes of them: `done` with the sum of each picture, or `nothing`.
    fn of_given(&self, name: &str, given: &Given) -> Result<Vec<Case>> {
        let (codec, frames) = given.input.split_once(' ').context("no frame")?;
        ensure!(codec == self.name, "a frame of {codec}, and not of {}", self.name);
        let frames: Vec<&str> = frames.split(' ').collect();
        let mut all = Vec::new();
        for (profile, gives) in &given.gives {
            let is_not_yet = given.not_yet.contains(profile);
            ensure!(
                is_not_yet || AS_THE_TEXT.contains(&&**profile),
                "there is no profile `{profile}`, and it does not say so"
            );
            let each = match &gives[..] {
                [line] if line == "nothing" => Json::Null,
                [line] => {
                    let sums = line.strip_prefix("done ").with_context(|| format!("`{line}` has no sum"))?;
                    json!(sums.split(' ').collect::<Vec<_>>())
                }
                _ => bail!("{profile} gives more than a line"),
            };
            all.push(Case {
                id: format!("profiles/{name}/{profile}"),
                request: json!({ "codec": self.name, "pieces": frames }),
                expected: json!({ "each": each, "notYet": is_not_yet }),
            });
        }
        Ok(all)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SUM: &str = "83c78b5db579710f61f9354d5c51e8c8";

    /// spec 068 FR19: a list has the sum of each frame in their order, but of those that are not shown.
    #[test]
    fn lists_have_the_sums_of_frames() {
        let list = format!("{SUM}  a-1-176x144-0001.i420\n{SUM}  a-1-176x144-0002.i420\n");
        assert_eq!(sums(&list).unwrap(), [SUM, SUM]);
        assert_eq!(sums(&list.replace("0002", "0004")).unwrap(), [SUM, SUM]);
        for wrong in
            [list.replace("0002", "0001"), list.replace(".i420", ""), list.replace("  ", " "), String::new()]
        {
            assert!(sums(&wrong).is_err(), "{wrong}");
        }
    }

    /// spec 068 FR19, spec 004 FR20: a case has what each profile gives. One that is not there yet has to do something else.
    #[test]
    fn frames_are_judged_by_their_sums() {
        let text =
            format!("# not yet: libvpx\n# Why.\n\nvp8 00\n\nstandard:\ndone {SUM}\nlibvpx:\nnothing\n");
        let all = VP8.of_given("a", &Given::read(&text).unwrap()).unwrap();
        let ids: Vec<&str> = all.iter().map(|own| &*own.id).collect();
        assert_eq!(ids, ["profiles/a/libvpx", "profiles/a/standard"]);
        let passes = |case: usize, ended: &str, each: &[&str]| {
            VP8.judge(&all[case], &json!({ "ended": ended, "each": each })) == Verdict::pass()
        };
        assert!(passes(1, "done", &[SUM]) && !passes(1, "done", &[]) && !passes(1, "error", &[SUM]));
        assert!(passes(0, "done", &[SUM]) && !passes(0, "error", &[]));
        let other = text.replace("# not yet: libvpx\n", "").replace("libvpx", "webkit");
        assert!(VP8.of_given("a", &Given::read(&other).unwrap()).is_err());
        assert!(VP9.of_given("a", &Given::read(&text).unwrap()).is_err());
    }
}
