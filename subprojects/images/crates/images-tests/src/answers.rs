//! What others say of a file, and whether our program shows that. A file is one case however many have it, and everybody who says something of it is heard.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use conformance::{Asked, Case, Over, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};

use crate::picture::Picture;
use crate::{png, sums};

/// What somebody says of a file, and whose rules our program is asked for it by.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Said {
    pub who: String,
    pub profile: Profile,
    pub what: What,
}

/// Whose rules a file is read by.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Profile {
    /// Those of the texts.
    Text,
    Chromium,
    Firefox,
    Webkit,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum What {
    /// It shows one of these pictures, of which so many pixels may be off by so much.
    Picture { files: Vec<PathBuf>, most: u16, pixels: usize },
    /// It shows what this file of the same format shows.
    Like(PathBuf),
    /// It is broken: nothing of it can be shown, or our program says which rule of the text it breaks.
    Broken,
    /// A page with it looks empty: it shows nothing, or only pixels that are white or clear.
    Blank,
    /// The CRC-32 of its picture in the form of Wuffs, which draws it on opaque black. That program is none of our profiles: it repeats bits as Firefox does, knows the forms that Chromium does,
    /// and stops at broken runs in its own way. So one of them has to give its sum, whichever it is, and `profile` is the first one that is asked.
    Sum(String),
}

/// The files of a suite, each once by its bytes.
#[derive(Default)]
pub struct Files {
    /// By the SHA-256: the name of its case, where it is, and what is said of it.
    all: BTreeMap<String, (String, PathBuf, Vec<Said>)>,
}

impl Files {
    /// Hear what somebody says of a file. `name` is its case, unless another one had the same bytes before.
    pub fn say(&mut self, name: &str, path: &Path, said: Option<Said>) -> Result<()> {
        let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let hash: String = Sha256::digest(&bytes).iter().map(|byte| format!("{byte:02x}")).collect();
        let own =
            self.all.entry(hash).or_insert_with(|| (name.replace(' ', "_"), path.to_path_buf(), Vec::new()));
        own.2.extend(said.filter(|said| !own.2.contains(said)));
        Ok(())
    }

    /// The cases, and the names of files of which nobody says anything.
    pub fn cases(self, format: impl Fn(&Path) -> &'static str) -> (Vec<Case>, Vec<String>) {
        let (said, silent): (Vec<_>, Vec<_>) =
            self.all.into_values().partition(|(.., said)| !said.is_empty());
        let case = |(id, path, said): (String, PathBuf, Vec<Said>)| Case {
            id,
            request: json!({ "format": format(&path), "file": path }),
            expected: json!(said),
        };
        (said.into_iter().map(case).collect(), silent.into_iter().map(|(id, ..)| id).collect())
    }
}

/// What our program says of a file: how it ended, and its pictures, of which an icon can have several.
#[derive(Debug, Default, Deserialize)]
#[serde(default)]
struct Answer {
    ended: String,
    width: usize,
    height: usize,
    entries: Vec<Answer>,
    /// The rules that the file breaks, where the request asks for them.
    problems: Vec<String>,
}

impl Answer {
    /// The pictures, whose pixels stand one after the other in these bytes.
    fn pictures(&self, bytes: &mut &[u8]) -> Result<Vec<Picture>> {
        if !self.entries.is_empty() {
            let own = self.entries.iter().map(|one| one.pictures(bytes)).collect::<Result<Vec<_>>>()?;
            return Ok(own.into_iter().flatten().collect());
        }
        if self.ended != "done" {
            return Ok(Vec::new());
        }
        let own = bytes.split_off(..4 * self.width * self.height).context("fewer pixels than it says")?;
        Ok(vec![Picture::of_bytes(self.width, self.height, 8, own)?])
    }
}

/// A file for the pixels of an answer, which is gone when the case is over.
struct Pixels(PathBuf);

impl Pixels {
    fn of(case: &Case) -> Pixels {
        let name = format!("images-tests-{}-{}", std::process::id(), case.id.replace('/', "-"));
        Pixels(std::env::temp_dir().join(name))
    }
}

impl Drop for Pixels {
    fn drop(&mut self) {
        // It isn't there when the program stopped before it wrote it.
        let _ = std::fs::remove_file(&self.0);
    }
}

/// What our program says of a file by one profile: its last word, and the pictures.
struct Ours {
    ended: String,
    pictures: Vec<Picture>,
    problems: Vec<String>,
}

/// Our program, asked about a case and only once by each profile.
struct Conversation<'a, 'b> {
    case: &'a Case,
    program: &'a mut Asked<'b>,
    /// Whether somebody says that the file is broken.
    asks_rules: bool,
    known: BTreeMap<(Profile, PathBuf), Ours>,
}

impl Conversation<'_, '_> {
    fn ask(&mut self, profile: Profile, file: &Path) -> Result<&Ours, Over> {
        let key = (profile, file.to_path_buf());
        if !self.known.contains_key(&key) {
            let to = Pixels::of(self.case);
            let mut request = self.case.request.clone();
            request["file"] = json!(file);
            request["profile"] = json!(profile);
            request["to"] = json!(to.0);
            request["rules"] = json!(self.asks_rules);
            let answer = self.program.ask(&request)?;
            let bytes = std::fs::read(&to.0).with_context(|| format!("reading {}", to.0.display()))?;
            self.known.insert(key.clone(), Ours::of(&answer, &bytes)?);
        }
        Ok(&self.known[&key])
    }
}

/// Ask our program about a file by the rules of each profile that somebody speaks for, and hear everybody. What isn't as they say is said with who says otherwise.
pub fn converse(case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
    let said = Vec::<Said>::deserialize(&case.expected).map_err(anyhow::Error::from)?;
    let file = PathBuf::deserialize(&case.request["file"]).map_err(anyhow::Error::from)?;
    let asks_rules = said.iter().any(|own| own.what == What::Broken);
    let mut own = Conversation { case, program, asks_rules, known: BTreeMap::new() };
    let mut faults = Vec::new();
    for Said { who, profile, what } in &said {
        let fault = match what {
            What::Like(other) => {
                let theirs = own.ask(*profile, other)?.pictures.clone();
                let ours = own.ask(*profile, &file)?;
                (ours.pictures != theirs).then(|| format!("it isn't like {}", other.display()))
            }
            What::Sum(_) => {
                let all = [*profile, Profile::Text, Profile::Chromium, Profile::Firefox, Profile::Webkit];
                let mut fault = None;
                for profile in all {
                    fault = own.ask(profile, &file)?.fault(what)?;
                    if fault.is_none() {
                        break;
                    }
                }
                fault
            }
            _ => own.ask(*profile, &file)?.fault(what)?,
        };
        faults.extend(fault.map(|fault| format!("{who}: {fault}")));
    }
    Ok(if faults.is_empty() { Verdict::pass() } else { Verdict::fail(faults.join("; ")) })
}

impl Ours {
    fn of(answer: &Value, mut bytes: &[u8]) -> Result<Ours> {
        let answer = Answer::deserialize(answer).context("no answer about a file")?;
        let pictures = answer.pictures(&mut bytes)?;
        Ok(Ours { pictures, ended: answer.ended, problems: answer.problems })
    }

    /// What is wrong with it by what somebody says, if anything is.
    fn fault(&self, what: &What) -> Result<Option<String>> {
        let ours = &self.pictures;
        Ok(match what {
            What::Broken | What::Blank if ours.is_empty() => None,
            What::Broken if !self.problems.is_empty() => None,
            What::Broken => Some("it is broken, and no rule is".to_string()),
            What::Blank if ours.iter().all(Picture::is_blank) => None,
            What::Blank => Some("nothing is to be shown".to_string()),
            _ if ours.is_empty() => Some(format!("it ends with `{}`", self.ended)),
            What::Picture { files, most, pixels } => apart(ours, files, *most, *pixels)?,
            What::Sum(crc) => {
                let sum = |own: &Picture| sums::nia(&[(0, own.on_black())], own.width, own.height, 0);
                (!ours.iter().any(|own| sum(own) == *crc)).then(|| "another sum".to_string())
            }
            What::Like(_) => unreachable!("two files are asked for that"),
        })
    }
}

/// How far the nearest of our pictures is from the nearest of these; none when that is near enough.
fn apart(ours: &[Picture], files: &[PathBuf], most: u16, pixels: usize) -> Result<Option<String>> {
    let mut nearest = None;
    let mut sizes = Vec::new();
    for file in files {
        // Ours have 8 bits for a sample, and some of these have 16.
        let theirs =
            png::read(&std::fs::read(file)?).with_context(|| format!("reading {}", file.display()))?.narrow();
        sizes.push(format!("{} by {}", theirs.width, theirs.height));
        for own in ours.iter().filter_map(|own| own.difference(&theirs)) {
            if own.most <= most && own.pixels <= pixels || own.pixels == 0 {
                return Ok(None);
            }
            if nearest.is_none_or(|(pixels, most)| (own.pixels, own.most) < (pixels, most)) {
                nearest = Some((own.pixels, own.most));
            }
        }
    }
    Ok(Some(match nearest {
        Some((_, most)) => format!("pixels are off by up to {most}"),
        None => format!("another size than {}", sizes.join(" or ")),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: what our program shows is held to what is said of a file. Of an icon one of its pictures has to be it, a sum is of what is drawn on black, and an empty page can have a white picture.
    #[test]
    fn answers_are_held_to_what_is_said() {
        let pixel = [1, 2, 3, 255];
        let picture = |bytes: &[u8]| Picture::of_bytes(1, 1, 8, bytes).unwrap();
        let sum = What::Sum(sums::nia(&[(0, picture(&pixel))], 1, 1, 0));
        let right = json!({ "ended": "done", "width": 1, "height": 1 });
        let icon = json!({ "ended": "done", "entries": [{ "ended": "planes" }, right, right] });
        let stopped = json!({ "ended": "size" });
        let fault = |what: &What, answer: &Value, bytes: &[u8]| {
            Ours::of(answer, bytes).unwrap().fault(what).unwrap().unwrap_or_default()
        };
        assert_eq!(fault(&sum, &right, &pixel), "");
        assert_eq!(fault(&sum, &icon, &[9, 9, 9, 9, 1, 2, 3, 255]), "");
        assert_eq!(fault(&sum, &right, &[1, 2, 4, 255]), "another sum");
        assert_eq!(fault(&sum, &stopped, &[]), "it ends with `size`");
        let black = What::Sum(sums::nia(&[(0, picture(&[0, 0, 0, 255]))], 1, 1, 0));
        assert_eq!(fault(&black, &right, &[9, 9, 9, 0]), "");
        let wrong = json!({ "ended": "done", "width": 1, "height": 1, "problems": ["cut"] });
        assert_eq!(fault(&What::Broken, &stopped, &[]), "");
        assert_eq!(fault(&What::Broken, &wrong, &pixel), "");
        assert_eq!(fault(&What::Broken, &right, &pixel), "it is broken, and no rule is");
        assert_eq!(fault(&What::Blank, &stopped, &[]), "");
        assert_eq!(fault(&What::Blank, &right, &[255; 4]), "");
        assert_eq!(fault(&What::Blank, &right, &[1, 2, 3, 0]), "");
        assert_eq!(fault(&What::Blank, &right, &pixel), "nothing is to be shown");
        assert!(Ours::of(&right, &[1, 2, 3]).is_err());
    }

    /// spec 066 FR10: a file that two have is one case, with what both say.
    #[test]
    fn a_file_is_one_case() {
        let folder = std::env::temp_dir().join(format!("images-tests-files-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        for (name, bytes) in [("a.bmp", "x"), ("b.bmp", "x"), ("c.bmp", "y")] {
            std::fs::write(folder.join(name), bytes).unwrap();
        }
        let mut files = Files::default();
        let said = |who: &str| Some(Said { who: who.into(), profile: Profile::Text, what: What::Blank });
        files.say("one/a", &folder.join("a.bmp"), said("one")).unwrap();
        files.say("two/b", &folder.join("b.bmp"), said("two")).unwrap();
        files.say("two/c", &folder.join("c.bmp"), None).unwrap();
        let (cases, silent) = files.cases(|_| "bmp");
        assert_eq!((cases.len(), cases[0].id.as_str(), silent), (1, "one/a", vec!["two/c".to_string()]));
        assert_eq!(cases[0].expected.as_array().unwrap().len(), 2);
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
