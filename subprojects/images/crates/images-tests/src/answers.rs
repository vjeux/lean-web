//! What others say of a file, and whether our program shows that. A file is one case however many have it, and everybody who says something of it is heard.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, anyhow, ensure};
use conformance::{Asked, Case, Over, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};

use crate::folders::{ending, format};
use crate::gtests::Painted;
use crate::picture::Picture;
use crate::{makepng, numbers, png, sums, tables};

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
    /// It shows one of these pictures, of which so many pixels may be off by so much, each with 8 bits for a sample. Where a ground is said both are seen on that.
    Picture { files: Vec<PathBuf>, most: u16, pixels: usize, ground: Option<[u8; 3]> },
    /// Each of its frames shows one of these pictures, in their order.
    Frames(Vec<PathBuf>),
    /// Its last frame shows the picture of this file, which can be smaller: beyond it nothing is seen. Both are seen on this ground.
    Last { file: PathBuf, ground: [u8; 3] },
    /// It shows this, and each sample may be off by so much.
    Shows(Painted, u16),
    /// Each of its frames does.
    Plays(Vec<Painted>, u16),
    /// It shows every pixel as somebody else says it, with as many bits as it has.
    Exact(Source),
    /// It shows what this file of the same format shows.
    Like(PathBuf),
    /// It shows what this file does, as far to the right and down as it says here, and nothing where that isn't.
    Moved { file: PathBuf, by: (usize, usize) },
    /// It is broken: nothing of it can be shown, or our program says which rule of the text it breaks.
    Broken,
    /// It is shown, and breaks no rule.
    Right,
    /// A page with it looks empty: it shows nothing, or only pixels that are white or clear.
    Blank,
    /// The CRC-32 of its picture, or of its frames with their times, in the form of Wuffs, which draws it on opaque black, or on nothing where the format has transparency of its own. That program is none of our profiles: it repeats bits as Firefox does, knows the forms that Chromium does,
    /// and stops at broken runs in its own way. So one of them has to give its sum, whichever it is, and `profile` is the first one that is asked.
    Sum(String),
}

/// Where the right pixels come from.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Source {
    /// A list of numbers, as PngSuite has them.
    Numbers(PathBuf),
    /// How libpng's `makepng` fills a picture with this name.
    Makepng(String),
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
    pub fn cases(self) -> (Vec<Case>, Vec<String>) {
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
    /// How many bits a sample has in what is written: 8 where nothing is said.
    bits: usize,
    /// Of an animation how long each frame is shown, and how often all of them are, which is nothing for without an end.
    frames: Vec<Shown>,
    plays: Option<u32>,
}

/// How many of Wuffs' units of time a millisecond has.
const FLICKS: u64 = 705_600;

/// A frame, with its time as a part of a second, by the text, or in milliseconds.
#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(default)]
struct Shown {
    num: u64,
    den: u64,
    milliseconds: Option<f64>,
    /// Nothing of it can be shown.
    fails: bool,
}

impl Shown {
    /// In the unit of Wuffs.
    fn flicks(self) -> u64 {
        match self.milliseconds {
            Some(time) => (time * FLICKS as f64) as u64,
            None => 1000 * FLICKS * self.num / self.den.max(1),
        }
    }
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
        Ok(vec![self.picture(bytes)?])
    }

    fn picture(&self, bytes: &mut &[u8]) -> Result<Picture> {
        let bits = self.bits.max(8);
        let size = 4 * self.width * self.height * (bits / 8);
        let own = bytes.split_off(..size).context("fewer pixels than it says")?;
        Picture::of_bytes(self.width, self.height, bits, own)
    }
}

/// A file for the pixels of an answer, which is gone when the case is over.
pub struct Pixels(pub PathBuf);

impl Pixels {
    pub fn of(case: &Case) -> Pixels {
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

/// What our program says of a file by one profile: its last word, the pictures, and the frames of an animation, each with when it ends.
#[derive(Default)]
pub struct Ours {
    /// Why nobody can make sense of its answer, if that is so.
    senseless: Option<String>,
    ended: String,
    pub pictures: Vec<Picture>,
    problems: Vec<String>,
    frames: Vec<(u64, Picture)>,
    /// The same with how many milliseconds each is shown, and with those of which nothing can be.
    pub shown: Vec<(f64, Option<Picture>)>,
    /// How often all frames are shown, 0 for without an end.
    pub plays: u32,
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
            request["format"] = json!(format(file));
            request["file"] = json!(file);
            request["profile"] = json!(profile);
            request["to"] = json!(to.0);
            request["rules"] = json!(self.asks_rules);
            let answer = self.program.ask(&request)?;
            // An answer that makes no sense is wrong for everybody who says something of this file, and has nothing to do with the other ones.
            let ours = std::fs::read(&to.0).map_err(|_| anyhow!("it has written no pixels"));
            let ours = ours.and_then(|bytes| Ours::of(&answer, &bytes));
            let ours =
                ours.unwrap_or_else(|why| Ours { senseless: Some(format!("{why:#}")), ..Ours::default() });
            self.known.insert(key.clone(), ours);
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
                (ours.pictures != theirs || theirs.is_empty()).then(|| unlike(other))
            }
            What::Moved { file: other, by: (right, down) } => {
                let moved = |own: &Picture| own.moved(*right, *down);
                let theirs: Vec<Picture> = own.ask(*profile, other)?.pictures.iter().map(moved).collect();
                let ours = own.ask(*profile, &file)?;
                (ours.pictures != theirs || theirs.is_empty()).then(|| unlike(other))
            }
            What::Last { file: other, ground } => {
                let theirs = match is_reference(other) {
                    true => Some(reference(other)?),
                    false => own.ask(*profile, other)?.pictures.first().cloned(),
                };
                own.ask(*profile, &file)?.last_fault(theirs, *ground, other)
            }
            What::Sum(_) => {
                let all = [*profile, Profile::Text, Profile::Chromium, Profile::Firefox, Profile::Webkit];
                let mut fault = None;
                for profile in all {
                    fault = own.ask(profile, &file)?.fault(what, &file)?;
                    if fault.is_none() {
                        break;
                    }
                }
                fault
            }
            _ => own.ask(*profile, &file)?.fault(what, &file)?,
        };
        faults.extend(fault.map(|fault| format!("{who}: {fault}")));
    }
    Ok(if faults.is_empty() { Verdict::pass() } else { Verdict::fail(faults.join("; ")) })
}

fn unlike(other: &Path) -> String {
    format!("it isn't like {}", other.file_name().unwrap_or_default().display())
}

impl Ours {
    pub fn of(answer: &Value, mut bytes: &[u8]) -> Result<Ours> {
        let answer = Answer::deserialize(answer).context("no answer about a file")?;
        // First the picture that an element gives a canvas, or by the text the still image, and behind it the frames.
        let pictures = answer.pictures(&mut bytes)?;
        let (mut frames, mut shown, mut end) = (Vec::new(), Vec::new(), 0);
        for one in &answer.frames {
            let own = if one.fails { None } else { Some(answer.picture(&mut bytes)?) };
            shown.push((one.flicks() as f64 / FLICKS as f64, own.clone()));
            if let Some(own) = own {
                end += one.flicks();
                frames.push((end, own));
            }
        }
        ensure!(bytes.is_empty(), "{} bytes more than it says", bytes.len());
        Ok(Ours {
            senseless: None,
            pictures,
            ended: answer.ended,
            problems: answer.problems,
            frames,
            shown,
            plays: answer.plays.unwrap_or(0),
        })
    }

    /// Every sum that Wuffs could have of it: of the frames where it has some, else of its pictures; on black, or with what they let through, whose color is kept or is none. Of 16 bits it
    /// takes the higher byte.
    fn sums(&self) -> impl Iterator<Item = String> {
        // A file without any frame has the sum of nothing but its size.
        let empty = self.pictures.first().filter(|_| self.frames.is_empty());
        let empty = empty.map(|own| sums::nia(&[], own.width, own.height, 0));
        let all: Vec<(Vec<(u64, Picture)>, u32)> = match &self.frames[..] {
            [] => self.pictures.iter().map(|own| (vec![(0, own.clone())], 0)).collect(),
            frames => vec![(frames.to_vec(), self.plays)],
        };
        let grounds: [fn(&Picture) -> Picture; 3] = [Picture::on_black, Picture::cut, Picture::emptied];
        empty.into_iter().chain(all.into_iter().flat_map(move |(frames, plays)| {
            grounds.map(|ground| {
                let own: Vec<(u64, Picture)> = frames.iter().map(|(end, own)| (*end, ground(own))).collect();
                sums::nia(&own, own[0].1.width, own[0].1.height, plays)
            })
        }))
    }

    /// What is wrong with the last frame, which has to look like this picture of another file.
    fn last_fault(&self, theirs: Option<Picture>, ground: [u8; 3], other: &Path) -> Option<String> {
        let own = self.frames.last().map(|(_, own)| own).or(self.pictures.first());
        let (Some(own), Some(theirs)) = (own, theirs) else {
            return Some(format!("it ends with `{}`", self.ended));
        };
        let difference = own.on(ground).difference(&theirs.within(own.width, own.height).on(ground));
        let most = difference.filter(|own| own.pixels > 0)?.most;
        Some(format!("{}: pixels are off by up to {most}", unlike(other)))
    }

    /// What is wrong with it by what somebody says of this file, if anything is.
    fn fault(&self, what: &What, file: &Path) -> Result<Option<String>> {
        let ours = &self.pictures;
        Ok(match what {
            _ if self.senseless.is_some() => {
                self.senseless.as_ref().map(|why| format!("the answer makes no sense: {why}"))
            }
            What::Broken | What::Blank if ours.is_empty() => None,
            What::Broken if !self.problems.is_empty() => None,
            What::Broken => Some("it is broken, and no rule is".to_string()),
            What::Blank if ours.iter().all(Picture::is_blank) => None,
            What::Blank => Some("nothing is to be shown".to_string()),
            _ if ours.is_empty() => Some(format!("it ends with `{}`", self.ended)),
            What::Right => (!self.problems.is_empty())
                .then(|| format!("it is right, and not {}", self.problems.join(", "))),
            What::Picture { files, most, pixels, ground } => apart(ours, files, *most, *pixels, *ground)?,
            What::Shows(painted, most) => off(&ours[0], painted, *most)?,
            What::Plays(painted, most) => {
                let frames: Vec<&Picture> = self.frames.iter().map(|(_, own)| own).collect();
                let wrong = frames.iter().zip(painted).enumerate().map(|(i, (own, painted))| {
                    Ok(off(own, painted, *most)?.map(|fault| format!("in frame {i} {fault}")))
                });
                let wrong: Vec<String> = wrong.filter_map(Result::transpose).collect::<Result<_>>()?;
                match frames.len() == painted.len() {
                    false => Some(format!("it has {} frames, and not {}", frames.len(), painted.len())),
                    true => (!wrong.is_empty()).then(|| wrong.join(", ")),
                }
            }
            What::Frames(files) if files.len() != self.frames.len() => {
                Some(format!("it has {} frames, and not {}", self.frames.len(), files.len()))
            }
            What::Frames(files) => {
                let mut wrong = Vec::new();
                for (i, ((_, own), file)) in self.frames.iter().zip(files).enumerate() {
                    let fault = apart(std::slice::from_ref(own), std::slice::from_ref(file), 0, 0, None)?;
                    wrong.extend(fault.map(|fault| format!("in frame {i} {fault}")));
                }
                (!wrong.is_empty()).then(|| wrong.join(", "))
            }
            What::Exact(source) => exactly(&ours[0], &source.picture(file)?),
            What::Sum(crc) => (!self.sums().any(|sum| sum == *crc)).then(|| "another sum".to_string()),
            What::Like(_) | What::Moved { .. } | What::Last { .. } => {
                unreachable!("two files are asked for that")
            }
        })
    }
}

impl Source {
    fn picture(&self, file: &Path) -> Result<Picture> {
        match self {
            Source::Numbers(list) => {
                let list =
                    std::fs::read_to_string(list).with_context(|| format!("reading {}", list.display()))?;
                numbers::read(&list, &std::fs::read(file)?)
            }
            Source::Makepng(name) => {
                let has_clear = std::fs::read(file)?.windows(4).any(|own| own == b"tRNS");
                makepng::picture(name, has_clear)
            }
        }
    }
}

/// What differs between two pictures that have to be the same to the last bit, also in the color of what lets everything through.
fn exactly(ours: &Picture, theirs: &Picture) -> Option<String> {
    if (ours.width, ours.height) != (theirs.width, theirs.height) {
        return Some(format!("another size than {} by {}", theirs.width, theirs.height));
    }
    let wrong = ours.pixels().zip(theirs.pixels()).filter(|(a, b)| a != b).count();
    (wrong > 0).then(|| "its numbers are others".to_string())
}

/// How far a picture is from one that is painted by a rule, if that is more than `most`.
fn off(ours: &Picture, painted: &Painted, most: u16) -> Result<Option<String>> {
    let theirs = Picture::of_bytes(painted.width, painted.height, 8, &painted.bytes())?;
    Ok(match ours.narrow().difference(&theirs) {
        None => Some(format!("another size than {} by {}", theirs.width, theirs.height)),
        Some(own) => (own.most > most).then(|| format!("pixels are off by up to {}", own.most)),
    })
}

/// Whether we read a file with a right picture ourselves, and not with our program.
fn is_reference(file: &Path) -> bool {
    ["png", "html"].contains(&ending(file).as_str())
}

/// The picture in a file that somebody gives as the right one: a PNG file, or a page with a cell for each pixel.
fn reference(file: &Path) -> Result<Picture> {
    let bytes = std::fs::read(file)?;
    match file.extension().is_some_and(|end| end == "html") {
        true => tables::read(std::str::from_utf8(&bytes)?),
        false => Ok(png::read(&bytes)?.narrow()),
    }
}

/// How far the nearest of our pictures is from the nearest of these; none when that is near enough.
fn apart(
    ours: &[Picture],
    files: &[PathBuf],
    most: u16,
    pixels: usize,
    ground: Option<[u8; 3]>,
) -> Result<Option<String>> {
    let seen = |own: &Picture| ground.map_or_else(|| own.narrow(), |ground| own.on(ground));
    let mut nearest = None;
    let mut sizes = Vec::new();
    for file in files {
        let theirs = seen(&reference(file).with_context(|| format!("reading {}", file.display()))?);
        sizes.push(format!("{} by {}", theirs.width, theirs.height));
        for own in ours.iter().filter_map(|own| seen(own).difference(&theirs)) {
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
            Ours::of(answer, bytes).unwrap().fault(what, Path::new("")).unwrap().unwrap_or_default()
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
        let senseless = Ours { senseless: Some("no pixels".into()), ..Ours::default() };
        for what in [What::Broken, What::Blank, sum] {
            let fault = senseless.fault(&what, Path::new("")).unwrap();
            assert_eq!(fault.as_deref(), Some("the answer makes no sense: no pixels"));
        }
        assert!(Ours::of(&right, &[1, 2, 3]).is_err());
        assert!(Ours::of(&right, &[1, 2, 3, 4, 5]).is_err());
    }

    /// spec 066 FR10: an animation has its frames behind the still image, each with its time; and samples of 16 bits are two bytes.
    #[test]
    fn answers_have_frames() {
        let by_text = json!({ "ended": "done", "width": 1, "height": 1, "bits": 16, "plays": 3, "frames": [{ "num": 1, "den": 10 }, { "num": 1, "den": 5 }] });
        let pixels = |v: u8| [[v, 1], [v, 1], [v, 1], [255, 255]].concat();
        let own = Ours::of(&by_text, &[pixels(9), pixels(7), pixels(8)].concat()).unwrap();
        assert_eq!((own.pictures.len(), own.pictures[0].samples[0], own.plays), (1, 0x0901, 3));
        assert_eq!(
            own.frames.iter().map(|one| (one.0, one.1.samples[0])).collect::<Vec<_>>(),
            [(70_560_000, 0x0701), (211_680_000, 0x0801)]
        );
        let of = |v: u8| Picture::of_bytes(1, 1, 8, &[v, v, v, 255]).unwrap();
        assert!(
            own.sums().any(|sum| sum == sums::nia(&[(70_560_000, of(7)), (211_680_000, of(8))], 1, 1, 3))
        );
        let in_a_page = json!({ "ended": "done", "width": 1, "height": 1, "frames": [{ "milliseconds": 20 }, { "milliseconds": 30, "fails": true }] });
        let own = Ours::of(&in_a_page, &[9, 9, 9, 255, 7, 7, 7, 255]).unwrap();
        assert_eq!((own.pictures[0].samples[0], own.frames.len(), own.frames[0].0), (0x0909, 1, 14_112_000));
        let times: Vec<(f64, bool)> = own.shown.iter().map(|(time, own)| (*time, own.is_some())).collect();
        assert_eq!(times, [(20.0, true), (30.0, false)]);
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
        let (cases, silent) = files.cases();
        assert_eq!((cases.len(), cases[0].id.as_str(), silent), (1, "one/a", vec!["two/c".to_string()]));
        assert_eq!(cases[0].expected.as_array().unwrap().len(), 2);
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
