//! Texts (spec 064 FR6, FR16): `cargo xtask differential fonts/texts`, random characters with random features, in fonts whose rules nobody wrote (`layouts.rs`), in HarfBuzz (`harfbuzz_driver.cc`),
//! which Chromium, Firefox and WebKit shape text with, and in `lean-web-fonts`: every glyph, the character that it stands for, its place and how far the pen goes on.
//! A font and a text in which the two differ lose one part after the other, as long as they still do, so that what is said of them is the reason and little else.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, ensure};
use conformance::{Compared, Worker};
use serde_json::{Value, json};

use crate::engines::{Options, Random, answer, harfbuzz, worker};
use crate::layouts::{Layout, SCRIPTS, Script, layout};
use crate::shaping::{Answer, Placed, question, theirs};

/// How many texts a font is asked for.
const TEXTS: usize = 6;

pub fn main(arguments: &[String]) -> ExitCode {
    match Options::of(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// A text with what is asked of it.
#[derive(Clone, Debug, PartialEq)]
struct Text {
    characters: Vec<u32>,
    script: &'static str,
    direction: &'static str,
    /// A feature, its value, and the part of the text that it is asked for: from a character to before another one.
    features: Vec<(String, u32, usize, Option<usize>)>,
    clusters: u32,
    before: Vec<u32>,
    after: Vec<u32>,
    ignorables: Option<&'static str>,
}

impl Text {
    fn of(r: &mut Random, script: &Script, font: &Layout) -> Text {
        let count = 1 + r.below(9);
        let character = |r: &mut Random| match r.below(8) {
            0..=3 => script.letters[r.below(script.letters.len())],
            4..=6 => script.marks[r.below(script.marks.len())],
            _ => font.characters[r.below(font.characters.len())],
        };
        let characters: Vec<u32> = (0..count).map(|_| character(r)).collect();
        let tags: Vec<&str> = [font.tags(), vec!["liga", "kern"]].concat();
        let features = (0..[0, 0, 1, 2][r.below(4)]).map(|_| {
            let tag = tags[r.below(tags.len())].to_string();
            let first = [0, r.below(count)][r.below(2)];
            let last = (r.below(2) == 0).then(|| first + 1 + r.below(count - first));
            (tag, r.below(3) as u32, first, last)
        });
        let features = features.collect();
        let around = |r: &mut Random| (0..[0, 0, 0, 2][r.below(4)]).map(|_| character(r)).collect();
        Text {
            characters,
            script: script.name,
            direction: [script.direction, script.direction, script.direction, "ltr", "rtl", "ttb"]
                [r.below(6)],
            features,
            clusters: r.below(3) as u32,
            before: around(r),
            after: around(r),
            ignorables: [None, None, Some("remove"), Some("keep")][r.below(4)],
        }
    }

    fn request(&self, path: &Path) -> Value {
        let mut request = json!({ "of": path, "shape": self.characters, "script": self.script, "direction": self.direction, "clusters": self.clusters });
        if !self.features.is_empty() {
            request["features"] = json!(self.features);
        }
        for (name, all) in [("before", &self.before), ("after", &self.after)] {
            if !all.is_empty() {
                request[name] = json!(all);
            }
        }
        if let Some(what) = self.ignorables {
            request["ignorables"] = json!(what);
        }
        request
    }

    /// The same text with a part less, for each that it can lose.
    fn smaller(&self) -> Vec<Text> {
        let mut all = Vec::new();
        for k in 0..self.characters.len() {
            if self.characters.len() > 1 {
                let mut new = self.clone();
                new.characters.remove(k);
                all.push(new);
            }
        }
        for k in 0..self.features.len() {
            let mut new = self.clone();
            new.features.remove(k);
            all.push(new);
        }
        let mut push = |is: bool, new: Text| {
            if is {
                all.push(new)
            }
        };
        push(!self.before.is_empty(), Text { before: Vec::new(), ..self.clone() });
        push(!self.after.is_empty(), Text { after: Vec::new(), ..self.clone() });
        push(self.ignorables.is_some(), Text { ignorables: None, ..self.clone() });
        push(self.direction != "ltr", Text { direction: "ltr", ..self.clone() });
        push(self.clusters != 1, Text { clusters: 1, ..self.clone() });
        all
    }
}

/// What is not the same, if anything is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Difference {
    Glyphs,
    Clusters,
    Places,
    Advances,
    /// One of them gives nothing, or an error.
    Nothing,
}

fn difference(ours: &Answer, theirs: &Answer) -> Option<Difference> {
    let same =
        |a: (i64, i64), b: (i64, i64)| i128::from(a.0) * i128::from(b.1) == i128::from(b.0) * i128::from(a.1);
    let (a, b) = (&ours.glyphs, &theirs.glyphs);
    if a.len() != b.len() || a.iter().zip(b).any(|(a, b)| a.0 != b.0) {
        return Some(Difference::Glyphs);
    }
    if a.iter().zip(b).any(|(a, b)| a.2 != b.2) {
        return Some(Difference::Clusters);
    }
    if a.iter().zip(b).any(|(a, b)| !same(a.3, b.3) || !same(a.4, b.4)) {
        return Some(Difference::Places);
    }
    a.iter().zip(b).any(|(a, b)| !same(a.5, b.5)).then_some(Difference::Advances)
}

fn shown(answer: &Answer) -> String {
    let at = |(a, b): (i64, i64)| (a as f64 / b as f64 * 100.0).round() / 100.0;
    let one = |g: &Placed| format!("{}={}@{},{}+{}", g.0, g.2, at(g.3), at(g.4), at(g.5));
    answer.glyphs.iter().map(one).collect::<Vec<_>>().join("|")
}

/// What a small font and its text have to do with a difference: the rules that are left, and what is asked beside them.
fn kind_of(what: Difference, font: &Layout, text: &Text) -> String {
    let mut all = vec![format!("{what:?}")];
    if text.direction != "ltr" {
        all.push(text.direction.to_string());
    }
    all.extend(text.ignorables.map(str::to_string));
    if !text.features.is_empty() {
        all.push("features".to_string());
    }
    if !text.before.is_empty() || !text.after.is_empty() {
        all.push("around".to_string());
    }
    if text.characters.iter().any(|c| [0x200C, 0x200D, 0x034F].contains(c)) {
        all.push("unseen".to_string());
    }
    if text.clusters != 1 {
        all.push(format!("level {}", text.clusters));
    }
    all.extend(font.kinds());
    all.join(", ")
}

/// What both programs give.
enum Asked {
    Both(Option<Difference>, String, String),
    /// A font can ask for more than anybody does.
    Limit,
}

struct Sides {
    ours: Worker,
    theirs: Worker,
}

impl Sides {
    fn ask(&mut self, path: &Path, text: &Text) -> Result<Asked> {
        let request = text.request(path);
        let other: Value = answer(self.theirs.ask(&question(&request, None))?)?;
        let own: Value = answer(self.ours.ask(&request)?)?;
        let fault = own.get("fault").or(own.get("error")).cloned();
        let text_of = own.to_string();
        if text_of.contains("limit") && own.get("glyphs").is_none() {
            return Ok(Asked::Limit);
        }
        let their = theirs(&other, None);
        let mine: std::result::Result<Answer, _> = serde_json::from_value(own);
        Ok(match (mine, their) {
            (Ok(mine), Ok(their)) => Asked::Both(difference(&mine, &their), shown(&mine), shown(&their)),
            (mine, their) => {
                let mine =
                    mine.map_or_else(|_| fault.unwrap_or(json!(text_of)).to_string(), |own| shown(&own));
                let their = their.map_or_else(|why| format!("{why:#}"), |own| shown(&own));
                Asked::Both(Some(Difference::Nothing), mine, their)
            }
        })
    }

    /// What is different in a font.
    fn of(
        &mut self,
        path: &Path,
        font: &Layout,
        text: &Text,
    ) -> Result<Option<(Difference, String, String)>> {
        std::fs::write(path, font.bytes())?;
        Ok(match self.ask(path, text)? {
            Asked::Both(Some(what), mine, their) => Some((what, mine, their)),
            _ => None,
        })
    }

    /// The smallest font and text that one comes to by taking one part away after the other, while the same thing is different.
    fn reduce(
        &mut self,
        path: &Path,
        mut font: Layout,
        mut text: Text,
        what: Difference,
    ) -> Result<(Layout, Text)> {
        for _ in 0..400 {
            let mut found = false;
            for new in text.smaller() {
                if self.of(path, &font, &new)?.is_some_and(|(own, ..)| own == what) {
                    (text, found) = (new, true);
                    break;
                }
            }
            if found {
                continue;
            }
            for new in font.smaller() {
                if self.of(path, &new, &text)?.is_some_and(|(own, ..)| own == what) {
                    (font, found) = (new, true);
                    break;
                }
            }
            if !found {
                break;
            }
        }
        std::fs::write(path, font.bytes())?;
        Ok((font, text))
    }
}

fn run(options: &Options) -> Result<bool> {
    println!("with HarfBuzz {}", options.version("harfbuzz")?);
    std::fs::create_dir_all(&options.found)
        .with_context(|| format!("creating {}", options.found.display()))?;
    println!("seed {}, {} seconds", options.seed, options.seconds);
    let program = harfbuzz(options.input("harfbuzz")?)?;
    drop(program);
    let (next, started) = (AtomicUsize::new(0), Instant::now());
    let counts: Mutex<BTreeMap<String, usize>> = Mutex::new(BTreeMap::new());
    // by its kind: how many there are, and the one that is said in the fewest words
    let different: Mutex<BTreeMap<String, (usize, String)>> = Mutex::new(BTreeMap::new());
    let reduced = AtomicUsize::new(0);
    let most = std::env::var("LEAN_WEB_DIFFERENCES").ok().and_then(|most| most.parse().ok()).unwrap_or(200);
    let one = || -> Result<()> {
        let mut sides = Sides { ours: options.ours(), theirs: worker(harfbuzz(options.input("harfbuzz")?)?) };
        let mut own: BTreeMap<String, usize> = BTreeMap::new();
        while started.elapsed() < Duration::from_secs(options.seconds) {
            let seed = options.seed.wrapping_add(next.fetch_add(1, Ordering::Relaxed) as u64);
            let mut r = Random::new(seed);
            let script = &SCRIPTS[r.below(SCRIPTS.len())];
            let font = layout(&mut r, script);
            let path: PathBuf = options.found.join(format!("{seed}.ttf"));
            std::fs::write(&path, font.bytes())?;
            let mut alike = true;
            for _ in 0..TEXTS {
                let text = Text::of(&mut r, script, &font);
                let what = match sides.ask(&path, &text)? {
                    Asked::Limit => {
                        *own.entry("texts that take more than we do".to_string()).or_default() += 1;
                        continue;
                    }
                    Asked::Both(what, ..) => what,
                };
                *own.entry(format!("texts in {}", script.name)).or_default() += 1;
                let Some(what) = what else { continue };
                alike = false;
                *own.entry("different".to_string()).or_default() += 1;
                if reduced.fetch_add(1, Ordering::Relaxed) < most {
                    let (font, text) = sides.reduce(&path, font.clone(), text, what)?;
                    let (_, mine, their) =
                        sides.of(&path, &font, &text)?.context("the smaller font is none")?;
                    let characters: Vec<String> =
                        text.characters.iter().map(|c| format!("{c:04X}")).collect();
                    let said = format!(
                        "{}: {} {} {:?} level {} {:?} {:?} {:?}\n{font}  ours {mine}\n  hb   {their}",
                        path.display(),
                        characters.join(" "),
                        text.direction,
                        text.features,
                        text.clusters,
                        text.before,
                        text.after,
                        text.ignorables
                    );
                    let mut all = different.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                    let (count, shortest) = all.entry(kind_of(what, &font, &text)).or_default();
                    *count += 1;
                    if shortest.is_empty() || said.len() < shortest.len() {
                        *shortest = said;
                    }
                }
                break;
            }
            if alike {
                std::fs::remove_file(&path)?;
            }
        }
        let mut all = counts.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        own.into_iter().for_each(|(what, count)| *all.entry(what).or_default() += count);
        Ok(())
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..processors::share().div_ceil(2)).map(|_| scope.spawn(one)).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("a question does not panic"))
    })?;
    let different = different.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    let mut said: Vec<(String, (usize, String))> = different.into_iter().collect();
    said.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
    said.iter().for_each(|(kind, (count, said))| println!("== {count} of {kind}\n{said}"));
    let counts = counts.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    counts.iter().for_each(|(what, count)| println!("{count:>9}  {what}"));
    let wrong = counts.get("different").copied().unwrap_or(0);
    let asked: usize =
        counts.iter().filter(|(what, _)| what.starts_with("texts in ")).map(|(_, count)| count).sum();
    ensure!(asked > 0, "nothing was compared");
    let compared = Compared::of(Path::new("."), (asked, wrong), [])?;
    compared.say()?;
    println!("{asked} texts: {}", compared.shown());
    Ok(wrong == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR6; spec 004 FR6: two answers are the same when every glyph, the character that it stands for, its place and its advance are, however their fractions are written, and each other number
    /// is a difference of its kind.
    #[test]
    fn other_glyphs_of_a_text_are_refused() {
        let of = |text: &str| -> Answer { serde_json::from_str(text).unwrap() };
        let right = r#"{"direction":"ltr","unitsPerEm":1000,"glyphs":[[7,"",0,[0,1],[0,1],[500,1]],[8,"",1,[490,1],[20,1],[0,1]]]}"#;
        assert_eq!(difference(&of(right), &of(&right.replace("[490,1]", "[980,2]"))), None);
        for (from, to, what) in [
            ("[8,", "[9,", Difference::Glyphs),
            (",1,[490", ",0,[490", Difference::Clusters),
            ("[490,1]", "[491,1]", Difference::Places),
            ("[20,1]", "[20,3]", Difference::Places),
            ("[500,1]", "[501,1]", Difference::Advances),
            (",[8,\"\",1,[490,1],[20,1],[0,1]]", "", Difference::Glyphs),
        ] {
            assert!(right.contains(from), "{from}");
            assert_eq!(difference(&of(right), &of(&right.replacen(from, to, 1))), Some(what), "{from}");
        }
    }
}
