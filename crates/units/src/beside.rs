//! The Lean beside a comment (spec 004 FR25, spec 006 FR15). A sentence that a comment quotes, or whose rule it names, is done by the Lean that the comment is about, so a second agent reads the two
//! together, and has to read them again when one of them is another one.
//!
//! A comment is about the declaration that it stands in front of or in, the innermost one, such as a constructor. The first `/-! … -/` of a module is about all of it, and any other one about what follows it
//! up to the next. Another comment that stands in front of no declaration, but of an instance without a name for instance, is about the lines below it up to an empty one. On a page a line is about itself.
//! Where several comments account for a sentence, those say most that are about least: the head of a module counts only when nothing in it does.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

use anyhow::{Context as _, Result, bail, ensure};

use crate::lean;
use crate::marked::HEAD_OF_READINGS;
use crate::marks::{Declared, Readings, Signed, Waiting, number_of};

/// What a comment is about: a name where there is one, and what stands there.
pub type Piece = (String, String);

/// A sentence, or something else that has a name of its own, that comments account for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Accounted {
    pub name: String,
    pub words: String,
    /// Where the comments stand, `<path>:<line>`.
    pub by: BTreeSet<String>,
}

/// The files whose comments account for something, each read once.
#[derive(Default)]
pub struct Beside {
    root: PathBuf,
    files: Mutex<BTreeMap<String, Arc<OnceLock<File>>>>,
}

impl Beside {
    /// Of the repository with this root.
    pub fn of(root: &Path) -> Beside {
        Beside { root: root.to_path_buf(), files: Mutex::default() }
    }

    /// What the comment at a place is about, `<path>:<line>`.
    pub fn at(&self, place: &str) -> Result<Vec<Piece>> {
        self.with(place, |file, line| file.pieces(line))
    }

    /// A number for that, which is another one when what stands there is.
    pub fn number(&self, place: &str) -> Result<u64> {
        self.with(place, |file, line| {
            let mut numbers = file.numbers.lock().expect("no thread panicked");
            *numbers.entry(line).or_insert_with(|| {
                // Which sentences somebody has held it to is no part of what was read.
                let pieces =
                    file.pieces(line).into_iter().map(|(_, says)| crate::numbers::without_lists(&says));
                let pieces: Vec<String> = pieces.collect();
                number_of(&pieces.join("\n"))
            })
        })
    }

    /// How much the comment at a place is about, and the number of that.
    pub(crate) fn look(&self, place: &str) -> Result<(usize, u64)> {
        Ok((self.with(place, File::width)?, self.number(place)?))
    }

    /// Of these places those whose comments are about least.
    pub fn closest<'a>(&self, by: impl IntoIterator<Item = &'a str>) -> Result<Vec<&'a str>> {
        let all =
            by.into_iter().map(|at| Ok((self.with(at, File::width)?, at))).collect::<Result<Vec<_>>>()?;
        let least = all.iter().map(|(width, _)| *width).min();
        Ok(all.into_iter().filter(|(width, _)| Some(*width) == least).map(|(_, at)| at).collect())
    }

    /// A number for what a second agent reads of a sentence that comments at these places account for: another one when its words are, or the Lean beside one of the comments.
    pub fn number_with<'a>(&self, words: &str, by: impl IntoIterator<Item = &'a str>) -> Result<u64> {
        let closest = self.closest(by)?;
        let numbers: BTreeSet<u64> = closest.into_iter().map(|at| self.number(at)).collect::<Result<_>>()?;
        let numbers: String = numbers.iter().map(|number| format!("\n{number:016x}")).collect();
        Ok(number_of(&format!("{words}{numbers}")))
    }

    /// The Lean beside the comments at these places, each line behind this: a piece of it once, for `shown` keeps what stood there before.
    pub fn show<'a>(
        &self,
        by: impl IntoIterator<Item = &'a str>,
        start: &str,
        shown: &mut BTreeSet<Piece>,
    ) -> Result<String> {
        let mut out = String::new();
        for at in self.closest(by)? {
            let new: Vec<Piece> =
                self.at(at)?.into_iter().filter(|piece| shown.insert(piece.clone())).collect();
            let _ = writeln!(out, "{start}@ {at}{}", if new.is_empty() { " (as above)" } else { "" });
            for (_, says) in &new {
                says.lines().for_each(|line| out += &format!("{start}| {line}\n"));
            }
        }
        Ok(out)
    }

    /// Those that wait for a second agent, each with its number.
    pub fn unread<'a>(&self, readings: &Readings, all: &'a [Accounted]) -> Result<Vec<(&'a Accounted, u64)>> {
        let mut found = Vec::new();
        for own in all {
            let by = || own.by.iter().map(String::as_str);
            if !self.is_read(readings, &own.name, &own.words, by()) {
                found.push((own, self.number_with(&own.words, by())?));
            }
        }
        Ok(found)
    }

    /// Say that a lane has read what is named of these, or all of it where nothing is, as `Signed` has it, and forget what `there` has no more. Gives how many it has read.
    pub fn sign(
        &self,
        readings: &mut Readings,
        all: &[Accounted],
        (lane, signed): (&str, &Signed),
        is_named: impl Fn(&str, &str) -> bool,
        there: &BTreeSet<String>,
    ) -> Result<usize> {
        let waits: Vec<Waiting> = self
            .unread(readings, all)?
            .into_iter()
            .filter(|(own, _)| {
                signed.names.is_empty() || signed.names.iter().any(|name| is_named(&own.name, name))
            })
            .map(|(own, number)| (own.name.clone(), (own.name.clone(), number)))
            .collect();
        for name in &signed.names {
            let is_there = waits.iter().any(|(own, _)| is_named(own, name));
            ensure!(is_there, "nothing of `{name}` waits for a second reader");
        }
        let (read, _) = signed.of_waiting(&waits, is_named)?;
        let count = read.len();
        readings.sign(read, lane);
        readings.keep(there);
        Ok(count)
    }

    /// Whether these readings have such a sentence, by its name, as it is now. One that no comment accounts for needs none.
    pub fn is_read<'a>(
        &self,
        readings: &Readings,
        name: &str,
        words: &str,
        by: impl IntoIterator<Item = &'a str>,
    ) -> bool {
        let mut by = by.into_iter().peekable();
        // Most have no reading, and then nobody has to look at the Lean.
        by.peek().is_none()
            || readings.number(name).is_some()
                && self.number_with(words, by).is_ok_and(|number| readings.has(name, number))
    }

    /// What a reader without marks is asked of a text about what only comments account for there, as `units::run` has it for the others: `show [<unit> …]`, all that waits for a second agent where no unit is
    /// named, with its words and its Lean, for a screen; and `sign <lane> [<unit> …] [--but <unit> …]`, the file of the readings with these. A name of a unit means its parts and what is below it. Of the
    /// readings only what one of these has goes away with it: a text can have marks beside them.
    pub fn answer(&self, mut readings: Readings, all: &[Accounted], asked: &[&str]) -> Result<String> {
        fn is_named(own: &str, name: &str) -> bool {
            own.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with(['/', '.', ':']))
        }
        match asked {
            ["show", names @ ..] => {
                let unread: BTreeSet<&str> =
                    self.unread(&readings, all)?.into_iter().map(|(own, _)| own.name.as_str()).collect();
                let is_asked = |own: &&Accounted| match names {
                    [] => unread.contains(own.name.as_str()),
                    _ => names.iter().any(|name| is_named(&own.name, name)),
                };
                let (mut out, mut shown) = (String::new(), BTreeSet::new());
                for own in all.iter().filter(is_asked) {
                    let state =
                        if unread.contains(own.name.as_str()) { "waits for a second reader" } else { "read" };
                    let _ = writeln!(out, "{} ({state})", own.name);
                    own.words.lines().for_each(|line| out += &format!("  {line}\n"));
                    out += &self.show(own.by.iter().map(String::as_str), "      ", &mut shown)?;
                }
                Ok(out)
            }
            ["sign", lane, names @ ..] => {
                let there =
                    all.iter().map(|own| own.name.clone()).chain(readings.names().map(str::to_string));
                let there = there.collect();
                self.sign(&mut readings, all, (*lane, &Signed::of(names)?), is_named, &there)?;
                Ok(readings.show(HEAD_OF_READINGS))
            }
            _ => bail!("`show <text> [<unit> …]` and `sign <text> <lane> [<unit> …] [--but <unit> …]`"),
        }
    }

    fn with<T>(&self, place: &str, look: impl FnOnce(&File, usize) -> T) -> Result<T> {
        let (path, line) = place.rsplit_once(':').with_context(|| format!("`{place}` is no line"))?;
        let line: usize = line.parse().with_context(|| format!("`{place}` is no line"))?;
        let own =
            Arc::clone(self.files.lock().expect("no thread panicked").entry(path.to_string()).or_default());
        let file = match own.get() {
            Some(file) => file,
            None => {
                // `about <text>` has it.
                let text = crate::tree::text(&self.root.join(path))?;
                own.get_or_init(|| File::of(path, &text))
            }
        };
        Ok(look(file, line.saturating_sub(1)))
    }
}

/// A module, or a page.
struct File {
    lines: Vec<String>,
    /// Nothing of a page.
    declared: Vec<Declared>,
    /// The lines of its comments that are about what follows them, each with all that they take.
    heads: Vec<Range<usize>>,
    is_page: bool,
    /// The number of what stands at a line.
    numbers: Mutex<BTreeMap<usize, u64>>,
}

impl File {
    fn of(path: &str, text: &str) -> File {
        let is_page = !path.ends_with(".lean");
        let (mut declared, mut heads) = (Vec::new(), Vec::new());
        if !is_page {
            declared = Declared::of(text);
            let comments = lean::split(text).comments;
            let own = comments.iter().filter(|comment| comment.text.starts_with("/-!"));
            heads = own
                .map(|comment| {
                    let first = comment.line - 1;
                    first..first + comment.text.matches('\n').count() + 1
                })
                .collect();
        }
        let lines = text.lines().map(str::to_string).collect();
        File { lines, declared, heads, is_page, numbers: Mutex::default() }
    }

    /// How much the comment at a line is about: a declaration or some lines, a part of a module, or all of it.
    fn width(&self, line: usize) -> usize {
        match self.heads.iter().position(|head| head.start == line) {
            None => 0,
            Some(0) => 2,
            Some(_) => 1,
        }
    }

    /// The words of some lines.
    fn text(&self, lines: Range<usize>) -> String {
        let end = lines.end.min(self.lines.len());
        self.lines[lines.start.min(end)..end].join("\n").trim_end().to_string()
    }

    fn pieces(&self, line: usize) -> Vec<Piece> {
        if self.is_page {
            return vec![(String::new(), self.text(line..line + 1))];
        }
        let inside = self.declared.iter().filter(|own| own.lines.contains(&line));
        if let Some(own) = inside.max_by_key(|own| (own.lines.start, Reverse(own.lines.end))) {
            return vec![(own.name.clone(), own.said.clone())];
        }
        let Some(at) = self.heads.iter().position(|head| head.start == line) else {
            // The lines of the comment, and those below it: an empty line of the comment itself ends nothing.
            let is_comment = |line: &String| line.starts_with("--") || line.starts_with("/-");
            let start = self.lines[line.min(self.lines.len())..].iter();
            let first = start.take_while(|line| is_comment(line) || line.starts_with(' ')).count();
            let below = self.lines[(line + first).min(self.lines.len())..].iter();
            let below = below.take_while(|line| !line.trim().is_empty()).count();
            return vec![(String::new(), self.text(line..line + first + below))];
        };
        let own = &self.heads[at];
        let end = if at == 0 { None } else { self.heads.get(at + 1).map(|next| next.start) };
        let end = end.unwrap_or(self.lines.len());
        let mut found = vec![(String::new(), self.text(own.clone()))];
        // A constructor stands in what it is one of.
        let mut own: Vec<&Declared> =
            self.declared.iter().filter(|one| (own.end..end).contains(&one.lines.start)).collect();
        own.sort_by_key(|one| (one.lines.start, Reverse(one.lines.end)));
        let mut last = 0;
        for one in own {
            if one.lines.start >= last {
                found.push((one.name.clone(), one.said.clone()));
                last = one.lines.end;
            }
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MODULE: &str = "\
import Init

/-! # Boxes
RFC 9000, 3. -/

namespace Box

/-- A lid is \"blue\". -/
def lid := 1

/-! ## Sizes

RFC 9000, 4. -/

/-- Of a box. -/
structure Size where
  /-- How wide. -/
  wide : Nat
  high : Nat

-- They are small.
theorem small (s : Size) : s.wide = s.wide := by
  -- It is so.
  rfl

/-- Any two. -/
instance : Inhabited Size where
  default := ⟨1, 2⟩

/-! ## The end -/

def last := 2
end Box
";

    /// spec 004 FR25, spec 006 FR15: a comment is about the declaration that it stands in front of or in, and one at the head of a module or of a part of it about all of that; and what is read with a
    /// comment has another number when it is another one, wherever it stands.
    #[test]
    fn a_comment_has_its_lean() {
        let file = File::of("lean/Box.lean", MODULE);
        let line = |starts: &str| MODULE.lines().position(|line| line.trim().starts_with(starts)).unwrap();
        let names = |starts: &str| -> String {
            file.pieces(line(starts)).into_iter().map(|(name, _)| format!("[{name}]")).collect()
        };
        assert_eq!(names("/-- A lid"), "[Box.lid]");
        assert_eq!(names("/-- Of a box"), "[Box.Size]");
        assert_eq!(names("/-- How wide"), "[Box.Size.wide]");
        assert_eq!(names("-- They are small"), "[]");
        assert_eq!(names("-- It is so"), "[Box.small]");
        assert_eq!(names("/-! # Boxes"), "[][Box.lid][Box.Size][Box.small][Box.last]");
        assert_eq!(names("/-! ## Sizes"), "[][Box.Size][Box.small]");
        assert_eq!(names("/-! ## The end"), "[][Box.last]");
        let text = |starts: &str| file.pieces(line(starts)).remove(0).1;
        assert_eq!(
            text("/-- Any two"),
            "/-- Any two. -/\ninstance : Inhabited Size where\n  default := ⟨1, 2⟩"
        );
        assert!(text("-- They are small").ends_with("-- It is so.\n  rfl"));
        assert_eq!(text("/-! ## Sizes"), "/-! ## Sizes\n\nRFC 9000, 4. -/");
        let page = File::of("docs/a.md", "# One\n\n- Two.\n- Three.\n");
        assert_eq!(page.pieces(2), [(String::new(), "- Two.".to_string())]);

        let root = std::env::temp_dir().join(format!("units-beside-{}", std::process::id()));
        std::fs::create_dir_all(root.join("lean")).unwrap();
        let number = |text: &str, starts: &str| {
            std::fs::write(root.join("lean/Box.lean"), text).unwrap();
            let line = text.lines().position(|line| line.trim().starts_with(starts)).unwrap() + 1;
            Beside::of(&root).number(&format!("lean/Box.lean:{line}")).unwrap()
        };
        let own = |text: &str| number(text, "/-- A lid");
        let below = MODULE.replace("import Init\n", "import Init\nimport Std\n");
        assert_eq!(own(MODULE), own(&below));
        assert_eq!(own(MODULE), own(&MODULE.replace("last := 2", "last := 3")));
        assert_ne!(own(MODULE), own(&MODULE.replace("lid := 1", "lid := 2")));
        let head = |text: &str| number(text, "/-! # Boxes");
        assert_ne!(head(MODULE), head(&MODULE.replace("last := 2", "last := 3")));
        assert!(Beside::of(&root).at("lean/Gone.lean:1").is_err() && Beside::of(&root).at("lean").is_err());

        // The head of a module says nothing where a comment in it does, and each piece of Lean stands there once.
        std::fs::write(root.join("lean/Box.lean"), MODULE).unwrap();
        let beside = Beside::of(&root);
        let at = |starts: &str| format!("lean/Box.lean:{}", line(starts) + 1);
        let (head, part, lid) = (at("/-! # Boxes"), at("/-! ## Sizes"), at("/-- A lid"));
        let closest = |all: &[&String]| beside.closest(all.iter().map(|at| at.as_str())).unwrap().join(" ");
        assert_eq!(closest(&[&head, &lid, &part]), lid);
        assert_eq!((closest(&[&head, &part]), closest(&[&head])), (part.clone(), head.clone()));
        let mut shown = BTreeSet::new();
        let mut show = |at: &str| beside.show([at], "  ", &mut shown).unwrap();
        assert_eq!(show(&lid), format!("  @ {lid}\n  | /-- A lid is \"blue\". -/\n  | def lid := 1\n"));
        assert_eq!(show(&lid), format!("  @ {lid} (as above)\n"));
        assert!(!show(&head).contains("def lid"));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 006 FR15: what comments account for is signed by its name, a lane signs nothing that waits for nobody, and what is another one now waits again.
    #[test]
    fn what_is_accounted_for_is_signed() {
        let root = std::env::temp_dir().join(format!("units-signed-{}", std::process::id()));
        std::fs::create_dir_all(root.join("lean")).unwrap();
        std::fs::write(root.join("lean/Box.lean"), MODULE).unwrap();
        let line =
            |starts: &str| MODULE.lines().position(|line| line.trim().starts_with(starts)).unwrap() + 1;
        let one = |name: &str, words: &str, starts: &str| Accounted {
            name: name.into(),
            words: words.into(),
            by: [format!("lean/Box.lean:{}", line(starts))].into(),
        };
        let all = [one("3/1", "Blue.", "/-- A lid"), one("4/1", "Wide.", "/-- How wide")];
        let mut readings = Readings::default();
        let there: BTreeSet<String> = all.iter().map(|own| own.name.clone()).collect();
        let mut sign = |words: &[&str]| {
            let signed = Signed::of(words).unwrap();
            let is_named = |own: &str, name: &str| own.starts_with(name);
            Beside::of(&root).sign(&mut readings, &all, ("raster", &signed), is_named, &there)
        };
        assert!(sign(&["5"]).is_err());
        assert_eq!(sign(&["3"]).unwrap(), 1);
        assert!(sign(&["3"]).is_err());
        assert_eq!(sign(&["--but", "4/1"]).unwrap(), 0);
        assert_eq!(sign(&[]).unwrap(), 1);
        let unread = |all: &[Accounted]| Beside::of(&root).unread(&readings, all).unwrap().len();
        assert_eq!(unread(&all), 0);
        assert_eq!(unread(&[one("3/1", "Red.", "/-- A lid"), one("4/1", "Wide.", "/-- A lid")]), 2);

        // The same as a reader without marks is asked it.
        let ask = |readings: &str, asked: &[&str]| {
            std::fs::write(root.join("readings.txt"), readings).unwrap();
            Beside::of(&root).answer(Readings::at(&root).unwrap(), &all, asked)
        };
        let shown = ask("", &["show"]).unwrap();
        assert!(
            shown.starts_with("3/1 (waits for a second reader)\n  Blue.\n      @ lean/Box.lean:"),
            "{shown}"
        );
        assert!(shown.contains("\n4/1 (waits") && !ask("", &["show", "3"]).unwrap().contains("4/1"));
        let signed = ask("", &["sign", "raster", "--but", "4"]).unwrap();
        assert!(signed.lines().any(|line| line.starts_with("3/1 ") && line.ends_with(" raster")), "{signed}");
        assert!(!signed.contains("\n4/1 "));
        assert!(!ask(&signed, &["show"]).unwrap().contains("3/1"));
        assert!(ask(&signed, &["show", "3"]).unwrap().starts_with("3/1 (read)\n"));
        assert!(ask("", &["agree"]).is_err());
        std::fs::remove_dir_all(&root).unwrap();
    }
}
