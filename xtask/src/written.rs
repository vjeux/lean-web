//! What has become of the units of some texts from one commit to another (spec 006 FR14): what `units-first` judges a hand-off by, and what
//! `next --since` says of each lane. Units are compared by their names. A reader that takes a text apart in another way gives them other ones, and then nobody can
//! say of a unit that somebody wrote it: these are counted apart.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::coverage::{Listed, State, Texts, UNHELD, UNSEEN};
use crate::measures::Measures;
use crate::modules::Module;
use crate::repo::Repo;
use crate::tree::Tree;
use crate::{deps, generate, layout, stops};

/// What a unit of a text waits for that no crate reads begins with this.
const READER: &str = "a reader of ";

/// What a unit waits for that a reader takes by itself, a definition with a phrase or a block of IDL, as long as nothing of its text is transcribed. The first
/// entry of the text makes all of these count as written, and they are no work of anybody.
pub const FIRST_ENTRY: &str = "the transcription of its text";

/// Units by their texts and names, each with how far it is.
pub type Units<'a> = BTreeMap<(&'a str, &'a str), &'a State>;

pub fn by_name<'a>(units: impl IntoIterator<Item = &'a Listed>) -> Units<'a> {
    units.into_iter().map(|unit| ((unit.text.as_str(), unit.unit.as_str()), &unit.state)).collect()
}

/// The text that a file is work on: `css-values-4` for `spec-data/css-values-4/20240312/marks.txt`, in any part of the project. Who has read a text, what it is and its
/// license are no work on it, and neither is what a program writes about every text at once (`notation web lists`, `coverage --rules`), nor that a step that stopped does so no more.
pub fn text_of(path: &str) -> Option<&str> {
    let (text, rest) = layout::inside(path, "spec-data/")?.split_once('/')?;
    let file = rest.rsplit('/').next()?;
    let is_about = ABOUT.contains(&file) || file.starts_with("LICENSE");
    (!is_about).then_some(text)
}

const ABOUT: [&str; 6] =
    ["readings.txt", "about.txt", "missing.txt", stops::LIST, "dictionary.txt", "rules.txt"];

/// Where the Lean of each text is: below the modules that its entry in `xtask/measures.toml` names, or without one anywhere in the part of the project that the text is in.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Homes(BTreeMap<String, Vec<Home>>);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Home {
    Below(String),
    /// By its folder, `subprojects/raster/`.
    Part(String),
}

/// The texts of which a changed module cites a place that it did not cite before.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Cites {
    /// Those that it is about: units of them are written by its comments, and no file of `spec-data/` says so.
    pub own: BTreeSet<String>,
    /// All others. To cite a text is no work on it: VP9's own text names H.273 for what its colors mean, and so does its Lean.
    pub others: BTreeSet<String>,
}

impl Homes {
    pub fn of(repo: &Repo) -> Result<Homes> {
        let measures = Measures::of(&Tree::load(repo)?)?.unwrap_or_default();
        let texts = Texts::of(repo)?;
        let parts = texts.parts();
        let mut found = Homes::default();
        for (text, subsystem) in texts.names() {
            let of_entry = measures.lean_of(text, subsystem).unwrap_or_default();
            let homes = found.0.entry(text.to_string()).or_default();
            homes.extend(of_entry.iter().cloned().map(Home::Below));
            if homes.is_empty() {
                homes.extend(parts.get(text).cloned().map(Home::Part));
            }
        }
        Ok(found)
    }

    fn has(&self, text: &str, module: &Module) -> bool {
        self.0.get(text).into_iter().flatten().any(|home| match home {
            Home::Below(start) => {
                let rest = module.name.strip_prefix(start.as_str());
                rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
            }
            Home::Part(folder) => layout::part(&module.path).0 == folder,
        })
    }

    /// What a module of Lean cites that none of its versions before did. It is about a text when its first comment names that, or cites it more than any other where that names none, and
    /// when it is where the Lean of that text is. What a test cites is written nowhere.
    pub fn cites(&self, path: &str, before: &[String], now: &str) -> Cites {
        let module = Module::new(path, "");
        let is_module = path.ends_with(".lean") && layout::inside(path, "lean/").is_some();
        // What a generator writes is the work of who has changed that, or its data.
        if !is_module || deps::is_test(&module.name) || generate::is_generated(path) {
            return Cites::default();
        }
        let known: BTreeSet<_> = before.iter().flat_map(|old| units::Tree::cited_in(path, old)).collect();
        let new = units::Tree::cited_in(path, now).into_iter().filter(|place| !known.contains(place));
        let new: BTreeSet<String> = new.map(|(text, _)| text).collect();
        if new.is_empty() {
            return Cites::default();
        }
        let about = units::Tree::about(path, now);
        let (own, others) = new.into_iter().partition(|text| about.contains(text) && self.has(text, &module));
        Cites { own, others }
    }
}

/// How many units have moved, each in one of these ways.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Moved {
    /// They were to be written, and are written now; or their whole text was not there, and came with them.
    pub written: usize,
    /// They were written and did nothing, and something uses them now, or a theorem ties them to what runs (spec 006 FR17). Their Lean is no work of now.
    pub used: usize,
    /// They were to be written, and are left out now with their reasons.
    pub left_out: usize,
    /// They were to be written, and somebody says now that they ask for nothing, which nobody else has read yet.
    pub marked: usize,
    /// Of those that are written now, the ones of which a mark had said so already, and that somebody has held against the sentence since (spec 006 DEC-26).
    pub held: usize,
    /// They still wait, for less than before.
    pub waits_less: usize,
    /// Paragraphs that nobody had looked at, and that are to be written now.
    pub seen: usize,
    /// A reader takes them by itself, now that something of their text is transcribed.
    pub taken: usize,
    /// They were not there, and are written or left out: a reader takes their text apart in another way.
    pub new: usize,
    /// They were written, and are to be written again or not there any more.
    pub back: usize,
    /// Texts whose units all waited for somebody to read their kind of text, and that are read now.
    pub has_reader: usize,
    /// How many are to be written now, or do nothing yet.
    pub left: usize,
}

impl Moved {
    pub fn of(before: &Units<'_>, now: &Units<'_>) -> Moved {
        let mut moved = Moved::default();
        let was_there: BTreeSet<&str> = before.keys().map(|(text, _)| *text).collect();
        for (name, new) in now {
            match (before.get(name), new) {
                (Some(State::ToWrite(old)), State::Done | State::ReadOnce) => {
                    let is_taken = old.len() == 1 && old.contains(FIRST_ENTRY);
                    *(if is_taken { &mut moved.taken } else { &mut moved.written }) += 1;
                    moved.held += usize::from(old.contains(UNHELD));
                }
                // One that waits only for a caller in another text, or for a theorem that is to come, is written.
                (Some(State::ToWrite(_)), new) if new.is_to_come() => moved.written += 1,
                // Its Lean is there, and nothing uses it yet: it is no more written than before, and waits for less. `callers` refuses that of a library that a build of everything has, so these
                // are of one that is built by its name only, whose own reader says so (spec 006 FR17).
                (Some(State::ToWrite(_)), State::Unused { .. }) => moved.waits_less += 1,
                (Some(State::ToWrite(_)), State::LeftOut(_) | State::Undecided(_)) => moved.left_out += 1,
                (Some(State::ToWrite(_) | State::Unused { .. }), State::NothingYet) => moved.marked += 1,
                (Some(State::Unused { .. }), State::LeftOut(_)) => moved.left_out += 1,
                // Somebody had said that it asks for nothing, and it does something after all.
                (Some(State::NothingYet), State::Done | State::ReadOnce) => moved.written += 1,
                (Some(old), State::Done | State::ReadOnce) if old.is_unused() || old.is_to_come() => {
                    moved.used += 1;
                }
                // What used it is gone.
                (Some(State::Done | State::ReadOnce), State::Unused { .. }) if new.is_to_do() => {
                    moved.back += 1;
                }
                (Some(State::ToWrite(old)), State::ToWrite(new)) => {
                    // Whoever puts a mark there has looked at the paragraph. That it is done nobody has held against it yet, and so nothing waits for less.
                    if old.contains(UNSEEN) && !new.contains(UNSEEN) {
                        moved.seen += 1;
                    } else if new.len() < old.len() && new.is_subset(old) {
                        moved.waits_less += 1;
                    }
                }
                (Some(_), State::ToWrite(_)) => moved.back += 1,
                (None, State::Done | State::ReadOnce) if !was_there.contains(name.0) => moved.written += 1,
                (None, State::Done | State::ReadOnce | State::NothingYet | State::LeftOut(_)) => {
                    moved.new += 1
                }
                (None, State::Unused { .. }) if new.is_to_come() && !was_there.contains(name.0) => {
                    moved.written += 1;
                }
                (None, State::ToWrite(_) | State::Undecided(_) | State::Unused { .. }) | (Some(_), _) => {}
            }
        }
        let is_open = |state: &State| matches!(state, State::ToWrite(_));
        moved.back += before.iter().filter(|(name, old)| !is_open(old) && !now.contains_key(*name)).count();
        moved.left = now.values().filter(|state| state.is_to_do()).count();
        moved.has_reader = read_first(before, now);
        moved
    }
}

/// How many texts have a reader now that had none: all of their units waited for one, and none does.
fn read_first(before: &Units<'_>, now: &Units<'_>) -> usize {
    let waits = |state: &State| matches!(state, State::ToWrite(waits) if waits.iter().any(|what| what.starts_with(READER)));
    let texts = |units: &Units<'_>, is_unread: bool| -> BTreeSet<String> {
        let own = units.iter().filter(|(_, state)| waits(state) == is_unread);
        own.map(|((text, _), _)| text.to_string()).collect()
    };
    let (unread, read) = (texts(before, true), texts(before, false));
    let (still, now_read) = (texts(now, true), texts(now, false));
    unread
        .iter()
        .filter(|text| !read.contains(*text) && !still.contains(*text) && now_read.contains(*text))
        .count()
}

#[cfg(test)]
impl Homes {
    /// For tests: each text with the folder of its part, or with a module.
    pub fn at(all: &[(&str, &str)]) -> Homes {
        let home = |place: &str| {
            if place.ends_with('/') { Home::Part(place.into()) } else { Home::Below(place.into()) }
        };
        Homes(all.iter().map(|(text, place)| (text.to_string(), vec![home(place)])).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR1: to cite a text is no work on it. VP9's levels cite H.273 for what its colors mean, and the lane that has H.273 did nothing; the Lean of a text is work on it wherever its
    /// lane puts it.
    #[test]
    fn to_cite_a_text_is_no_work_on_it() {
        let homes = Homes::at(&[
            ("vp9-bitstream", "Codecs.Vp9"),
            ("h273", "subprojects/raster/"),
            ("rfc9110", "subprojects/net/"),
            ("rfc9113", "subprojects/net/"),
        ]);
        let of = |path: &str, before: &[&str], now: &str| {
            let before: Vec<String> = before.iter().map(|old| old.to_string()).collect();
            let Cites { own, others } = homes.cites(path, &before, now);
            let shown = |all: BTreeSet<String>| all.into_iter().collect::<Vec<_>>().join(" ");
            (shown(own), shown(others))
        };
        let cites = |own: &str, others: &str| (own.to_string(), others.to_string());
        let levels = "/-! # VP9's levels -/\n/-- By the numbers of ITU-T H.273, 8.3. -/ def a := 1";
        assert_eq!(of("subprojects/codecs/lean/Codecs/Vp9/Levels.lean", &[], levels), cites("", "h273"));
        let space = "subprojects/raster/lean/Raster/Space.lean";
        assert_eq!(
            of(space, &[], "/-! # Spaces of colors -/\n/-- ITU-T H.273, 8.3. -/ def a := 1"),
            cites("h273", "")
        );
        // The first comment says what a module is about, and what else it names is cited.
        let frames = "/-! # HTTP/2 (RFC 9113) -/\n/-- §6.2 -/ def a := 1\n/-- RFC 9110, 9.1 -/ def b := 1\n/-- RFC 9110, 9.2 -/ def c := 1";
        let http2 = "subprojects/net/lean/Net/Http2.lean";
        assert_eq!(of(http2, &[], frames), cites("rfc9113", "rfc9110"));
        // Of these, only what is new.
        let old = "/-! # HTTP/2 (RFC 9113) -/\n/-- §6.2 -/ def a := 1\n/-- RFC 9110, 9.1 -/ def b := 1";
        assert_eq!(of(http2, &[old], frames), cites("", "rfc9110"));
        assert_eq!(of(http2, &[old, frames], frames), cites("", ""));
        assert_eq!(of("subprojects/net/lean/Net/Http2Test.lean", &[], frames), cites("", ""));
        assert_eq!(of("subprojects/net/README.md", &[], frames), cites("", ""));
        // What a program has written of a text is no work on it.
        assert_eq!(of("subprojects/net/lean/Net/Gen/Http2.lean", &[], frames), cites("", ""));
    }

    /// spec 006 FR14: what somebody wrote is told from what a reader finds by itself, from what is left out, and from what is open again.
    #[test]
    fn units_move_in_one_way_each() {
        let waits = |what: &[&str]| State::ToWrite(what.iter().map(ToString::to_string).collect());
        let out = || State::LeftOut("spec 068 DEC-3".into());
        let unused = |lacks: &str| State::Unused { lacks: lacks.into(), is_read: true };
        let listed = |units: &[(&str, State)]| -> Vec<Listed> {
            let one = |(place, state): &(&str, State)| {
                let (text, unit) = place.split_once(':').unwrap();
                Listed {
                    text: text.into(),
                    unit: unit.into(),
                    subsystem: "Codecs".into(),
                    state: state.clone(),
                }
            };
            units.iter().map(one).collect()
        };
        let before = listed(&[
            ("a:1", waits(&["a table"])),
            ("a:2", waits(&["a table"])),
            ("a:3", waits(&["a table", "a formula"])),
            ("a:4", waits(&[UNSEEN])),
            ("a:5", waits(&[FIRST_ENTRY])),
            ("a:6", State::ReadOnce),
            ("a:7", State::Done),
            ("a:8", State::ReadOnce),
            ("a:9", waits(&["a table"])),
            ("a:12", waits(&["a table"])),
            ("a:13", waits(&[UNSEEN])),
            ("a:14", State::NothingYet),
            ("a:15", State::NothingYet),
            ("a:16", unused("a caller")),
            ("a:17", State::Undecided("a caller: b#1".into())),
            ("a:18", unused("a caller")),
            ("a:19", unused("a theorem")),
            ("a:20", State::Done),
            ("a:21", waits(&["a table"])),
            ("a:22", waits(&["a table"])),
            ("a:23", waits(&[UNHELD])),
            ("a:24", waits(&["a table"])),
            ("a:25", State::ReadOnce),
            ("b:x", waits(&["a reader of PDFs"])),
        ]);
        let now = listed(&[
            ("a:1", State::ReadOnce),
            ("a:2", out()),
            ("a:3", waits(&["a formula"])),
            ("a:4", waits(&["a sentence"])),
            ("a:5", State::ReadOnce),
            ("a:6", waits(&["a table"])),
            ("a:8", State::Done),
            ("a:9", waits(&["a figure"])),
            ("a:10", State::Done),
            ("a:11", waits(&["a table"])),
            ("a:12", State::Undecided("a caller: b#1".into())),
            // A mark that says that something asks for nothing writes nothing, and neither does who reads it.
            ("a:13", State::NothingYet),
            ("a:14", out()),
            ("a:15", State::ReadOnce),
            // What was written before and is used now is no work of now; what does nothing is not written, unless somebody says which theorem is to come, and only waits for less.
            ("a:16", State::ReadOnce),
            ("a:17", State::Done),
            ("a:18", unused("a caller")),
            ("a:19", State::NothingYet),
            ("a:20", unused("a caller")),
            ("a:21", unused("a theorem: spec 016 FR16")),
            ("a:22", unused("a theorem")),
            // A mark alone writes nothing. Whoever holds it against the sentence has written the unit, and where nothing holds it any more it is open again.
            ("a:23", State::ReadOnce),
            ("a:24", waits(&[UNHELD])),
            ("a:25", waits(&[UNHELD])),
            ("b:1", waits(&["a table"])),
            // A text that nobody had, with what is written of it.
            ("c:1", State::ReadOnce),
            ("c:2", out()),
        ]);
        let moved = Moved::of(&by_name(&before), &by_name(&now));
        let expected = Moved {
            written: 6,
            used: 2,
            held: 1,
            left_out: 1,
            marked: 2,
            waits_less: 2,
            seen: 1,
            taken: 1,
            new: 2,
            back: 4,
            has_reader: 1,
            left: 11,
        };
        assert_eq!(moved, expected);
        assert_eq!(Moved::of(&by_name(&now), &by_name(&now)), Moved { left: 11, ..Moved::default() });
    }
}
