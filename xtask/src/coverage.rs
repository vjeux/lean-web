//! `cargo xtask coverage` (spec 004 FR25): how much of every subsystem is done, counted from its texts. The crate that reads a kind
//! of text takes each apart into units, and a unit is transcribed when that crate finds nothing that it waits for. A text that no
//! crate reads yet has a unit for each of its sections, none of them done, so that nothing that is still to do is out of sight.
//!
//! A crate says in its `Cargo.toml` which texts it counts (`layout::Counts`). It is called once with all of them, at the root of the
//! checkout: `<package> coverage --input <text>=<directory> …`. It prints a line of JSON for each unit (`Unit`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use conformance::{Cause, NO_EDITION, NO_TEST, Reason, Status, Summary, grouped};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use units::UNDEFINED;
use units::marked::{MARKED, SECOND_OF_NOTHING};
use units::scope::{self, Line, Scope, Why};
use versions::{DEFAULT_SET, VersionSet, Versions};

use crate::answers::{Answers, Asked};
use crate::branches::ByTree;
use crate::callers::Unused;
use crate::citations::{Citation, citations};
use crate::cli::{Args, Verdict};
use crate::layout::{self, Counts, Crate};
use crate::map::{self, Row};
use crate::measures::{self, Gate};
use crate::programs::{self, Programs};
use crate::repo::{self, Repo};
use crate::seen::{self, Seen};
use crate::specs::{self, Entry, Spec};
use crate::tree::{self, Finding, Tree};
use crate::{
    branches, callers, commits, counts, fetch, generate, hold, own_suites, reach, second_tree, suites, texts,
    words,
};

/// What the specs do not say.
const WHOSE: &str = "xtask/coverage.toml";

/// What a unit waits for that nobody but its writer has read.
pub const SECOND_READER: &str = "a second reader";

/// What a paragraph waits for that nobody has looked at.
pub const UNSEEN: &str = "somebody to look at it";

/// How many of the constructs are shown when no subsystem is named.
const SHOWN: usize = 25;

/// `xtask/coverage.toml`.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Whose {
    /// Texts by their subsystem: an input, or `<input>/<path>` for a part of it.
    texts: BTreeMap<String, Vec<String>>,
    /// Texts that are several parts of an input, `<input>/<name>`, or the input itself where only these are its text, each with their paths in it.
    #[serde(default)]
    parts: BTreeMap<String, Vec<String>>,
    /// Inputs that are no texts, each with why. `<input>/<path>` is a part of one, or of several where the input has a `*`, and an input of which
    /// parts are texts stands for all the rest of it.
    no_text: BTreeMap<String, String>,
    /// Texts that are left out, each with why.
    left_out: BTreeMap<String, String>,
    /// Texts that are not pinned on purpose, by their titles, each with why.
    not_pinned: BTreeMap<String, String>,
    /// Texts that are sold and of which there is a private copy, by their titles, each with what is read of it: nobody can fetch them, so
    /// they are not pinned, and they are to be done like the others.
    #[serde(default)]
    held: BTreeMap<String, String>,
    /// Runs of a suite that are for another subsystem than the suite's own, by what they say, `<suite>: <reason>`, each with that subsystem.
    /// A commit before this one has no such table, and `coverage --check` reads its file.
    #[serde(default)]
    runs: BTreeMap<String, String>,
    /// Units of a text that are for another subsystem than the text's own, by that subsystem and the text. An empty list is for a text whose reader says of
    /// each unit whose it is.
    #[serde(default)]
    pub units: BTreeMap<String, BTreeMap<String, Vec<String>>>,
    /// Texts that are another one with changes in it, each with the inputs that have it without them: only the sections count that none of these
    /// has in the same file.
    #[serde(default)]
    copies: BTreeMap<String, Vec<String>>,
    /// Units that wait for a decision, by their text and their names there, in which `*` is any part, each with where the question stands: they are in a file of
    /// their own, `UNDECIDED`.
    #[serde(skip)]
    undecided: BTreeMap<String, BTreeMap<String, String>>,
    /// The sections that do not count, from the `spec-data/scope.txt` of every part of the project (`units::scope`), with the path of each, and what is wrong with their
    /// lines.
    #[serde(skip)]
    scope: Scoped,
    /// The sentences that somebody has looked at and that wait for their Lean (`seen.rs`).
    #[serde(skip)]
    seen: Seen,
}

/// The lines of all files that say which sections do not count.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Scoped {
    /// Of all files together, and each text's own file.
    lines: Scope,
    files: BTreeMap<String, String>,
    wrong: Vec<Finding>,
}

impl Scoped {
    fn of(tree: &Tree) -> Scoped {
        let mut all = Scoped::default();
        let place = format!("spec-data/{}", scope::FILE);
        for (path, text) in tree.files.iter().filter(|(path, _)| layout::part(path).1 == place) {
            let mut own = Scope::default();
            for (line, why) in own.add(text) {
                all.wrong.push(Finding::new(path, line, format!("{why} (spec 004 FR25)")));
            }
            all.lines.add(text);
            for line in own.lines() {
                // One text has its lines in one file, so that who reads one sees all of them.
                if let Some(other) =
                    all.files.insert(line.text.clone(), path.clone()).filter(|own| own != path)
                {
                    let what = format!("{} has lines in {other} too (spec 004 FR25)", line.text);
                    all.wrong.push(Finding::new(path, line.at, what));
                }
            }
        }
        all
    }

    fn find(&self, text: &str, line: usize, what: &str) -> Finding {
        let path = self.files.get(text).map_or(WHOSE, String::as_str);
        Finding::new(path, line, format!("{what} (spec 004 FR25)"))
    }

    /// What is wrong with reasons that name something: a decision, a text or a program that is not there, or that itself does not count, and a version that is pinned no
    /// more, so that the program has to be asked again. `is_decision` and `version` say what there is.
    fn wrong_reasons(
        &self,
        is_decision: &dyn Fn(&str, &str) -> bool,
        version: &dyn Fn(&str) -> Option<String>,
    ) -> Vec<Finding> {
        let wrong = |line: &Line| match &line.why {
            Why::Decision(spec, item) if !is_decision(spec, item) => {
                Some(format!("spec {spec} has no {item}"))
            }
            Why::Refused(program, asked) => match version(program) {
                None => Some(format!("external.toml has no program `{program}`")),
                Some(pinned) if pinned != *asked => {
                    Some(format!("{program} {pinned} is pinned now, and nobody has asked that one"))
                }
                Some(_) => None,
            },
            Why::Others(texts) => texts.iter().find_map(|other| match () {
                () if *other == line.text && self.lines.is_whole(other) => {
                    Some(format!("nothing of {other} counts, so that it says nothing for itself"))
                }
                () if version(other).is_none() => Some(format!("external.toml has no text `{other}`")),
                () if self.lines.is_whole(other) => Some(format!("{other}, which it names, counts nowhere")),
                () => None,
            }),
            _ => None,
        };
        let all = self.lines.lines().filter_map(|line| Some(self.find(&line.text, line.at, &wrong(line)?)));
        all.chain(self.wrong.iter().cloned()).collect()
    }

    /// The units of a text that do not count, each with why; and what is wrong: a line about a section that is not there, or a unit of such a section that something of ours
    /// is about, for then something does reach it.
    fn apply(&self, units: &mut [Unit]) -> Vec<Finding> {
        let mut found = Vec::new();
        let mut names: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for unit in units.iter() {
            let names = names.entry(&unit.text).or_default();
            names.push(&unit.unit);
            names.extend(unit.under.iter().map(String::as_str));
        }
        let names: Vec<(&str, Vec<&str>)> = names.into_iter().collect();
        let gone =
            processors::in_parallel(&names, |(text, units)| self.lines.gone(text, units.iter().copied()));
        for ((text, _), gone) in names.iter().zip(gone) {
            for (line, section) in gone {
                found.push(self.find(text, line, &format!("{text} has no `{section}`")));
            }
        }
        // Which line leaves each of them out takes longest, and changes nothing.
        let pieces: Vec<&[Unit]> = units.chunks(MANY_LINES).collect();
        let lines = processors::in_parallel(&pieces, |piece| -> Vec<Option<&scope::Line>> {
            let line = |unit: &Unit| {
                let about = if scope::is_a_correction(&unit.unit) { &unit.uses[..] } else { &[] };
                self.lines.of(&unit.text, &unit.unit, &unit.under, about)
            };
            piece.iter().map(line).collect()
        });
        let lines: Vec<Option<&scope::Line>> = lines.into_iter().flatten().collect();
        let mut ours: BTreeMap<(String, usize, String, String), usize> = BTreeMap::new();
        // How many units a text has, and which line leaves how many of them out.
        let mut whole: BTreeMap<String, (usize, BTreeMap<usize, usize>)> = BTreeMap::new();
        for (unit, line) in units.iter_mut().zip(lines) {
            let (count, by) = whole.entry(unit.text.clone()).or_default();
            *count += 1;
            let Some(line) = line else { continue };
            *by.entry(line.at).or_default() += 1;
            // A decision left it out before, or it turned out to ask for nothing.
            if unit.excluded.as_ref().is_some_and(|why| is_a_decision(why)) || unit.is_nothing() {
                continue;
            }
            // Whoever has marked it as something that asks for nothing has written nothing for it.
            let is_ours = unit.is_transcribed() || unit.is_read_once();
            if is_ours {
                let section = unit.unit.rsplit_once('/').filter(|_| is_a_part(&unit.unit));
                let section = section.map_or(unit.unit.as_str(), |(section, _)| section).to_string();
                let place = (unit.text.clone(), line.at, line.reason.clone(), section);
                *ours.entry(place).or_default() += 1;
                continue;
            }
            unit.excluded = Some(line.reason.clone());
            unit.waits.clear();
        }
        for ((text, line, reason, section), units) in ours {
            let what = format!(
                "{text}:{section} is said not to count, `{reason}`, and something of ours is about {} of it",
                if units == 1 { "one unit".to_string() } else { format!("{} units", grouped(units)) }
            );
            found.push(self.find(&text, line, &what));
        }
        // Whoever names sections and leaves out everything meant less, as by the title of a page, under which all of it stands.
        for (text, (count, by)) in whole {
            let most = by.iter().max_by_key(|(_, units)| **units);
            if let Some((line, _)) =
                most.filter(|_| by.values().sum::<usize>() == count && !self.lines.is_whole(&text))
            {
                let what = format!("nothing of {text} is left to count: `{text} only -: <why>` says that");
                found.push(self.find(&text, *line, &what));
            }
        }
        found
    }
}

/// A part of an input: a directory, a file, or a pattern for some of these.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Part {
    path: String,
    /// Whether the line that has it is about several inputs, `wasm*/document`: it says less than one about this input alone.
    is_of_several: bool,
}

impl Part {
    /// How closely it says what a file of the input is: by the characters that it has of its path, and then whether it is a path of this input and
    /// no pattern.
    fn closeness(&self, path: &str) -> Option<(usize, bool)> {
        let stars = self.path.matches('*').count();
        let is_there = self.path.is_empty() || is_in(path, &self.path);
        is_there.then(|| (self.path.len() - stars, stars == 0 && !self.is_of_several))
    }
}

/// A text of a subsystem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Text {
    /// The input, or `<input>/<path>` for a part of it.
    pub name: String,
    input: String,
    subsystem: String,
    /// Only what is there of the input.
    parts: Vec<Part>,
    /// The other parts of the input that are named: texts of their own, and what is none.
    others: Vec<Part>,
    /// That of the input.
    directory: PathBuf,
}

impl Text {
    /// Where its reader finds it.
    fn place(&self) -> PathBuf {
        match &self.parts[..] {
            [part] if !self.is_whole_input() && !part.path.contains('*') => self.directory.join(&part.path),
            _ => self.directory.clone(),
        }
    }

    fn is_whole_input(&self) -> bool {
        self.name == self.input
    }

    /// How closely it names a file that is in it.
    fn closeness(&self, path: &str) -> Option<(usize, bool)> {
        self.parts.iter().filter_map(|part| part.closeness(path)).max()
    }

    /// Whether a file is this text's: of all the parts that have it, the one that is named most closely has it. What is beside a text is none of it, unless a part is that file: some proposals
    /// are written in their `README.md`.
    fn has(&self, path: &str) -> bool {
        let is_of_another = |own| self.others.iter().any(|part| part.closeness(path) > Some(own));
        let is_named = self.parts.iter().any(|part| part.path == path);
        (is_named || !is_beside(path)) && self.closeness(path).is_some_and(|own| !is_of_another(own))
    }

    /// The paths of its files, in their order.
    fn files(&self) -> Result<Vec<String>> {
        Ok(files(&self.directory)?.into_iter().filter(|path| self.has(path)).collect())
    }
}

/// The kinds of units.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Algorithm,
    Definition,
    Requirement,
    Table,
    Production,
    Structure,
    /// Examples and test vectors.
    Data,
    /// A paragraph in which no word says that it asks for something, and that nobody has looked at yet. It can still define
    /// something, as "The supported property names are…" does. These count apart.
    Prose,
}

/// A unit of a text, as its reader prints it.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct Unit {
    /// The input that has it.
    text: String,
    /// Its name in the text.
    unit: String,
    /// None for a section of a text that nobody reads yet, and it may be left out where the unit is given up.
    kind: Option<Kind>,
    /// What has to be there first, the same words for the same construct in every text. Nothing when it is transcribed.
    #[serde(default)]
    waits: Vec<String>,
    /// The units that it calls or refers to: `5.1.3` of its own text, `fips180-4:6.4` of another.
    #[serde(default)]
    uses: Vec<String>,
    /// Why it is not to do: the decision that gives it up, or what the text says.
    excluded: Option<String>,
    /// The headings that it is under, by their ids, where its name does not say in which section it is.
    #[serde(default)]
    under: Vec<String>,
    /// Whose it is, where a text has units of several subsystems.
    subsystem: Option<String>,
}

impl Unit {
    fn is_transcribed(&self) -> bool {
        self.excluded.is_none() && self.waits.is_empty()
    }

    /// Whether it waits for nothing but a second reader, of itself or of what it calls (`a second reader of a helper`), and something is written for it.
    fn is_read_once(&self) -> bool {
        self.excluded.is_none()
            && !self.waits.is_empty()
            && !self.is_nothing_yet()
            && self.waits.iter().all(|what| what.starts_with(SECOND_READER))
    }

    /// Whether its own reader says that it is written and nothing uses it (`USER`), and then whether somebody else has read it. The Lean of a library that no build of everything has (`deps::is_apart`) is
    /// none that `callers` looks at, so nobody else can say so.
    fn is_used_by_nobody(&self) -> Option<bool> {
        let others: Vec<&String> = self.waits.iter().filter(|what| *what != USER).collect();
        let is_written = self.excluded.is_none()
            && others.len() < self.waits.len()
            && others.iter().all(|what| what.starts_with(SECOND_READER));
        is_written.then_some(others.is_empty())
    }

    /// Whether somebody says that it asks for nothing, and nobody else has read that yet.
    fn is_nothing_yet(&self) -> bool {
        self.excluded.is_none() && self.waits == [SECOND_OF_NOTHING]
    }

    /// Whether it is left out since it asks for nothing, and not by a decision.
    fn is_nothing(&self) -> bool {
        self.excluded.as_ref().is_some_and(|why| !is_a_decision(why))
    }

    /// Whether it is a paragraph that nobody has looked at yet. One that somebody has is a unit like any other.
    fn is_unseen(&self) -> bool {
        self.excluded.is_none()
            && self.kind == Some(Kind::Prose)
            && self.waits.iter().any(|what| what == UNSEEN)
    }
}

/// The units that wait for a decision (spec 006 FR16).
pub const UNDECIDED: &str = "xtask/undecided.toml";

/// What such a unit waits for begins with this, and goes on with where the question stands.
const DECISION: &str = "a decision: ";

/// Whether what leaves something out is a decision: `spec 063 DEC-3`.
fn is_a_decision(why: &str) -> bool {
    why.starts_with("spec ") && why.contains(" DEC-")
}

/// Whether something is left out since its section or its text does not count, and not since whoever looked at it found that it asks for nothing.
pub fn is_apart(why: &str) -> bool {
    is_a_decision(why) || scope::is_a_reason(why)
}

/// What a file waits for that no program reads begins with this.
pub const NO_READER: &str = "a reader of ";

/// How far a unit is, for who asks what is to be written (spec 006 FR14).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum State {
    Done,
    /// It waits for nothing but a second reader: it is written.
    ReadOnce,
    /// Somebody has marked it as something that asks for nothing, and nobody else has read that yet: there is nothing to write, and nothing is written.
    NothingYet,
    /// With why, or a paragraph that asks for nothing.
    LeftOut(String),
    /// With what it waits for.
    ToWrite(BTreeSet<String>),
    /// Nobody can write it before somebody has decided something, with where the question stands; or it is written and waits for a caller in another text, `a caller: …`. It is
    /// open, and its lane can do nothing for it.
    Undecided(String),
    /// It is written and does nothing (spec 006 FR17): nothing uses its Lean, `a caller`, or it is a relation that no theorem ties to what runs, `a theorem`, or
    /// `a theorem: spec 016 FR16` where a list says which requirement brings it. No reader can say so, for that is known only when all is built: `callers.rs` does. With
    /// whether somebody else has read it.
    Unused {
        lacks: String,
        is_read: bool,
    },
}

impl State {
    /// Whether its lane has something to do for it: nobody has written it, or it does nothing and nobody has said when it will.
    pub fn is_to_do(&self) -> bool {
        matches!(self, State::ToWrite(_)) || self.is_unused() && !self.is_to_come()
    }

    pub fn is_unused(&self) -> bool {
        matches!(self, State::Unused { .. })
    }

    /// Whether a mark is all that says that it is done: some Lean is there for it, and nothing holds that to its very sentence, no quotation beside it, not its number and no second reader (spec 006 DEC-26). It is not written, and what there is to do is to hold the two against
    /// each other. What else it waits for others have to do.
    pub fn is_marked(&self) -> bool {
        let is_of_others = |what: &String| {
            what.starts_with(SECOND_READER) || what.starts_with(USER) || what.starts_with(DEFINITION)
        };
        matches!(self, State::ToWrite(waits) if waits.contains(UNHELD) && waits.iter().all(|what| what == UNHELD || is_of_others(what)))
    }

    /// Whether nobody has written anything for it.
    pub fn is_to_write(&self) -> bool {
        matches!(self, State::ToWrite(_)) && !self.is_marked()
    }

    /// Whether it is written, and what makes it do something has its place: a unit of another text, or a theorem that is still to be proved.
    pub fn is_to_come(&self) -> bool {
        match self {
            State::Undecided(what) => what.starts_with(CALLER),
            State::Unused { lacks, .. } => lacks.contains(": "),
            _ => false,
        }
    }

    /// Whether nobody but the one who has written it, or marked it, has read it.
    pub fn is_unread(&self) -> bool {
        matches!(self, State::ReadOnce | State::NothingYet | State::Unused { is_read: false, .. })
            || self.is_marked()
    }

    /// How much is there of it: nothing, what waits for its caller in another text, or all of it, whether something uses it or not.
    fn how_written(&self) -> u8 {
        match self {
            State::Done | State::ReadOnce | State::Unused { .. } => 2,
            _ => u8::from(self.is_to_come()),
        }
    }
}

impl Unit {
    fn state(&self) -> State {
        if let Some(asked) = self.waits.iter().find_map(|what| what.strip_prefix(DECISION)) {
            return State::Undecided(asked.to_string());
        }
        match &self.excluded {
            Some(why) => State::LeftOut(why.clone()),
            None if self.waits.is_empty() => State::Done,
            None if self.is_nothing_yet() => State::NothingYet,
            None if self.is_read_once() => State::ReadOnce,
            None => match (self.is_used_by_nobody(), self.caller()) {
                (Some(is_read), _) => State::Unused { lacks: USER.to_string(), is_read },
                (None, Some(caller)) => State::Undecided(caller.to_string()),
                (None, None) => State::ToWrite(self.waits.iter().cloned().collect()),
            },
        }
    }

    /// What another text has to bring, when it waits for nothing else but a second reader: who calls it, or the definition of what our steps call.
    fn caller(&self) -> Option<&str> {
        let is_of_others = |what: &str| what.starts_with(CALLER) || what.starts_with(DEFINITION);
        let is_other = |what: &&String| !is_of_others(what) && !what.starts_with(SECOND_READER);
        let first = self.waits.iter().find(|what| is_of_others(what))?;
        self.waits.iter().find(is_other).is_none().then_some(first)
    }
}

/// What an operation waits for that no algorithm calls yet, and of which its text says who has to: `a caller: html#update-the-rendering`.
pub const CALLER: &str = "a caller: ";

/// What a unit waits for whose mark nobody has held against the sentence.
pub const UNHELD: &str = MARKED;

/// What its Lean waits for that nothing uses, and a relation that no theorem ties to what runs (`State::Unused`).
pub const USER: &str = "a caller";
pub const THEOREM: &str = "a theorem";

/// What an operation waits for that the steps of one text call and that another one of ours defines: `a definition of another text: dom#in-a-document`.
pub const DEFINITION: &str = "a definition of another text: ";

/// How many units there are, and how many of them are done.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Count {
    units: usize,
    /// Only a second reader is missing of what is written; and of what one agent says to ask for nothing.
    read_once: usize,
    nothing_yet: usize,
    /// A mark says that it is done, and nobody has held that against the sentence.
    marked: usize,
    transcribed: usize,
    /// Those of them that call nothing that is not transcribed, and neither does what they call.
    closed: usize,
    /// Those of them whose reader does not say what a unit calls, so that nobody knows whether they are closed.
    unknown: usize,
    /// Not to do, with the reason: a decision gives it up, or the text says that it asks for nothing.
    left_out: usize,
    /// Sections of texts that no crate reads.
    unread: usize,
    /// Those that are written and that nothing uses, and the relations that no theorem ties to what runs. They are neither read once nor transcribed.
    unused: usize,
    untied: usize,
    /// Paragraphs that nobody has looked at. They are in none of the others.
    prose: usize,
}

impl Count {
    fn add(&mut self, other: Count) {
        self.units += other.units;
        self.read_once += other.read_once;
        self.nothing_yet += other.nothing_yet;
        self.marked += other.marked;
        self.transcribed += other.transcribed;
        self.closed += other.closed;
        self.unknown += other.unknown;
        self.left_out += other.left_out;
        self.unread += other.unread;
        self.unused += other.unused;
        self.untied += other.untied;
        self.prose += other.prose;
    }

    /// What is written of all that counts, as `progress` has it: what waits only for a second reader is, and neither what does nothing nor what has only a mark; what nobody has looked at counts, for some of it asks for something. What asks for nothing does not count, also where only one
    /// agent says so, and has columns of its own.
    fn share(&self) -> f64 {
        let written = self.transcribed + self.read_once;
        let all = self.units - self.left_out - self.nothing_yet + self.prose;
        if all == 0 { 0.0 } else { 100.0 * written as f64 / all as f64 }
    }

    /// The cells of a table.
    fn cells(&self) -> String {
        let closed = match (self.closed, self.unknown) {
            (closed, 0) => grouped(closed),
            (0, _) => "not known".to_string(),
            (closed, unknown) => format!("{}, {} not known", grouped(closed), grouped(unknown)),
        };
        format!(
            "{} | {} ({:.1} %) | {} | {} | {closed} | {} | {} | {} | {} | {} | {} | {}",
            grouped(self.units),
            grouped(self.transcribed + self.read_once),
            self.share(),
            grouped(self.read_once),
            grouped(self.transcribed),
            grouped(self.marked),
            grouped(self.unused),
            grouped(self.untied),
            grouped(self.left_out),
            grouped(self.nothing_yet),
            grouped(self.unread),
            grouped(self.prose)
        )
    }
}

/// What there is and what is done.
pub struct Counted {
    rows: Vec<Row>,
    /// Each with the name of its subsystem.
    units: Vec<(String, Unit)>,
    is_closed: Vec<bool>,
    /// The texts that no crate reads.
    unread: BTreeSet<String>,
    /// The texts whose reader does not say what a unit calls.
    without_calls: BTreeSet<String>,
    /// The texts that `xtask/coverage.toml` leaves out as a whole.
    left_out: BTreeSet<String>,
    /// What is wrong with the lines that say which sections do not count.
    wrong: Vec<Finding>,
    /// What is written and does nothing, as somebody has found it who had everything built (`callers.rs`). `coverage --check` goes without it: that is no unit that was lost.
    unused: Option<Unused>,
}

pub fn coverage(repo: &Repo, args: &Args) -> Result<Verdict> {
    // Comments of generated modules count too, and a generator that has changed has to write them first.
    generate::write_silently(repo)?;
    if let Some(file) = args.value("counts") {
        ensure!(args.positional.is_empty() && !args.flag("check"), "`--counts` is about every text");
        let known = Known::of(repo)?;
        let (counted, _) = known.count(repo, &readers_in(&known.tree)?, &of_this(repo))?;
        write(Path::new(file), &Tally::of(repo, &known, &counted)?)?;
        return Ok(Verdict::Pass);
    }
    if args.flag("share") {
        ensure!(args.positional.is_empty() && !args.flag("check"), "`--share` is about every text");
        return share(repo, args.value("by"));
    }
    if args.flag("check") {
        ensure!(args.positional.is_empty(), "`--check` is about every text");
        let base = args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))?;
        return check(repo, &base);
    }
    let known = Known::of(repo)?;
    if let Some(verdict) = of_one_text(repo, args, &known)? {
        return Ok(verdict);
    }
    for name in &args.positional {
        let is_one = known.rows.iter().any(|row| row.subsystem == *name);
        let all: Vec<String> = known.rows.iter().map(|row| format!("`{}`", row.subsystem)).collect();
        ensure!(is_one, "no subsystem `{name}`: there are {}", all.join(", "));
    }
    known.has_what_can_be_fetched(|text| {
        args.positional.is_empty() || args.positional.contains(&text.subsystem)
    })?;
    let no_text = no_text(&known)?;
    let (counted, mut wrong) = known.count(repo, &readers_in(&known.tree)?, &of_this(repo))?;
    let counted = Counted { unused: Unused::at(repo, "HEAD")?, ..counted };
    let verdict = tree::report("coverage", &mut wrong);
    if args.flag("gates") {
        // Only how far each subsystem's texts are through the five gates, a line for each subsystem.
        let explains = Explains::of(&known.tree);
        let gate = Gate::of(repo, &known.tree, &explains)?;
        let mut units: Vec<Listed> = counted.listed().collect();
        counted.unused.iter().for_each(|unused| unused.say_of(&mut units));
        let shown = gate.show(&units, &args.positional);
        let table: Vec<&str> = shown
            .lines()
            .take_while(|line| !line.starts_with("What ") && !line.starts_with("Suites "))
            .collect();
        println!("{}", table.join("\n").trim_end());
        return Ok(verdict);
    }
    print!("{}", counted.show(&args.positional, &known.there));
    let set = known.versions.set(DEFAULT_SET)?;
    let explains = Explains::of(&known.tree);
    let suites = expected(repo, &known, set, &args.positional)?;
    let left: Vec<Left> = known
        .rows
        .iter()
        .filter(|row| args.positional.is_empty() || args.positional.contains(&row.subsystem))
        .map(|row| Left::of(row, &counted, &known, &explains, &suites))
        .collect();
    print!("{}", what_is_left(left, !args.positional.is_empty()));
    let gate = Gate::of(repo, &known.tree, &explains)?;
    let mut units: Vec<Listed> = counted.listed().collect();
    counted.unused.iter().for_each(|unused| unused.say_of(&mut units));
    print!("{}", gate.show(&units, &args.positional));
    println!("\n{}", what_does_nothing(counted.unused.as_ref()));
    for row in known.rows.iter().filter(|row| args.positional.contains(&row.subsystem)) {
        print!("{}", as_meant(&row.subsystem, &not_passing(row, &known.whose, &explains, &suites, true)));
    }
    if !known.gone.is_empty() {
        println!("\nNot here, and so not counted, and nothing that calls them is closed:");
        known.how_to_get().iter().for_each(|line| println!("- {line}"));
    }
    print!("{}", not_pinned(&counted.rows, &known.about, &known.whose, &args.positional));
    if args.positional.is_empty() {
        println!("\nWhat is there beside the texts of an input, and why it is none:");
        for (name, files) in no_text {
            println!("- {name}, {} files: {}", grouped(files), known.whose.no_text[&name]);
        }
        println!("\n{}", of_suites(&suites));
    }
    Ok(verdict)
}

/// The line under a table that has what nothing uses and what no theorem ties to what runs in columns of their own (spec 006 DEC-21): of which commit that is, and why less counts as
/// written than before Dec 31 2026.
pub fn what_does_nothing(unused: Option<&Unused>) -> String {
    match unused {
        Some(unused) => format!(
            "What is written and does nothing yet is as it was at {}, for that takes all of the Lean built: no branch is counted so. Until Dec 31 2026 it counted as written, and nobody has lost anything \
             since: it is to be done, by a program that uses it, or a theorem that ties it to what runs (spec 006 FR17). `cargo xtask callers <text>` names each such unit.",
            unused.commit()
        ),
        None => "Nobody has found here what is written and does nothing: `cargo xtask callers` does, where all of the Lean is built (spec 006 FR17). It is among what is written.".to_string(),
    }
}

/// What a checkout says of its texts, before anybody reads them.
pub struct Known {
    /// Where what readers say of the commit that is checked out is kept, when that is a branch's (`branches.rs`).
    pub keeps: Option<Keeps>,
    pub tree: Tree,
    rows: Vec<Row>,
    pub versions: Versions,
    about: BTreeMap<u16, texts::About>,
    pub whose: Whose,
    /// The texts that are here, and those that are not.
    pub there: Vec<Text>,
    gone: Vec<Text>,
}

impl Known {
    pub fn of(repo: &Repo) -> Result<Known> {
        Known::with(repo, Whose::of(repo)?)
    }

    fn with(repo: &Repo, whose: Whose) -> Result<Known> {
        let tree = Tree::load(repo)?;
        let versions = Versions::load(&repo.root)?;
        let set = versions.set(DEFAULT_SET)?;
        let seen = Seen::of(&tree, &|name| set.version(name).ok().map(str::to_string));
        let whose = Whose { scope: Scoped::of(&tree), seen, ..whose };
        let rows = map::rows(&tree)?;
        let about = texts::of_specs(repo)?;
        let texts = whose_is_each(&rows, &about, &versions, versions.set(DEFAULT_SET)?, &whose)?;
        // An older copy of a text that nobody can fetch is none.
        let is_old = |text: &Text| {
            matches!(versions.set(DEFAULT_SET).map(|set| set.if_there(&text.input)), Ok(Ok(None)))
        };
        let (there, gone) =
            texts.into_iter().partition(|text: &Text| text.directory.is_dir() && !is_old(text));
        Ok(Known { keeps: None, tree, rows, versions, about, whose, there, gone })
    }

    /// The same checkout for the readers of another one. In which files of a text nothing is depends on who reads them, so that one says it, for
    /// every input that has texts in both, and the same version.
    pub fn read_by(self, repo: &Repo, readers: &Known) -> Result<Known> {
        let (own, theirs) = (self.versions.set(DEFAULT_SET)?, readers.versions.set(DEFAULT_SET)?);
        let has_texts = |known: &Known, input: &str| {
            known.there.iter().chain(&known.gone).any(|text| text.input == input)
        };
        let is_same = |input: &str, version: &str| {
            theirs.version(input).is_ok_and(|other| other == version)
                && has_texts(&self, input)
                && has_texts(readers, input)
        };
        let same = own.own().filter(|(input, version, _)| is_same(input, version));
        let whose = self.whose.with_files_of(&readers.whose, &same.map(|(input, ..)| input).collect());
        Known::with(repo, whose)
    }

    /// An error when one of these texts is not here and `fetch` could bring it.
    fn has_what_can_be_fetched(&self, is_asked: impl Fn(&Text) -> bool) -> Result<()> {
        let needed =
            self.gone.iter().filter(|text| is_asked(text) && !may_be_gone(&self.versions, &text.input));
        let needed: Vec<&str> = needed.map(|text| text.input.as_str()).collect();
        ensure!(needed.is_empty(), "not here: `cargo xtask fetch {}`", needed.join(" "));
        Ok(())
    }

    /// The inputs whose texts are not here, each with what to do to have it.
    fn how_to_get(&self) -> Vec<String> {
        let inputs: BTreeSet<&str> = self.gone.iter().map(|text| text.input.as_str()).collect();
        inputs
            .into_iter()
            .filter_map(|name| Some(format!("{name}: {}", self.how_to_get_one(name)?)))
            .collect()
    }

    fn how_to_get_one(&self, name: &str) -> Option<String> {
        let (_, input) = self.versions.inputs().find(|(own, _)| *own == name)?;
        Some(versions::to_get(name, input.versions.values().last()?))
    }

    /// The texts that have units of another subsystem, and of which `units` does not say so. Who asks for the units of a subsystem would not have them.
    fn unsaid(&self, counted: &Counted) -> Vec<String> {
        unsaid(&self.whose, &self.there, counted)
    }

    /// A text that is here with the crate that counts its units.
    fn reader_of<'a>(&'a self, all: &'a [Reader], name: &str) -> Result<(&'a Text, &'a Reader)> {
        if let Some(text) = self.gone.iter().find(|text| text.name == name) {
            bail!("{name} is not here: {}", self.how_to_get_one(&text.input).context("it is no input")?);
        }
        let text = self.there.iter().find(|text| text.name == name);
        let text = text.with_context(|| format!("no text `{name}` in external.toml"))?;
        let (of_each, _) = readers(all, std::slice::from_ref(text), files_of)?;
        let reader = of_each.iter().find(|(_, own)| !own.is_empty()).map(|(reader, _)| *reader);
        Ok((text, reader.with_context(|| format!("no crate reads {name}"))?))
    }

    /// The texts that `--show <text> …` is about, each with the units that are asked for: `x690 8.1.3 8.1.4`, or `x690:8.1.3 x680:8 x680:9`, as messages have it. A name can have such a sign itself, so what
    /// stands in front of it has to be a text.
    fn texts_asked<'a>(&self, first: &'a str, more: &'a [String]) -> Result<Vec<(&'a str, Vec<&'a str>)>> {
        let is_text = |name: &str| self.there.iter().chain(&self.gone).any(|text| text.name == name);
        let apart = |word: &'a str| match word.split_once(':') {
            Some((text, unit)) if is_text(text) => (Some(text), Some(unit)),
            _ if is_text(word) => (Some(word), None),
            _ => (None, Some(word)),
        };
        let (Some(text), unit) = apart(first) else {
            bail!("no text `{}` in external.toml", first.split(':').next().unwrap_or(first))
        };
        let mut found: Vec<(&str, Vec<&str>)> = vec![(text, unit.into_iter().collect())];
        let mut last = text;
        for word in more {
            let (text, unit) = apart(word);
            // A unit without a text is of the one that was named last.
            let text = text.unwrap_or(last);
            last = text;
            match found.iter_mut().find(|(own, _)| *own == text) {
                Some((_, units)) => units.extend(unit),
                None => found.push((text, unit.into_iter().collect())),
            }
        }
        Ok(found)
    }

    /// What the reader of a text says to `<command> <text> <word> …`: the crate that counts its units.
    fn ask_of(&self, repo: &Repo, command: &str, name: &str, words: &[&str]) -> Result<String> {
        let all = readers_in(&self.tree)?;
        let (text, reader) = self.reader_of(&all, name)?;
        self.has_the_command(reader, command, name)?;
        let mut program = program_of(repo, &reader.package)?.command(&reader.package);
        program.args([command, name]).args(words);
        ask(program, self.versions.set(DEFAULT_SET)?, reader, &[text])
    }

    /// Whether a reader has a command about one text: it has all of them from `units::run`, and so has one that reads texts whole, from `Units::answer` of `rfc-text`. Another one without marks has `show` and
    /// `sign` from `Beside::answer` or its own in place of them. An older one has others, and what it says of these explains nothing.
    fn has_the_command(&self, reader: &Reader, command: &str, name: &str) -> Result<()> {
        let sources = self.tree.under(&reader.directory, ".rs");
        let is_for_a_reader = ["show", "sign"].contains(&command);
        let has_it = |text: &str| {
            ["units::run", "units::of_reading("].iter().any(|call| text.contains(call))
                || is_for_a_reader
                    && ["beside.answer(", "(\"show\" | \"sign\")"].iter().any(|own| text.contains(own))
        };
        let has_them = sources.into_iter().any(|(_, text)| has_it(text));
        let others = match reader.package.as_str() {
            "notation" => format!("`notation web units {name} [<unit> …]` shows its sentences"),
            package => format!("`{package}` alone says which it has"),
        };
        ensure!(has_them, "{} reads {name}, and has other commands: {others}", reader.package);
        Ok(())
    }

    /// Where a file that is made of a text goes, `spec-data/<text>/<version>/<file>`: where it is already, or in the part of the project that has the
    /// spec of its subsystem. Who has read the marks of a text stands beside these.
    fn place_of(&self, name: &str, file: &str) -> Result<String> {
        let version = self.versions.set(DEFAULT_SET)?.version(name)?;
        let inside = |file: &str| format!("spec-data/{name}/{version}/{file}");
        let of_marks = if ["readings.txt", seen::FILE].contains(&file) { "marks.txt" } else { file };
        let is_there = |path: &&String| layout::part(path).1 == inside(of_marks);
        if let Some(path) = self.tree.files.keys().find(is_there) {
            return Ok(format!("{}{}", layout::part(path).0, inside(file)));
        }
        let subsystem = self.there.iter().find(|text| text.name == name).map(|text| &text.subsystem);
        let row = self.rows.iter().find(|row| Some(&row.subsystem) == subsystem);
        let specs = specs::read(&self.tree).0;
        let spec = row.and_then(|row| row.specs.iter().find_map(|spec| specs.get(spec)));
        let spec = spec.with_context(|| format!("no spec is about {name}"))?;
        Ok(format!("{}{}", layout::part(&spec.path).0, inside(file)))
    }

    /// Refuse to write marks for a text whose words may not be here before it has the file of its rules: its reader knows by that file alone to put none of them under a mark.
    fn has_places(&self, repo: &Repo, name: &str) -> Result<()> {
        let text = self.there.iter().find(|text| text.name == name);
        let input = text.with_context(|| format!("no text `{name}` is here"))?.input.as_str();
        if words::may_be_quoted(repo, &self.versions, input)? {
            return Ok(());
        }
        let rules = self.place_of(name, "rules.txt")?;
        needs_rules(name, &rules, repo.path(&rules).is_file())
    }

    /// Take the signatures away of marks that are there no more, once the file of the marks is written: what somebody has read of them is about nothing now. Says how many
    /// went.
    fn forget_readings(&self, repo: &Repo, name: &str) -> Result<Option<String>> {
        let path = self.place_of(name, "readings.txt")?;
        let Ok(before) = std::fs::read_to_string(repo.path(&path)) else { return Ok(None) };
        let now = self.ask_of(repo, "readings", name, &[])?;
        let gone = before.lines().count().saturating_sub(now.lines().count());
        if gone == 0 {
            return Ok(None);
        }
        write_file(repo, &path, &now)?;
        Ok(Some(format!("{path}: {} readings of marks that are there no more went, too", grouped(gone))))
    }

    /// How many lines a file of marks or of readings has, and how many of these it had not before.
    fn how_many(&self, path: &str, now: &str) -> Vec<String> {
        let lines = |text: &str| -> BTreeSet<String> {
            let is_one = |line: &&str| !line.starts_with(['#', ' ']) && !line.is_empty();
            text.lines().filter(is_one).map(str::to_string).collect()
        };
        let (now, before) = (lines(now), lines(self.tree.files.get(path).map_or("", String::as_str)));
        let (new, gone) = (now.difference(&before).count(), before.difference(&now).count());
        vec![format!("{path}: {} lines, {} new and {} gone", grouped(now.len()), grouped(new), grouped(gone))]
    }

    /// How much is in the file of the rules of a text, and which units are other ones than in the file that is there. Who has written down
    /// something of these has to look at them.
    fn what_rules_change(&self, name: &str, path: &str, rules: &str) -> Vec<String> {
        let is_line = |line: &&str| !line.starts_with('#');
        let now: BTreeSet<&str> = rules.lines().filter(is_line).collect();
        let units = now.iter().filter(|line| line.contains("\tall\t")).count();
        let mut found = vec![format!("{path}: {units} units with {} rules", now.len() - units)];
        let before = self.tree.files.get(path).map_or("", String::as_str);
        let others = before.lines().filter(is_line).filter(|line| !now.contains(line));
        let others: BTreeSet<&str> = others.filter_map(|line| line.split('\t').next()).collect();
        let is_there = |unit: &str| now.iter().any(|line| line.split('\t').next() == Some(unit));
        found.extend(others.iter().map(|unit| match is_there(unit) {
            true => {
                format!(
                    "{unit} is another one now: `cargo xtask coverage --show {name}:{unit}` has who names it"
                )
            }
            false => format!("{unit} is gone"),
        }));
        found
    }

    /// The units of every text that is here, each by its reader, whose program `start` starts, and what the readers say is wrong.
    pub fn count(
        &self,
        repo: &Repo,
        readers: &[Reader],
        start: &Start<'_>,
    ) -> Result<(Counted, Vec<Finding>)> {
        self.count_with(repo, readers, (start, &self.tree), &mut |_, _, why| Err(why))
    }

    /// The same, with the tree that the readers are built from, and what to do when one cannot read its texts: when that is no error, they have no units.
    pub fn count_with(
        &self,
        repo: &Repo,
        readers: &[Reader],
        (start, sources): (&Start<'_>, &Tree),
        cannot: &mut Cannot<'_>,
    ) -> Result<(Counted, Vec<Finding>)> {
        let set = self.versions.set(DEFAULT_SET)?;
        let to_ask = ToAsk {
            repo,
            tree: &self.tree,
            versions: &self.versions,
            sources,
            start,
            keeps: self.keeps.as_ref(),
        };
        let (units, mut wrong) =
            read(readers, set, &self.there, &self.whose, &files_of_rules(&self.tree), &to_ask, cannot)?;
        let counted = Counted::new(self.rows.clone(), units, &self.there, &self.whose);
        let counted = counted.with_context(|| format!("counting in {}", repo.root.display()))?;
        wrong.extend(counted.wrong.iter().cloned());
        let specs = specs::read(&self.tree).0;
        let is_decision = |spec: &str, item: &str| {
            let item = item.strip_prefix("DEC-").and_then(|number| number.parse().ok());
            let spec = spec.parse().ok().and_then(|number: u16| specs.get(&number));
            spec.zip(item).is_some_and(|(spec, item)| spec.decisions.contains(&item))
        };
        let version = |name: &str| Some(set.version(name).ok()?.to_string());
        wrong.extend(self.whose.scope.wrong_reasons(&is_decision, &version));
        Ok((counted, wrong))
    }
}

/// A unit of a text, and how far it is.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Listed {
    pub text: String,
    pub unit: String,
    pub subsystem: String,
    pub state: State,
}

/// How far every unit is, and the texts that were not there: nobody knows it of theirs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Listing {
    pub units: Vec<Listed>,
    pub gone: BTreeSet<String>,
    /// What each text lacks besides its units (spec 006 FR16). A commit from before there were entries of what measures them says nothing of any.
    pub measured: measures::All,
    /// What each entry is asked for.
    pub asked: measures::Asked,
}

/// What a commit has, counted by its own program as for `coverage --check`; none when that does not say it yet.
pub fn listed_at(repo: &Repo, commit: &str) -> Result<Option<Listing>> {
    let commit = format!("{commit}^{{commit}}");
    let commit = repo::output(repo.command("git").args(["rev-parse", "--verify", &commit]))?;
    let start = |tree: &Repo| programs::tools(repo, tree);
    let count: &Counting<'_> = &|commit, tree, kept| by_itself(commit, tree, kept, &start);
    Ok(at_base(repo, commit.trim(), count)?.listed())
}

/// The same with the texts that count by other parts since: those that have got their first marks, and all RFCs and PDFs where the base still counted a text without marks
/// by its sections. Nobody would find their names among the units of that commit's own count.
pub fn listed_as_here(repo: &Repo, commit: &str, listing: Listing) -> Result<Listing> {
    let known = Known::of(repo)?;
    let texts = first_marks(repo, &known.tree, commit)?;
    let is_of_sections = is_of_sections(repo, commit)?;
    let mut readers: BTreeMap<String, String> = BTreeMap::new();
    if is_of_sections {
        let all = readers_in(&known.tree)?;
        for (reader, own) in self::readers(&all, &known.there, files_of)?.0 {
            readers.extend(own.into_iter().map(|text| (text.name.clone(), reader.package.clone())));
        }
    }
    let is_asked = |name: &str| {
        let reader = readers.get(name).map(String::as_str);
        texts.contains_key(name) || reader.is_some_and(|reader| OF_SENTENCES.contains(&reader))
    };
    if texts.is_empty() && !is_of_sections {
        return Ok(listing);
    }
    let none = AllDone::new();
    let again = by_ours(repo, &Programs::build(repo)?, &known, commit, (&none, &none), &is_asked)?;
    let mut units: Vec<Listed> = listing.units.into_iter().filter(|unit| !is_asked(&unit.text)).collect();
    units.extend(again.listed().unwrap_or_default().units);
    Ok(Listing { units, ..listing })
}

/// A number for the inputs that a checkout has, of those that it pins.
pub fn inputs_there(repo: &Repo) -> Result<String> {
    let versions = Versions::load(&repo.root)?;
    let mut hash = Sha256::new();
    for (name, input) in versions.inputs() {
        for version in input.versions.keys() {
            let there = versions::stamp(&versions.directory(name, version)).unwrap_or_default();
            hash.update(format!("{name} {version} {there}\n"));
        }
    }
    Ok(hash.finalize().iter().take(16).map(|byte| format!("{byte:02x}")).collect())
}

/// The texts that lanes have counted themselves and given to everybody, for nobody else has them (`coverage --share --by <lane>`): each with the lane, when that was,
/// and its units.
pub fn given_by_lanes(
    repo: &Repo,
    is_lane: &dyn Fn(&str) -> bool,
) -> Result<Vec<(String, u64, Vec<Listed>)>> {
    let mut found = Vec::new();
    for (lane, time, text) in counts::of_lanes(repo)?.into_iter().filter(|(lane, ..)| is_lane(lane)) {
        let counts = Tally::read(&text).with_context(|| format!("reading what {lane} has counted"))?;
        found.push((lane, time, counts.listed().map(|listed| listed.units).unwrap_or_default()));
    }
    Ok(found)
}

/// What this checkout has of the texts that are asked for: as `coverage --check` has kept it of the same tree, or counted now, by the readers of these alone.
pub fn listed_here(repo: &Repo, texts: &Texts, is_asked: &dyn Fn(&str, &str) -> bool) -> Result<Listing> {
    let kept = kept(repo, "HEAD^{tree}")?;
    if repo.is_clean()? && kept.is_file() {
        let counts = read_counts(&kept)?;
        let is_all = !has_come(repo, "HEAD", &counts.gone)?;
        if let Some(listed) = counts.listed().filter(|_| is_all) {
            return Ok(listed);
        }
    }
    Ok(Tally::of(repo, &texts.0, &texts.counted(repo, is_asked)?)?.listed().unwrap_or_default())
}

/// The same after a landing check that has passed: the counts that it has made of `HEAD` are for everybody whose work starts from there. None where it had no reason to count, or is about what
/// is in no commit.
pub fn share_kept(
    repo: &Repo,
    said: &dyn Fn(&Repo) -> Result<Vec<counts::Answer>>,
) -> Result<Option<String>> {
    let tree = repo.tree_of("HEAD")?;
    let kept = kept(repo, &tree)?;
    if !repo.is_clean()? || !kept.is_file() {
        return Ok(None);
    }
    give(repo, &kept, said(repo)?).map(Some)
}

/// How far every unit of a commit is, as whoever has landed it has counted; none when nobody has given that away, or the commit is not here.
pub fn given_of(repo: &Repo, commit: &str) -> Result<Option<Vec<Listed>>> {
    let tree = format!("{commit}^{{tree}}");
    if repo::output(repo.command("git").args(["rev-parse", "--verify", "--quiet", &tree])).is_err() {
        return Ok(None);
    }
    let Some((_, text)) = counts::given(repo, &tree)? else { return Ok(None) };
    Ok(Tally::read(&text)?.states.as_ref().map(units_of))
}

/// The files of what each reader has said of the texts here, for everybody else (`counts::Given`).
pub fn said_here(repo: &Repo) -> Result<Vec<counts::Answer>> {
    let path = |path: PathBuf| path.to_str().map(str::to_string).context("a path in UTF-8");
    let known = Known::of(repo)?;
    let set = known.versions.set(DEFAULT_SET)?;
    let answers = Answers::of(repo, &known.tree, &known.versions);
    let all = readers_in(&known.tree)?;
    let mut found = Vec::new();
    for (reader, own) in
        readers(&all, &known.there, files_of)?.0.into_iter().filter(|(_, own)| !own.is_empty())
    {
        if let Some((name, asked, said)) =
            answers.files(&OfReader::of(&known.tree, set, reader, &own)?.asked())?
        {
            found.push(counts::Answer { name, asked: path(asked)?, said: path(said)? });
        }
    }
    Ok(found)
}

/// Put what this checkout knows of `HEAD` where everybody else finds it (`counts.rs`): its counts, which Lean nothing asks for, and what each reader has said of its texts.
fn give(repo: &Repo, kept: &Path, answers: Vec<counts::Answer>) -> Result<String> {
    let path = |path: &Path| path.to_str().map(str::to_string).context("a path in UTF-8");
    let callers = callers::for_others(repo, &repo.tree_of("HEAD")?)?;
    let callers = callers.as_deref().map(path).transpose()?;
    counts::share(repo, &counts::Given { counts: &path(kept)?, callers, answers })
}

/// Give the counts of `HEAD` to everybody else (`counts.rs`): those that this checkout has kept, or made now. With a lane it is what that has counted on its own machine, of
/// texts that nobody else has: only those that anybody may be missing, which `progress` takes from there.
fn share(repo: &Repo, lane: Option<&str>) -> Result<Verdict> {
    ensure!(repo.is_clean()?, "something here is in no commit, and counts are for one");
    let kept = kept(repo, "HEAD^{tree}")?;
    let known = Known::of(repo)?;
    if !kept.is_file() {
        let (counted, _) = known.count(repo, &readers_in(&known.tree)?, &of_this(repo))?;
        write(&kept, &Tally::of(repo, &known, &counted)?)?;
    }
    let Some(lane) = lane else {
        println!("{}", give(repo, &kept, said_here(repo)?)?);
        return Ok(Verdict::Pass);
    };
    let mut counts = read_counts(&kept)?;
    let is_rare = |name: &str| {
        known.there.iter().any(|text| text.name == name && may_be_gone(&known.versions, &text.input))
    };
    let states = counts.states.get_or_insert_default();
    states.retain(|text, _| is_rare(text));
    ensure!(!states.is_empty(), "every text here is one that `fetch` brings, so everybody can count it");
    let names = states.keys().cloned().collect::<Vec<_>>().join(", ");
    let counts = Tally { states: counts.states, ..Tally::default() };
    let path = repo.path(branches::COUNTED).join(format!("of-{lane}.json"));
    write(&path, &counts)?;
    println!("{names}: {}", counts::share_of_lane(repo, &path, lane)?);
    Ok(Verdict::Pass)
}

/// The texts of a checkout, for who asks for the units of some of them (`lanes.rs`).
pub struct Texts(Known);

impl Texts {
    pub fn of(repo: &Repo) -> Result<Texts> {
        Ok(Texts(Known::of(repo)?))
    }

    /// The folder of the part of the project that each text is in, `subprojects/raster/`: that of its files, or of the spec of its subsystem.
    pub fn parts(&self) -> BTreeMap<String, String> {
        let Texts(known) = self;
        let specs = specs::read(&known.tree).0;
        let mut of_subsystems: BTreeMap<&str, &str> = BTreeMap::new();
        for row in &known.rows {
            if let Some(spec) = row.specs.iter().find_map(|spec| specs.get(spec)) {
                of_subsystems.insert(&row.subsystem, layout::part(&spec.path).0);
            }
        }
        let all = known.there.iter().chain(&known.gone);
        let mut found: BTreeMap<String, String> = all
            .filter_map(|text| {
                Some((text.name.clone(), of_subsystems.get(text.subsystem.as_str())?.to_string()))
            })
            .collect();
        // A text can have files in two parts, as its license is also where a grammar was taken from it: it is in the one that has its marks.
        for is_of_marks in [false, true] {
            for (path, inside) in layout::under(&known.tree, "spec-data/") {
                if let Some((text, file)) = inside.split_once('/')
                    && (!is_of_marks || file.ends_with("/marks.txt"))
                {
                    found.insert(text.to_string(), layout::part(path).0.to_string());
                }
            }
        }
        found
    }

    /// Every text, once with each subsystem that it has units of: its own first, and then those that some of its units are for.
    pub fn names(&self) -> impl Iterator<Item = (&str, &str)> {
        let all = self.0.there.iter().chain(&self.0.gone);
        all.flat_map(|text| {
            let others = self.0.whose.units.iter().filter(|(_, texts)| texts.contains_key(&text.name));
            std::iter::once(&text.subsystem)
                .chain(others.map(|(subsystem, _)| subsystem))
                .map(|subsystem| (text.name.as_str(), subsystem.as_str()))
        })
    }

    pub fn subsystems(&self) -> impl Iterator<Item = &str> {
        self.0.rows.iter().map(|row| row.subsystem.as_str())
    }

    /// Which of these texts are not here for nobody can fetch them, each with what to do to have it: how far they are is not known. A text is asked for by its
    /// name and a subsystem that it has units of.
    pub fn missing(&self, is_asked: &dyn Fn(&str, &str) -> bool) -> Vec<String> {
        let missing = self.0.gone.iter().filter(|text| self.is_of(text, is_asked));
        let how = |text: &Text| self.0.how_to_get_one(&text.input).unwrap_or_default();
        missing.map(|text| format!("{} is not here: {}", text.name, how(text))).collect()
    }

    fn is_of(&self, text: &Text, is_asked: &dyn Fn(&str, &str) -> bool) -> bool {
        self.names().any(|(name, subsystem)| name == text.name && is_asked(name, subsystem))
    }

    /// The units of the texts that are asked for: text by text, and those of each in the order in which its reader has them. Only their readers run.
    pub fn units(&self, repo: &Repo, is_asked: &dyn Fn(&str, &str) -> bool) -> Result<Vec<Listed>> {
        let counted = self.counted(repo, is_asked)?;
        let unsaid = self.0.unsaid(&counted);
        ensure!(unsaid.is_empty(), "{WHOSE}: {}", unsaid.join("; "));
        let mut found: Vec<Listed> = counted.listed().collect();
        let place = |name: &str| self.0.there.iter().position(|text| text.name == name);
        found.sort_by_cached_key(|unit| place(&unit.text));
        Ok(found)
    }

    fn counted(&self, repo: &Repo, is_asked: &dyn Fn(&str, &str) -> bool) -> Result<Counted> {
        // Comments of generated modules say what is written too.
        generate::write_silently(repo)?;
        let Texts(known) = self;
        known.has_what_can_be_fetched(|text| self.is_of(text, is_asked))?;
        let set = known.versions.set(DEFAULT_SET)?;
        let texts: Vec<Text> =
            known.there.iter().filter(|text| self.is_of(text, is_asked)).cloned().collect();
        let all = readers_in(&known.tree)?;
        let cannot: &mut Cannot<'_> = &mut |_, _, why| Err(why);
        let to_ask = ToAsk {
            repo,
            tree: &known.tree,
            versions: &known.versions,
            sources: &known.tree,
            start: &of_this(repo),
            keeps: None,
        };
        let (units, _) = read(&all, set, &texts, &known.whose, &BTreeMap::new(), &to_ask, cannot)?;
        Counted::new(known.rows.clone(), units, &known.there, &known.whose)
    }

    /// By the text and the unit the comments that name it, of the readers that say so: `<path>:<line>`. Only those run that have such a text among these.
    pub fn cited(
        &self,
        repo: &Repo,
        texts: &BTreeSet<&str>,
    ) -> Result<BTreeMap<(String, String), BTreeSet<String>>> {
        let Texts(known) = self;
        let all = readers_in(&known.tree)?;
        let (of_each, _) = readers(&all, &known.there, files_of)?;
        let is_asked = |text: &&Text| texts.contains(text.name.as_str());
        let of_each: Vec<_> = of_each
            .into_iter()
            .filter(|(reader, own)| reader.counts.cites && own.iter().any(is_asked))
            .collect();
        let (set, start) = (known.versions.set(DEFAULT_SET)?, of_this(repo));
        let to_ask = ToAsk {
            repo,
            tree: &known.tree,
            versions: &known.versions,
            sources: &known.tree,
            start: &start,
            keeps: None,
        };
        let mut found = BTreeMap::new();
        for ((reader, own), lines) in of_each.iter().zip(to_ask.lines(set, &of_each)?) {
            let package = &reader.package;
            let said = cited(package, &lines.with_context(|| format!("{package} counts its texts"))?)?;
            if let Some(silent) = own.iter().find(|text| !said.contains_key(&text.name)) {
                bail!(
                    "{package} does not say which comments name the units of {}: `cites` in its Cargo.toml",
                    silent.name
                );
            }
            let said = said.into_iter().filter(|(text, _)| texts.contains(text.as_str()));
            found.extend(said.flat_map(|(text, units)| {
                units.into_iter().map(move |(unit, by)| ((text.clone(), unit), by))
            }));
        }
        Ok(found)
    }

    /// What these units of a text say, as its reader shows them, with their Lean where `is_beside` asks for it; none when that has no command for it.
    pub fn words(&self, repo: &Repo, name: &str, units: &[&str], is_beside: bool) -> Result<Option<String>> {
        let Texts(known) = self;
        let all = readers_in(&known.tree)?;
        let (text, reader) = known.reader_of(&all, name)?;
        let Some((package, line)) = shows(&all, reader, name, is_beside) else { return Ok(None) };
        let mut program = program_of(repo, package)?.command(package);
        for word in line {
            match word.as_str() {
                "<units>" => program.args(units),
                "<inputs>" => &mut program,
                word => program.arg(word.replace("<text>", name)),
            };
        }
        match line.iter().any(|word| word == "<inputs>") {
            true => ask(program, known.versions.set(DEFAULT_SET)?, reader, &[text]).map(Some),
            false => repo::output(&mut program).map(Some),
        }
    }
}

fn unsaid(whose: &Whose, texts: &[Text], counted: &Counted) -> Vec<String> {
    let own: BTreeMap<&str, &str> =
        texts.iter().map(|text| (text.name.as_str(), text.subsystem.as_str())).collect();
    let is_said = |subsystem: &str, text: &str| {
        own.get(text) == Some(&subsystem)
            || whose.units.get(subsystem).is_some_and(|texts| texts.contains_key(text))
    };
    let units = counted.units.iter().map(|(subsystem, unit)| (subsystem, &unit.text));
    let unsaid: BTreeSet<_> = units.filter(|(subsystem, text)| !is_said(subsystem, text)).collect();
    let say = |(subsystem, text)| format!("`[units.\"{subsystem}\"]` has to name `{text}`");
    unsaid.into_iter().map(say).collect()
}

/// Has the programs of these crates, each to be started at the root of the checkout whose texts it counts. It is asked for those alone that have to run.
pub type Start<'a> = dyn Fn(&BTreeSet<String>) -> Result<Programs> + 'a;

/// What to do with a reader that cannot read its texts, and why it cannot.
pub type Cannot<'a> = dyn FnMut(&Reader, &[&Text], anyhow::Error) -> Result<()> + 'a;

/// The units of a text that are done.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Done {
    /// All that its reader finds, the paragraphs that nobody has looked at among them; none for a text without a reader.
    units: BTreeSet<String>,
    transcribed: BTreeSet<String>,
    /// Those of them that are closed; none when the reader does not say what units call.
    closed: BTreeSet<String>,
}

impl Done {
    /// What these texts have together, each unit with the name of its text.
    fn of_all(names: &[String], all: &AllDone) -> Done {
        let of = |part: fn(&Done) -> &BTreeSet<String>| {
            let of_one = |name: &String| {
                part(&all[name]).iter().map(|unit| format!("{}:{unit}", text_of(name))).collect::<Vec<_>>()
            };
            names.iter().flat_map(of_one).collect()
        };
        Done {
            units: of(|own| &own.units),
            transcribed: of(|own| &own.transcribed),
            closed: of(|own| &own.closed),
        }
    }

    /// What another way to count makes of the same text and the same tree, or another version of the text: `units 20 -> 17 (3 gone),
    /// transcribed 3 -> 3, closed 3 -> 3`, with how many of the old ones are not among the new, by their names.
    fn change(&self, new: &Done) -> String {
        let of = |old: &BTreeSet<String>, new: &BTreeSet<String>| {
            let gone = old.difference(new).count();
            let gone = if gone > 0 { format!(" ({} gone)", grouped(gone)) } else { String::new() };
            format!("{} -> {}{gone}", grouped(old.len()), grouped(new.len()))
        };
        format!(
            "units {}, transcribed {}, closed {}",
            of(&self.units, &new.units),
            of(&self.transcribed, &new.transcribed),
            of(&self.closed, &new.closed)
        )
    }
}

/// What is done of each text, by its name and its pinned version: another version is another text.
type AllDone = BTreeMap<String, Done>;

/// What a commit has. Its own program writes it for the check of a later one (`--counts`), so that a field can only be added with a default,
/// and one that has another name now is still read under its old one: what this checkout does not know is refused, or a base would seem to have
/// nothing.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tally {
    done: AllDone,
    /// Whether every text that can be taken apart into sentences was. A commit from before that says nothing.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_by_sentences: bool,
    /// The texts that were not there when it was counted, by the same names.
    pub gone: BTreeSet<String>,
    /// How far each unit is, by text and subsystem. A commit from before `units-first` does not say it.
    #[serde(default)]
    pub states: Option<AllStates>,
    /// What each text lacks besides its units (`measures.rs`): it goes by the generated Lean too, which git does not have.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    measured: measures::All,
    /// What the entries of `xtask/measures.toml` ask for.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    asked: measures::Asked,
}

/// Units by their texts and their subsystems, as counts are written.
pub type AllStates = BTreeMap<String, BTreeMap<String, States>>;

/// How far these units are, to be written.
pub fn states_of<'a>(units: impl IntoIterator<Item = &'a Listed>) -> AllStates {
    let mut all = AllStates::new();
    for Listed { text, unit, subsystem, state } in units {
        all.entry(text.clone())
            .or_default()
            .entry(subsystem.clone())
            .or_default()
            .add(unit.clone(), state.clone());
    }
    all
}

/// The same units, read again.
pub fn units_of(all: &AllStates) -> Vec<Listed> {
    let mut units = Vec::new();
    for (text, subsystems) in all {
        for (subsystem, states) in subsystems {
            units.extend(states.units().into_iter().map(|(unit, state)| Listed {
                text: text.clone(),
                unit: unit.to_string(),
                subsystem: subsystem.clone(),
                state,
            }));
        }
    }
    units
}

/// Units by how far they are (`State`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct States {
    done: BTreeSet<String>,
    read_once: BTreeSet<String>,
    /// Those that one agent says to ask for nothing. A count from before has them among `read_once`.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    nothing_yet: BTreeSet<String>,
    /// By why they are left out.
    left_out: BTreeMap<String, BTreeSet<String>>,
    /// By what they wait for: one can wait for several things.
    to_write: BTreeMap<String, BTreeSet<String>>,
    /// By where the question stands that they wait for.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    undecided: BTreeMap<String, BTreeSet<String>>,
    /// By what their Lean lacks: those that somebody else has read, and those that nobody has.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    unused: BTreeMap<String, [BTreeSet<String>; 2]>,
}

impl States {
    fn add(&mut self, name: String, state: State) {
        match state {
            State::Done => drop(self.done.insert(name)),
            State::ReadOnce => drop(self.read_once.insert(name)),
            State::NothingYet => drop(self.nothing_yet.insert(name)),
            State::LeftOut(why) => drop(self.left_out.entry(why).or_default().insert(name)),
            State::Undecided(asked) => drop(self.undecided.entry(asked).or_default().insert(name)),
            State::Unused { lacks, is_read } => {
                self.unused.entry(lacks).or_default()[usize::from(!is_read)].insert(name);
            }
            State::ToWrite(waits) => {
                for what in waits {
                    self.to_write.entry(what).or_default().insert(name.clone());
                }
            }
        }
    }

    fn units(&self) -> BTreeMap<&str, State> {
        let mut found = BTreeMap::new();
        found.extend(self.done.iter().map(|unit| (unit.as_str(), State::Done)));
        found.extend(self.read_once.iter().map(|unit| (unit.as_str(), State::ReadOnce)));
        found.extend(self.nothing_yet.iter().map(|unit| (unit.as_str(), State::NothingYet)));
        for (why, units) in &self.left_out {
            found.extend(units.iter().map(|unit| (unit.as_str(), State::LeftOut(why.clone()))));
        }
        for (asked, units) in &self.undecided {
            found.extend(units.iter().map(|unit| (unit.as_str(), State::Undecided(asked.clone()))));
        }
        for (lacks, [read, unread]) in &self.unused {
            for (units, is_read) in [(read, true), (unread, false)] {
                let state = || State::Unused { lacks: lacks.clone(), is_read };
                found.extend(units.iter().map(|unit| (unit.as_str(), state())));
            }
        }
        for (what, units) in &self.to_write {
            for unit in units {
                match found.entry(unit).or_insert_with(|| State::ToWrite(BTreeSet::new())) {
                    State::ToWrite(waits) => drop(waits.insert(what.clone())),
                    other => *other = State::ToWrite([what.clone()].into()),
                }
            }
        }
        found
    }
}

impl Tally {
    fn read(text: &str) -> Result<Tally> {
        Ok(serde_json::from_str(text)?)
    }

    fn of(repo: &Repo, known: &Known, counted: &Counted) -> Result<Tally> {
        let units: Vec<Listed> = counted.listed().collect();
        let gate = Gate::of(repo, &known.tree, &Explains::of(&known.tree))?;
        let (measured, asked) = (gate.all(&units), gate.asked());
        Ok(Tally { measured, asked, ..Tally::of_units(known, counted)? })
    }

    /// The same without what measures the texts.
    pub fn of_units(known: &Known, counted: &Counted) -> Result<Tally> {
        let set = known.versions.set(DEFAULT_SET)?;
        let name = |text: &Text| Ok(format!("{} {}", text.name, set.version(&text.input)?));
        let gone = known.gone.iter().map(name).collect::<Result<_>>()?;
        let states = states_of(&counted.listed().collect::<Vec<_>>());
        let done = counted.done(&known.versions)?;
        Ok(Tally { done, is_by_sentences: true, gone, states: Some(states), ..Tally::default() })
    }

    /// How far each unit is; none when who counted did not say.
    pub fn listed(&self) -> Option<Listing> {
        let units = units_of(self.states.as_ref()?);
        let gone = self.gone.iter().map(|name| text_of(name).to_string()).collect();
        Some(Listing { units, gone, measured: self.measured.clone(), asked: self.asked.clone() })
    }

    /// Every text, by its name and its version.
    fn names(&self) -> impl Iterator<Item = &String> {
        self.done.keys().chain(&self.gone)
    }
}

/// Where the counts of commits are kept, by the hashes of their trees.
const COUNTS: &str = "target/coverage/counts";

/// `coverage --check`: every unit that is transcribed or closed at the base is still written, whatever else is done, and every reader finds all units
/// that it found. One that waits for its second reader again is named, and holds nothing up: it is read on `main` (spec 006 DEC-23). The base is counted in its own tree by its own program and its own readers, so that nothing of a change is held to itself. A
/// commit says which units were found wrong, `Undone: <text>:<unit>: <why>`, or of a whole part of a text whose Lean goes out how many, `Undone: <text>:types.*: 412 units: <why>`, and a decision can give one up: such units are put back before
/// the two are compared, with what they take from others. `Recounted: <text>: <change>: <why>` is for a change of a reader, or of this program,
/// that counts in another way: then the base is counted by this checkout too, and what that changes, with everything else as it was, has to be
/// what the line says. It is also for another version of a text, whose units are held to those of the old one by their names: when one that
/// was done is not done there, the line has the two versions and what is between them.
pub fn check(repo: &Repo, base: &str) -> Result<Verdict> {
    let commit = format!("{base}^{{commit}}");
    let commit =
        repo::output(repo.command("git").args(["rev-parse", "--verify", &commit]))?.trim().to_string();
    let known = Known::of(repo)?;
    known.has_what_can_be_fetched(|_| true)?;
    no_text(&known)?;
    let messages: Vec<String> =
        commits::since(repo, base)?.into_iter().map(|commit| commit.message).collect();
    let said = Said::read(&messages)?;
    // Each has a tree of its own, so that they are counted beside each other: here, and what the base has by itself. Only what this checkout makes of the base has to wait.
    let (here, of_base) = std::thread::scope(|scope| {
        let of_base = scope.spawn(|| {
            let start = |tree: &Repo| programs::tools(repo, tree);
            at_base(repo, &commit, &|commit, tree, kept| by_itself(commit, tree, kept, &start))
        });
        let here = (|| -> Result<_> {
            let (counted, findings) = known.count(repo, &readers_in(&known.tree)?, &of_this(repo))?;
            let now = Tally::of(repo, &known, &counted)?;
            Ok((counted, findings, now))
        })();
        (here, of_base.join().expect("no thread panicked"))
    });
    let (counted, mut findings, now) = here?;
    findings.extend(known.unsaid(&counted).into_iter().map(|what| Finding::new(WHOSE, 0, what)));
    keep(repo, &now)?;
    // What the next landing starts from is counted with these: they were built for this count.
    if counts::is_own() {
        programs::keep_tools(repo)?;
    }
    let at_base = of_base?;
    let mut before = at_base.clone();
    let is_same = |name: &&String| {
        newer(name, &now.done).is_none()
            && (said.recounted.contains_key(text_of(name)) || said.recounted.contains_key(EVERY))
    };
    let again = match before.names().any(|name| is_same(&name)) {
        true => {
            let programs = Programs::build(repo)?;
            by_ours(repo, &programs, &known, &commit, (&at_base.done, &now.done), &|_| true)?.done
        }
        false => AllDone::new(),
    };
    findings.extend(said.recount(&mut before, &now.done, &again));
    findings.extend(not_known(&before, &now));
    let opened = Opened::between(
        &before.states.as_ref().map(units_of).unwrap_or_default(),
        &counted.listed().collect::<Vec<_>>(),
    );
    findings.extend(said.wrong(&before.done, &now.done, &opened));
    let (says, wrong) = said.parts(&before.done, &opened);
    findings.extend(wrong);
    // What waits for nothing but its second reader again is written as before, and is read on `main`.
    let put_back = counted.with(&said.all_undone(&opened), &before.done).as_written();
    let put_back = put_back.done(&known.versions)?;
    let not_closed = not_closed(&before.done, &put_back);
    findings.extend(fewer(&before.done, &Tally { done: put_back, ..now.clone() }));
    let verdict = tree::report("coverage --check", &mut findings);
    // What is shown is what the base has by itself, whatever a commit says of it.
    let before = at_base;
    for line in says.into_iter().chain(counted.open_again(&before.done)).chain(not_closed) {
        println!("{line}");
    }
    for line in counted.given_up(&before.done).into_iter().chain(newer_ones(&before, &now.done)) {
        println!("{line}");
    }
    for name in &now.gone {
        println!("not here, and so not compared: {name}");
    }
    // What a text has is the same in both, so that the readers make the difference.
    for (name, old) in &before.done {
        if let Some(new) = now.done.get(name).filter(|new| new.units != old.units && !old.units.is_empty()) {
            println!("{name}: {}", old.change(new));
        }
    }
    let sum = |all: &AllDone| {
        let of = |count: fn(&Done) -> usize| grouped(all.values().map(count).sum());
        format!(
            "{} transcribed and {} closed",
            of(|done| done.transcribed.len()),
            of(|done| done.closed.len())
        )
    };
    println!("coverage --check: {} at {}, {} here", sum(&before.done), &commit[..10], sum(&now.done));
    Ok(verdict)
}

/// `rfc8032` of `rfc8032 2017-01`.
pub fn text_of(name: &str) -> &str {
    name.split(' ').next().unwrap_or(name)
}

/// The name of the version that has taken the place of this one.
fn newer<'a>(name: &str, now: &'a AllDone) -> Option<&'a String> {
    let is_other = |other: &&String| text_of(other) == text_of(name);
    (!now.contains_key(name)).then(|| now.keys().find(is_other)).flatten()
}

fn version_of(name: &str) -> &str {
    name.split_once(' ').map_or("", |(_, version)| version)
}

/// From one version of a text to another, as a commit has to say it: `es2026 -> es2027, units 20 -> 17 (3 gone), …`.
fn between(name: &str, old: Option<&Done>, other: &str, new: &Done) -> String {
    let change = old.map_or(NOT_KNOWN.to_string(), |old| old.change(new));
    format!("{} -> {}, {change}", version_of(name), version_of(other))
}

/// The texts in which something that was done is not any more, each with some of it, and those that have lost units. Another version of a text
/// has others, and what was done has to be done in it all the same. One that this machine does not have is not compared.
fn fewer(before: &AllDone, now: &Tally) -> Vec<Finding> {
    let mut findings = Vec::new();
    let nothing = Done::default();
    for (name, old) in before.iter().filter(|(name, _)| !now.gone.contains(*name)) {
        let mut find = |message: String| findings.push(Finding::new(text_of(name), 0, message));
        if let Some(other) = newer(name, &now.done) {
            let new = &now.done[other];
            let of = |old: &BTreeSet<String>, new: &BTreeSet<String>| old.difference(new).count();
            let (transcribed, closed) =
                (of(&old.transcribed, &new.transcribed), of(&old.closed, &new.closed));
            if transcribed > 0 {
                find(format!(
                    "it is in another version now, in which {} units are not transcribed that were, and {} not closed. What is done stays \
                     done, unless a commit says `Recounted: {}: {}: <why>`, or names each as `Undone:` (spec 004 FR25)",
                    grouped(transcribed),
                    grouped(closed),
                    text_of(name),
                    between(name, Some(old), other, new)
                ));
            }
            continue;
        }
        let new = now.done.get(name).unwrap_or(&nothing);
        if let Some((count, some)) = lost(&old.transcribed, &new.transcribed) {
            find(format!(
                "{count} units are not transcribed any more: {some}. What is done stays done, unless a commit says {} (spec 004 FR25)",
                Undone::FORM
            ));
        }
        // A sentence that is data now has another kind in its name, `a/requirement-1` in the place of `a/prose-1`: a section with as many sentences as before has lost none.
        let (before, after) = (sentences(&old.units), sentences(&new.units));
        let is_renamed =
            |unit: &String| section_of(unit).is_some_and(|own| after.get(own) >= before.get(own));
        // An operation that nothing defined was never done, and whoever defines it has written what was missing.
        let is_defined = |unit: &String| unit.starts_with(UNDEFINED);
        let gone = old.units.iter().filter(|unit| !is_renamed(unit) && !is_defined(unit));
        let gone: BTreeSet<String> = gone.cloned().collect();
        if let Some((count, some)) = lost(&gone, &new.units) {
            find(format!(
                "its reader does not find {count} units any more that it found at the base: {some}. If it is right not to, a commit says \
                 so: `Recounted: <text>: <change>: <why>` (spec 004 FR25)"
            ));
        }
    }
    findings
}

/// What is in one set and not in another one: how many, and some of them.
fn lost(old: &BTreeSet<String>, new: &BTreeSet<String>) -> Option<(String, String)> {
    let lost: Vec<&str> = old.difference(new).map(String::as_str).collect();
    let some = lost[..lost.len().min(5)].join(", ");
    let more = if lost.len() > 5 { ", …" } else { "" };
    (!lost.is_empty()).then(|| (grouped(lost.len()), format!("{some}{more}")))
}

/// The units that are written as before and call something now, however indirectly, that nobody has written: a definition that had no meaning here has one, or a step was put right. More is known of them then than at the base, and nothing that was done is lost: it is said, and holds
/// nothing up. (On Jan 2 2027 the focusable areas of HTML had steps for the first time, and a closed unit that names them was not closed any more since something below them asks for the File API: a whole section had to wait.)
fn not_closed(before: &AllDone, now: &AllDone) -> Vec<String> {
    let of = |(name, old): (&String, &Done)| {
        let new = now.get(name)?;
        let as_before = old.closed.intersection(&new.transcribed).cloned().collect();
        let (count, some) = lost(&as_before, &new.closed)?;
        let text = text_of(name);
        Some(format!(
            "{text}: {count} units are written as before, and call something now that is to be written: {some}"
        ))
    };
    before.iter().filter_map(of).collect()
}

/// How many sentences each section has: `a/prose-1` and `a/requirement-2` are two of `a`.
fn sentences(all: &BTreeSet<String>) -> BTreeMap<&str, usize> {
    let mut found = BTreeMap::new();
    all.iter().filter_map(|unit| section_of(unit)).for_each(|own| *found.entry(own).or_default() += 1);
    found
}

/// The section of a sentence. Of what is none, nothing.
fn section_of(unit: &str) -> Option<&str> {
    let (section, name) = unit.split_once('/')?;
    let number = name.strip_prefix("prose-").or_else(|| name.strip_prefix("requirement-"))?;
    number.parse::<usize>().ok().map(|_| section)
}

/// Every unit that is transcribed, by its text and its name.
fn transcribed(all: &AllDone) -> BTreeSet<(&str, &str)> {
    all.iter()
        .flat_map(|(name, done)| done.transcribed.iter().map(move |unit| (text_of(name), unit.as_str())))
        .collect()
}

/// The texts of which another version is here now, each with what is between the two.
fn newer_ones(before: &Tally, now: &AllDone) -> Vec<String> {
    let shown = before.names().filter_map(|name| {
        let other = newer(name, now)?;
        let change = between(name, before.done.get(name), other, &now[other]);
        Some(format!("another version of {}: {change}", text_of(name)))
    });
    shown.collect()
}

/// What a commit has to say of a text that the base pins with files that are not here.
const NOT_KNOWN: &str = "not known";

/// The texts that are here, or that nobody pins any more, and that could not be counted at the base, for the files that the base pins are not
/// here: a pin can get other files under the same version, and another version can come where the old one has never been.
fn not_known(before: &Tally, now: &Tally) -> Vec<Finding> {
    let of = |name: &String| {
        let change = newer(name, &now.done)
            .map_or(NOT_KNOWN.to_string(), |other| between(name, None, other, &now.done[other]));
        let message = format!(
            "nobody can say what was done of it at the base, for the files that the base pins are not here. Its counts are kept where the \
             check runs on the base while they are; or a commit says `Recounted: {}: {change}: <why>` (spec 004 FR25)",
            text_of(name)
        );
        Finding::new(text_of(name), 0, message)
    };
    before.gone.iter().filter(|name| !now.gone.contains(*name)).map(of).collect()
}

/// What a line `Undone:` says is open again: one unit that was found wrong, or all of a part of a text that were written there, by how their names begin and with how many they are. That is for Lean which goes out as a whole: on Jan 2 2027
/// whole sections were found to be made of what a program answers, with no sentence behind them, and nobody can name thousands of units.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Undone {
    pub text: String,
    /// The unit, or how the names of all begin.
    name: String,
    /// How many, of those that begin so.
    count: Option<usize>,
    why: String,
}

impl Undone {
    pub const FORM: &str = "`Undone: <text>:<unit>: <why>`, or for a whole part of a text `Undone: <text>:<how the names begin>*: <how many> units: <why>`";

    pub fn of(line: &str) -> Option<Undone> {
        let (text, rest) = line.split_once(':')?;
        let (name, why) = rest.split_once(": ")?;
        let of = |name: &str, count, why: &str| {
            let whole = [text, why].iter().all(|part| !part.trim().is_empty());
            whole.then(|| Undone {
                text: text.trim().to_string(),
                name: name.to_string(),
                count,
                why: why.trim().to_string(),
            })
        };
        // A star is the end of some names, too, `attr-aria-*` of HTML: what follows is a number only where all are meant that begin so.
        let all = name.trim().strip_suffix('*').and_then(|start| {
            let (count, why) = why.split_once(": ")?;
            let count = count.trim().trim_end_matches("units").trim_end_matches("unit").trim_end();
            Some((start, count.replace(',', "").parse().ok()?, why))
        });
        match all {
            Some((start, count, why)) => of(start, Some(count), why),
            None if name.trim().is_empty() => None,
            None => of(name.trim(), None, why),
        }
    }

    /// Whether it says that Lean goes out of which no unit counted as written, by a mark or by a comment that cites it (spec 006 DEC-27).
    pub fn is_of_none(&self) -> bool {
        self.count == Some(0)
    }

    /// Whether it is about this unit, or about all whose names begin as its own does.
    fn is_about(&self, unit: &str) -> bool {
        if self.count.is_some() { unit.starts_with(&self.name) } else { unit == self.name }
    }

    /// As it stands in the message.
    fn place(&self) -> String {
        format!("{}:{}{}", self.text, self.name, if self.count.is_some() { "*" } else { "" })
    }
}

/// What some commits have opened again.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AllUndone {
    named: BTreeSet<(String, String)>,
    parts: Vec<Undone>,
}

impl AllUndone {
    pub fn of<'a>(messages: impl Iterator<Item = &'a str>) -> AllUndone {
        let mut found = AllUndone::default();
        let lines = messages.flat_map(|message| commits::labelled(message, "Undone:"));
        for own in lines.filter_map(|line| Undone::of(&line)) {
            if own.count.is_some() {
                found.parts.push(own);
            } else {
                found.named.insert((own.text, own.name));
            }
        }
        found
    }

    /// Whether the whole of a part of a text goes out.
    pub fn takes_out(&self) -> bool {
        !self.parts.is_empty()
    }

    /// Whether a unit is among them: one that is named, or one of a part of a text.
    pub fn has(&self, unit: &Listed) -> bool {
        self.named.contains(&(unit.text.clone(), unit.unit.clone()))
            || self.parts.iter().any(|part| part.text == unit.text && part.is_about(&unit.unit))
    }

    /// The same of one that was so far before: a part of a text has lost nothing that nobody had written.
    pub fn has_opened(&self, unit: &Listed, was: Option<&State>) -> bool {
        self.named.contains(&(unit.text.clone(), unit.unit.clone()))
            || was.is_some_and(|was| was.how_written() > 0) && self.has(unit)
    }
}

/// The units that were written at a commit, by their texts, and those of them of which less is there at another one: nobody has written them any more, or somebody says now that they ask for nothing.
#[derive(Debug, Default)]
pub struct Opened {
    written: BTreeMap<String, BTreeSet<String>>,
    open: BTreeMap<String, BTreeSet<String>>,
}

impl Opened {
    pub fn between(before: &[Listed], now: &[Listed]) -> Opened {
        let name = |unit: &'_ Listed| (unit.text.clone(), unit.unit.clone());
        let now: BTreeMap<(String, String), u8> =
            now.iter().map(|unit| (name(unit), unit.state.how_written())).collect();
        let mut found = Opened::default();
        for unit in before.iter().filter(|unit| unit.state.how_written() > 0) {
            found.written.entry(unit.text.clone()).or_default().insert(unit.unit.clone());
            // What its reader does not find any more is not open.
            if now.get(&name(unit)).is_some_and(|now| *now < unit.state.how_written()) {
                found.open.entry(unit.text.clone()).or_default().insert(unit.unit.clone());
            }
        }
        found
    }

    /// Those that a line is about.
    pub fn of<'a>(&'a self, said: &'a Undone) -> impl Iterator<Item = &'a String> {
        self.open.get(&said.text).into_iter().flatten().filter(|unit| said.is_about(unit))
    }

    /// How many were written of those that a line is about.
    pub fn written(&self, said: &Undone) -> usize {
        self.written.get(&said.text).into_iter().flatten().filter(|unit| said.is_about(unit)).count()
    }
}

/// What a line `Recounted: *: …` is about: all texts that a new way to count takes apart in another way.
pub const EVERY: &str = "*";

/// What the commits say of counts that fall.
#[derive(Debug, Default)]
struct Said {
    /// The units that were found wrong, by text and name, each with why.
    undone: BTreeMap<(String, String), String>,
    /// The parts of texts whose Lean is gone.
    parts: Vec<Undone>,
    /// The texts that are counted in another way, each with what that changes and why.
    recounted: BTreeMap<String, (String, String)>,
}

impl Said {
    fn read(messages: &[String]) -> Result<Said> {
        let mut said = Said::default();
        for message in messages {
            for line in commits::labelled(message, "Undone:") {
                let own =
                    Undone::of(&line).with_context(|| format!("`Undone: {line}` is not {}", Undone::FORM))?;
                if own.count.is_some() {
                    said.parts.push(own);
                } else {
                    said.undone.insert((own.text, own.name), own.why);
                }
            }
            for line in commits::labelled(message, "Recounted:") {
                let parsed = line.split_once(": ").and_then(|(text, rest)| {
                    let (change, why) = rest.split_once(": ")?;
                    let is_whole = [text, change, why].iter().all(|part| !part.trim().is_empty());
                    is_whole.then(|| (text.trim().to_string(), (change.trim().to_string(), why.to_string())))
                });
                let (text, change) = parsed.with_context(|| {
                    format!("`Recounted: {line}` is not `Recounted: <text>: <change>: <why>`; the check says what the change is")
                })?;
                said.recounted.insert(text, change);
            }
        }
        Ok(said)
    }

    /// Take what this checkout counts at the base for the texts that it counts in another way, and what is done of the new version for those that
    /// are in another one. What that changes is measured, so that a line for three units cannot cover thirty: one that says something else is
    /// refused.
    fn recount(&self, before: &mut Tally, now: &AllDone, again: &AllDone) -> Vec<Finding> {
        let mut findings = Vec::new();
        if let Some((said, _)) = self.recounted.get(EVERY) {
            // All texts that have no line of their own and that this checkout counts in another way, as one.
            let is_other = |name: &&String| {
                !self.recounted.contains_key(text_of(name))
                    && again.get(*name).is_some_and(|new| before.done[*name] != *new)
            };
            let names: Vec<String> = before.done.keys().filter(is_other).cloned().collect();
            let (old, new) = (Done::of_all(&names, &before.done), Done::of_all(&names, again));
            let change = old.change(&new);
            if change == *said {
                before.done.extend(names.into_iter().map(|name| (name.clone(), again[&name].clone())));
            } else {
                findings.push(Finding::new(
                    EVERY,
                    0,
                    format!(
                        "all texts are said to be recounted with the change `{said}`, and this checkout makes this one of {}: `{change}` (spec 004 FR25)",
                        grouped(names.len())
                    ),
                ));
            }
        }
        for (text, (said, _)) in self.recounted.iter().filter(|(text, _)| *text != EVERY) {
            let names: Vec<String> = before.names().filter(|name| text_of(name) == text).cloned().collect();
            let mut find = |message: String| findings.push(Finding::new(text, 0, message));
            if names.is_empty() {
                find("is said to be recounted, and the base has no such text (spec 004 FR25)".to_string());
            }
            for name in names {
                let old = before.done.get(&name);
                let (new, change) = match newer(&name, now) {
                    Some(other) => (now[other].clone(), between(&name, old, other, &now[other])),
                    None => {
                        // One that is counted by its parts now has other names, and nothing under this one.
                        let new = again.get(&name).cloned().unwrap_or_default();
                        let change = old.map_or(NOT_KNOWN.to_string(), |old| old.change(&new));
                        (new, change)
                    }
                };
                if change != *said {
                    find(format!(
                        "is said to be recounted with the change `{said}`, and this checkout makes this one: `{change}` \
                         (spec 004 FR25)"
                    ));
                } else if !before.gone.remove(&name) {
                    before.done.insert(name, new);
                }
            }
        }
        findings
    }

    /// All units that commits call undone, each with why: those that they name, and those of the parts of texts whose Lean is gone.
    fn all_undone(&self, opened: &Opened) -> BTreeMap<(String, String), String> {
        let of = |part: &Undone| {
            let own = opened.of(part).map(|unit| ((part.text.clone(), unit.clone()), part.why.clone()));
            own.collect::<Vec<_>>()
        };
        self.parts.iter().flat_map(of).chain(self.undone.clone()).collect()
    }

    /// What there is to say of the parts of texts whose Lean is gone, and which lines are not so. No more units may fall than such a line says, so that nobody takes back more than he has looked at; and it says no more than were written. That
    /// fewer have fallen is right: another commit of the same landing can have written some again. Where several commits have a line for the same units, all of these count, and so does a line for one unit.
    fn parts(&self, before: &AllDone, opened: &Opened) -> (Vec<String>, Vec<Finding>) {
        let had = transcribed(before);
        let (mut says, mut findings) = (Vec::new(), Vec::new());
        for part in &self.parts {
            let count = part.count.unwrap_or_default();
            let open: Vec<&String> = opened.of(part).collect();
            let read = open.iter().filter(|unit| had.contains(&(part.text.as_str(), unit.as_str()))).count();
            let is_named = |unit: &&&String| self.undone.contains_key(&(part.text.clone(), unit.to_string()));
            let is_of_both = |other: &&Undone| {
                let (one, other_one) = (&part.name, &other.name);
                other.text == part.text && (one.starts_with(other_one) || other_one.starts_with(one))
            };
            let of_lines: usize = self.parts.iter().filter(is_of_both).filter_map(|other| other.count).sum();
            let all = of_lines + open.iter().filter(is_named).count();
            let what = format!(
                "{} of its units were written and {} of these are not any more, of which somebody had read {}",
                grouped(opened.written(part)),
                grouped(open.len()),
                grouped(read)
            );
            // That none goes is right where none was written, and nowhere else.
            let is_of_none = part.is_of_none() && opened.written(part) == 0;
            if !is_of_none && (open.is_empty() || open.len() > all || count > opened.written(part)) {
                let message = format!(
                    "is said to lose {} units. {what}: `Undone: {}: {} units: <why>` (spec 004 FR25)",
                    grouped(count),
                    part.place(),
                    grouped(open.len())
                );
                findings.push(Finding::new(&part.place(), 0, message));
            } else {
                says.push(format!("{}: {what}: {}", part.place(), part.why));
            }
        }
        (says, findings)
    }

    /// The units that a commit calls undone and that were not written at the base, or have lost nothing: one can have been corrected, and call
    /// something now that is open.
    fn wrong(&self, before: &AllDone, now: &AllDone, opened: &Opened) -> Vec<Finding> {
        // 0, or 1 for one that is transcribed, or 2 for one that is closed.
        let how_far = |all: &AllDone, (text, unit): &(String, String)| {
            let own = all.iter().filter(|(name, _)| text_of(name) == text).map(|(_, done)| {
                usize::from(done.transcribed.contains(unit)) + usize::from(done.closed.contains(unit))
            });
            own.max().unwrap_or(0)
        };
        // One that nobody had read was written as well.
        let is_open =
            |(text, unit): &(String, String)| opened.open.get(text).is_some_and(|own| own.contains(unit));
        let wrong =
            self.undone.keys().filter(|unit| how_far(before, unit) <= how_far(now, unit) && !is_open(unit));
        let message = |(text, unit): &(String, String)| {
            let all = unit.strip_suffix('*').map(|start| Undone {
                text: text.clone(),
                name: start.to_string(),
                count: Some(1),
                why: String::new(),
            });
            let some = all.as_ref().map(|all| (all, opened.of(all).count())).filter(|(_, count)| *count > 0);
            match some {
                Some((all, count)) => format!(
                    "is no unit. All that begin so are open with their number: `Undone: {}: {} units: <why>` (spec 004 FR25)",
                    all.place(),
                    grouped(count)
                ),
                None => "is said to be undone, and was not written at the base, or is as far as it was (spec 004 FR25)"
                    .to_string(),
            }
        };
        wrong.map(|own| Finding::new(&format!("{}:{}", own.0, own.1), 0, message(own))).collect()
    }
}

/// Counts what a commit has, in its own tree, and may leave that in a file for the next time.
type Counting<'a> = dyn Fn(&str, &Repo, &Path) -> Result<Tally> + 'a;

/// What the base has. It is counted once, unless a text has come since that was not there; and not here when somebody else's count of it is there
/// (`counts.rs`).
fn at_base(repo: &Repo, commit: &str, count: &Counting<'_>) -> Result<Tally> {
    let tree = format!("{commit}^{{tree}}");
    let kept = kept(repo, &tree)?;
    if kept.is_file() {
        let counts = read_counts(&kept)?;
        if !has_come(repo, commit, &counts.gone)? {
            return Ok(counts);
        }
    }
    if let Some((from, text)) = counts::shared(repo, &tree)? {
        let counts =
            Tally::read(&text).with_context(|| format!("reading the counts of {commit} in {from}"))?;
        if !has_come(repo, commit, &counts.gone)? {
            println!(
                "the counts of {} are those of {from}, so this is no landing check: for one, `{}=own` counts them here",
                &commit[..10.min(commit.len())],
                counts::VARIABLE
            );
            return Ok(counts);
        }
    }
    let tree = second_tree::open(repo, second_tree::BASE)?;
    second_tree::go_to(repo, &tree, commit)?;
    count(commit, &tree, &kept)
}

/// Whether one of these texts of a commit is here now, with the files that it pins.
fn has_come(repo: &Repo, commit: &str, gone: &BTreeSet<String>) -> Result<bool> {
    if gone.is_empty() {
        return Ok(false);
    }
    let own = |file: &str| repo::output(repo.command("git").args(["show", &format!("{commit}:{file}")]));
    let pins = Versions::parse(&repo.root, &own("external.toml")?, &own("versions.toml")?)?;
    let is_here = |name: &String| {
        let input = text_of(name).split('/').next().unwrap_or_default();
        matches!(pins.if_there(input, version_of(name)), Ok(Some(_)))
    };
    Ok(gone.iter().any(is_here))
}

/// The program of the base counts its texts: whatever a change makes of this one, or of what it is built from, nothing is held to the rules of
/// the change. `start` has the program that is built from the sources of the base.
fn by_itself(
    commit: &str,
    tree: &Repo,
    kept: &Path,
    start: &dyn Fn(&Repo) -> Result<Command>,
) -> Result<Tally> {
    std::fs::create_dir_all(kept.parent().context("a file is in a directory")?)?;
    let mut command = start(tree)?;
    command.args(["coverage", "--counts"]).arg(kept);
    repo::output(&mut command).with_context(|| format!("counting the texts of {}", &commit[..10]))?;
    read_counts(kept)
}

/// What this checkout makes of the base: this program, and its own readers, with what it says of the files that have no text in them. A reader
/// that the base does not have reads its texts there, too. An input that the base does not pin is there for the readers as this checkout pins it.
/// A new one that needs still more, such as data that came with it, cannot read the base, and nobody can say what it would find there. So its texts
/// are held to what the base has by its own count, as another version of a text is: `now` is what they have here, and `before` what they had. A
/// reader that the base has too and that cannot read it is an error: it would be wrong in every tree. A text that has got its first marks counts by its
/// sentences now, and so it does there, where nothing has a mark. Only the texts that are asked for are counted.
fn by_ours(
    repo: &Repo,
    programs: &Programs,
    ours: &Known,
    commit: &str,
    (before, now): (&AllDone, &AllDone),
    is_asked: &dyn Fn(&str) -> bool,
) -> Result<Tally> {
    let tree = second_tree::open(repo, second_tree::BASE)?;
    second_tree::go_to(repo, &tree, commit)?;
    generate::write_by(&tree, &|packages| Programs::kept_of(repo, &tree, packages))?;
    for path in first_marks(repo, &ours.tree, commit)?.into_values() {
        let path = tree.path(&path);
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        std::fs::write(&path, "# none\n").with_context(|| format!("writing {}", path.display()))?;
    }
    let mut known = Known::of(&tree)?.read_by(&tree, ours)?;
    let of_base: BTreeSet<String> = readers_in(&known.tree)?.into_iter().map(|own| own.package).collect();
    add_pins(repo, &tree, &|_| true)?;
    fetch::lend(repo, &tree)?;
    known.versions = Versions::load(&tree.root)?;
    known.there.retain(|text| is_asked(&text.name));
    let start = |packages: &BTreeSet<String>| {
        Ok(Programs::at(&tree, packages.iter().map(|package| (package.clone(), programs.path(package)))))
    };
    let mut again = AllDone::new();
    let set = known.versions.set(DEFAULT_SET)?;
    if !is_asked("*") {
        // A name of another text has no unit then, and what is closed is not known.
        known.whose.units.values_mut().for_each(|texts| texts.retain(|text, _| is_asked(text)));
    }
    let (counted, _) = known.count_with(&tree, &readers_in(&ours.tree)?, (&start, &ours.tree), &mut |reader, texts, why| {
        if of_base.contains(&reader.package) {
            return Err(why);
        }
        println!(
            "{} is new and cannot read the base, so its texts are held to what the base has by its own count: {why:#}",
            reader.package
        );
        for text in texts {
            let name = format!("{} {}", text.name, set.version(&text.input)?);
            let Some(new) = now.get(&name) else { continue };
            for unit in before.get(&name).into_iter().flat_map(|old| old.transcribed.difference(&new.transcribed)) {
                println!("{}:{unit} was transcribed at the base, and is not here", text.name);
            }
            again.insert(name, new.clone());
        }
        Ok(())
    })?;
    second_tree::go_to(repo, &tree, commit)?;
    // What the suites say of the base is known from its own count, and asking them there would build all of them.
    let mut counts = Tally::of_units(&known, &counted)?;
    again.extend(std::mem::take(&mut counts.done));
    Ok(Tally { done: again, ..counts })
}

/// The readers that took a text apart by its sections until it had marks.
const OF_SENTENCES: [&str; 3] = ["rfc-text", "pdf-text", "compression-tables"];

/// Whether the readers of a commit count a text by its sections until it has marks: those from before the count by sentences do, and have no file of what does not count.
fn is_of_sections(repo: &Repo, commit: &str) -> Result<bool> {
    let there = ["ls-tree", "--name-only", commit, "crates/units/src/scope.rs"];
    Ok(repo::output(repo.command("git").args(there))?.trim().is_empty())
}

/// Whether some texts of a base are counted again with the readers of this checkout before a hand-off is judged (`listed_as_here`): those that have got their first marks since.
pub fn has_first_marks(repo: &Repo, base: &str) -> Result<bool> {
    Ok(!first_marks(repo, &Tree::load(repo)?, base)?.is_empty())
}

/// The files of marks that a commit does not have and this checkout does, each by its text.
fn first_marks(repo: &Repo, tree: &Tree, commit: &str) -> Result<BTreeMap<String, String>> {
    let there = repo::output(repo.command("git").args(["ls-tree", "-r", "--name-only", commit]))?;
    let there: BTreeSet<&str> = there.lines().collect();
    let of = |path: &&String| match layout::part(path).1.split('/').collect::<Vec<_>>()[..] {
        ["spec-data", text, _, "marks.txt"] => Some((text.to_string(), path.to_string())),
        _ => None,
    };
    Ok(tree.files.keys().filter(|path| !there.contains(path.as_str())).filter_map(|path| of(&path)).collect())
}

/// Pin in another tree those of these inputs that it does not pin at all, as this checkout does, in every set of versions. What it pins stays as it is.
pub fn add_pins(repo: &Repo, tree: &Repo, is_asked: &dyn Fn(&str) -> bool) -> Result<()> {
    let read = |of: &Repo, file: &str| -> Result<toml::Table> {
        let text = std::fs::read_to_string(of.path(file)).with_context(|| format!("reading {file}"))?;
        text.parse().with_context(|| format!("reading {file}"))
    };
    let (mut pins, mut sets) = (read(tree, "external.toml")?, read(tree, "versions.toml")?);
    let ours = read(repo, "versions.toml")?;
    let picks = ours.get(DEFAULT_SET).and_then(toml::Value::as_table);
    let picks = picks.with_context(|| format!("versions.toml has no set `{DEFAULT_SET}`"))?;
    for (name, input) in read(repo, "external.toml")? {
        if pins.contains_key(&name) || !is_asked(&name) {
            continue;
        }
        let pick = picks.get(&name).with_context(|| format!("versions.toml picks no {name}"))?;
        for set in sets.iter_mut().filter_map(|(_, set)| set.as_table_mut()) {
            set.insert(name.clone(), pick.clone());
        }
        pins.insert(name, input);
    }
    for (file, table) in [("external.toml", pins), ("versions.toml", sets)] {
        std::fs::write(tree.path(file), toml::to_string(&table)?)
            .with_context(|| format!("writing {file}"))?;
    }
    Ok(())
}

/// Where the counts of a tree of git are kept, which its own program has made: whatever decides them is in the tree.
pub fn kept(repo: &Repo, tree: &str) -> Result<PathBuf> {
    let hash = repo::output(repo.command("git").args(["rev-parse", "--verify", tree]))?;
    Ok(repo.path(COUNTS).join(format!("{}.json", hash.trim())))
}

fn read_counts(path: &Path) -> Result<Tally> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    Tally::read(&text).with_context(|| format!("reading {}", path.display()))
}

fn write(path: &Path, counts: &Tally) -> Result<()> {
    std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
    std::fs::write(path, serde_json::to_string(counts)?)
        .with_context(|| format!("writing {}", path.display()))
}

/// Keep the counts of this commit, which is the base of the next one; not when something here is in no commit.
fn keep(repo: &Repo, counts: &Tally) -> Result<()> {
    if repo.is_clean()? {
        write(&kept(repo, "HEAD^{tree}")?, counts)?;
    }
    Ok(())
}

/// The texts that nobody has pinned yet: they are not in the counts, and are named for that.
fn not_pinned(rows: &[Row], about: &BTreeMap<u16, texts::About>, whose: &Whose, named: &[String]) -> String {
    let mut out = "\nTexts that nobody has pinned yet, and that count as nothing above:\n".to_string();
    for row in rows.iter().filter(|row| named.is_empty() || named.contains(&row.subsystem)) {
        let written: Vec<&texts::About> = row.specs.iter().filter_map(|spec| about.get(spec)).collect();
        let missing: BTreeSet<&str> =
            written.iter().flat_map(|about| &about.missing).map(String::as_str).collect();
        let missing: Vec<&str> = missing.into_iter().filter(|name| whose.has_no_reason(name)).collect();
        if written.is_empty() {
            let _ = writeln!(out, "- {}: its spec is not written", row.subsystem);
        } else if !missing.is_empty() {
            let _ = writeln!(out, "- {}, {}: {}", row.subsystem, missing.len(), missing.join("; "));
        }
    }
    for (what, names) in [
        (
            "Texts that are sold, of which there is a private copy, and whose units nobody counts yet",
            &whose.held,
        ),
        ("Texts that are not pinned on purpose, and why", &whose.not_pinned),
    ] {
        if named.is_empty() && !names.is_empty() {
            let _ = writeln!(out, "\n{what}:");
            for (name, why) in names {
                let _ = writeln!(out, "- {name}: {why}");
            }
        }
    }
    out
}

/// What of the inputs is no text, for whoever looks at texts too.
pub struct NoText(Whose);

/// What the lines of `[no-text]` say.
pub fn no_text_of_inputs(repo: &Repo) -> Result<NoText> {
    Whose::of(repo).map(NoText)
}

impl NoText {
    /// Whether nothing of an input is a text.
    pub fn is_whole(&self, input: &str) -> bool {
        self.0.no_text.contains_key(input)
            && !self.0.texts.values().flatten().any(|text| text.starts_with(&format!("{input}/")))
    }

    /// Whether a line is about this file of an input, and none of its texts is closer to it.
    pub fn has(&self, input: &str, path: &str) -> bool {
        let of_lines = self.0.none_of(input).filter_map(|(_, part)| part.closeness(path)).max();
        let start = format!("{input}/");
        let texts = self.0.texts.values().flatten().filter_map(|text| text.strip_prefix(&start));
        let parts = texts.flat_map(|text| match self.0.parts.get(&format!("{input}/{text}")) {
            Some(paths) => paths.clone(),
            None => vec![text.to_string()],
        });
        let of_texts =
            parts.filter_map(|path_of| Part { path: path_of, is_of_several: false }.closeness(path)).max();
        of_lines > of_texts
    }
}

/// Whether an input may be missing where everything is asked for: `fetch` does not bring what only people read, a server may not
/// have kept another, and a third is for each person to get.
pub fn may_be_gone(versions: &Versions, name: &str) -> bool {
    versions.may_be_gone(name) || versions.inputs().any(|(input, of)| input == name && of.read_by.is_some())
}

/// Whose each text is: what `xtask/coverage.toml` says, or the one subsystem whose Scope names it, or, where none does, the one that
/// names it at all.
fn whose_is_each(
    rows: &[Row],
    about: &BTreeMap<u16, texts::About>,
    versions: &Versions,
    set: VersionSet<'_>,
    whose: &Whose,
) -> Result<Vec<Text>> {
    let inputs: BTreeSet<&str> = versions.inputs().map(|(name, _)| name).collect();
    // By their inputs: the subsystem, and the name for what it is of the input.
    let mut told: BTreeMap<&str, Vec<(&String, Option<&String>)>> = BTreeMap::new();
    for (subsystem, names) in &whose.texts {
        ensure!(rows.iter().any(|row| row.subsystem == *subsystem), "{WHOSE}: the map has no `{subsystem}`");
        for name in names {
            let (input, part) = name.split_once('/').unwrap_or((name, ""));
            ensure!(inputs.contains(input), "{WHOSE}: external.toml has no `{input}`");
            let part = (!part.is_empty()).then_some(name);
            let own = told.entry(input).or_default();
            ensure!(own.iter().all(|(_, other)| *other != part), "{WHOSE}: `{name}` is there twice");
            own.push((subsystem, part));
        }
    }
    for (name, why) in whose.reasons() {
        ensure!(!why.trim().is_empty(), "{WHOSE}: `{name}` has no reason");
    }
    for (name, parts) in &whose.parts {
        let is_named = whose.texts.values().flatten().any(|text| text == name);
        ensure!(is_named, "{WHOSE}: `{name}` has parts, and is no text of a subsystem");
        ensure!(!parts.is_empty(), "{WHOSE}: `{name}` has no parts");
    }
    for name in whose.no_text.keys().chain(whose.left_out.keys()) {
        let (input, part) = name.split_once('/').unwrap_or((name, ""));
        let is_one =
            inputs.iter().any(|own| matches(input, own)) && (!part.is_empty() || !input.contains('*'));
        ensure!(is_one, "{WHOSE}: external.toml has no `{input}`");
        let is_told = whose.texts.values().flatten().any(|text| text == name);
        ensure!(!whose.no_text.contains_key(name) || !is_told, "{WHOSE}: `{name}` is there twice");
    }
    let is_no_text = |name: &str| whose.no_text.contains_key(name) && !told.contains_key(name);
    let named_by = |name: &str, has_scope: bool| -> BTreeSet<&String> {
        let names = |spec: &u16| {
            about.get(spec).is_some_and(|about| about.has_scope == has_scope && about.inputs.contains(name))
        };
        rows.iter().filter(|row| row.specs.iter().any(names)).map(|row| &row.subsystem).collect()
    };
    let (mut found, mut open) = (Vec::new(), Vec::new());
    for (name, input) in versions.inputs().filter(|(name, _)| !is_no_text(name)) {
        let is_text =
            input.used_by.iter().any(|by| by == "gen" || by == "coverage") || input.read_by.is_some();
        let named: Vec<(String, Option<&String>)> = match told.get(name) {
            Some(own) => own.iter().map(|(subsystem, part)| (subsystem.to_string(), *part)).collect(),
            // What suites read can be a text all the same.
            None if !is_text => {
                open.push(format!("`{name}` (or it is no text)"));
                continue;
            }
            None => {
                let of_scopes = named_by(name, true);
                let named = if of_scopes.is_empty() { named_by(name, false) } else { of_scopes };
                match &named.into_iter().collect::<Vec<_>>()[..] {
                    [one] => vec![(one.to_string(), None)],
                    several => {
                        let several: Vec<&str> = several.iter().map(|name| name.as_str()).collect();
                        open.push(format!("`{name}` ({})", several.join("; ")));
                        continue;
                    }
                }
            }
        };
        let version = set.version(name)?;
        // One that is not here is named.
        let directory = versions.if_there(name, version)?.unwrap_or(versions.directory(name, version));
        let parts_of = |text: Option<&String>| -> Vec<Part> {
            let of = |path: &str| Part { path: path.to_string(), is_of_several: false };
            let path = text.and_then(|text| text.split_once('/')).map_or("", |(_, path)| path);
            match whose.parts.get(text.map_or(name, String::as_str)) {
                Some(paths) => paths.iter().map(|path| of(path)).collect(),
                None => vec![of(path)],
            }
        };
        for (i, (subsystem, text)) in named.iter().enumerate() {
            let others = named.iter().enumerate().filter(|(j, _)| *j != i);
            let others = others.flat_map(|(_, (_, other))| parts_of(*other));
            found.push(Text {
                name: text.map_or(name, |text| text).to_string(),
                input: name.to_string(),
                subsystem: subsystem.clone(),
                parts: parts_of(*text),
                others: others.chain(whose.none_of(name).map(|(_, part)| part)).collect(),
                directory: directory.clone(),
            });
        }
    }
    ensure!(
        open.is_empty(),
        "{WHOSE} has to say whose these texts are, for no spec names them or several do: {}",
        open.join(", ")
    );
    for name in whose.no_text.keys().filter(|name| name.contains('/')) {
        let has_texts = found.iter().any(|text| part_for(name, &text.input).is_some());
        ensure!(has_texts, "{WHOSE}: `{name}` is no text, and neither is all the rest of its input");
    }
    check_copies(&whose.copies, &found, &inputs)?;
    Ok(found)
}

/// What a line of `xtask/coverage.toml` says of an input: `document/core` for `wasm*/document/core`, and nothing more for the whole input.
fn part_for<'a>(name: &'a str, input: &str) -> Option<&'a str> {
    let (own, part) = name.split_once('/').unwrap_or((name, ""));
    matches(own, input).then_some(part)
}

/// What a text is a copy of is an input, and no two are copies of each other: what both of them have would count for neither.
fn check_copies(
    copies: &BTreeMap<String, Vec<String>>,
    texts: &[Text],
    inputs: &BTreeSet<&str>,
) -> Result<()> {
    let mut open: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (name, of) in copies {
        let text = texts.iter().find(|text| text.name == *name);
        let text =
            text.with_context(|| format!("{WHOSE}: no text is called `{name}`, which is said to be a copy"))?;
        if let Some(other) = of.iter().find(|input| !inputs.contains(&input[..]) || **input == text.input) {
            bail!("{WHOSE}: `{name}` cannot be a copy of `{other}`");
        }
        ensure!(!of.is_empty(), "{WHOSE}: `{name}` is a copy of nothing");
        // The same part of the others.
        let path = &name[text.input.len()..];
        open.insert(name.clone(), of.iter().map(|input| format!("{input}{path}")).collect());
    }
    while let Some(name) = open.iter().find(|(_, of)| of.iter().all(|other| !open.contains_key(other))) {
        let name = name.0.clone();
        open.remove(&name);
    }
    let names: Vec<&str> = open.keys().map(String::as_str).collect();
    ensure!(open.is_empty(), "{WHOSE}: these are copies of each other: {}", names.join(", "));
    Ok(())
}

/// The lines of `[no-text]` about inputs that have texts too, each with how many files it is about. Every file of an input is in one text, or in
/// one such line: nothing that is pinned falls out of the count without a word.
fn no_text(known: &Known) -> Result<Vec<(String, usize)>> {
    let (whose, mut wrong) = (&known.whose, Vec::new());
    let mut found: BTreeMap<&String, usize> = BTreeMap::new();
    let mut of_input: BTreeMap<&String, Vec<&Text>> = BTreeMap::new();
    for text in &known.there {
        of_input.entry(&text.input).or_default().push(text);
    }
    for (input, texts) in of_input {
        let lines: Vec<(&String, Part)> = whose.none_of(input).collect();
        for (name, _) in &lines {
            found.entry(name).or_default();
        }
        if texts.iter().any(|text| text.is_whole_input()) && lines.is_empty() {
            continue;
        }
        let mut lost = Vec::new();
        let mut twice: BTreeMap<[&String; 2], Vec<String>> = BTreeMap::new();
        for path in files(&texts[0].directory)?.into_iter().filter(|path| !is_beside(path)) {
            let of_texts = texts.iter().filter_map(|text| Some((text.closeness(&path)?, &text.name)));
            let of_lines = lines.iter().filter_map(|(name, part)| Some((part.closeness(&path)?, *name)));
            let all: Vec<_> = of_texts.chain(of_lines).collect();
            let closest = all.iter().map(|(close, _)| *close).max();
            let mut have = all.iter().filter(|(close, _)| Some(*close) == closest).map(|(_, name)| *name);
            match (have.next(), have.next()) {
                (None, _) => lost.push(path),
                (Some(one), Some(other)) => twice.entry([one, other]).or_default().push(path),
                (Some(one), None) => *found.entry(one).or_default() += 1,
            }
        }
        let some = |files: &[String]| files[..files.len().min(4)].join(", ");
        for ([one, other], files) in &twice {
            let count = grouped(files.len());
            wrong
                .push(format!("{count} files of `{input}` are in `{one}` and in `{other}`: {}", some(files)));
        }
        if !lost.is_empty() {
            let count = grouped(lost.len());
            wrong.push(format!(
                "{count} files of `{input}` are in no text, and no line says why: {}",
                some(&lost)
            ));
        }
    }
    // What is about an input that is not here can have its files there.
    let is_whole = |name: &str| known.gone.iter().all(|text| part_for(name, &text.input).is_none());
    let empty = found.iter().filter(|(name, files)| **files == 0 && is_whole(name));
    wrong.extend(empty.map(|(name, _)| format!("`{name}` has no file")));
    ensure!(wrong.is_empty(), "{WHOSE}: {}", wrong.join("; "));
    let lines = found.into_iter().filter(|(name, _)| whose.no_text.contains_key(*name));
    Ok(lines.map(|(name, files)| (name.clone(), files)).collect())
}

/// A crate that counts units.
#[derive(Clone, Debug)]
pub struct Reader {
    pub package: String,
    /// Where its crate is.
    directory: String,
    pub counts: Counts,
}

/// The crates of a checkout that count units.
pub fn readers_in(tree: &Tree) -> Result<Vec<Reader>> {
    let crates = layout::all_crates(tree)?.into_iter();
    let reader = |own: Crate| {
        Some(Reader { package: own.name, directory: own.directory, counts: own.metadata.coverage? })
    };
    Ok(crates.filter_map(reader).collect())
}

/// The names of the files of a text.
pub fn files_of(text: &Text) -> Result<Vec<String>> {
    Ok(text.files()?.iter().map(|path| last(path).to_string()).collect())
}

/// Each crate with the texts that it reads.
pub type OfEach<'a> = Vec<(&'a Reader, Vec<&'a Text>)>;

/// Which crate reads which texts, and the texts that none reads.
pub fn readers<'a>(
    readers: &'a [Reader],
    texts: &'a [Text],
    files: impl Fn(&Text) -> Result<Vec<String>>,
) -> Result<(OfEach<'a>, Vec<&'a Text>)> {
    let mut of_each: OfEach<'_> = readers.iter().map(|reader| (reader, Vec::new())).collect();
    let mut unread = Vec::new();
    for text in texts {
        let mut own: Vec<usize> =
            (0..readers.len()).filter(|i| readers[*i].counts.inputs.contains(&text.name)).collect();
        // Who reads all of a kind reads a whole input, never a part of one.
        if own.is_empty()
            && text.is_whole_input()
            && readers.iter().any(|reader| !reader.counts.every.is_empty())
        {
            let names = files(text)?;
            let has = |pattern: &String| names.iter().any(|name| matches(pattern, name));
            own = (0..readers.len()).filter(|i| readers[*i].counts.every.iter().any(has)).collect();
        }
        match own[..] {
            [] => unread.push(text),
            [one] => of_each[one].1.push(text),
            _ => {
                let names: Vec<&str> = own.iter().map(|i| readers[*i].package.as_str()).collect();
                bail!("{} is read by {}: one of them has to", text.name, names.join(" and "));
            }
        }
    }
    Ok((of_each, unread))
}

/// Whether a name is one of a pattern, in which `*` is any part of a name.
pub fn matches(pattern: &str, name: &str) -> bool {
    let mut parts = pattern.split('*');
    let first = parts.next().unwrap_or_default();
    let Some(mut rest) = name.strip_prefix(first) else { return false };
    let parts: Vec<&str> = parts.collect();
    let Some((last, middle)) = parts.split_last() else { return rest.is_empty() };
    for part in middle {
        match rest.find(part) {
            Some(at) => rest = &rest[at + part.len()..],
            None => return false,
        }
    }
    rest.len() >= last.len() && rest.ends_with(last)
}

/// The texts whose sentences are named by their places, each with the file of these (`crates/units`).
fn files_of_rules(tree: &Tree) -> BTreeMap<String, String> {
    let of = |path: &String| match layout::part(path).1.split('/').collect::<Vec<_>>()[..] {
        ["spec-data", text, _, "rules.txt"] => Some((text.to_string(), path.clone())),
        _ => None,
    };
    tree.files.keys().filter_map(of).collect()
}

/// The program of one crate.
fn program_of(repo: &Repo, package: &str) -> Result<Programs> {
    Programs::build_these(repo, &[package.to_string()].into())
}

/// The programs of this checkout.
fn of_this(repo: &Repo) -> impl Fn(&BTreeSet<String>) -> Result<Programs> + '_ {
    |packages| Programs::build_these(repo, packages)
}

/// Where somebody who counts what never lands keeps what readers say.
#[derive(Clone, Debug)]
pub enum Keeps {
    /// By the tree: of a branch's own readers, which may open whatever there is.
    ByTree(ByTree),
    /// By what they have asked for, in this directory, for all trees together.
    ByQuestions(PathBuf),
}

/// What the readers of a checkout are asked with.
struct ToAsk<'a> {
    repo: &'a Repo,
    tree: &'a Tree,
    versions: &'a Versions,
    /// What the readers are built from: that checkout itself, or this one where it counts another by its own readers.
    sources: &'a Tree,
    start: &'a Start<'a>,
    /// Where the answers are taken from and kept by who counts what never lands.
    keeps: Option<&'a Keeps>,
}

impl ToAsk<'_> {
    /// What each of these readers says of its texts: as it was kept, or by its program. All that have to run are built in one go, and only these.
    fn lines(&self, set: VersionSet<'_>, of_each: &OfEach) -> Result<Vec<Result<String>>> {
        let answers = Answers::of(self.repo, self.tree, self.versions);
        let (answers, by_tree) = match self.keeps {
            None => (answers, None),
            Some(Keeps::ByTree(by_tree)) => (answers.of_no_landing(), Some(by_tree)),
            Some(Keeps::ByQuestions(place)) => (answers.shared(place.clone()), None),
        };
        let whats: Vec<Result<OfReader>> =
            of_each.iter().map(|(reader, own)| OfReader::of(self.sources, set, reader, own)).collect();
        let kept: Vec<Result<Option<String>>> = processors::in_parallel(&whats, |what| {
            let what = what.as_ref().map_err(|why| anyhow!("{why:#}"))?;
            match by_tree {
                Some(said) => said.of(&what.asked()),
                None => answers.kept(&what.asked()),
            }
        });
        let has_to = |(what, kept): (&Result<OfReader>, &Result<Option<String>>)| match (what, kept) {
            (Ok(what), Ok(None)) => Some(what.reader.package.clone()),
            _ => None,
        };
        let missing: BTreeSet<String> = whats.iter().zip(&kept).filter_map(has_to).collect();
        let programs = if missing.is_empty() { None } else { Some((self.start)(&missing)?) };
        let ask = |(what, kept): (Result<OfReader>, Result<Option<String>>)| -> Result<String> {
            let what = what?;
            if let Some(kept) = kept? {
                return Ok(kept);
            }
            let programs = programs.as_ref().context("a reader that has to run is built")?;
            let mut command = programs.command(&what.reader.package);
            command.arg("coverage");
            add_inputs(&mut command, &what.texts)?;
            add_inputs(&mut command, &what.beside)?;
            let answer = answers.ask(&what.asked(), &command)?;
            by_tree.map_or(Ok(()), |said| said.keep(&what.asked(), &answer))?;
            Ok(answer)
        };
        Ok(std::thread::scope(|scope| {
            let ask = &ask;
            let running: Vec<_> =
                whats.into_iter().zip(kept).map(|own| scope.spawn(move || ask(own))).collect();
            running.into_iter().map(|reader| reader.join().expect("no thread panicked")).collect()
        }))
    }
}

/// A reader with what it is asked for.
struct OfReader<'a> {
    reader: &'a Reader,
    sources: String,
    /// Whether it writes down what it asks for: one of a commit from before Dec 31 2026 does not.
    says_what_it_asks: bool,
    texts: Vec<(String, PathBuf)>,
    beside: Vec<(String, PathBuf)>,
}

impl<'a> OfReader<'a> {
    fn of(sources: &Tree, set: VersionSet<'_>, reader: &'a Reader, texts: &[&Text]) -> Result<OfReader<'a>> {
        let beside = reader.counts.reads.iter().map(|name| Ok((name.clone(), set.directory(name)?)));
        Ok(OfReader {
            reader,
            sources: reach::number_of(sources, &reader.package)?,
            says_what_it_asks: reach::is_built_from(sources, &reader.package, "asked")?,
            texts: texts.iter().map(|text| (text.name.clone(), text.place())).collect(),
            beside: beside.collect::<Result<_>>()?,
        })
    }

    fn asked(&self) -> Asked<'_> {
        Asked {
            package: &self.reader.package,
            sources: &self.sources,
            sees: self.says_what_it_asks.then_some(&self.reader.counts.sees),
            texts: &self.texts,
            beside: &self.beside,
            needs: self.reader.counts.takes.unwrap_or_default(),
        }
    }
}

/// The units of every text: from its reader, or else its sections. And what the readers say is wrong.
fn read(
    all: &[Reader],
    set: VersionSet<'_>,
    texts: &[Text],
    whose: &Whose,
    with_rules: &BTreeMap<String, String>,
    to_ask: &ToAsk<'_>,
    cannot: &mut Cannot<'_>,
) -> Result<(Vec<Unit>, Vec<Finding>)> {
    let (of_each, unread) = readers(all, texts, files_of)?;
    let of_each: Vec<_> = of_each.into_iter().filter(|(_, own)| !own.is_empty()).collect();
    let all_lines = to_ask.lines(set, &of_each)?;
    let (mut units, mut findings) = (Vec::new(), Vec::new());
    let copied = |text: &Text| -> Result<Vec<PathBuf>> {
        let of = whose.copies.get(&text.name).into_iter().flatten();
        of.map(|input| set.directory(input)).collect()
    };
    for text in unread {
        units.extend(sections(text, &text.files()?, &copied(text)?)?);
        let of_rules = with_rules.get(&text.name);
        findings.extend(
            of_rules.map(|path| Finding::new(path, 0, "no crate reads its text and holds it to that")),
        );
    }
    for ((reader, own), lines) in of_each.into_iter().zip(all_lines) {
        let package = &reader.package;
        let lines = match lines.with_context(|| format!("{package} counts its texts")) {
            Ok(lines) => lines,
            Err(why) => {
                cannot(reader, &own, why)?;
                continue;
            }
        };
        let (mut of_reader, read, wrong) = said(package, &own, with_rules, &lines)?;
        findings.extend(wrong);
        for text in own {
            let is_copy = whose.copies.contains_key(&text.name);
            let left = left_of(package, text, read.get(&text.name), is_copy)?;
            if !left.is_empty() {
                of_reader.extend(sections(text, &left, &copied(text)?)?);
            }
        }
        units.extend(of_reader);
    }
    Ok((units, findings))
}

/// The files of a text that its reader has not read. A text can be of the right kind, and written in a way that the crate does not know yet:
/// then it has read none. One in which it found something has to be a file of the text, and one in which it found
/// nothing has to be none: a line of `[no-text]` says why nothing is in it. Only a copy of other texts has files in which it changes nothing.
fn left_of(
    package: &str,
    text: &Text,
    read: Option<&BTreeMap<String, usize>>,
    is_copy: bool,
) -> Result<Vec<String>> {
    let mut left = text.files()?;
    let mut empty = Vec::new();
    for (path, units) in read.into_iter().flatten() {
        ensure!(
            text.directory.join(path).is_file(),
            "{package} says that it has read `{path}` of {}, which is not there",
            text.name
        );
        match (units, left.iter().position(|own| own == path)) {
            (0, Some(at)) if is_copy => drop(left.remove(at)),
            (0, Some(_)) => empty.push(&path[..]),
            (0, None) => {}
            (_, Some(at)) => drop(left.remove(at)),
            (_, None) => bail!(
                "{package} finds {units} units in `{path}` of {}, which is no file of that text",
                text.name
            ),
        }
    }
    ensure!(
        empty.is_empty(),
        "{package} has read these files of {} and finds nothing in them, and no line of `[no-text]` in {WHOSE} says why: {}",
        text.name,
        empty.join(", ")
    );
    Ok(left)
}

/// The files of a text that its reader has read: it prints a line of these beside those of the units.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Read {
    text: String,
    read: BTreeMap<String, usize>,
}

/// Which comments name each unit of a text, where only its reader can tell that.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Cited {
    text: String,
    cited: BTreeMap<String, BTreeSet<String>>,
}

/// What its reader says is wrong with how the repository names what a text says: a line of these beside those of the units. A text with a file of
/// rules has one also where nothing is wrong, so that nobody takes a file for right that was not looked at.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Wrong {
    text: String,
    wrong: Vec<String>,
}

/// The files of each text that its reader has read.
type AllRead = BTreeMap<String, BTreeMap<String, usize>>;

/// How many lines of a reader one processor takes apart at a time.
const MANY_LINES: usize = 2_000;

/// What one line of a reader says.
enum Printed {
    Unit(Box<Unit>),
    Wrong(Wrong),
    Cited,
    Read(Read),
}

impl Printed {
    fn of(package: &str, line: &str) -> Result<Printed> {
        let context = || format!("{package} prints `{line}`");
        let value: serde_json::Value = serde_json::from_str(line).with_context(context)?;
        Ok(if value.get("wrong").is_some() {
            Printed::Wrong(serde_json::from_value(value).with_context(context)?)
        } else if value.get("cited").is_some() {
            Printed::Cited
        } else if value.get("read").is_none() {
            Printed::Unit(serde_json::from_value(value).with_context(context)?)
        } else {
            Printed::Read(serde_json::from_value(value).with_context(context)?)
        })
    }
}

/// What a reader has printed: the units of its texts, which files of each it has read, and what is wrong. `with_rules` are the texts whose
/// sentences are named by their places, each with the file of these.
fn said(
    package: &str,
    own: &[&Text],
    with_rules: &BTreeMap<String, String>,
    lines: &str,
) -> Result<(Vec<Unit>, AllRead, Vec<Finding>)> {
    let (mut units, mut read, mut findings) = (Vec::<Unit>::new(), BTreeMap::new(), Vec::new());
    let mut held = BTreeSet::new();
    // A line says all by itself, and the largest reader has two hundred thousand.
    let lines: Vec<&str> = lines.lines().collect();
    let pieces: Vec<&[&str]> = lines.chunks(MANY_LINES).collect();
    let of_a_piece =
        |lines: &&[&str]| lines.iter().map(|line| Printed::of(package, line)).collect::<Result<Vec<_>>>();
    for piece in processors::in_parallel(&pieces, of_a_piece) {
        for one in piece? {
            match one {
                Printed::Unit(unit) => units.push(*unit),
                Printed::Wrong(Wrong { text, wrong }) => {
                    findings.extend(wrong.into_iter().map(|message| Finding::new(&text, 0, message)));
                    held.insert(text);
                }
                // Only `callers` goes by these.
                Printed::Cited => {}
                Printed::Read(Read { text, read: files }) => ensure!(
                    read.insert(text.clone(), files).is_none(),
                    "{package} says twice what it has read of {text}"
                ),
            }
        }
    }
    if let Some(unit) = units.iter().find(|unit| unit.kind.is_none() && unit.excluded.is_none()) {
        bail!("{package} does not say what kind of unit `{}` of {} is", unit.unit, unit.text);
    }
    let counted: BTreeSet<&str> = units.iter().map(|unit| unit.text.as_str()).collect();
    let named = counted.iter().copied().chain(read.keys().map(String::as_str));
    let named = named.chain(held.iter().map(String::as_str));
    if let Some(other) = named.into_iter().find(|name| own.iter().all(|text| text.name != **name)) {
        bail!("{package} counts `{other}`, which it was not given");
    }
    // What it does not say, nobody would miss: files that it leaves out, or a text in which it finds nothing.
    if let Some(silent) = counted.iter().find(|name| !read.contains_key(**name)) {
        bail!("{package} does not say which files of {silent} it has read");
    }
    if let Some(empty) = read.keys().find(|name| !counted.contains(&name[..])) {
        bail!("{package} has read {empty}, and finds nothing in it");
    }
    let not_held = own.iter().filter(|text| !held.contains(&text.name));
    findings.extend(not_held.filter_map(|text| with_rules.get(&text.name)).map(|path| {
        let message = format!("{package} does not hold it to its text, as `units::run` does");
        Finding::new(path, 0, message)
    }));
    for (text, files) in &read {
        let all = units.iter().filter(|unit| unit.text == *text).count();
        let of_files: usize = files.values().sum();
        ensure!(all == of_files, "{package} counts {all} units of {text}, and {of_files} in its files");
    }
    Ok((units, read, findings))
}

/// The lines of a reader that say which comments name what: by the text and its unit.
fn cited(package: &str, lines: &str) -> Result<BTreeMap<String, BTreeMap<String, BTreeSet<String>>>> {
    let mut found = BTreeMap::new();
    for line in lines.lines().filter(|line| line.contains("\"cited\"")) {
        let context = || format!("{package} prints `{line}`");
        let value: serde_json::Value = serde_json::from_str(line).with_context(context)?;
        if value.get("cited").is_some() {
            let Cited { text, cited } = serde_json::from_value(value).with_context(context)?;
            ensure!(
                !found.contains_key(&text),
                "{package} says twice which comments name the units of {text}"
            );
            found.insert(text, cited);
        }
    }
    Ok(found)
}

/// What shows the words of a text's units: a program and what it is asked, by the manifest of the text's reader. With `is_beside` it is what shows their Lean, too,
/// where the reader has that. `rfc-text` can show every RFC, whoever reads it: the first word can be the name of another crate.
fn shows<'a>(
    all: &'a [Reader],
    reader: &'a Reader,
    text: &str,
    is_beside: bool,
) -> Option<(&'a str, &'a [String])> {
    let of = |all: &'a BTreeMap<String, Vec<String>>| all.get(text).or_else(|| all.get("*"));
    let beside = if is_beside { of(&reader.counts.beside) } else { None };
    let line = beside.or_else(|| of(&reader.counts.words))?;
    Some(match line.split_first() {
        Some((first, rest)) if all.iter().any(|other| other.package == *first) => (first, rest),
        _ => (&reader.package, line),
    })
}

/// What a reader prints about its texts.
fn ask(mut command: Command, set: VersionSet<'_>, reader: &Reader, texts: &[&Text]) -> Result<String> {
    add_inputs(&mut command, &given(set, reader, texts)?)?;
    repo::output(&mut command)
}

/// What a reader of these texts is given: each with its directory, and what it reads beside them.
fn given(set: VersionSet<'_>, reader: &Reader, texts: &[&Text]) -> Result<Vec<(String, PathBuf)>> {
    let texts = texts.iter().map(|text| Ok((text.name.clone(), text.place())));
    let beside = reader.counts.reads.iter().map(|name| Ok((name.clone(), set.directory(name)?)));
    texts.chain(beside).collect()
}

fn add_inputs(command: &mut Command, given: &[(String, PathBuf)]) -> Result<()> {
    for (name, directory) in given {
        command.arg("--input").arg(format!("{name}={}", directory.to_str().context("not UTF-8")?));
    }
    Ok(())
}

/// The paths of the files of a directory, in their order.
pub fn files(directory: &Path) -> Result<Vec<String>> {
    let (mut found, mut open) = (Vec::new(), vec![String::new()]);
    while let Some(inside) = open.pop() {
        let place = directory.join(&inside);
        for entry in std::fs::read_dir(&place).with_context(|| format!("reading {}", place.display()))? {
            let entry = entry?;
            let path = format!("{inside}{}", entry.file_name().to_string_lossy());
            match entry.file_type()? {
                kind if kind.is_dir() => open.push(format!("{path}/")),
                kind if kind.is_file() => found.push(path),
                _ => {}
            }
        }
    }
    found.sort();
    Ok(found)
}

fn last(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// Sections, by their file and their name, each with what has to read it and its words.
type Sections = BTreeMap<(String, String), (&'static str, Vec<String>)>;

/// Every section of these files of a directory. The second one of a name is another one.
fn sections_of(directory: &Path, files: &[String]) -> Result<Sections> {
    let mut all = Sections::new();
    for path in files {
        let bytes = std::fs::read(directory.join(path)).with_context(|| format!("reading {path}"))?;
        let (reader, found) = cut(path, &String::from_utf8_lossy(&bytes));
        let mut names: BTreeMap<String, usize> = BTreeMap::new();
        for (heading, words) in found {
            let times = names.entry(heading.clone()).or_default();
            *times += 1;
            let name = if *times == 1 { heading } else { format!("{heading} ({times})") };
            all.insert((path.clone(), name), (reader, words));
        }
    }
    Ok(all)
}

/// These files of a text by their headings, for what no crate reads: a unit for each, or one for a whole file that has none. Of a copy, only what
/// it changes: a section that none of the others has in the same file, word for word, and one that all of them have there and it has not.
fn sections(text: &Text, files: &[String], copied: &[PathBuf]) -> Result<Vec<Unit>> {
    let unit = |path: &str, heading: &str, reader: &str| Unit {
        text: text.name.clone(),
        unit: if heading.is_empty() { path.to_string() } else { format!("{path}: {heading}") },
        kind: None,
        waits: vec![format!("{NO_READER}{reader}")],
        uses: Vec::new(),
        excluded: None,
        under: Vec::new(),
        subsystem: None,
    };
    let own = sections_of(&text.directory, files)?;
    let mut others = Vec::new();
    for directory in copied {
        let there: Vec<String> = self::files(directory)?.into_iter().filter(|path| text.has(path)).collect();
        let shown = directory.display();
        ensure!(!there.is_empty(), "{} is no copy of {shown}, which has none of its files", text.name);
        others.push(sections_of(directory, &there)?);
    }
    let has_words = |path: &String, words: &Vec<String>| {
        others.iter().flatten().any(|((other, _), (_, there))| other == path && there == words)
    };
    let changed = own.iter().filter(|((path, _), (_, words))| !has_words(path, words));
    let mut units: Vec<Unit> =
        changed.map(|((path, heading), (reader, _))| unit(path, heading, reader)).collect();
    if let Some((first, rest)) = others.split_first() {
        let is_gone = |name: &(String, String)| {
            !own.contains_key(name) && rest.iter().all(|other| other.contains_key(name))
        };
        let gone = first.iter().filter(|(name, _)| is_gone(name));
        units.extend(gone.map(|((path, heading), (reader, _))| {
            unit(path, format!("{heading}, which it takes out").trim_start_matches(", "), reader)
        }));
    }
    ensure!(!units.is_empty(), "nothing of {} is a text", text.name);
    Ok(units)
}

/// Whether a file is in a part of an input: a directory, a file, or a pattern for some of these.
fn is_in(path: &str, part: &str) -> bool {
    match part.contains('*') {
        true => matches(part, path) || matches(&format!("{part}/*"), path),
        false => path.strip_prefix(part).is_some_and(|rest| rest.is_empty() || rest.starts_with('/')),
    }
}

/// Whether a file is beside a text: its license, what a repository says of itself and is built with, its pictures, and what a page is shown with.
fn is_beside(path: &str) -> bool {
    let name = last(path).to_lowercase();
    // `LICENSE-MIT` too.
    let is_license = ["license", "copying", "notice", "patents"]
        .iter()
        .any(|start| name.strip_prefix(start).is_some_and(|rest| !rest.starts_with(char::is_alphanumeric)));
    let says = ["authors", "owners", "contributing", "code_of_conduct", "security"];
    let is_of_repository = says.contains(&name.split('.').next().unwrap_or_default());
    let builds = [
        "makefile",
        "make.bat",
        "build.bazel",
        "build.gn",
        "cargo.toml",
        "package.json",
        "package-lock.json",
    ];
    let extension = name.rsplit_once('.').map_or("", |(_, extension)| extension);
    let is_shown = ["png", "jpg", "jpeg", "gif", "svg", "css", "js", "ico", "woff", "woff2", "ttf"];
    let is_hidden = path.split('/').any(|name| name.starts_with('.'));
    let is_readme = path.to_lowercase().starts_with("readme");
    is_license
        || is_of_repository
        || is_hidden
        || is_readme
        || builds.contains(&&name[..])
        || is_shown.contains(&extension)
}

/// What has to read such a file, and its sections: each heading, and the words from there to the next one. What stands before the first one
/// belongs to that.
type Cut = (&'static str, Vec<(String, Vec<String>)>);

fn cut(path: &str, text: &str) -> Cut {
    let extension = last(path).rsplit_once('.').map_or("", |(_, extension)| extension);
    let (reader, mut found) = match extension {
        "html" | "htm" | "emu" => ("pages like this", of_tags(&without_code(text))),
        "bs" | "md" => ("sources like this", of_source(text)),
        "rst" => ("reStructuredText", of_underlines(text)),
        "spectec" => ("SpecTec", of_definitions(text)),
        "txt" => ("plain texts like this", of_numbers(text)),
        "pdf" => ("PDFs", Vec::new()),
        "c" | "cc" | "cpp" | "h" | "hpp" => ("C++", Vec::new()),
        _ => ("data like this", Vec::new()),
    };
    found.sort();
    match found.first_mut() {
        Some((at, _)) => *at = 0,
        None => found.push((0, String::new())),
    }
    let ends = found.iter().skip(1).map(|(at, _)| *at).chain([text.len()]).collect::<Vec<_>>();
    let words = |from: usize, to: usize| -> Vec<String> {
        String::from_utf8_lossy(&text.as_bytes()[from.min(to)..to])
            .split_whitespace()
            .map(str::to_string)
            .collect()
    };
    let sections = found.iter().zip(ends).map(|((at, heading), end)| (heading.clone(), words(*at, end)));
    (reader, sections.collect())
}

/// Where a tag ends: its `>` that is in no quotation marks.
fn end_of_tag(text: &str) -> Option<usize> {
    let mut quote = None;
    text.char_indices().find_map(|(at, c)| {
        match quote {
            Some(mark) if c == mark => quote = None,
            None if c == '"' || c == '\'' => quote = Some(c),
            None if c == '>' => return Some(at),
            _ => {}
        }
        None
    })
}

/// A page with spaces for its comments, scripts and styles.
fn without_code(page: &str) -> String {
    let lower = page.to_ascii_lowercase();
    let mut out = page.as_bytes().to_vec();
    for (start, end) in [("<!--", "-->"), ("<script", "</script>"), ("<style", "</style>")] {
        let mut at = 0;
        while let Some(from) = lower[at..].find(start).map(|found| at + found) {
            let to = lower[from..].find(end).map_or(lower.len(), |found| from + found + end.len());
            out[from..to].iter_mut().filter(|byte| **byte != b'\n').for_each(|byte| *byte = b' ');
            at = to;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// The headings of a page, each with its place and without the tags in it. One that is not closed ends with its line.
fn of_tags(page: &str) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    for (at, _) in page.match_indices("<h").chain(page.match_indices("<H")) {
        let rest = &page[at + 2..];
        let Some(level) = rest.chars().next().filter(|c| ('1'..='6').contains(c)) else { continue };
        if !rest[1..].starts_with(|c: char| c == '>' || c.is_whitespace()) {
            continue;
        }
        let inside = end_of_tag(rest).map_or("", |end| &rest[end + 1..]);
        let next = inside
            .find("<h")
            .into_iter()
            .chain(inside.find("<H"))
            .filter(|next| inside[next + 2..].starts_with(|c: char| ('1'..='6').contains(&c)));
        let next = next.min().unwrap_or(inside.len());
        let closed = [format!("</h{level}"), format!("</H{level}")];
        let end = closed.iter().filter_map(|close| inside[..next].find(close.as_str())).min();
        let end = end.or_else(|| inside.find('\n')).unwrap_or(inside.len());
        let mut shown = String::new();
        let mut is_tag = false;
        for c in inside[..end].chars() {
            match c {
                '<' => is_tag = true,
                '>' if is_tag => is_tag = false,
                _ if is_tag => {}
                _ => shown.push(c),
            }
        }
        let shown = shown.split_whitespace().collect::<Vec<_>>().join(" ");
        found.push((at, if shown.is_empty() { format!("h{level}") } else { shown }));
    }
    found
}

/// The lines of a text, each with where it begins.
fn numbered(text: &str) -> Vec<(usize, &str)> {
    text.split_inclusive('\n').map(|line| (line.as_ptr() as usize - text.as_ptr() as usize, line)).collect()
}

/// The headings of a source: `## Memory`, a line with `===` or `---` below it, and those of HTML. What stands before the text between
/// two `---`, and code, have none.
fn of_source(source: &str) -> Vec<(usize, String)> {
    let lines = numbered(source);
    let is_line = |(_, line): &(usize, &str)| line.trim() == "---";
    let mut start = 0;
    if lines.first().is_some_and(is_line) {
        start = lines.iter().skip(1).position(is_line).map_or(0, |end| end + 2);
    }
    let mut found = Vec::new();
    // The source with spaces for all that is no prose, so that every place is as it was.
    let mut prose = String::new();
    let mut is_code = false;
    for (i, (at, line)) in lines.iter().enumerate() {
        let trimmed = line.trim();
        let is_mark = i >= start && trimmed.starts_with("```");
        is_code ^= is_mark;
        let marks = trimmed.bytes().take_while(|byte| *byte == b'#').count();
        let below = lines.get(i + 1).map_or("", |(_, line)| line.trim());
        let is_underlined =
            below.len() >= 3 && (below.bytes().all(|b| b == b'=') || below.bytes().all(|b| b == b'-'));
        let is_alone = i == start || i > start && lines[i - 1].1.trim().is_empty();
        let heading = if i < start || is_code || is_mark {
            None
        } else if (1..=6).contains(&marks) && trimmed[marks..].starts_with(' ') {
            Some(&trimmed[marks..])
        } else {
            let is_text = trimmed.starts_with(char::is_alphanumeric) && !trimmed.contains('|');
            (is_underlined && is_alone && is_text).then_some(trimmed)
        };
        // `## Memory ## {#memory}`
        if let Some(heading) = heading {
            let heading = heading.split(" {#").next().unwrap_or_default();
            found.push((*at, heading.trim().trim_end_matches('#').trim().to_string()));
        }
        match i >= start && !is_code && !is_mark && heading.is_none() {
            true => prose.push_str(line),
            false => prose.extend(line.bytes().map(|byte| if byte == b'\n' { '\n' } else { ' ' })),
        }
    }
    found.extend(of_tags(&without_code(&prose)));
    found
}

/// The headings of reStructuredText: a line with another one of the same sign below it that is not much shorter.
fn of_underlines(source: &str) -> Vec<(usize, String)> {
    let is_line = |line: &str| {
        let mut signs = line.trim().bytes();
        let first = signs.next();
        first.is_some_and(|sign| sign.is_ascii_punctuation()) && signs.all(|sign| Some(sign) == first)
    };
    let lines = numbered(source);
    let headings = lines.windows(2).enumerate().filter(|(i, two)| {
        let (title, below) = (two[0].1.trim_end(), two[1].1.trim_end());
        let is_alone = *i == 0 || lines[i - 1].1.trim().is_empty() || is_line(lines[i - 1].1);
        let is_title = !title.is_empty() && !title.starts_with(' ') && !is_line(title);
        is_title && is_alone && is_line(below) && below.len() >= 3 && below.len() + 2 >= title.chars().count()
    });
    headings.map(|(_, two)| (two[0].0, two[0].1.trim().to_string())).collect()
}

/// The definitions of a SpecTec source, each by its first words: `relation Expr_ok`, `rule Step/block`. Those of one name in a row are one.
fn of_definitions(source: &str) -> Vec<(usize, String)> {
    let words = ["syntax", "def", "relation", "rule", "rulegroup", "grammar", "var"];
    let mut found: Vec<(usize, String)> = Vec::new();
    for (at, line) in numbered(source) {
        let Some((word, rest)) = line.split_once(' ').filter(|(word, _)| words.contains(word)) else {
            continue;
        };
        let name = rest.trim_start().split(|c: char| c.is_whitespace() || c == '(' || c == ':').next();
        let name = format!("{word} {}", name.unwrap_or_default());
        if found.last().is_none_or(|(_, last)| *last != name) {
            found.push((at, name));
        }
    }
    found
}

/// The numbered headings of a plain text, `3.1. Blocks`: a line by itself. Those of a table of contents and the items of a list have
/// others beside them.
fn of_numbers(text: &str) -> Vec<(usize, String)> {
    let lines = numbered(text);
    let is_empty =
        |at: Option<usize>| at.and_then(|at| lines.get(at)).is_none_or(|(_, line)| line.trim().is_empty());
    let mut found = Vec::new();
    for (i, (at, line)) in lines.iter().enumerate() {
        let Some((number, title)) = line.trim().split_once(' ') else { continue };
        let is_number = number.starts_with(|c: char| c.is_ascii_digit())
            && number.contains('.')
            && number.split('.').all(|part| part.len() < 3 && part.bytes().all(|byte| byte.is_ascii_digit()));
        let title = title.trim();
        if is_number
            && title.starts_with(char::is_uppercase)
            && is_empty(i.checked_sub(1))
            && is_empty(Some(i + 1))
        {
            found.push((*at, format!("{} {title}", number.trim_end_matches('.'))));
        }
    }
    found
}

/// Have each sentence that somebody has looked at wait for its Lean, and not for somebody to look at it. Says what is wrong with the files that have these.
fn looked_at(seen: &Seen, units: &mut [Unit]) -> Vec<Finding> {
    for unit in units.iter_mut().filter(|unit| unit.is_unseen()) {
        if seen.has(&unit.text, &unit.unit) {
            unit.waits
                .iter_mut()
                .filter(|what| *what == UNSEEN)
                .for_each(|what| *what = seen::WAITS.to_string());
        }
    }
    let mut there: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for unit in units.iter() {
        there.entry(&unit.text).or_default().insert(&unit.unit);
    }
    seen.wrong(&there)
}

impl Counted {
    fn new(rows: Vec<Row>, mut units: Vec<Unit>, texts: &[Text], whose: &Whose) -> Result<Counted> {
        let mut wrong = whose.scope.apply(&mut units);
        wrong.extend(looked_at(&whose.seen, &mut units));
        let of_text: BTreeMap<&str, &str> =
            texts.iter().map(|text| (text.name.as_str(), text.subsystem.as_str())).collect();
        // The units that are of another subsystem, by the text and the name; a name stands for its sentences too, where these are units.
        let mut elsewhere: BTreeMap<(String, String), &str> = BTreeMap::new();
        let mut is_there: BTreeSet<(String, String)> = BTreeSet::new();
        for (subsystem, texts) in &whose.units {
            for (text, units) in texts {
                let own =
                    of_text.get(&text[..]).with_context(|| format!("{WHOSE}: no text is called `{text}`"))?;
                ensure!(own != subsystem, "{WHOSE}: `{text}` is {subsystem}'s with all of its units");
                for unit in units {
                    let is_new = elsewhere.insert((text.clone(), unit.clone()), subsystem).is_none();
                    ensure!(is_new, "{WHOSE}: `{unit}` of `{text}` is named twice in `units`");
                }
            }
        }
        let mut found = Vec::new();
        let mut names = BTreeSet::new();
        let (mut unread, mut without_calls) = (BTreeSet::new(), BTreeSet::new());
        let mut waited: BTreeSet<(String, String)> = BTreeSet::new();
        for mut unit in units {
            ensure!(!unit.unit.is_empty(), "a unit of {} has no name", unit.text);
            ensure!(
                names.insert((unit.text.clone(), unit.unit.clone())),
                "{} has two units called `{}`",
                unit.text,
                unit.unit
            );
            let own =
                of_text.get(&unit.text[..]).with_context(|| format!("no text is called `{}`", unit.text))?;
            let whole = unit.unit.rsplit_once('/').filter(|_| is_a_part(&unit.unit)).map(|(whole, _)| whole);
            let names = [Some(&unit.unit[..]), whole].into_iter().flatten();
            let place = names
                .map(|name| (unit.text.clone(), name.to_string()))
                .find(|place| elsewhere.contains_key(place));
            let named = place.as_ref().map(|place| elsewhere[place].to_string());
            is_there.extend(place);
            let subsystem = named.or(unit.subsystem.clone()).unwrap_or_else(|| own.to_string());
            ensure!(
                rows.iter().any(|row| row.subsystem == subsystem),
                "`{}` of {} is of `{subsystem}`, which the map does not have",
                unit.unit,
                unit.text
            );
            if let Some(why) = whose.left_out.get(&unit.text) {
                unit.excluded = Some(why.clone());
            }
            let undecided = whose.undecided.get(&unit.text).into_iter().flatten();
            if let Some((name, asked)) = undecided.into_iter().find(|(name, _)| matches(name, &unit.unit)) {
                ensure!(
                    unit.excluded.is_none() && !unit.is_transcribed(),
                    "{UNDECIDED}: `{name}` of {} waits for a decision no more: `{}` is done",
                    unit.text,
                    unit.unit
                );
                unit.waits = vec![format!("{DECISION}{asked}")];
                waited.insert((unit.text.clone(), name.clone()));
            }
            if unit.kind.is_none() && unit.excluded.is_none() {
                unread.insert(unit.text.clone());
            }
            without_calls.insert(unit.text.clone());
            found.push((subsystem, unit));
        }
        for (_, unit) in found.iter().filter(|(_, unit)| !unit.uses.is_empty()) {
            without_calls.remove(&unit.text);
        }
        // Of a text that is not fetched there are none.
        let has_units = |text: &str| found.iter().any(|(_, unit)| unit.text == text);
        let mut gone = elsewhere.keys().filter(|place| !is_there.contains(place));
        if let Some((text, unit)) = gone.find(|(text, _)| has_units(text)) {
            bail!("{WHOSE}: `{text}` has no unit `{unit}`");
        }
        let named = whose.undecided.iter().flat_map(|(text, own)| own.keys().map(move |name| (text, name)));
        let mut gone = named.filter(|(text, name)| !waited.contains(&(text.to_string(), name.to_string())));
        if let Some((text, name)) = gone.find(|(text, _)| has_units(text)) {
            bail!("{UNDECIDED}: `{text}` has no unit `{name}`");
        }
        let is_closed = closed(&found);
        let left_out = whose.left_out.keys().cloned().collect();
        Ok(Counted { rows, units: found, is_closed, unread, without_calls, left_out, wrong, unused: None })
    }

    /// What is done, by text and version. A part of an input has the version of the input.
    fn done(&self, versions: &Versions) -> Result<AllDone> {
        let set = versions.set(DEFAULT_SET)?;
        let mut all = AllDone::new();
        for ((_, unit), is_closed) in self.units.iter().zip(&self.is_closed) {
            let input = unit.text.split('/').next().unwrap_or_default();
            let done = all.entry(format!("{} {}", unit.text, set.version(input)?)).or_default();
            if unit.kind.is_some() {
                done.units.insert(unit.unit.clone());
            }
            if unit.is_transcribed() {
                done.transcribed.insert(unit.unit.clone());
                if *is_closed && !self.without_calls.contains(&unit.text) {
                    done.closed.insert(unit.unit.clone());
                }
            }
        }
        Ok(all)
    }

    /// Whether a decision gives a unit up, which its reader has read there. A line that leaves a whole text out names a decision too, whatever
    /// that says of the text: it gives up nothing that was done.
    fn is_given_up(&self, unit: &Unit) -> bool {
        let is_by_a_decision = unit.excluded.as_ref().is_some_and(|why| is_a_decision(why));
        is_by_a_decision && !self.left_out.contains(&unit.text)
    }

    /// The same with these units done, and those that a decision gives up: nothing that calls one of them waits for it then. Only what was
    /// done at the base is put back, or a unit that was given up long ago would make up for one that is lost.
    fn with(&self, undone: &BTreeMap<(String, String), String>, before: &AllDone) -> Counted {
        let had = transcribed(before);
        let mut units = self.units.clone();
        for (_, unit) in &mut units {
            let is_said = undone.contains_key(&(unit.text.clone(), unit.unit.clone()));
            if (is_said || self.is_given_up(unit)) && had.contains(&(unit.text.as_str(), unit.unit.as_str()))
            {
                (unit.excluded, unit.waits, unit.uses) = (None, Vec::new(), Vec::new());
            }
        }
        let is_closed = closed(&units);
        self.of_units(units, is_closed)
    }

    /// The same with every unit done that is written and only waits for a second reader, of itself or of what it calls: who reads does so on `main` (spec 006 DEC-23), so a landing is held to what is
    /// written.
    fn as_written(&self) -> Counted {
        let mut units = self.units.clone();
        for (_, unit) in units.iter_mut().filter(|(_, unit)| unit.is_read_once()) {
            unit.waits.clear();
        }
        let is_closed = closed(&units);
        self.of_units(units, is_closed)
    }

    /// The units of each text that somebody had read at the base and that wait for a second reader again, since they or the Lean that they name have changed.
    fn open_again(&self, before: &AllDone) -> Vec<String> {
        const SHOWN: usize = 5;
        let had = transcribed(before);
        let mut again: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (_, unit) in &self.units {
            if unit.is_read_once() && had.contains(&(unit.text.as_str(), unit.unit.as_str())) {
                again.entry(&unit.text).or_default().push(&unit.unit);
            }
        }
        let show = |(text, units): (&str, Vec<&str>)| {
            let more = if units.len() > SHOWN { ", …" } else { "" };
            let some = units[..units.len().min(SHOWN)].join(", ");
            format!(
                "{text}: {} units that somebody had read wait for a second reader again: {some}{more}",
                grouped(units.len())
            )
        };
        again.into_iter().map(show).collect()
    }

    /// The same count with these units.
    fn of_units(&self, units: Vec<(String, Unit)>, is_closed: Vec<bool>) -> Counted {
        Counted {
            rows: self.rows.clone(),
            units,
            is_closed,
            unread: self.unread.clone(),
            without_calls: self.without_calls.clone(),
            left_out: self.left_out.clone(),
            wrong: Vec::new(),
            unused: self.unused.clone(),
        }
    }

    /// The units that were done and that a decision gives up now, each with that.
    fn given_up(&self, before: &AllDone) -> Vec<String> {
        let had = transcribed(before);
        let is_lost =
            |unit: &&Unit| self.is_given_up(unit) && had.contains(&(unit.text.as_str(), unit.unit.as_str()));
        let lost = self.units.iter().map(|(_, unit)| unit).filter(is_lost);
        let why = |unit: &Unit| unit.excluded.clone().unwrap_or_default();
        lost.map(|unit| format!("done, and given up by {}: {}:{}", why(unit), unit.text, unit.unit)).collect()
    }

    /// The counts of the units that this is true of.
    fn count(&self, is_in: impl Fn(&str, &Unit) -> bool) -> Count {
        let mut count = Count::default();
        let unused = self.unused.as_ref().map(Unused::by_unit).unwrap_or_default();
        for ((subsystem, unit), is_closed) in self.units.iter().zip(&self.is_closed) {
            // A paragraph that turned out to ask for nothing is shown with why, and is no unit.
            let is_none = unit.kind == Some(Kind::Prose) && unit.excluded.is_some();
            if is_in(subsystem, unit) && unit.is_unseen() {
                count.prose += 1;
            } else if is_in(subsystem, unit) && !is_none {
                let is_known = !self.without_calls.contains(&unit.text);
                // What is written and does nothing is to be done, whoever has read it.
                let lacks = unused
                    .get(&(unit.text.as_str(), unit.unit.as_str()))
                    .filter(|_| unit.is_transcribed() || unit.is_read_once());
                if let Some(lacks) = lacks.or_else(|| unit.is_used_by_nobody().map(|_| &USER)) {
                    let untied = usize::from(lacks.starts_with(THEOREM));
                    count.add(Count { units: 1, unused: 1 - untied, untied, ..Count::default() });
                    continue;
                }
                count.add(Count {
                    units: 1,
                    read_once: usize::from(unit.is_read_once()),
                    nothing_yet: usize::from(unit.is_nothing_yet()),
                    marked: usize::from(unit.state().is_marked()),
                    transcribed: usize::from(unit.is_transcribed()),
                    closed: usize::from(*is_closed && is_known),
                    unknown: usize::from(unit.is_transcribed() && !is_known),
                    left_out: usize::from(unit.excluded.is_some()),
                    unread: usize::from(unit.kind.is_none() && unit.excluded.is_none()),
                    ..Count::default()
                });
            }
        }
        count
    }

    /// How far each unit is.
    fn listed(&self) -> impl Iterator<Item = Listed> + '_ {
        self.units.iter().map(|(subsystem, unit)| Listed {
            text: unit.text.clone(),
            unit: unit.unit.clone(),
            subsystem: subsystem.clone(),
            state: unit.state(),
        })
    }

    /// Every subsystem, or the texts of the named ones, and the constructs that hold the most back.
    fn show(&self, named: &[String], texts: &[Text]) -> String {
        let head = "Units | Written, of all that counts | Of these read once | Transcribed | Closed | Nobody has held its Lean against it | Written, and nothing uses it yet | \
                    Written, and no theorem ties it to what runs | Left out | Asks for nothing, as one agent says | In texts without a reader | Paragraphs not looked at";
        let line = "|---|---|---|---|---|---|---|---|---|---|---|---|---|";
        let mut out = String::new();
        if named.is_empty() {
            let _ = writeln!(out, "| Subsystem | {head} |\n{line}");
            for row in &self.rows {
                let count = self.count(|subsystem, _| subsystem == row.subsystem);
                let _ = writeln!(out, "| {} | {} |", row.subsystem, count.cells());
            }
            let _ = writeln!(out, "| **All** | {} |", self.count(|_, _| true).cells());
        }
        for name in named {
            let _ = writeln!(out, "**{name}**\n\n| Text | {head} |\n{line}");
            let own: BTreeSet<&str> =
                self.units.iter().filter(|(of, _)| of == name).map(|(_, unit)| unit.text.as_str()).collect();
            for text in own {
                let count = self.count(|subsystem, unit| subsystem == name && unit.text == text);
                let _ = writeln!(out, "| {text} | {} |", count.cells());
            }
            let _ = writeln!(out, "| **All** | {} |\n", self.count(|subsystem, _| subsystem == name).cells());
        }
        let is_named = |subsystem: &str| named.is_empty() || named.iter().any(|name| name == subsystem);
        let constructs = self.constructs(is_named);
        let shown = if named.is_empty() { SHOWN } else { constructs.len() };
        let _ =
            writeln!(out, "\nWhat units wait for, with how many it holds back; a unit can wait for several:");
        for (construct, units) in constructs.iter().take(shown) {
            let _ = writeln!(out, "{:>8}  {construct}", grouped(*units));
        }
        if constructs.len() > shown {
            let _ = writeln!(out, "and {} more: name a subsystem to see its own", constructs.len() - shown);
        }
        let mut left_out: BTreeMap<&str, usize> = BTreeMap::new();
        for (_, unit) in self.units.iter().filter(|(of, _)| is_named(of)) {
            unit.excluded.iter().for_each(|why| *left_out.entry(why).or_default() += 1);
        }
        if !left_out.is_empty() {
            let _ = writeln!(out, "\nWhat is left out, and why:");
            for (why, units) in left_out {
                let _ = writeln!(out, "{:>8}  {why}", grouped(units));
            }
        }
        let unread =
            texts.iter().filter(|text| self.unread.contains(&text.name) && is_named(&text.subsystem));
        let _ = writeln!(
            out,
            "\n{} of {} texts have files that no crate reads yet: each of their sections is a unit, and a file without any is one.",
            unread.count(),
            texts.iter().filter(|text| is_named(&text.subsystem)).count()
        );
        out
    }

    /// What holds units back, the most first.
    fn constructs(&self, is_named: impl Fn(&str) -> bool) -> Vec<(&str, usize)> {
        let mut held: BTreeMap<&str, usize> = BTreeMap::new();
        let is_open = |unit: &Unit| unit.excluded.is_none() && !unit.is_unseen();
        for (_, unit) in self.units.iter().filter(|(of, unit)| is_named(of) && is_open(unit)) {
            let own: BTreeSet<&str> = unit.waits.iter().map(String::as_str).collect();
            own.into_iter().for_each(|what| *held.entry(what).or_default() += 1);
        }
        let mut held: Vec<(&str, usize)> = held.into_iter().collect();
        held.sort_by_key(|(what, units)| (std::cmp::Reverse(*units), *what));
        held
    }
}

/// Which units are closed: transcribed, with everything that they call, and what that calls. The number of a section means what is
/// below it too, its name its sentences where these are units (`5.3/2`), and the name of a text all of it. A sentence that needs nothing holds nobody
/// back. A name without a unit leaves the caller open, for nobody knows whether what it calls is there.
fn closed(units: &[(String, Unit)]) -> Vec<bool> {
    let places: BTreeMap<(&str, &str), usize> =
        units.iter().enumerate().map(|(i, (_, unit))| ((&unit.text[..], &unit.unit[..]), i)).collect();
    let texts: BTreeSet<&str> = units.iter().map(|(_, unit)| &unit.text[..]).collect();
    let mut is_closed: Vec<bool> = units.iter().map(|(_, unit)| unit.is_transcribed()).collect();
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); units.len()];
    for (i, (_, unit)) in units.iter().enumerate() {
        for used in &unit.uses {
            let other = used.split_once([':', '#']).filter(|(text, _)| texts.contains(text));
            let (text, name) = if places.contains_key(&(&unit.text[..], &used[..])) {
                (&unit.text[..], &used[..])
            } else {
                other.unwrap_or((&unit.text[..], &used[..]))
            };
            let mut called: Vec<usize> = places.get(&(text, name)).copied().into_iter().collect();
            let starts = |start: String| -> Vec<usize> {
                let own = places.range((text, &start[..])..);
                let own = own.take_while(|((of, name), _)| *of == text && name.starts_with(&start));
                own.map(|(_, callee)| *callee).collect()
            };
            if is_a_number(name) {
                called.extend(starts(format!("{name}.")));
            }
            let is_part = |callee: &usize| is_a_part(&units[*callee].1.unit);
            called.extend(starts(format!("{name}/")).into_iter().filter(is_part));
            let is_there = !called.is_empty();
            called.retain(|callee| !is_part(callee) || !units[*callee].1.is_nothing());
            // `rfc6066` means all of that text that is to do.
            if called.is_empty() && texts.contains(&used[..]) {
                let all = places.range((&used[..], "")..).take_while(|((of, _), _)| *of == used);
                called.extend(all.map(|(_, unit)| *unit).filter(|unit| units[*unit].1.excluded.is_none()));
            }
            is_closed[i] &= is_there || !called.is_empty();
            called.into_iter().for_each(|callee| callers[callee].push(i));
        }
    }
    let mut open: Vec<usize> = (0..units.len()).filter(|i| !is_closed[*i]).collect();
    while let Some(callee) = open.pop() {
        for caller in &callers[callee] {
            if is_closed[*caller] {
                is_closed[*caller] = false;
                open.push(*caller);
            }
        }
    }
    is_closed
}

/// The unit of a line of a text's list, where a name has `_` for its spaces: a section of `spec-data/scope.txt` is named as the text has it, `Amendment 1, 6.8`.
fn unit_of(line: &str) -> String {
    line.split('\t').next().unwrap_or_default().replace('_', " ")
}

/// Refuse to write marks for a text whose words may not be here when it has no file of rules at this place.
fn needs_rules(name: &str, rules: &str, is_there: bool) -> Result<()> {
    ensure!(
        is_there,
        "the words of {name} may not be here (xtask/words.toml), and it has no {rules}, by which its marks go by places alone: first `cargo xtask coverage --rules {name}`"
    );
    Ok(())
}

/// Whether a unit is a sentence of one by its place there, `5.3/2`.
fn is_a_part(name: &str) -> bool {
    let place = name.rsplit_once('/').map(|(_, place)| place);
    place.is_some_and(|place| !place.is_empty() && place.bytes().all(|byte| byte.is_ascii_digit()))
}

/// `coverage --show`, `--sentences`, `--left-out`, `--rules`, `--mark`, `--hold` and `--sign`: what one text says, and what is said of it. None of these when it is asked for
/// nothing of one text.
fn of_one_text(repo: &Repo, args: &Args, known: &Known) -> Result<Option<Verdict>> {
    const ASKS: [&str; 7] = ["show", "sentences", "left-out", "rules", "mark", "hold", "sign"];
    let asked: Vec<(&str, &str)> = ASKS.iter().filter_map(|ask| Some((*ask, args.value(ask)?))).collect();
    let by = args.value("by");
    ensure!(
        by.is_some() == args.value("sign").is_some() && (by.is_some() || args.values("but").is_empty()),
        "`--sign <text> --by <lane> [<unit> …] [--but <unit> …]` says who has read what"
    );
    let [(ask, name)] = asked[..] else {
        ensure!(
            asked.is_empty(),
            "one of `--show`, `--sentences`, `--left-out`, `--rules`, `--mark`, `--hold` and `--sign` at a time"
        );
        return Ok(None);
    };
    if ask == "hold" {
        // A file says what somebody has found; sections, or nothing, ask for what waits there.
        return match &args.positional[..] {
            [file] if Path::new(file).is_file() => hold::hold(repo, name, file).map(Some),
            sections => hold::show(repo, name, sections).map(Some),
        };
    }
    if ["show", "sentences", "left-out"].contains(&ask) {
        let texts = known.texts_asked(name, &args.positional)?;
        ensure!(ask == "show" || texts.iter().all(|(_, units)| units.is_empty()), "`--{ask}` is about texts");
        // Each reader reads all comments of the repository, whatever it is asked, so they do that beside each other.
        let said = processors::in_parallel(&texts, |(name, units)| known.ask_of(repo, ask, name, units));
        for ((name, _), said) in texts.iter().zip(said) {
            let said = said?;
            if texts.len() > 1 {
                println!("# {name}");
            }
            print!("{said}");
        }
        return Ok(Some(Verdict::Pass));
    }
    // `--show x690:8.1.3`, as messages have it.
    let (name, unit) = name.split_once(':').map_or((name, None), |(name, unit)| (name, Some(unit)));
    let words: Vec<&str> = unit.into_iter().chain(args.positional.iter().map(String::as_str)).collect();
    let but = args.values("but").iter().map(String::as_str);
    let but: Vec<&str> = but.clone().next().map(|_| "--but").into_iter().chain(but).collect();
    let (command, file, words) = match (ask, by) {
        ("mark", _) => {
            ensure!(words.len() == 1 && unit.is_none(), "`--mark <text> <file>` takes one file of marks");
            ("marks", "marks.txt", words)
        }
        ("sign", Some(by)) => ("sign", "readings.txt", [vec![by], words, but].concat()),
        _ => {
            ensure!(words.is_empty(), "`--{ask}` is about one text");
            (ask, "rules.txt", words)
        }
    };
    if ask == "mark" {
        known.has_places(repo, name)?;
    }
    let said = known.ask_of(repo, command, name, &words)?;
    let path = known.place_of(name, file)?;
    let changes = if ask == "rules" {
        known.what_rules_change(name, &path, &said)
    } else {
        known.how_many(&path, &said)
    };
    changes.iter().for_each(|line| println!("{line}"));
    write_file(repo, &path, &said)?;
    if ask == "mark" {
        known.forget_readings(repo, name)?.iter().for_each(|line| println!("{line}"));
    }
    Ok(Some(Verdict::Pass))
}

/// Texts for who marks many of their sentences at once (`marking.rs`): what the reader of each says of them, and where their marks go.
pub struct Marker<'a> {
    repo: &'a Repo,
    known: Known,
    programs: Programs,
    texts: Vec<Marked>,
}

/// One of them.
struct Marked {
    name: String,
    /// Whether it is a web standard: the reader of these keeps their marks itself, and wants to see what they are about.
    is_web: bool,
    has_words: bool,
}

impl<'a> Marker<'a> {
    pub fn of(repo: &'a Repo, names: &[String]) -> Result<Marker<'a>> {
        let known = Known::of(repo)?;
        let all = readers_in(&known.tree)?;
        let one = |name: &String| -> Result<Marked> {
            let (text, reader) = known.reader_of(&all, name)?;
            Ok(Marked {
                name: name.clone(),
                is_web: reader.package == "notation",
                has_words: words::may_be_quoted(repo, &known.versions, &text.input)?,
            })
        };
        let texts = names.iter().map(one).collect::<Result<_>>()?;
        Ok(Marker { repo, programs: program_of(repo, "notation")?, texts, known })
    }

    /// Whether there is a text with this name.
    pub fn has(&self, name: &str) -> bool {
        self.known.there.iter().chain(&self.known.gone).any(|text| text.name == name)
    }

    /// Every sentence of each text that stands in a section that counts, in a line with a TAB between its name, kind, state, mark and words.
    pub fn lists(&self) -> Result<Vec<String>> {
        let web: Vec<&str> =
            self.texts.iter().filter(|text| text.is_web).map(|text| text.name.as_str()).collect();
        let mut lists: BTreeMap<&str, String> = BTreeMap::new();
        if !web.is_empty() {
            let listing = repo::output(self.programs.command("notation").args(["web", "listing"]).args(web))?;
            for line in listing.lines() {
                let cells: Vec<&str> = line.splitn(7, '\t').collect();
                let [text, unit, kind, waits, under, mark, words] = cells[..] else {
                    bail!("no unit with its text, name, kind, state, headings, mark and words: {line}")
                };
                let of_text =
                    self.texts.iter().find(|own| own.name == text).context("nobody asked for it")?;
                let under: Vec<String> = under.split(' ').map(str::to_string).collect();
                let out = lists.entry(&of_text.name).or_default();
                if self.counts(text, unit, &under) {
                    *out += &format!("{unit}\t{kind}\t{waits}\t{mark}\t{words}\n");
                }
            }
        }
        for text in self.texts.iter().filter(|text| !text.is_web) {
            let list = self.known.ask_of(self.repo, "list", &text.name, &[])?;
            let own = list
                .lines()
                .filter(|line| self.counts(&text.name, &unit_of(line), &[]))
                .map(|line| format!("{line}\n"))
                .collect();
            lists.insert(&text.name, own);
        }
        Ok(self.texts.iter().map(|text| lists.remove(text.name.as_str()).unwrap_or_default()).collect())
    }

    /// Whether a unit counts: nobody has to look at what stands in a section that does not.
    fn counts(&self, text: &str, unit: &str, under: &[String]) -> bool {
        self.known.whose.scope.lines.of(text, unit, under, &[]).is_none()
    }

    /// What stands under the mark of a sentence with these words in a file for `take`; `i` is the number of its text.
    pub fn under(&self, i: usize, words: &str, beginning: &str) -> Option<String> {
        let text = &self.texts[i];
        let number = || format!("#{:016x}", units::marks::number_of(words));
        text.is_web.then(|| if text.has_words { beginning.to_string() } else { number() })
    }

    /// Where the files of a text are, unless it is a web standard: these are in no text's directory of their own.
    pub fn directory(&self, i: usize) -> Result<Option<PathBuf>> {
        let own = &self.texts[i];
        let text = self.known.there.iter().find(|text| text.name == own.name);
        let text = text.with_context(|| format!("no text `{}` is here", own.name))?;
        Ok((!own.is_web).then(|| text.place()))
    }

    /// The file of what somebody has looked at in a text: where it is or goes, and what it has.
    pub fn seen(&self, i: usize) -> Result<(String, String)> {
        let path = self.known.place_of(&self.texts[i].name, seen::FILE)?;
        let text = self.known.tree.files.get(&path).cloned().unwrap_or_default();
        Ok((path, text))
    }

    /// Have it be this one, or none, and say how much is new in it.
    pub fn keep_seen(&self, path: &str, before: &str, now: Option<&str>) -> Result<Option<String>> {
        if now.unwrap_or_default() == before {
            return Ok(None);
        }
        match now {
            Some(now) => write_file(self.repo, path, now)?,
            None => std::fs::remove_file(self.repo.path(path)).with_context(|| format!("removing {path}"))?,
        }
        let (was, is) = (seen::names(before)?, seen::names(now.unwrap_or_default())?);
        Ok(Some(format!(
            "{path}: {} sentences were looked at and wait for their Lean, {} new and {} gone",
            grouped(is.len()),
            grouped(is.difference(&was).count()),
            grouped(was.difference(&is).count())
        )))
    }

    /// Put the marks of files into those of their texts, all of a text or none; and say how many these are.
    pub fn take(&self, given: &[(usize, PathBuf)]) -> Result<Vec<String>> {
        let mut changes = Vec::new();
        let mut web = Vec::new();
        for (i, given) in given {
            let given = given.to_str().context("a path in UTF-8")?;
            let Marked { name, is_web, .. } = &self.texts[*i];
            if *is_web {
                web.extend([name.as_str(), given]);
                continue;
            }
            self.known.has_places(self.repo, name)?;
            let said = self.known.ask_of(self.repo, "marks", name, &[given])?;
            let path = self.known.place_of(name, "marks.txt")?;
            changes.extend(self.known.how_many(&path, &said));
            write_file(self.repo, &path, &said)?;
            changes.extend(self.known.forget_readings(self.repo, name)?);
        }
        if !web.is_empty() {
            let said = repo::output(self.programs.command("notation").args(["web", "mark"]).args(web))?;
            changes.extend(said.lines().map(str::to_string));
        }
        Ok(changes)
    }
}

fn write_file(repo: &Repo, path: &str, text: &str) -> Result<()> {
    let path = repo.path(path);
    std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
    std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))
}

/// Whether a name is that of a section of a numbered text: `5.1.7`, `A`, `B.2`.
fn is_a_number(name: &str) -> bool {
    let mut parts = name.split('.');
    let first = parts.next().unwrap_or_default();
    let is_digits =
        |part: &str| (1..=3).contains(&part.len()) && part.bytes().all(|byte| byte.is_ascii_digit());
    let is_letter = first.len() == 1 && first.bytes().all(|byte| byte.is_ascii_uppercase());
    (is_digits(first) || is_letter) && parts.all(is_digits)
}

/// A subsystem, what runs for it say, and how many say so.
type Says<'a> = (&'a str, String, usize);

/// A suite that is there, with what its expectations say of its runs: nothing is run.
struct Expected {
    /// `test262`, `crypto/cavp`.
    name: String,
    subsystem: String,
    /// Without what it reads, nobody knows.
    said: Result<Summary, String>,
}

impl Expected {
    /// The runs that do not pass, those that are as they are meant to be apart from the others: by what they say, each with the subsystem that
    /// they are for, and how many they are. A suite of which nobody knows what it says has one that is not.
    fn not_passing<'a>(&'a self, whose: &'a Whose, explains: &Explains, is_meant: bool) -> Vec<Says<'a>> {
        let said = match &self.said {
            Ok(said) => said,
            Err(_) if is_meant => return Vec::new(),
            Err(why) => return vec![(&self.subsystem, why.clone(), 1)],
        };
        let own = said.reasons.iter().filter(|reason| explains.is_meant(&reason.cause) == is_meant);
        let of = |reason: &'a Reason| {
            let own = whose.runs.get(&self.says(&reason.cause)).unwrap_or(&self.subsystem);
            (own.as_str(), format!("{}, {}", self.name, reason.cause), reason.runs)
        };
        own.map(of).collect()
    }

    /// What such a run says, as `xtask/coverage.toml` names it.
    fn says(&self, cause: &Cause) -> String {
        format!("{}: {}", self.name, cause.why)
    }
}

/// What says of a run of a checkout whether it is as it is meant to be.
pub struct Explains {
    specs: BTreeMap<u16, Spec>,
    /// The rows of `docs/disagreements.md`, each by the name of its case: `| `caller-of-a-function` | …`.
    rows: BTreeSet<String>,
}

/// The one place of what implementations and suites do otherwise than their texts (spec 004 FR26).
pub const DISAGREEMENTS: &str = "docs/disagreements.md";

/// The rows of that page.
pub fn disagreements(tree: &Tree) -> BTreeSet<String> {
    let page = tree.files.get(DISAGREEMENTS).map_or("", String::as_str);
    let rows = page.lines().filter_map(|line| line.strip_prefix("| `")?.split_once('`'));
    rows.map(|(name, _)| name.to_string()).collect()
}

/// The row that an explanation names: `docs/disagreements.md, caller-of-a-function`.
pub fn row_of(explained: &str) -> Option<&str> {
    explained.strip_prefix(DISAGREEMENTS)?.strip_prefix(", ").map(str::trim)
}

impl Explains {
    pub fn of(tree: &Tree) -> Explains {
        Explains { specs: specs::read(tree).0, rows: disagreements(tree) }
    }

    /// Whether a run that does not pass is as it is meant to be, by what explains it and never by what it says: a decision or a requirement that is there and leaves
    /// something out by its title, `spec 063 DEC-3`; that no edition has it; that it is no test; or a row of the page of the disagreements.
    pub fn is_meant(&self, cause: &Cause) -> bool {
        let Some(explained) = &cause.explained else { return false };
        let leaves_out = |Citation { spec, item, .. }: Citation| {
            let title = self.specs.get(&spec).zip(item).and_then(|(spec, item)| spec.titles.get(&item));
            title.is_some_and(|title| title.ends_with("left out"))
        };
        [NO_EDITION, NO_TEST].contains(&explained.as_str())
            || row_of(explained).is_some_and(|row| self.rows.contains(row))
            || citations(explained).into_iter().any(leaves_out)
    }
}

/// The subsystem of a suite: its crate says whose it is, or the spec of its sub-project does, `subprojects/crypto/specs/063-cryptography`.
fn subsystem_of<'a>(suite: &own_suites::OwnSuite, tree: &Tree, rows: &'a [Row]) -> Result<&'a Row> {
    let folder = format!("{}specs/", layout::folder(layout::uncalled(&suite.name).0));
    let number = |path: &String| path.strip_prefix(&folder)?.split('-').next()?.parse::<u16>().ok();
    let specs: BTreeSet<u16> = tree.files.keys().filter_map(number).collect();
    let is_its = |row: &&Row| match suite.subsystem() {
        Some(subsystem) => row.subsystem == subsystem,
        None => row.specs.iter().any(|spec| specs.contains(spec)),
    };
    rows.iter().find(is_its).with_context(|| {
        format!(
            "the map has no subsystem {}for the suite {}: {} has them all",
            suite.subsystem().map_or(String::new(), |said| format!("`{said}` ")),
            suite.name,
            map::SPEC
        )
    })
}

/// Every suite of the project; with names, those that say something about these subsystems.
fn expected(repo: &Repo, known: &Known, set: VersionSet<'_>, named: &[String]) -> Result<Vec<Expected>> {
    let is_asked = |suite: &str, own: &str| {
        let start = format!("{suite}: ");
        let others = known.whose.runs.iter().filter(|(runs, _)| runs.starts_with(&start));
        let mut of = others.map(|(_, subsystem)| subsystem.as_str()).chain([own]);
        named.is_empty() || of.any(|subsystem| named.iter().any(|name| name == subsystem))
    };
    let mut all = Vec::new();
    if is_asked("test262", "ECMA-262") {
        let said = Ok(suites::expected(repo, set)?);
        all.push(Expected { name: "test262".to_string(), subsystem: "ECMA-262".to_string(), said });
    }
    let lacking = generate::lacking(repo)?;
    for suite in own_suites::all(&known.tree)? {
        let row = subsystem_of(&suite, &known.tree, &known.rows)?;
        if !is_asked(&suite.name, &row.subsystem) {
            continue;
        }
        let said = match suite.without(&known.tree, &known.versions, set.name, &lacking)? {
            Some(why) => Err(why),
            None => Ok(suite.expected(repo, &known.tree, set)?),
        };
        all.push(Expected { name: suite.name, subsystem: row.subsystem.clone(), said });
    }
    if named.is_empty() {
        known.whose.check_runs(&known.rows, &all)?;
    }
    Ok(all)
}

impl Whose {
    fn of(repo: &Repo) -> Result<Whose> {
        let read = |path| std::fs::read_to_string(repo.path(path)).with_context(|| format!("reading {path}"));
        let mut whose: Whose = toml::from_str(&read(WHOSE)?).with_context(|| format!("reading {WHOSE}"))?;
        // A commit from before this one has no such file.
        if repo.path(UNDECIDED).is_file() {
            whose.undecided =
                toml::from_str(&read(UNDECIDED)?).with_context(|| format!("reading {UNDECIDED}"))?;
        }
        Ok(whose)
    }

    /// The same with what another checkout says of the files of these inputs that are no text, instead of what this one says of them, and of those that are the text where both have the same texts of an input.
    /// All other lines stay: whether an input is a text at all, and which texts it has.
    fn with_files_of(&self, other: &Whose, inputs: &BTreeSet<&str>) -> Whose {
        let is_text = |name: &String| self.texts.values().flatten().any(|text| text == name);
        let is_about_files =
            |name: &String| name.contains('/') && inputs.iter().any(|input| part_for(name, input).is_some());
        let own = self.no_text.iter().filter(|(name, _)| !is_about_files(name));
        let others = other.no_text.iter().filter(|(name, _)| is_about_files(name) && !is_text(name));
        let no_text = own.chain(others).map(|(name, why)| (name.clone(), why.clone())).collect();
        // Files that have come to one text can have been another's, so nothing of an input changes that is divided otherwise.
        let texts_of = |whose: &Whose, input: &str| -> BTreeSet<String> {
            let is_one = |text: &&String| text.split('/').next() == Some(input);
            whose.texts.values().flatten().filter(is_one).cloned().collect()
        };
        let mut parts = self.parts.clone();
        for input in inputs {
            let own = texts_of(self, input);
            if own != texts_of(other, input) {
                continue;
            }
            for text in own {
                match other.parts.get(&text) {
                    Some(files) => parts.insert(text, files.clone()),
                    None => parts.remove(&text),
                };
            }
        }
        Whose { no_text, parts, ..self.clone() }
    }

    /// Everything that has to say why.
    fn reasons(&self) -> impl Iterator<Item = (&String, &String)> {
        self.no_text.iter().chain(&self.left_out).chain(&self.not_pinned).chain(&self.held)
    }

    /// What is no text of an input: each line, with the part that it is about.
    fn none_of(&self, input: &str) -> impl Iterator<Item = (&String, Part)> {
        self.no_text.keys().filter_map(move |name| {
            let is_of_several = name.split('/').next() != Some(input);
            Some((name, Part { path: part_for(name, input)?.to_string(), is_of_several }))
        })
    }

    /// Whether nothing says why this text is not pinned.
    fn has_no_reason(&self, title: &str) -> bool {
        !self.not_pinned.contains_key(title) && !self.held.contains_key(title)
    }

    /// What says that runs are for another subsystem is about runs that there are, and about a subsystem of the map.
    fn check_runs(&self, rows: &[Row], suites: &[Expected]) -> Result<()> {
        for (runs, subsystem) in &self.runs {
            let is_there = rows.iter().any(|row| row.subsystem == *subsystem);
            ensure!(is_there, "{WHOSE}: the map has no `{subsystem}`");
            let says = |suite: &Expected| match &suite.said {
                Ok(said) => said.reasons.iter().any(|reason| suite.says(&reason.cause) == *runs),
                // Nobody knows.
                Err(_) => runs.starts_with(&format!("{}: ", suite.name)),
            };
            ensure!(suites.iter().any(says), "{WHOSE}: no run says `{runs}`");
        }
        Ok(())
    }
}

/// The cases of every suite.
fn of_suites(suites: &[Expected]) -> String {
    let mut out = "What the suites say, by their expectations:\n\n| Suite | Runs | Pass | Fail | Crash | Timeout | Skipped |\n|---|---|---|---|---|---|---|".to_string();
    let mut without = String::new();
    for Expected { name, said, .. } in suites {
        let counts = match said {
            Ok(said) => &said.counts,
            Err(why) => {
                without.push_str(&format!("\n{why}"));
                continue;
            }
        };
        let of = |status: Status| grouped(counts.get(&status).copied().unwrap_or(0));
        let _ = write!(
            out,
            "\n| {name} | {} | {} | {} | {} | {} | {} |",
            grouped(counts.values().sum()),
            of(Status::Pass),
            of(Status::Fail),
            of(Status::Crash),
            of(Status::Timeout),
            of(Status::Skip)
        );
    }
    out + &without
}

/// What keeps a subsystem from being complete (spec 006, Milestones): every text of its Scope is pinned and has a reader, every unit is
/// transcribed and closed with no paragraph left that nobody has looked at, and its suites and comparisons are complete.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Left {
    subsystem: String,
    is_written: bool,
    /// Texts of its Scope that are not pinned, or not here, and that `xtask/coverage.toml` has no reason for.
    not_pinned: BTreeSet<String>,
    /// Texts whose sections stand in for units, and those of which there is only a private copy, whose units nobody knows here.
    without_reader: BTreeSet<String>,
    /// Units that are not transcribed, those that are and are not known to be closed, and paragraphs that nobody has looked at.
    open: usize,
    not_closed: usize,
    prose: usize,
    /// What runs say that do not pass, each with how many they are, the most first.
    runs: Vec<(String, usize)>,
    /// The suites and comparisons that its specs name and that are still to be built. What several subsystems have in one spec counts for each.
    to_be_built: BTreeSet<String>,
    /// The other tests, theorems and commands that are. They are shown, and are no part of what spec 006 calls complete.
    others_to_be_built: BTreeSet<String>,
}

/// What runs for a subsystem say that do not pass, the most first: those that are as they are meant to be, or the others.
fn not_passing(
    row: &Row,
    whose: &Whose,
    explains: &Explains,
    suites: &[Expected],
    is_meant: bool,
) -> Vec<(String, usize)> {
    let all = suites.iter().flat_map(|suite| suite.not_passing(whose, explains, is_meant));
    let own = all.filter(|(subsystem, ..)| *subsystem == row.subsystem);
    let mut runs: Vec<(String, usize)> = own.map(|(_, said, runs)| (said, runs)).collect();
    runs.sort_by_key(|(said, runs)| (std::cmp::Reverse(*runs), said.clone()));
    runs
}

impl Left {
    fn of(row: &Row, counted: &Counted, known: &Known, explains: &Explains, suites: &[Expected]) -> Left {
        let written: Vec<&texts::About> = row.specs.iter().filter_map(|spec| known.about.get(spec)).collect();
        let missing = || written.iter().flat_map(|about| &about.missing);
        let held = missing().filter(|name| known.whose.held.contains_key(*name));
        let held = held.map(|name| format!("{name} (a private copy)"));
        let own = |texts: &[Text], is_it: &dyn Fn(&Text) -> bool| -> BTreeSet<String> {
            let own = texts.iter().filter(|text| text.subsystem == row.subsystem && is_it(text));
            own.map(|text| text.name.clone()).collect()
        };
        let count = counted.count(|subsystem, _| subsystem == row.subsystem);
        let runs = not_passing(row, &known.whose, explains, suites, false);
        let plans = row.specs.iter().filter_map(|spec| explains.specs.get(spec)).flat_map(|spec| &spec.rows);
        let todo = plans.flat_map(|plan| {
            let entries = plan.entries.iter().chain(&plan.explained);
            entries.filter_map(move |entry| match entry {
                Entry::Todo(what) => Some((what.clone(), is_a_comparison(what, plan))),
                _ => None,
            })
        });
        let (to_be_built, others): (Vec<_>, Vec<_>) = todo.partition(|(_, is_one)| *is_one);
        let names = |all: Vec<(String, bool)>| all.into_iter().map(|(what, _)| what).collect();
        Left {
            subsystem: row.subsystem.clone(),
            is_written: !written.is_empty(),
            not_pinned: missing()
                .filter(|name| known.whose.has_no_reason(name))
                .cloned()
                .chain(own(&known.gone, &|_| true))
                .collect(),
            without_reader: held
                .chain(own(&known.there, &|text| counted.unread.contains(&text.name)))
                .collect(),
            open: count.units - count.left_out - count.transcribed,
            not_closed: count.transcribed - count.closed,
            prose: count.prose,
            runs,
            to_be_built: names(to_be_built),
            others_to_be_built: names(others),
        }
    }

    /// Whether nothing is left but what spec 006 does not ask for.
    fn is_complete(&self) -> bool {
        let (subsystem, others_to_be_built) = (self.subsystem.clone(), self.others_to_be_built.clone());
        *self == Left { subsystem, is_written: true, others_to_be_built, ..Left::default() }
    }

    /// How much there is to do in its texts: what decides which one is nearest to complete. A subsystem whose spec is not written can have any
    /// number of units.
    fn distance(&self) -> (bool, usize) {
        (!self.is_written, self.open + self.not_closed + self.prose)
    }
}

/// The runs that do not pass and that nothing is left of, with what explains each: so that whoever reads that a subsystem is complete sees
/// what it was excused.
fn as_meant(subsystem: &str, runs: &[(String, usize)]) -> String {
    let mut out = String::new();
    if !runs.is_empty() {
        let _ = writeln!(out, "\nWhat runs for {subsystem} say that do not pass and are not meant to:");
    }
    for (said, runs) in runs {
        let _ = writeln!(out, "{:>8}  {said}", grouped(*runs));
    }
    out
}

/// What a verification plan has as a run of a suite, or as a comparison with something else. A comparison can be a test, and then the type of its
/// row says so. Such a row can have other tests too, and nothing says which: all of them count.
fn is_a_comparison(what: &str, plan: &specs::Row) -> bool {
    let words =
        ["suite ", "xtask differential", "xtask conformance", "xtask profiles", "xtask check-browser"];
    words.iter().any(|start| what.starts_with(start)) || plan.is_differential && !what.starts_with("theorem ")
}

/// Whether each subsystem is complete, and what is left of it, the nearest to complete first; with `is_named`, also what the runs say that do
/// not pass, and what is to be built.
fn what_is_left(mut all: Vec<Left>, is_named: bool) -> String {
    all.sort_by_key(Left::distance);
    let complete = all.iter().filter(|left| left.is_complete()).count();
    let mut out = format!(
        "\n{complete} of {} subsystems are complete (spec 006, Milestones). What is left, the nearest first:\n\n",
        all.len()
    );
    out.push_str("| Subsystem | Complete | Units open | Transcribed, not closed | Paragraphs not looked at | Texts not pinned | Texts without a reader | Runs that do not pass | Suites and comparisons to be built | Other checks to be built |\n|---|---|---|---|---|---|---|---|---|---|\n");
    let mut more = String::new();
    for left in all {
        let name = &left.subsystem;
        if !left.is_written {
            let _ = writeln!(out, "| {name} | no: its spec is not written | | | | | | | | |");
            continue;
        }
        let numbers = [
            left.open,
            left.not_closed,
            left.prose,
            left.not_pinned.len(),
            left.without_reader.len(),
            left.runs.iter().map(|(_, runs)| runs).sum(),
            left.to_be_built.len(),
            left.others_to_be_built.len(),
        ];
        let numbers = numbers.map(grouped).join(" | ");
        let is_complete = if left.is_complete() { "**yes**" } else { "no" };
        let _ = writeln!(out, "| {name} | {is_complete} | {numbers} |");
        if !is_named {
            continue;
        }
        if !left.runs.is_empty() {
            let _ = writeln!(more, "\nWhat runs for {name} say that do not pass:");
            for (said, runs) in &left.runs {
                let _ = writeln!(more, "{:>8}  {said}", grouped(*runs));
            }
        }
        for (what, names) in [
            ("Texts that are not pinned", &left.not_pinned),
            ("Texts without a reader", &left.without_reader),
            ("Suites and comparisons to be built", &left.to_be_built),
            ("Other tests, theorems and commands to be built", &left.others_to_be_built),
        ] {
            if !names.is_empty() {
                let names: Vec<&str> = names.iter().map(String::as_str).collect();
                let _ = writeln!(more, "\n{what}, for {name}: {}", names.join("; "));
            }
        }
    }
    out + &more
}

#[cfg(test)]
mod tests {
    use conformance::With;

    use super::*;
    use crate::written;

    #[test]
    fn a_text_is_in_the_part_that_has_its_marks() {
        let parts = Texts::of(&Repo::find().unwrap()).unwrap().parts();
        // Its license is in `subprojects/net/`, too, with what was taken from its grammar.
        assert_eq!(parts["rfc4647"], "");
        assert_eq!(parts["rfc9110"], "subprojects/net/");
    }

    /// spec 003 FR14: under the marks of a text whose words may not be here there is none of them, and nobody can write marks for one that lacks the file by which its reader knows
    /// that.
    #[test]
    fn marks_have_no_words_that_may_not_be_here() {
        let repo = Repo::find().unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        let tree = Tree::load(&repo).unwrap();
        // A line of the file of marks can be a remark, and a number stands for the words of some.
        let has_words = |line: &&str| {
            line.strip_prefix("  ")
                .is_some_and(|own| !own.trim_start().starts_with('#') && !own.trim().is_empty())
        };
        let mut looked_at = 0;
        for (path, marks) in &tree.files {
            let inside: Vec<&str> = layout::part(path).1.split('/').collect();
            let ["spec-data", text, _, "marks.txt"] = inside[..] else { continue };
            // What does not stand under its own name in `external.toml` is a part of an input, or another edition of one.
            let Ok(may_be) = words::may_be_quoted(&repo, &versions, text) else { continue };
            looked_at += 1;
            let words = marks.lines().find(has_words);
            assert!(may_be || words.is_none(), "{path}: {words:?}");
        }
        assert!(looked_at > 20, "{looked_at} files of marks");
        assert_eq!(unit_of("Amendment_1,_6.8/2\tprose\twords_of_it"), "Amendment 1, 6.8/2");
        assert!(needs_rules("h264", "spec-data/h264/1/rules.txt", true).is_ok());
        let why = needs_rules("h264", "spec-data/h264/1/rules.txt", false).unwrap_err().to_string();
        assert!(why.contains("first `cargo xtask coverage --rules h264`"), "{why}");
    }
    use crate::repo::Scratch;

    fn rows() -> Vec<Row> {
        let row = |subsystem: &str, spec: u16| Row {
            subsystem: subsystem.to_string(),
            specs: [spec].into(),
            agent: String::new(),
            checkpoint: String::new(),
        };
        vec![row("Shapes", 1), row("Words", 2), row("Nothing yet", 3)]
    }

    fn part(path: &str) -> Part {
        Part { path: path.to_string(), is_of_several: false }
    }

    fn text(name: &str, subsystem: &str) -> Text {
        Text {
            name: name.into(),
            input: name.into(),
            subsystem: subsystem.into(),
            parts: vec![part("")],
            others: Vec::new(),
            directory: PathBuf::new(),
        }
    }

    fn units(lines: &str) -> Vec<Unit> {
        lines.lines().map(|line| serde_json::from_str(line).unwrap()).collect()
    }

    /// The spec of `Words`, which has 002: its decision 3 leaves something out.
    const SPEC_OF_WORDS: &str = "# Spec\n\n**Status**: Active | **Lane**: a\n\n- **FR1 — A.** A MUST b.\n\n\
        ## Verification plan\n\n| FR | Verification | Type |\n|---|---|---|\n| FR1 | PLAN | unit |\n\n\
        ## Decision log\n\n### DEC-3 — What is left out\n\nEd448.\n\n### DEC-4 — What is taken\n\nEd25519.\n";

    /// A page of the disagreements with one row.
    const PAGE: &str = "| Case | What the text says |\n|---|---|\n| `a-case` | 4 |\n";

    /// Two texts: of `one` all calls are known, and `two` says of none what it calls.
    const LINES: &str = r#"{"text":"one","unit":"3.1","kind":"algorithm","waits":[],"uses":["3.2","4"]}
{"text":"one","unit":"3.2","kind":"definition","waits":[],"uses":["one:3.3"]}
{"text":"one","unit":"3.3","kind":"table","waits":["a second reader"],"uses":[]}
{"text":"one","unit":"4.1","kind":"production","waits":[],"uses":[]}
{"text":"one","unit":"4.2","kind":"structure","waits":["a table","a formula"],"uses":[],"subsystem":"Words"}
{"text":"one","unit":"5","kind":"requirement","waits":[],"uses":["4","9"]}
{"text":"one","unit":"6","excluded":"spec 001 DEC-3"}
{"text":"two","unit":"a","kind":"algorithm","waits":["a table"]}
{"text":"two","unit":"b","kind":"data","waits":[]}
{"text":"two","unit":"c","kind":"prose","waits":["somebody to look at it"]}"#;

    fn counted() -> Counted {
        Counted::new(rows(), units(LINES), &[text("one", "Shapes"), text("two", "Words")], &Whose::default())
            .unwrap()
    }

    /// spec 006 FR17: a reader says once for a text which comments name its units, and counts none by that.
    #[test]
    fn readers_say_which_comments_name_a_unit() {
        let line = units::cited_line(
            "one",
            &BTreeMap::from([("a/1".to_string(), vec!["lean/A.lean:3".to_string()])]),
        );
        let found = cited("a-gen", &format!("{LINES}\n{line}")).unwrap();
        assert_eq!(found["one"]["a/1"], BTreeSet::from(["lean/A.lean:3".to_string()]));
        assert_eq!(found.len(), 1);
        let twice = cited("a-gen", &format!("{line}\n{line}")).unwrap_err().to_string();
        assert_eq!(twice, "a-gen says twice which comments name the units of one");
    }

    /// spec 004 FR25: units count for the subsystem of their text, or for the one that they name; what waits is not transcribed, also
    /// when it waits only for a second reader; and what is left out counts for neither.
    #[test]
    fn coverage_counts_what_its_readers_say() {
        let counted = counted();
        let of = |name: &str| counted.count(|subsystem, _| subsystem == name);
        assert_eq!(
            of("Shapes"),
            Count { units: 6, read_once: 1, transcribed: 4, closed: 1, left_out: 1, ..Count::default() }
        );
        // A paragraph that nobody has looked at is in no other count.
        assert_eq!(of("Words"), Count { units: 3, transcribed: 1, unknown: 1, prose: 1, ..Count::default() });
        // One that somebody has looked at is a unit: read once, transcribed, or none, with the reason.
        let seen = |said: &str| {
            let lines = LINES.replace(r#""waits":["somebody to look at it"]"#, said);
            let texts = [text("one", "Shapes"), text("two", "Words")];
            Counted::new(rows(), units(&lines), &texts, &Whose::default())
                .unwrap()
                .count(|name, _| name == "Words")
        };
        let two = Count { units: 3, transcribed: 1, unknown: 1, ..Count::default() };
        assert_eq!(seen(r#""waits":["a second reader"]"#), Count { units: 4, read_once: 1, ..two });
        // What has only a mark is not written, and stands apart (spec 006 DEC-26); and what one agent says to ask for nothing counts in no share.
        let marked = seen(r#""waits":["somebody to hold the Lean against it"]"#);
        assert_eq!(marked, Count { units: 4, marked: 1, ..two });
        let nothing = seen(r#""waits":["a second reader of what asks for nothing"]"#);
        assert_eq!(nothing, Count { units: 4, nothing_yet: 1, ..two });
        assert!((marked.share() - 25.0).abs() < 0.1 && (nothing.share() - 33.3).abs() < 0.1);
        // Its steps can call something that nobody else has read either: it is written all the same, and with anything else beside it, it is not.
        let of_helper = r#""waits":["a second reader","a second reader of a helper"]"#;
        assert_eq!(seen(of_helper), Count { units: 4, read_once: 1, ..two });
        assert_eq!(seen(r#""waits":["a second reader","a table"]"#), Count { units: 4, ..two });
        assert_eq!(seen(r#""waits":[]"#), Count { units: 4, transcribed: 2, unknown: 2, ..two });
        assert_eq!(seen(r#""excluded":"it only tells what the section is about""#), two);
        assert_eq!(of("Shapes").cells(), "6 | 5 (100.0 %) | 1 | 4 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0");
        assert_eq!(of("Words").cells(), "3 | 1 (25.0 %) | 0 | 1 | not known | 0 | 0 | 0 | 0 | 0 | 0 | 1");
        assert_eq!(grouped(1_234_567) + &grouped(999), "1,234,567999");
        let refused = |lines: &str| {
            let texts = [text("one", "Shapes")];
            format!("{:#}", Counted::new(rows(), units(lines), &texts, &Whose::default()).err().unwrap())
        };
        let line = r#"{"text":"one","unit":"1","kind":"data"}"#;
        assert!(refused(&format!("{line}\n{line}")).contains("two units called `1`"));
        assert!(refused(r#"{"text":"three","unit":"1","kind":"data"}"#).contains("no text is called"));
        assert!(
            refused(r#"{"text":"one","unit":"1","subsystem":"Sounds"}"#)
                .contains("which the map does not have")
        );
        assert!(serde_json::from_str::<Unit>(r#"{"text":"one","unit":"1","kind":"rule"}"#).is_err());
    }

    /// spec 004 FR25: a unit is closed when everything that it calls is transcribed, and what that calls. The number of a section means
    /// what is below it too, and a name without a unit keeps its caller open, whatever it is.
    #[test]
    fn coverage_closed_needs_every_callee() {
        let of = |lines: &str| {
            let of_text = |unit: Unit| (String::new(), unit);
            closed(&units(lines).into_iter().map(of_text).collect::<Vec<_>>())
        };
        // 3.1 calls 3.2, which calls 3.3, which waits; 5 calls 4.2 by its section.
        assert_eq!(of(LINES), [false, false, false, true, false, false, false, false, true, false]);
        let calls = |name: &str| {
            let lines = format!(
                "{{\"text\":\"one\",\"unit\":\"a\",\"kind\":\"data\",\"uses\":[\"{name}\"]}}\n{{\"text\":\"one\",\"unit\":\"2\",\"kind\":\"data\"}}"
            );
            of(&lines)[0]
        };
        assert!(calls("2") && calls("one:2") && calls("one#2") && calls("a"));
        assert!(!calls("7.1") && !calls("B.2") && !calls("one:3") && !calls("2.1"));
        // A whole text, which has another unit that waits, or none.
        let of_all = |waits: &str| {
            let caller = "{\"text\":\"one\",\"unit\":\"a\",\"kind\":\"data\",\"uses\":[\"two\"]}";
            let two = format!(
                "{{\"text\":\"two\",\"unit\":\"1\",\"kind\":\"data\"}}\n{{\"text\":\"two\",\"unit\":\"2\",\"kind\":\"data\"{waits}}}"
            );
            of(&format!("{caller}\n{two}"))[0]
        };
        assert!(of_all("") && of_all(",\"excluded\":\"thanks\"") && !of_all(",\"waits\":[\"a table\"]"));
        assert!(!calls("dfn-throw") && !calls("one:dfn-throw") && !calls("other:2") && !calls(""));
        // Where a text counts by its sentences, the name of a unit means these, but for those that need nothing; one that a decision leaves out does.
        let of_sentences = |used: &str, one: &str, other: &str| {
            let caller = format!(r#"{{"text":"one","unit":"a","kind":"data","uses":["{used}"]}}"#);
            let first = format!(r#"{{"text":"one","unit":"2/1","kind":"prose",{one}}}"#);
            let second = format!(r#"{{"text":"one","unit":"2/2","kind":"requirement",{other}}}"#);
            of(&format!("{caller}\n{first}\n{second}"))[0]
        };
        let (nothing, done) = (r#""excluded":"it explains, and asks for nothing""#, r#""waits":[]"#);
        let (open, given_up) = (r#""waits":["a table"]"#, r#""excluded":"spec 001 DEC-3""#);
        assert!(of_sentences("2", nothing, done) && of_sentences("2/2", nothing, done));
        assert!(of_sentences("2/1", nothing, open) && of_sentences("2", nothing, nothing));
        assert!(!of_sentences("2", nothing, open) && !of_sentences("2", given_up, done));
        assert!(!of_sentences("3", nothing, done));
    }

    /// Two texts by `LINES` with these changes, and their pins.
    fn changed(changes: &[(&str, &str)]) -> (Counted, Versions) {
        let mut lines = LINES.replace("[\"4\",\"9\"]", "[\"4.1\"]");
        for (from, to) in changes {
            assert!(lines.contains(from), "{from}");
            lines = lines.replace(from, to);
        }
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let counted = Counted::new(rows(), units(&lines), &texts, &Whose::default()).unwrap();
        let input = |name: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is old\" }}\n[{name}.versions.1]\n\
                 files = {{ a = \"https://example.com/a\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let sets = "[latest]\none = \"1\"\ntwo = \"1\"\n";
        let versions = Versions::parse(Path::new(""), &(input("one") + &input("two")), sets).unwrap();
        (counted, versions)
    }

    /// spec 004 FR25, spec 006 DEC-27: when the Lean of a whole part of a text goes out, one line says so with how many of its units are not written any more, whether somebody had read them or not. The number is held to the counts, so that nobody takes back more than he knows
    /// of; and what is not in that part stays as it was.
    #[test]
    fn a_part_of_a_text_goes_out_by_one_line() {
        let (counted, versions) = changed(&[]);
        let before = counted.done(&versions).unwrap();
        let listed = |counted: &Counted| counted.listed().collect::<Vec<_>>();
        let gone = |units: &[&str]| {
            let (mut now, _) = changed(&[]);
            for (_, unit) in now.units.iter_mut().filter(|(_, unit)| units.contains(&unit.unit.as_str())) {
                unit.waits = vec!["a table".to_string()];
            }
            let is_closed = closed(&now.units);
            now.of_units(now.units.clone(), is_closed)
        };
        // What is refused of these units with this message: the lines of it, and what is less.
        let of = |units: &[&str], lines: &str| {
            let now = gone(units);
            let said = Said::read(&[format!("Take it out\n\n{lines}")]).unwrap();
            let opened = Opened::between(&listed(&counted), &listed(&now));
            let (says, mut wrong) = said.parts(&before, &opened);
            wrong.extend(said.wrong(&before, &now.done(&versions).unwrap(), &opened));
            let put_back = now.with(&said.all_undone(&opened), &before).as_written().done(&versions).unwrap();
            let less = fewer(&before, &Tally { done: put_back, ..Tally::default() });
            (says, wrong.into_iter().map(|own| own.to_string()).collect::<Vec<_>>(), less.len())
        };
        let why = "it came from what a program answers";
        // Two that somebody had read, and one that nobody had.
        let three = ["3.1", "3.2", "3.3"];
        assert_eq!(of(&three, "").2, 1);
        for place in ["3.*", "3*", "*"] {
            let (says, wrong, less) = of(&three, &format!("Undone: one:{place}: 3 units: {why}"));
            assert_eq!((wrong, less), (vec![], 0), "{place}");
            let written = if place == "*" { 5 } else { 3 };
            let expected = format!(
                "one:{place}: {written} of its units were written and 3 of these are not any more, of which somebody had read 2: {why}"
            );
            assert_eq!(says, [expected]);
        }
        // Another number is told the right one.
        for count in ["2", "4", "1,003"] {
            let (_, wrong, _) = of(&three, &format!("Undone: one:3.*: {count} units: {why}"));
            assert_eq!(wrong.len(), 1);
            assert!(
                wrong[0].starts_with(&format!(
                    "one:3.*: is said to lose {count} units. 3 of its units were written and 3"
                )) && wrong[0].contains("`Undone: one:3.*: 3 units: <why>`"),
                "{wrong:?}"
            );
        }
        // Without a number it would be a name, and here there is none such.
        let (_, wrong, _) = of(&three, &format!("Undone: one:3.*: {why}"));
        assert!(
            wrong[0].contains(
                "is no unit. All that begin so are open with their number: `Undone: one:3.*: 3 units"
            )
        );
        // Nothing of the part has gone, or something beside it has.
        assert_eq!(of(&three, &format!("Undone: one:4.*: 1 unit: {why}")).1.len(), 1);
        let (_, wrong, less) = of(&["3.1", "3.2", "3.3", "5"], &format!("Undone: one:3.*: 3 units: {why}"));
        assert_eq!((wrong, less), (vec![], 1));
        // Several commits of one landing: their lines count together, and so does one for a unit by its name, which nobody has to have read.
        for lines in [
            format!("Undone: one:3.*: 2 units: {why}\nUndone: one:3.3: {why}"),
            format!("Undone: one:3.*: 2 units: {why}\nUndone: one:3.1*: 1 unit: {why}"),
        ] {
            let (_, wrong, less) = of(&three, &lines);
            assert_eq!((wrong, less), (vec![], 0), "{lines}");
        }
        // Another commit has written one again.
        assert_eq!(of(&["3.1", "3.2"], &format!("Undone: one:3.*: 3 units: {why}")).1, [""; 0]);
        for (line, count) in [
            ("html:attr-aria-*: it has another type", None),
            ("html:attr-aria-*: 5 of its pages say so: all do", None),
            ("rust-reference:types.*: 1,412 units: it came from a program", Some(1412)),
            ("rust-reference:*: 1 unit: it came from a program", Some(1)),
            ("rust-reference:*: 3: it came from a program", Some(3)),
        ] {
            assert_eq!(Undone::of(line).unwrap().count, count, "{line}");
        }
        // What was never said to be written takes nothing with it, and that is held to the counts as well.
        assert_eq!(Undone::of("one:3.*: 0 units: a program made it").map(|own| own.is_of_none()), Some(true));
        let none = format!("Undone: one:4.2*: 0 units: {why}");
        let (says, wrong, less) = of(&[], &none);
        assert_eq!((wrong, less), (vec![], 0));
        assert!(
            says[0].starts_with("one:4.2*: 0 of its units were written and 0 of these are not any more"),
            "{says:?}"
        );
        for (units, line) in
            [(&["3.1"][..], "one:3.*: 0 units"), (&[], "one:3.*: 0 units"), (&["3.1"], "one:*: 0 units")]
        {
            let (_, wrong, _) = of(units, &format!("Undone: {line}: {why}"));
            assert!(wrong.len() == 1 && wrong[0].contains("is said to lose 0 units"), "{line}: {wrong:?}");
        }
        for wrong in ["one:3.*: 3 units: ", "one: all of it", ":3.*: 3 units: all"] {
            assert_eq!(Undone::of(wrong), None, "{wrong}");
        }
    }

    /// spec 004 FR25, spec 002 FR18: a landing with fewer units transcribed in a text than at the base is refused, also when another
    /// text has more, but for a unit that a commit calls undone, and for one that a decision gives up. One that is written as before and calls something that is open now is only named.
    #[test]
    fn coverage_check_refuses_fewer_done_units() {
        let (counted, versions) = changed(&[]);
        let before = counted.done(&versions).unwrap();
        assert_eq!(before["one 1"].transcribed.len(), 4);
        assert_eq!(before["one 1"].closed, ["4.1", "5"].map(str::to_string).into());
        let refused = |now: &AllDone| fewer(&before, &Tally { done: now.clone(), ..Tally::default() }).len();
        assert_eq!(refused(&before), 0);
        // One that waits again, which closes nothing that calls it.
        let waits = (
            r#""unit":"4.1","kind":"production","waits":[]"#,
            r#""unit":"4.1","kind":"production","waits":["a table"]"#,
        );
        let more = (
            r#""unit":"a","kind":"algorithm","waits":["a table"]"#,
            r#""unit":"a","kind":"algorithm","waits":[]"#,
        );
        let (counted, _) = changed(&[waits, more]);
        let now = counted.done(&versions).unwrap();
        assert_eq!(refused(&now), 1);
        let calls_it = "one: 1 units are written as before, and call something now that is to be written: 5";
        assert_eq!(super::not_closed(&before, &now), [calls_it]);
        // One that only waits for its second reader again, since what it names has changed, is written as before, and so is what calls it: that is said, and nothing is refused (spec 006 DEC-23).
        let again = (
            r#""unit":"4.1","kind":"production","waits":[]"#,
            r#""unit":"4.1","kind":"production","waits":["a second reader"]"#,
        );
        let (opened, _) = changed(&[again]);
        assert_eq!(refused(&opened.done(&versions).unwrap()), 1);
        let written = opened.as_written().done(&versions).unwrap();
        assert_eq!((refused(&written), super::not_closed(&before, &written)), (0, vec![]));
        assert_eq!(
            opened.open_again(&before),
            ["one: 1 units that somebody had read wait for a second reader again: 4.1"]
        );
        assert_eq!(refused(&counted.as_written().done(&versions).unwrap()), 1);
        assert!(counted.open_again(&before).is_empty());
        // Another unit of the same text that is done now makes up for nothing.
        let done_now = (r#""waits":["a second reader"]"#, r#""waits":[]"#);
        assert_eq!(refused(&changed(&[waits, done_now]).0.done(&versions).unwrap()), 1);
        assert_eq!(refused(&changed(&[done_now]).0.done(&versions).unwrap()), 0);
        let with = |counted: &Counted, undone: &BTreeMap<_, _>| {
            counted.with(undone, &before).done(&versions).unwrap()
        };
        let said = |message: &str| Said::read(&[message.to_string()]);
        let undone = said("A fix\n\nUndone: one:4.1: it left out a step").unwrap();
        assert_eq!(refused(&with(&counted, &undone.undone)), 0);
        assert!(undone.wrong(&before, &now, &Opened::default()).is_empty());
        // What is said has to be so.
        assert_eq!(undone.wrong(&before, &before, &Opened::default()).len(), 1);
        assert_eq!(
            said("Undone: one:3.3: it is wrong").unwrap().wrong(&before, &now, &Opened::default()).len(),
            1
        );
        // One that was corrected, and calls something open now: it is transcribed as before, and not closed. No commit has to say so.
        let (corrected, _) = changed(&[(r#""uses":["4.1"]"#, r#""uses":["4.1","3.3"]"#)]);
        let calls = corrected.done(&versions).unwrap();
        assert_eq!((refused(&calls), super::not_closed(&before, &calls)), (0, vec![calls_it.to_string()]));
        for wrong in [
            "Undone: one:4.1",
            "Undone: one: it is wrong",
            "Undone: one:4.1: ",
            "Recounted: one: notes do not count",
        ] {
            assert!(said(wrong).is_err(), "{wrong}");
        }
        // A decision gives a unit up, and is named; what the text says of itself is no decision. `6` is given up at the base already, and makes
        // up for nothing.
        for (why, expected) in [("spec 001 DEC-9", 0), ("its section is informative", 1)] {
            let left_out =
                format!("\"unit\":\"4.1\",\"excluded\":\"{why}\",\"kind\":\"production\",\"waits\":[]");
            let (counted, _) = changed(&[(r#""unit":"4.1","kind":"production","waits":[]"#, &left_out)]);
            assert_eq!(refused(&with(&counted, &BTreeMap::new())), expected, "{why}");
            let given_up = ["done, and given up by spec 001 DEC-9: one:4.1".to_string()];
            assert_eq!(counted.given_up(&before), given_up[..1 - expected], "{why}");
        }
        // A line that leaves out a whole text names a decision that may say nothing of it: what was done there has to be named.
        let left_out = [("one".to_string(), "spec 001 DEC-9 gives it up".to_string())].into();
        let whose = Whose { left_out, ..Whose::default() };
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let all = Counted::new(rows(), units(LINES), &texts, &whose).unwrap();
        assert_eq!((refused(&with(&all, &BTreeMap::new())), all.given_up(&before).len()), (1, 0));
        let undone = ["3.1", "3.2", "4.1", "5"].map(|unit| format!("Undone: one:{unit}: it was wrong\n"));
        assert_eq!(refused(&with(&all, &said(&undone.concat()).unwrap().undone)), 0);
        // `5` calls `6` now, which was given up long ago and never done: that is no reason for `5` to count as closed, and it is named.
        let (calls, _) = changed(&[(r#""uses":["4.1"]"#, r#""uses":["4.1","6"]"#)]);
        let calls = with(&calls, &BTreeMap::new());
        assert_eq!((refused(&calls), super::not_closed(&before, &calls)), (0, vec![calls_it.to_string()]));
        // A reader finds the units that it found, by their names, though none was done; a text without one has none that can be lost.
        let (mut less, _) = changed(&[]);
        less.units.retain(|(_, unit)| unit.unit != "c");
        assert_eq!(refused(&less.done(&versions).unwrap()), 1);
        let (renamed, _) = changed(&[(r#""unit":"c""#, r#""unit":"C""#)]);
        assert_eq!(refused(&renamed.done(&versions).unwrap()), 1);
        // A sentence whose steps are transcribed is called by what it asks for, and is none that is lost; with one sentence less in its section, one is.
        let named = |units: &[&str]| -> AllDone {
            let units = units.iter().map(|unit| unit.to_string()).collect();
            [("one 1".to_string(), Done { units, ..Done::default() })].into()
        };
        let lost = |old: &[&str], new: &[&str]| {
            fewer(&named(old), &Tally { done: named(new), ..Tally::default() }).len()
        };
        assert_eq!(lost(&["a/prose-1", "a/prose-2"], &["a/prose-1", "a/requirement-1"]), 0);
        assert_eq!(lost(&["a/prose-1", "a/prose-2"], &["a/requirement-1"]), 1);
        assert_eq!(lost(&["a/prose-1"], &["b/requirement-1"]), 1);
        assert_eq!(lost(&["a/prose-1"], &["a/table-1"]), 1);
        assert_eq!(lost(&["a/table-1", "a/prose-1"], &["a/prose-1", "a/prose-2"]), 1);
        // Somebody has written the operation that steps called and nothing defined.
        assert_eq!(lost(&["a", "operations:Keep"], &["a", "a/prose-1"]), 0);
        assert_eq!(lost(&["a", "operations:Keep"], &["a/prose-1"]), 1);
    }

    /// spec 004 FR25: who counts in another way says what that changes, as it is measured, and hides nothing else. A text that nobody could
    /// count at the base is named too, and one that is in another version, or not on this machine, is not compared.
    #[test]
    fn coverage_check_measures_another_way_to_count() {
        let (counted, versions) = changed(&[]);
        let before = Tally { done: counted.done(&versions).unwrap(), ..Tally::default() };
        let (mut other, _) = changed(&[]);
        other.units.retain(|(_, unit)| unit.unit != "4.1");
        other.is_closed = closed(&other.units);
        let again = other.done(&versions).unwrap();
        let said = |message: &str| Said::read(&[message.to_string()]).unwrap();
        let recount = |before: &Tally, change: &str| {
            let mut base = before.clone();
            let said = said(&format!("Recounted: one: {change}: a title is no unit"));
            let found = said.recount(&mut base, &before.done, &again);
            (found.len(), base)
        };
        let change = "units 6 -> 5 (1 gone), transcribed 4 -> 3 (1 gone), closed 2 -> 0 (2 gone)";
        assert_eq!(recount(&before, change), (0, Tally { done: again.clone(), ..Tally::default() }));
        for wrong in ["units 6 -> 5, transcribed 4 -> 4, closed 2 -> 2", "not known"] {
            assert_eq!(recount(&before, wrong), (1, before.clone()), "{wrong}");
        }
        let now = |done: &AllDone| Tally { done: done.clone(), ..Tally::default() };
        assert!(fewer(&recount(&before, change).1.done, &now(&again)).is_empty());
        // Beside that, this checkout has lost `3.1`.
        let mut lost = again.clone();
        assert!(lost.get_mut("one 1").unwrap().transcribed.remove("3.1"));
        assert_eq!(fewer(&recount(&before, change).1.done, &now(&lost)).len(), 1);
        let unknown =
            said("Recounted: three: units 1 -> 0: x").recount(&mut before.clone(), &before.done, &again);
        assert_eq!(unknown.len(), 1);
        let of = |names: &[&str]| -> AllDone {
            let own = |name: &&str| (name.to_string(), before.done.get(*name).cloned().unwrap_or_default());
            names.iter().map(own).collect()
        };
        // One that nobody has pinned any more is gone with what was done; one that is only not on this machine is not.
        assert_eq!(fewer(&before.done, &now(&of(&["two 1"]))).len(), 2);
        let absent = Tally { done: of(&["two 1"]), gone: ["one 1".to_string()].into(), ..Tally::default() };
        assert_eq!((fewer(&before.done, &absent).len(), not_known(&before, &absent).len()), (0, 0));
        // At the base the files of `one` were not there: what was done of it is not known, which has to be said.
        assert_eq!(not_known(&absent, &before).len(), 1);
        assert_eq!(recount(&absent, "not known"), (0, Tally { gone: BTreeSet::new(), ..absent.clone() }));
        assert_eq!(recount(&absent, change), (1, absent.clone()));
        assert_eq!(not_known(&absent, &absent).len(), 0);
    }

    /// spec 004 FR25: what was done of a text is done in its next version too, or a commit says what is not, with the two versions and the
    /// measured difference. A unit is the same one by its name.
    #[test]
    fn coverage_check_holds_another_version_to_the_old_one() {
        let (counted, versions) = changed(&[]);
        let before = Tally { done: counted.done(&versions).unwrap(), ..Tally::default() };
        let done = &before.done["one 1"];
        let mut next = done.clone();
        next.units.insert("7".to_string());
        let with = |next: &Done| -> AllDone {
            [("one 2".to_string(), next.clone()), ("two 1".into(), before.done["two 1"].clone())].into()
        };
        let refused = |before: &Tally, next: &Done| {
            let found = fewer(&before.done, &Tally { done: with(next), ..Tally::default() });
            found.into_iter().map(|finding| finding.message).collect::<Vec<_>>()
        };
        // A new version may have other units, as long as everything that was done is.
        assert_eq!(refused(&before, &next), [""; 0]);
        assert!(next.units.remove("4.2") && refused(&before, &next).is_empty());
        let change = "1 -> 2, units 6 -> 6 (1 gone), transcribed 4 -> 4, closed 2 -> 2";
        assert_eq!(newer_ones(&before, &with(&next)), [format!("another version of one: {change}")]);
        assert!(next.transcribed.remove("5") && next.closed.remove("5") && next.closed.remove("4.1"));
        let change = "1 -> 2, units 6 -> 6 (1 gone), transcribed 4 -> 3 (1 gone), closed 2 -> 0 (2 gone)";
        let found = refused(&before, &next);
        assert!(
            found.len() == 1 && found[0].contains(&format!("`Recounted: one: {change}: <why>`")),
            "{found:?}"
        );
        // What is said is measured, between these two versions.
        let said = |change: &str| Said::read(&[format!("Recounted: one: {change}: it is ES2027")]).unwrap();
        let recount = |base: &Tally, change: &str| {
            let mut base = base.clone();
            let found = said(change).recount(&mut base, &with(&next), &AllDone::new());
            (found.len(), refused(&base, &next).len(), not_known(&base, &Tally::default()).len())
        };
        assert_eq!(recount(&before, change), (0, 0, 0));
        for wrong in
            [change.split_once(", ").unwrap().1, &change.replace("1 -> 2, ", "1 -> 3, "), "not known"]
        {
            assert_eq!(recount(&before, wrong), (1, 1, 0), "{wrong}");
        }
        // The old one was not there when the base was counted.
        let absent = Tally { gone: ["one 1".to_string()].into(), ..Tally::default() };
        let now = Tally { done: with(&next), ..Tally::default() };
        assert!(not_known(&absent, &now)[0].message.contains("`Recounted: one: 1 -> 2, not known: <why>`"));
        assert_eq!(recount(&absent, "1 -> 2, not known"), (0, 0, 0));
        assert_eq!(recount(&absent, "not known"), (1, 0, 1));
        // Each unit can be named by itself as well.
        let undone =
            ["5", "4.1"].map(|unit| format!("Undone: one:{unit}: it says something else now\n")).concat();
        let undone = Said::read(&[undone]).unwrap();
        assert_eq!(undone.wrong(&before.done, &with(&next), &Opened::default()).len(), 0);
    }

    /// spec 004 FR25, FR10: a text that has got its first marks since the base is counted there again, and a landing keeps room for that; marks that are other ones, or that
    /// a text has lost, change nothing.
    #[test]
    fn first_marks_are_told_from_others() {
        let scratch = Scratch::new("coverage-first-marks");
        let repo = &scratch.0;
        for text in ["a", "b"] {
            std::fs::create_dir_all(repo.path(format!("subprojects/net/spec-data/{text}/1"))).unwrap();
        }
        let (a, b) = ("subprojects/net/spec-data/a/1/marks.txt", "subprojects/net/spec-data/b/1/marks.txt");
        let base = scratch.commit(&[(a, Some("1 reader"))], "One");
        assert!(!has_first_marks(repo, &base).unwrap());
        scratch.commit(&[(a, Some("1 head"))], "Two");
        assert!(!has_first_marks(repo, &base).unwrap());
        let both = scratch.commit(&[(b, Some("1 reader"))], "Three");
        assert!(has_first_marks(repo, &base).unwrap());
        assert_eq!(
            first_marks(repo, &Tree::load(repo).unwrap(), &base).unwrap(),
            [("b".to_string(), b.to_string())].into()
        );
        scratch.commit(&[(b, None)], "Four");
        assert!(!has_first_marks(repo, &both).unwrap());
    }

    /// spec 004 FR25: the base is counted by its own program, so that no rule of a change counts for what it is held to. What was counted is
    /// kept, and counted again when a text has come that was not there.
    #[test]
    fn coverage_counts_the_base_by_itself() {
        let scratch = Scratch::new("coverage-base");
        std::fs::create_dir_all(scratch.0.path("xtask/src")).unwrap();
        let pins = "[one]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = { fixed = \"it is one\" }\n[one.versions.1]\n\
                    files = { a = \"https://example.com/a\" }\nhash = \"sha256:HASH\"\nlicense = \"MIT\"\n";
        let pins = pins.replace("HASH", &"0".repeat(64));
        let files = [
            ("external.toml", Some(&pins[..])),
            ("versions.toml", Some("[latest]\none = \"1\"\n")),
            ("xtask/src/main.rs", Some("x")),
        ];
        scratch.commit(&files, "x");
        let commit = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        let repo = &scratch.0;
        let asked = std::cell::Cell::new(0);
        let gone = Tally { gone: ["one 1".to_string()].into(), ..Tally::default() };
        let count = |_: &str, tree: &Repo, kept: &Path| -> Result<Tally> {
            asked.set(asked.get() + 1);
            assert!(tree.path("xtask/src/main.rs").is_file());
            write(kept, &gone)?;
            Ok(gone.clone())
        };
        let at_base = || at_base(repo, &commit, &count).unwrap();
        assert_eq!((at_base(), at_base(), asked.get()), (gone.clone(), gone.clone(), 1));
        // The text is there, but with other files than those that the commit pins.
        let place = repo.path("external/one/1");
        std::fs::create_dir_all(&place).unwrap();
        let stamp =
            |hash: &str| std::fs::write(versions::stamp_path(&place), format!("sha256:{hash}\n")).unwrap();
        stamp(&"1".repeat(64));
        at_base();
        assert_eq!(asked.get(), 1);
        stamp(&"0".repeat(64));
        at_base();
        assert_eq!(asked.get(), 2);
        // Its own program is asked, with a file to write to, and what that says counts.
        let kept = repo.path("counts/a.json");
        let own = |_: &Repo| {
            let mut command = Command::new("sh");
            command.args(["-c", "shift 2; echo '{\"done\":{},\"gone\":[\"two 1\"]}' > \"$1\"", "xtask"]);
            Ok(command)
        };
        let said = by_itself(&commit, repo, &kept, &own).unwrap();
        assert_eq!(said, Tally { gone: ["two 1".to_string()].into(), ..Tally::default() });
        let fails = |_: &Repo| Ok(Command::new("false"));
        assert!(by_itself(&commit, repo, &kept, &fails).is_err());
        // What it writes under names that this program does not have is refused, and so is what lacks one: that would be a base with nothing.
        let whole = Tally { done: [("one 1".to_string(), Done::default())].into(), ..gone.clone() };
        write(&kept, &whole).unwrap();
        assert_eq!(read_counts(&kept).unwrap(), whole);
        let text = std::fs::read_to_string(&kept).unwrap();
        for name in ["done", "gone", "units", "transcribed", "closed"] {
            for other in [text.replace(name, "others"), text.replace('{', "{\"others\":{},")] {
                assert!(other != text && serde_json::from_str::<Tally>(&other).is_err(), "{other}");
            }
        }
    }

    /// spec 004 FR25: when this checkout counts the base, its own lines say in which files of a text nothing is, for that depends on who reads
    /// them; the rest is as the base says it, and so is all of an input that is in another version here, or in no pin.
    #[test]
    fn our_readers_read_the_base_by_our_lines_about_files() {
        let whose = |lines: &[&str]| Whose {
            texts: [("Shapes".to_string(), vec!["one/whole.html".to_string()])].into(),
            no_text: lines.iter().map(|line| (line.to_string(), "it is".to_string())).collect(),
            ..Whose::default()
        };
        let base = whose(&["one/changes.html", "old/index.html", "part-*/cover.html", "suite"]);
        let ours =
            whose(&["one/cover.html", "one/whole.html", "old/cover.html", "new/cover.html", "another"]);
        let read = base.with_files_of(&ours, &["one", "part-a"].into());
        assert_eq!(
            read.no_text.into_keys().collect::<Vec<_>>(),
            ["old/index.html", "one/cover.html", "suite"]
        );
        assert_eq!(read.texts, base.texts);

        // The same is so of the files that are the text, unless they are divided into other texts here.
        let of = |texts: &[&str], parts: &[(&str, &str)]| Whose {
            texts: [("Shapes".to_string(), texts.iter().map(|text| text.to_string()).collect())].into(),
            parts: parts.iter().map(|(text, file)| (text.to_string(), vec![file.to_string()])).collect(),
            ..Whose::default()
        };
        let base = of(&["one", "two", "three", "old"], &[("one", "a.c"), ("three", "a"), ("old", "a")]);
        let ours =
            of(&["one", "two", "three/a", "three", "old"], &[("one", "a.h"), ("two", "b"), ("three", "b")]);
        let read = base.with_files_of(&ours, &["one", "two", "three"].into());
        assert_eq!(read.parts, of(&[], &[("one", "a.h"), ("two", "b"), ("three", "a"), ("old", "a")]).parts);
        assert_eq!(read.with_files_of(&base, &["two"].into()).parts.get("two"), None);
    }

    /// spec 004 FR25: when this checkout counts the base, an input that the base does not pin is there as this checkout pins it, in every set of
    /// versions; and what the base pins stays as it is, also where this checkout has another version.
    #[test]
    fn what_the_base_does_not_pin_is_as_we_pin_it() {
        let (base, ours) = (Scratch::new("coverage-pins-base"), Scratch::new("coverage-pins-ours"));
        let pin = |name: &str, version: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.{version}]\n\
                 files = {{ a = \"https://example.com/a\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let write = |repo: &Repo, pins: &str, sets: &str| {
            std::fs::write(repo.path("external.toml"), pins).unwrap();
            std::fs::write(repo.path("versions.toml"), sets).unwrap();
        };
        write(&base.0, &pin("one", "v1"), "[latest]\none = \"v1\"\n[old]\none = \"v1\"\n");
        write(&ours.0, &(pin("one", "v2") + &pin("new", "v7")), "[latest]\none = \"v2\"\nnew = \"v7\"\n");
        add_pins(&ours.0, &base.0, &|name| name != "new").unwrap();
        assert!(Versions::load(&base.0.root).unwrap().set("latest").unwrap().version("new").is_err());
        add_pins(&ours.0, &base.0, &|_| true).unwrap();
        let versions = Versions::load(&base.0.root).unwrap();
        for set in ["latest", "old"] {
            let set = versions.set(set).unwrap();
            assert_eq!((set.version("one").unwrap(), set.version("new").unwrap()), ("v1", "v7"));
        }
    }

    /// spec 004 FR25: a reader that came after the base may need more than the base has. Then its texts have no units there, and whoever counts the
    /// base is told which they are; the others are counted. For everybody else a reader that fails is an error.
    #[test]
    fn a_reader_that_cannot_read_the_base_is_told() {
        let scratch = Scratch::new("coverage-cannot");
        let texts = ["one", "two"].map(|name| {
            let directory = scratch.0.path(format!("external/{name}/1"));
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(directory.join("a.html"), "x").unwrap();
            Text { directory, ..text(name, "Shapes") }
        });
        let reader = |package: &str, input: &str| Reader {
            directory: String::new(),
            package: package.to_string(),
            counts: Counts { inputs: vec![input.to_string()], ..Counts::default() },
        };
        let all = [reader("pages", "one"), reader("new", "two")];
        // Another process writes the programs: one that somebody can write cannot be started.
        let program = |package: &str, script: &str| {
            std::fs::write(scratch.0.path("script"), format!("#!/bin/sh\n{script}\n")).unwrap();
            let mut install = Command::new("install");
            install.args(["-m", "755"]).args([scratch.0.path("script"), scratch.0.path(package)]);
            assert!(install.status().unwrap().success());
        };
        let says = "echo '{\"text\":\"one\",\"unit\":\"1\",\"kind\":\"prose\"}'; echo '{\"text\":\"one\",\"read\":{\"a.html\":1}}'";
        program("pages", says);
        program("new", "echo 'no such data' >&2; exit 2");
        let start = |packages: &BTreeSet<String>| {
            Ok(Programs::at(&scratch.0, packages.iter().map(|own| (own.clone(), scratch.0.path(own)))))
        };
        let crates = ["pages", "new"]
            .map(|name| (format!("crates/{name}/Cargo.toml"), format!("[package]\nname = \"{name}\"\n")));
        let lock = ["pages", "new"].map(|name| format!("[[package]]\nname = \"{name}\"\n")).concat();
        let files = crates.into_iter().chain([("Cargo.lock".to_string(), lock)]);
        let tree = Tree { files: files.collect(), ..Tree::default() };
        let pins = |name: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n\
                 files = {{ a = \"https://example.com/a\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let sets = "[latest]\none = \"1\"\ntwo = \"1\"\n";
        let versions = Versions::parse(&scratch.0.root, &(pins("one") + &pins("two")), sets).unwrap();
        let read = |cannot: &mut Cannot<'_>| {
            let (whose, no_rules) = (Whose::default(), BTreeMap::new());
            let to_ask = ToAsk {
                repo: &scratch.0,
                tree: &tree,
                versions: &versions,
                sources: &tree,
                start: &start,
                keeps: None,
            };
            read(&all, versions.set("latest").unwrap(), &texts, &whose, &no_rules, &to_ask, cannot)
        };
        let mut told = Vec::new();
        let units = read(&mut |reader, texts, why| {
            assert!(format!("{why:#}").contains("no such data"), "{why:#}");
            let texts: Vec<String> = texts.iter().map(|text| text.name.clone()).collect();
            told.push((reader.package.clone(), texts));
            Ok(())
        });
        assert_eq!(units.unwrap().0.iter().map(|unit| &unit.text[..]).collect::<Vec<_>>(), ["one"]);
        assert_eq!(told, [("new".to_string(), vec!["two".to_string()])]);
        assert!(read(&mut |_, _, why| Err(why)).is_err());
    }

    /// spec 004 FR25: the constructs come largest first, each with all the units that wait for it, and those of one subsystem alone when
    /// it is named.
    #[test]
    fn coverage_lists_constructs_largest_first() {
        let counted = counted();
        assert_eq!(counted.constructs(|_| true), [("a table", 2), ("a formula", 1), (SECOND_READER, 1)]);
        assert_eq!(counted.constructs(|name| name == "Shapes"), [(SECOND_READER, 1)]);
        let shown = counted.show(&["Words".to_string()], &[text("two", "Words")]);
        assert!(
            shown.contains("| two | 2 | 1 (33.3 %) | 0 | 1 | not known | 0 | 0 | 0 | 0 | 0 | 0 | 1 |"),
            "{shown}"
        );
        assert!(!shown.contains("somebody to look at it"), "{shown}");
        assert!(!shown.contains(SECOND_READER), "{shown}");
    }

    /// spec 004 FR25, spec 006 FR17: a unit that is written and does nothing is in a column of its own, whoever has read it, and neither transcribed nor read once. `coverage --check` knows nothing of
    /// that: whoever takes a caller away has lost no unit, and is told by `callers`.
    #[test]
    fn what_does_nothing_is_not_transcribed() {
        let counted = counted();
        let shapes = |counted: &Counted| counted.count(|name, _| name == "Shapes").cells();
        assert_eq!(shapes(&counted), "6 | 5 (100.0 %) | 1 | 4 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 0");
        let (mut done, mut once) = (Vec::new(), Vec::new());
        for unit in counted.units.iter().filter(|(name, _)| name == "Shapes").map(|(_, unit)| unit) {
            if unit.is_transcribed() {
                done.push(format!("\"{}\"", unit.unit));
            } else if unit.is_read_once() {
                once.push(format!("\"{}\"", unit.unit));
            }
        }
        let own = &counted.units.iter().find(|(name, _)| name == "Shapes").unwrap().1.text;
        let unused = format!(
            r#"{{"commit": "0123456789ab", "rule": "1", "units": {{"{own}": {{"a caller": [{}], "a theorem: spec 016 FR16": [{}]}}}}}}"#,
            done[0], once[0]
        );
        let counted = Counted { unused: Some(serde_json::from_str(&unused).unwrap()), ..counted };
        assert_eq!(
            shapes(&counted).split(" | ").nth(6).zip(shapes(&counted).split(" | ").nth(7)),
            Some(("1", "1"))
        );
        assert!(shapes(&counted).starts_with("6 | 3 (60.0 %) | 0 | 3 |"), "{}", shapes(&counted));
        let shown = counted.show(&["Shapes".to_string()], &[text("one", "Shapes")]);
        assert!(
            shown.contains(
                "| Written, and nothing uses it yet | Written, and no theorem ties it to what runs |"
            ),
            "{shown}"
        );
        // A reader says it itself of Lean that no build of everything has: nothing else is known of such a unit, and what calls it isn't done either.
        let of = |waits: &[&str]| {
            let mut own = super::tests::counted();
            let waits: Vec<String> = waits.iter().map(ToString::to_string).collect();
            let unit = &mut own
                .units
                .iter_mut()
                .find(|(name, unit)| name == "Shapes" && unit.is_transcribed())
                .unwrap()
                .1;
            unit.waits = waits;
            (unit.state(), shapes(&own).split(" | ").nth(6).unwrap().to_string())
        };
        let unused = |is_read| State::Unused { lacks: USER.to_string(), is_read };
        assert_eq!(of(&[USER]), (unused(true), "1".to_string()));
        assert_eq!(of(&[USER, "a second reader"]), (unused(false), "1".to_string()));
        assert_eq!(
            of(&[USER, "a table"]),
            (State::ToWrite([USER, "a table"].map(str::to_string).into()), "0".to_string())
        );
        assert!(unused(true).is_to_do());
        assert!(what_does_nothing(counted.unused.as_ref()).contains("as it was at 012345678, for"));
        assert!(what_does_nothing(None).contains("Nobody has found here what is written and does nothing"));
    }

    /// spec 006 FR13: every subsystem of the map is there, also one that has no unit.
    #[test]
    fn coverage_prints_every_subsystem_of_the_map() {
        let shown = counted().show(&[], &[]);
        for row in rows() {
            assert!(shown.contains(&format!("\n| {} | ", row.subsystem)), "{}: {shown}", row.subsystem);
        }
        assert!(
            shown.contains("\n| Nothing yet | 0 | 0 (0.0 %) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |\n"),
            "{shown}"
        );
        assert!(shown.contains("\n       1  spec 001 DEC-3\n"), "{shown}");
    }

    /// spec 004 FR25, spec 006 FR1, FR13: a subsystem is complete when nothing of its texts and of its suites is left, and what is left is shown with
    /// the nearest to complete first. A run that a decision explains is not left, and neither is a known disagreement.
    #[test]
    fn a_subsystem_is_complete_when_nothing_is_left() {
        let cause = |status, why: &str, explained: Option<&str>| Cause {
            status,
            why: why.to_string(),
            explained: explained.map(str::to_string),
            with: With::Cycle,
        };
        let suite = |subsystem: &str, causes: Vec<Cause>| {
            let reason = |cause| Reason { cause, runs: 3, test: "a".to_string() };
            let said = Summary { reasons: causes.into_iter().map(reason).collect(), ..Summary::default() };
            Expected { name: format!("{subsystem}/a"), subsystem: subsystem.to_string(), said: Ok(said) }
        };
        // `Words` has the text `two` for itself, all of which is done here but for what each case says.
        let whose = |held: &[&str]| Whose {
            held: held.iter().map(|name| (name.to_string(), "all of it".to_string())).collect(),
            not_pinned: [("ISO 9".to_string(), "sold".to_string())].into(),
            ..Whose::default()
        };
        let of = |unit_c: &str, missing: &[&str], causes: Vec<Cause>, plan: &str| {
            let done = LINES.replace(r#""waits":["a table"]}"#, r#""waits":[],"uses":["b"]}"#);
            let done = done.replace(r#""kind":"data","waits":[]}"#, r#""kind":"data","waits":[],"uses":[]}"#);
            let done = done.replace(r#","subsystem":"Words""#, "");
            let done = done.replace(r#""kind":"prose","waits":["somebody to look at it"]}"#, unit_c);
            let texts = vec![text("one", "Shapes"), text("two", "Words")];
            let counted = Counted::new(rows(), units(&done), &texts, &Whose::default()).unwrap();
            let row = rows().into_iter().find(|row| row.subsystem == "Words").unwrap();
            let number = *row.specs.first().unwrap();
            let about = texts::About {
                has_scope: true,
                inputs: BTreeSet::new(),
                missing: missing.iter().map(|name| name.to_string()).collect(),
            };
            let known = Known {
                keeps: None,
                tree: Tree::default(),
                rows: rows(),
                versions: changed(&[]).1,
                about: [(number, about)].into(),
                whose: whose(&["ISO 3"]),
                there: texts,
                gone: Vec::new(),
            };
            let path = format!("specs/{number:03}-a/spec.md");
            let (plan, level) = plan.split_once(" | ").unwrap_or((plan, "unit"));
            let spec = SPEC_OF_WORDS.replace("PLAN | unit", &format!("{plan} | {level}"));
            let explains = Explains::of(&Tree::of(&[(&path, &spec), (DISAGREEMENTS, PAGE)]));
            Left::of(
                &row,
                &counted,
                &known,
                &explains,
                &[suite("Words", causes), suite("Shapes", vec![cause(Status::Fail, "x", None)])],
            )
        };
        let done = r#""kind":"prose","waits":[],"uses":[]}"#;
        // Some of these are not there, and `spec-check` reads this file too.
        let by = |what: &str| {
            cause(Status::Skip, "unsupported: Ed448", Some(what.replace('§', "spec")).as_deref())
        };
        let complete = of(done, &[], Vec::new(), "`xtask coverage`");
        assert!(complete.is_complete(), "{complete:?}");
        let explained = vec![
            by("§ 002 DEC-3"),
            cause(Status::Skip, "decorators is a proposal", Some(NO_EDITION)),
            cause(Status::Skip, "it is the license", Some(NO_TEST)),
            cause(Status::Fail, "another answer", Some("docs/disagreements.md, a-case")),
        ];
        assert!(of(done, &[], explained.clone(), "`TODO theorem A.b`").is_complete());
        // They are shown with what explains them, apart from those that are left.
        let explains =
            Explains::of(&Tree::of(&[("specs/002-a/spec.md", SPEC_OF_WORDS), (DISAGREEMENTS, PAGE)]));
        let row = rows().into_iter().find(|row| row.subsystem == "Words").unwrap();
        let all = [suite("Words", [explained, vec![cause(Status::Fail, "x", None)]].concat())];
        let runs = |is_meant| not_passing(&row, &Whose::default(), &explains, &all, is_meant);
        assert_eq!(runs(false), [("Words/a, fail: x".to_string(), 3)]);
        assert_eq!(as_meant("Words", &[]), "");
        assert_eq!(
            as_meant("Words", &runs(true)),
            "\nWhat runs for Words say that do not pass and are not meant to:\n       \
             3  Words/a, fail (docs/disagreements.md, a-case): another answer\n       \
             3  Words/a, skip (no test): it is the license\n       \
             3  Words/a, skip (spec 002 DEC-3): unsupported: Ed448\n       \
             3  Words/a, skip (spec 004 FR16): decorators is a proposal\n"
        );
        for (left, what) in [
            (of(r#""kind":"prose","waits":["somebody to look at it"]}"#, &[], Vec::new(), ""), "a paragraph"),
            (of(r#""kind":"prose","waits":["a second reader"]}"#, &[], Vec::new(), ""), "a unit read once"),
            (of(r#""kind":"prose","waits":[],"uses":["d"]}"#, &[], Vec::new(), ""), "one that is not closed"),
            (of(done, &["ISO 1"], Vec::new(), ""), "a text that nobody has pinned"),
            (of(done, &[], vec![cause(Status::Skip, "unsupported: Ed448", None)], ""), "unsupported"),
            (
                of(done, &[], vec![cause(Status::Skip, "Ed448 (its spec's DEC-3)", None)], ""),
                "only its words",
            ),
            (of(done, &[], vec![cause(Status::Skip, "no edition has it", None)], ""), "only its words"),
            (of(done, &[], vec![by("§ 002 DEC-4")], ""), "a decision that leaves nothing out"),
            (of(done, &[], vec![by("§ 002 FR1")], ""), "a requirement that leaves nothing out"),
            (of(done, &[], vec![by("§ 002 DEC-33")], ""), "one that is not there"),
            (of(done, &[], vec![by("§ 999 DEC-3")], ""), "of a spec that is not there"),
            (of(done, &[], vec![by("§ 002")], ""), "a spec, and nothing in it"),
            (of(done, &[], vec![cause(Status::Timeout, "out of steps", None)], ""), "a timeout"),
            (of(done, &[], vec![cause(Status::Fail, "x", Some("docs/open-points.md"))], ""), "an open point"),
            (of(done, &[], vec![cause(Status::Fail, "x", Some(DISAGREEMENTS))], ""), "a page without a case"),
            (
                of(done, &[], vec![cause(Status::Fail, "x", Some("docs/disagreements.md, b"))], ""),
                "a case that is not there",
            ),
            (of(done, &[], Vec::new(), "`TODO suite words/a`"), "a suite to be built"),
            (of(done, &[], Vec::new(), "`TODO words_match` | differential"), "a comparison that is a test"),
        ] {
            assert!(!left.is_complete(), "{what}: {left:?}");
        }
        // Spec 006 does not ask for other tests and theorems, which are only shown.
        for plan in ["`TODO words_cases`", "`TODO theorem A.b` | proof, differential"] {
            let left = of(done, &[], Vec::new(), plan);
            assert!(left.is_complete() && left.others_to_be_built.len() == 1, "{plan}: {left:?}");
        }
        // What is not pinned on purpose is not left; what somebody holds a private copy of is.
        assert!(of(done, &["ISO 9"], Vec::new(), "").is_complete());
        let held = of(done, &["ISO 3"], Vec::new(), "");
        assert!(!held.is_complete() && held.not_pinned.is_empty(), "{held:?}");
        assert_eq!(held.without_reader, ["ISO 3 (a private copy)".to_string()].into());
        // A text without a reader is named, although its sections are open units too.
        let unread = of(r#""waits":["a reader"]}"#, &[], Vec::new(), "");
        assert_eq!((unread.open, unread.without_reader), (1, ["two".to_string()].into()));
        let far = Left { open: 7, ..complete.clone() };
        let near = Left { prose: 1, runs: vec![("words/a, fail: x".into(), 3)], ..complete.clone() };
        let shown = what_is_left(vec![Left::default(), far, near, complete], true);
        let lines: Vec<&str> = shown.lines().filter(|line| line.starts_with("| ")).skip(1).collect();
        assert_eq!(
            lines,
            [
                "| Words | **yes** | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |",
                "| Words | no | 0 | 0 | 1 | 0 | 0 | 3 | 0 | 0 |",
                "| Words | no | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |",
                "|  | no: its spec is not written | | | | | | | | |",
            ]
        );
        assert!(
            shown.starts_with("\n1 of 4 subsystems are complete")
                && shown.contains("\n       3  words/a, fail: x\n"),
            "{shown}"
        );
    }

    /// spec 004 FR25: units of a text can be for another subsystem than the text's own: the frames that a document on a compression defines are
    /// the network's. A unit that the text does not have, and one that is the text's own subsystem's anyway, are refused.
    #[test]
    fn units_are_for_the_subsystem_that_is_named() {
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let count = |named: &[(&str, &str, &[&str])]| {
            let mut whose = Whose::default();
            for (subsystem, text, units) in named {
                let units = units.iter().map(|unit| unit.to_string()).collect();
                whose.units.entry(subsystem.to_string()).or_default().insert(text.to_string(), units);
            }
            Counted::new(rows(), units(LINES), &texts, &whose)
        };
        let of = |counted: &Counted, subsystem: &str| -> Vec<String> {
            let own = counted.units.iter().filter(|(of, _)| of == subsystem);
            own.map(|(_, unit)| format!("{} {}", unit.text, unit.unit)).collect()
        };
        let before = count(&[]).unwrap();
        let after = count(&[("Words", "one", &["3.1", "3.2"])]).unwrap();
        assert!(of(&before, "Shapes").contains(&"one 3.1".to_string()));
        assert_eq!(of(&after, "Shapes").len() + 2, of(&before, "Shapes").len());
        assert!(["one 3.1", "one 3.2"].iter().all(|unit| of(&after, "Words").contains(&unit.to_string())));
        for wrong in [
            &[("Words", "one", &["3.1", "77"][..])][..],
            &[("Shapes", "one", &["3.1"])],
            &[("Words", "one", &["3.1", "3.1"])],
            &[("Words", "three", &["1"])],
            &[("Numbers", "one", &["3.1"])],
        ] {
            assert!(count(wrong).is_err(), "{wrong:?}");
        }
        // A reader can say it of each unit. Then a line names the text, or who asks for a subsystem's units would not ask for this text.
        let lines = LINES.replacen(r#""unit":"3.1""#, r#""subsystem":"Words","unit":"3.1""#, 1);
        let mut whose = Whose::default();
        let of = |whose: &Whose| {
            unsaid(whose, &texts, &Counted::new(rows(), units(&lines), &texts, whose).unwrap())
        };
        assert_eq!(of(&whose), [r#"`[units."Words"]` has to name `one`"#]);
        whose.units.entry("Words".to_string()).or_default().insert("one".to_string(), Vec::new());
        assert_eq!(of(&whose), [""; 0]);
    }

    /// spec 006 FR15, spec 004 FR25: a paragraph that somebody has looked at and that asks for Lean is a unit to be written like any other, and no more done than before; what a name there says that
    /// no sentence has is refused, and nothing changes for a unit that is written or that binds in so many words.
    #[test]
    fn what_was_looked_at_waits_for_its_lean() {
        let line = LINES.lines().find(|line| line.contains(UNSEEN)).unwrap();
        let name = line.split(r#""unit":""#).nth(1).unwrap().split('"').next().unwrap();
        let count = |file: &str| {
            let tree = Tree::of(&[("subprojects/box/spec-data/two/1/seen.txt", file)]);
            let seen = Seen::of(&tree, &|_| Some("1".to_string()));
            let texts = [text("one", "Shapes"), text("two", "Words")];
            let whose = Whose { seen, ..Whose::default() };
            Counted::new(rows(), units(LINES), &texts, &whose).unwrap()
        };
        let of = |counted: &Counted| counted.count(|name, _| name == "Words");
        let state = |counted: &Counted| {
            counted.listed().find(|unit| unit.text == "two" && unit.unit == name).unwrap().state
        };
        let (before, now) = (count(""), count(&format!("{name} 00112233aabbccdd\n")));
        assert_eq!(state(&before), State::ToWrite([UNSEEN.to_string()].into()));
        assert_eq!(state(&now), State::ToWrite([seen::WAITS.to_string()].into()));
        assert_eq!((of(&before).prose, of(&now).prose), (1, 0));
        assert_eq!((of(&now).units, of(&now).transcribed), (of(&before).units + 1, of(&before).transcribed));
        assert!(before.wrong.is_empty() && now.wrong.is_empty());
        let wrong = count("9/9 00112233aabbccdd\n").wrong;
        assert!(wrong.len() == 1 && wrong[0].message.starts_with("two has no `9/9`"), "{wrong:?}");
        // For the next hand-off it is a paragraph that somebody has looked at.
        let (before, now): (Vec<Listed>, Vec<Listed>) = (before.listed().collect(), now.listed().collect());
        let moved = written::Moved::of(&written::by_name(&before), &written::by_name(&now));
        assert_eq!((moved.seen, moved.written, moved.left), (1, 0, moved.left));
    }

    /// spec 004 FR25: the units of a section that does not count are left out with the reason of its line, and what is wrong with a line is said: a section that is not
    /// there, a reason that names what is not there or not pinned any more, and a unit that something of ours is about.
    #[test]
    fn what_does_not_count_is_left_out() {
        let file = "subprojects/box/spec-data/scope.txt";
        let of = |lines: &str| {
            let tree =
                Tree::of(&[(file, lines), ("spec-data/scope.txt", "two only a, b: spec 001 DEC-3: x")]);
            let whose = Whose { scope: Scoped::of(&tree), ..Whose::default() };
            let texts = [text("one", "Shapes"), text("two", "Words")];
            let lines = LINES.replace(
                r#""unit":"3.1","kind":"algorithm","waits":[]"#,
                r#""unit":"3.1/2","kind":"algorithm","waits":["steps"]"#,
            );
            let counted = Counted::new(rows(), units(&lines), &texts, &whose).unwrap();
            let version = |name: &str| {
                [("two", "1"), ("node", "26")]
                    .iter()
                    .find(|(own, _)| *own == name)
                    .map(|(_, version)| version.to_string())
            };
            let mut wrong = counted.wrong.clone();
            wrong.extend(whose.scope.wrong_reasons(&|spec, item| (spec, item) == ("001", "DEC-3"), &version));
            let left_out: Vec<String> = counted
                .units
                .iter()
                .filter_map(|(_, unit)| {
                    Some(format!("{}:{} {}", unit.text, unit.unit, unit.excluded.as_ref()?))
                })
                .collect();
            (
                left_out,
                wrong
                    .into_iter()
                    .map(|own| format!("{}:{}: {}", own.path, own.line, own.message))
                    .collect::<Vec<_>>(),
            )
        };
        let decision = "one:6 spec 001 DEC-3".to_string();
        let of_two = "two:c spec 001 DEC-3: x".to_string();
        let (left_out, wrong) = of("one without 3.1, 4.2: in two: it says so\n");
        assert_eq!(wrong, [""; 0]);
        let expected = [
            "one:3.1/2 in two: it says so".into(),
            "one:4.2 in two: it says so".into(),
            decision.clone(),
            of_two.clone(),
        ];
        assert_eq!(left_out, expected);
        for (line, what) in [
            ("one without 3.1, 7: people do it", "one has no `7`"),
            (
                "one without 3: people do it",
                "one:3.2 is said not to count, `people do it`, and something of ours is about one unit of it",
            ),
            ("one without 3.1: spec 001 DEC-4: x", "spec 001 has no DEC-4"),
            ("one without 3.1: in three: x", "external.toml has no text `three`"),
            (
                "one without 3.1: refused by node 24: x",
                "node 26 is pinned now, and nobody has asked that one",
            ),
            ("one without 3.1: refused by deno 2: x", "external.toml has no program `deno`"),
            ("one without 3.1: since it is long", "`since it is long` does not say what it is"),
            ("two without c: people do it", "two has lines in spec-data/scope.txt too"),
        ] {
            let (_, wrong) = of(line);
            assert!(wrong.contains(&format!("{file}:1: {what} (spec 004 FR25)")), "{line}: {wrong:?}");
        }
    }

    /// spec 004 FR25: lines that name sections and leave out every unit of their text are wrong, for whoever wrote them meant less: the title of a page is a heading too, and all of it stands
    /// under that one. Only `only -` says that nothing of a text counts.
    #[test]
    fn a_text_is_left_out_whole_only_by_its_own_word() {
        let wrong = |lines: &str| {
            let tree = Tree::of(&[("spec-data/scope.txt", lines)]);
            let whose = Whose { scope: Scoped::of(&tree), ..Whose::default() };
            let texts = [text("one", "Shapes"), text("two", "Words")];
            let wrong = Counted::new(rows(), units(LINES), &texts, &whose).unwrap().wrong;
            let whole = wrong.into_iter().filter(|own| own.message.contains("is left to count"));
            whole.map(|own| format!("{}: {}", own.line, own.message)).collect::<Vec<_>>()
        };
        let what = "nothing of one is left to count: `one only -: <why>` says that (spec 004 FR25)";
        assert_eq!(wrong("one without 3, 4, 5, 6: people do it"), [format!("1: {what}")]);
        // By two lines, the one that leaves out more is named.
        assert_eq!(
            wrong("one without 5, 6: people do it\none without 3, 4: people do it"),
            [format!("2: {what}")]
        );
        assert_eq!(wrong("one without 3, 4, 5: people do it"), [""; 0]);
        assert_eq!(wrong("one only -: people do it"), [""; 0]);
    }

    /// spec 004 FR25: one line can be for all texts that a new program takes apart in another way, with what that changes of all of them together.
    #[test]
    fn all_texts_can_be_counted_in_another_way() {
        let of = |units: &[&str], done: &[&str]| Done {
            units: units.iter().map(ToString::to_string).collect(),
            transcribed: done.iter().map(ToString::to_string).collect(),
            closed: BTreeSet::new(),
        };
        let all = |one: Done, two: Done, three: Done| -> AllDone {
            [("one 1".to_string(), one), ("two 1".to_string(), two), ("three 1".to_string(), three)].into()
        };
        let old = all(of(&["1", "2"], &["1"]), of(&["1"], &["1"]), of(&["1"], &["1"]));
        let again =
            all(of(&["1/1", "1/2", "2/1"], &["1/1", "1/2"]), of(&["1/1"], &["1/1"]), of(&["1"], &["1"]));
        let before = Tally { done: old.clone(), ..Tally::default() };
        let recount = |lines: &str| {
            let (mut base, said) = (before.clone(), Said::read(&[format!("x\n\n{lines}")]).unwrap());
            (said.recount(&mut base, &again, &again).len(), base.done)
        };
        let change = "units 3 -> 4 (3 gone), transcribed 2 -> 3 (2 gone), closed 0 -> 0";
        assert_eq!(recount(&format!("Recounted: *: {change}: sentences")), (0, again.clone()));
        assert_eq!(recount("Recounted: *: units 3 -> 5: sentences"), (1, old.clone()));
        // A text with a line of its own is not among them.
        let own = "Recounted: two: units 1 -> 1 (1 gone), transcribed 1 -> 1 (1 gone), closed 0 -> 0: x";
        assert_eq!(recount(&format!("Recounted: *: {change}: sentences\n{own}")).0, 1);
        let rest = "units 2 -> 3 (2 gone), transcribed 1 -> 2 (1 gone), closed 0 -> 0";
        assert_eq!(recount(&format!("Recounted: *: {rest}: sentences\n{own}")), (0, again.clone()));
    }

    /// spec 006 FR16: a unit that waits for a decision is open, says where the question stands, and is none that a lane has to write. A line about one that is done, or
    /// about none, is refused.
    #[test]
    fn what_waits_for_a_decision_holds_no_lane() {
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let count = |name: &str| {
            let mut whose = Whose::default();
            let own = BTreeMap::from([(name.to_string(), "asked on Dec 30".to_string())]);
            whose.undecided.insert("one".to_string(), own);
            Counted::new(rows(), units(LINES), &texts, &whose)
        };
        let before = Counted::new(rows(), units(LINES), &texts, &Whose::default()).unwrap();
        let open: Vec<Listed> = before
            .listed()
            .filter(|unit| unit.text == "one" && matches!(unit.state, State::ToWrite(_)))
            .collect();
        let own = &open[0].unit;
        let after = count(own).unwrap();
        let state = |counted: &Counted| {
            counted.listed().find(|unit| unit.text == "one" && unit.unit == *own).unwrap().state
        };
        assert_eq!(state(&after), State::Undecided("asked on Dec 30".to_string()));
        // It counts as open, and what is kept of a commit says so too.
        let all = |counted: &Counted| counted.count(|_, unit| unit.text == "one");
        assert_eq!(
            (all(&after).units, all(&after).transcribed),
            (all(&before).units, all(&before).transcribed)
        );
        let mut states = States::default();
        after
            .units
            .iter()
            .filter(|(_, unit)| unit.unit == *own)
            .for_each(|(_, unit)| states.add(unit.unit.clone(), unit.state()));
        assert_eq!(states.units()[own.as_str()], state(&after));
        let done = before.listed().find(|unit| unit.text == "one" && unit.state == State::Done).unwrap().unit;
        assert!(count(&done).is_err() && count("77").is_err());
        // One that is written and that another text has to call is open too, and its lane can do nothing for it; one that waits for something else is not written.
        let of = |waits: &[&str]| {
            let waits = waits.iter().map(ToString::to_string).collect();
            Unit {
                text: "one".into(),
                unit: "9".into(),
                kind: Some(Kind::Algorithm),
                waits,
                uses: vec![],
                excluded: None,
                under: vec![],
                subsystem: None,
            }
            .state()
        };
        let caller = "a caller: html#update-the-rendering";
        for waits in [&[caller][..], &["a second reader", caller]] {
            assert_eq!(of(waits), State::Undecided(caller.to_string()));
        }
        // So is an operation that steps call here and that another text of ours defines; one that nothing defines is this lane's to write.
        let elsewhere = "a definition of another text: dom#in-a-document";
        assert_eq!(of(&[elsewhere]), State::Undecided(elsewhere.to_string()));
        assert!(matches!(of(&["an operation that nothing defines"]), State::ToWrite(_)));
        assert!(matches!(of(&["a table", caller]), State::ToWrite(_)));
        assert_eq!(of(&["a second reader"]), State::ReadOnce);
        assert_eq!(of(&["a second reader", "a second reader of a helper"]), State::ReadOnce);
        // What one agent says to ask for nothing is not written.
        assert_eq!(of(&[SECOND_OF_NOTHING]), State::NothingYet);
        let mut states = States::default();
        states.add("9".into(), State::NothingYet);
        assert_eq!(states.units()["9"], State::NothingYet);
        // What has only a mark is open, and is told from what nobody has written: what else it waits for others have to do (spec 006 DEC-26).
        for others in [&[][..], &["a second reader of a helper"], &[USER], &[elsewhere]] {
            let state = of(&[&[UNHELD], others].concat());
            assert!(state.is_marked() && state.is_unread() && state.is_to_do(), "{state:?}");
            assert!(!state.is_to_write() && !state.is_unused(), "{state:?}");
        }
        assert!(!of(&[UNHELD, "a table"]).is_marked() && of(&[UNHELD, "a table"]).is_to_write());
        assert!(!of(&["a table"]).is_marked() && !of(&["a second reader"]).is_marked());
    }

    /// spec 004 FR25: runs of a suite can be for another subsystem than the suite's own, by what they say: Temporal's in test262.
    #[test]
    fn runs_are_for_the_subsystem_that_they_need() {
        let says = |why: &str| Cause::left_out(why, None);
        let reason = |why: &str, runs| Reason { cause: says(why), runs, test: "a".to_string() };
        let said =
            Summary { reasons: vec![reason("x is in es2027", 5), reason("a line", 2)], ..Summary::default() };
        let all = [Expected { name: "test262".into(), subsystem: "Shapes".into(), said: Ok(said) }];
        let whose = |runs: &str, subsystem: &str| Whose {
            runs: [(runs.to_string(), subsystem.to_string())].into(),
            ..Whose::default()
        };
        let own = whose("test262: x is in es2027", "Words");
        assert!(own.check_runs(&rows(), &all).is_ok());
        let of = |is_meant| -> Vec<(&str, usize)> {
            let all = all[0].not_passing(&own, &Explains::of(&Tree::default()), is_meant).into_iter();
            all.map(|(subsystem, _, runs)| (subsystem, runs)).collect()
        };
        assert_eq!((of(false), of(true)), (vec![("Words", 5), ("Shapes", 2)], vec![]));
        // What no run says any more, and what the map does not have.
        assert!(whose("test262: x is in es2028", "Words").check_runs(&rows(), &all).is_err());
        assert!(whose("test262: x is in es2027", "Numbers").check_runs(&rows(), &all).is_err());
    }

    /// spec 004 FR25: whose a text is comes from the Scopes, and a file says it only where several name it or none does. One that nobody
    /// answers for is refused, so that none is forgotten.
    #[test]
    fn a_text_is_of_one_subsystem() {
        let input = |name: &str, by: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\n{by}\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n\
                 files = {{ a = \"https://example.com/{name}\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let coverage = "used-by = [\"coverage\"]";
        let external = [
            input("one", coverage),
            input("two", coverage),
            input("three", "read-by = \"people\""),
            input("suite", "used-by = [\"conformance x\"]"),
        ];
        let sets = "[latest]\none = \"1\"\ntwo = \"1\"\nthree = \"1\"\nsuite = \"1\"\n";
        let versions = Versions::parse(Path::new("/r"), &external.concat(), sets).unwrap();
        let about = |has_scope: bool, inputs: &[&str]| texts::About {
            has_scope,
            inputs: inputs.iter().map(|name| name.to_string()).collect(),
            missing: BTreeSet::new(),
        };
        let about: BTreeMap<u16, texts::About> =
            [(1, about(true, &["one"])), (2, about(true, &["two"])), (3, about(false, &["one", "two"]))]
                .into();
        let of = |whose: &str| -> Result<Vec<(String, String, Vec<String>)>> {
            let whose: Whose = toml::from_str(whose)?;
            let set = versions.set("latest")?;
            let texts = whose_is_each(&rows(), &about, &versions, set, &whose)?;
            let paths = |text: &Text| {
                text.parts.iter().map(|part| part.path.clone()).filter(|path| !path.is_empty()).collect()
            };
            Ok(texts
                .into_iter()
                .map(|text| (text.name.clone(), text.subsystem.clone(), paths(&text)))
                .collect())
        };
        let empty = "[no-text]\n[left-out]\n[not-pinned]\n";
        let row = |name: &str, subsystem: &str, parts: &[&str]| {
            (name.to_string(), subsystem.to_string(), parts.iter().map(|part| part.to_string()).collect())
        };
        // `three` is named by no spec, and what only a suite reads can be a text too.
        let error = of(&format!("[texts]\n{empty}")).unwrap_err().to_string();
        assert!(error.ends_with("several do: `suite` (or it is no text), `three` ()"), "{error}");
        let found = of(&format!(
            "[texts]\n\"Shapes\" = [\"three/a/b\", \"suite\"]\n\"Words\" = [\"one\", \"three\"]\n{empty}"
        ));
        assert_eq!(
            found.unwrap(),
            [
                row("one", "Words", &[]),
                row("suite", "Shapes", &[]),
                row("three/a/b", "Shapes", &["a/b"]),
                row("three", "Words", &[]),
                row("two", "Words", &[])
            ]
        );
        // Of `three` and of `suite` only parts are texts, one of them under a name for several, and the rest is none.
        let parts = "[texts]\n\"Shapes\" = [\"three/drawing\", \"suite/doc\"]\n[parts]\n\"three/drawing\" = [\"a\", \"b/*.h\"]\n\
                     [no-text]\nthree = \"tools\"\n\"s*/doc/old\" = \"it is old\"\nsuite = \"tests\"\n[left-out]\n[not-pinned]\n";
        assert_eq!(
            of(parts).unwrap(),
            [
                row("one", "Shapes", &[]),
                row("suite/doc", "Shapes", &["doc"]),
                row("three/drawing", "Shapes", &["a", "b/*.h"]),
                row("two", "Words", &[])
            ]
        );
        let lists = "[no-text]\nsuite = \"tests\"\nthree = \"it is a list\"\n";
        // Of a whole input only some parts can be its text.
        let some = "[texts]\n\"Shapes\" = [\"three\"]\n[parts]\nthree = [\"a\", \"b\"]\n\
                    [no-text]\n\"three/a/old\" = \"it is old\"\nsuite = \"tests\"\n[left-out]\n[not-pinned]\n";
        assert_eq!(of(some).unwrap()[1], row("three", "Shapes", &["a", "b"]));
        let without = of(&format!("[texts]\n[left-out]\n[not-pinned]\n{lists}")).unwrap();
        assert_eq!(without, [row("one", "Shapes", &[]), row("two", "Words", &[])]);
        for (wrong, why) in [
            ("[texts]\n\"Sounds\" = [\"three\"]\n", "the map has no `Sounds`"),
            ("[texts]\n\"Shapes\" = [\"four\"]\n", "external.toml has no `four`"),
            ("[texts]\n\"Shapes\" = [\"three\"]\n\"Words\" = [\"three\"]\n", "`three` is there twice"),
            ("[texts]\n\"Words\" = [\"three/a\", \"three/a\"]\n", "`three/a` is there twice"),
            ("[texts]\n[parts]\n\"three/a\" = [\"b\"]\n", "`three/a` has parts, and is no text"),
            ("[texts]\n\"Words\" = [\"three/a\"]\n[parts]\n\"three/a\" = []\n", "`three/a` has no parts"),
            (
                "[copies]\n\"one\" = [\"two\"]\n\"two\" = [\"one\"]\n[texts]\n",
                "are copies of each other: one, two",
            ),
            ("[copies]\n\"one\" = [\"one\"]\n[texts]\n", "`one` cannot be a copy of `one`"),
            ("[copies]\n\"one\" = [\"four\"]\n[texts]\n", "`one` cannot be a copy of `four`"),
            ("[copies]\n\"four\" = [\"one\"]\n[texts]\n", "no text is called `four`"),
        ] {
            let rest = if wrong.contains("[copies]") {
                "[no-text]\nthree = \"x\"\nsuite = \"x\"\n[left-out]\n[not-pinned]\n"
            } else {
                empty
            };
            let error = of(&format!("{wrong}{rest}")).unwrap_err().to_string();
            assert!(error.contains(why), "{error}");
        }
        for (wrong, why) in [
            (
                "\"three/a\" = \"x\"\nthree = \"x\"\nsuite = \"x\"",
                "`three/a` is no text, and neither is all the rest",
            ),
            ("\"four/a\" = \"x\"", "external.toml has no `four`"),
            ("\"f*/a\" = \"x\"", "external.toml has no `f*`"),
            ("\"t*\" = \"x\"", "external.toml has no `t*`"),
        ] {
            let error = of(&format!("[texts]\n[no-text]\n{wrong}\n[left-out]\n[not-pinned]\n"))
                .unwrap_err()
                .to_string();
            assert!(error.contains(why), "{error}");
        }
        for table in [
            "[no-text]\nthree = \" \"\n[left-out]\n[not-pinned]\n",
            "[no-text]\n[left-out]\n[not-pinned]\nthree = \"\"\n",
        ] {
            let error = of(&format!("[texts]\n{table}")).unwrap_err().to_string();
            assert!(error.contains("`three` has no reason"), "{error}");
        }
        assert!(of(&format!("[texts]\n{empty}[more]\n")).is_err());
    }

    /// spec 004 FR25: every suite of a crate is one of a subsystem that the map has. Only a count with the suites asks for it, which no landing makes: the cycle found one on `main` whose subsystem had another name there (Jan 1 2027).
    #[test]
    fn every_suite_is_of_a_subsystem() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let rows = map::rows(&tree).unwrap();
        let all = own_suites::all(&tree).unwrap();
        assert!(all.len() > 50, "{} suites", all.len());
        for suite in &all {
            subsystem_of(suite, &tree, &rows).unwrap();
        }
        // One whose crate says another name is refused, and says which.
        let manifest =
            "[package]\nname = \"a\"\n[package.metadata.suites.a]\nrunner = \"r\"\nsubsystem = \"Styles\"\n";
        let other = own_suites::all(&Tree::of(&[("crates/a/Cargo.toml", manifest)])).unwrap();
        let why = subsystem_of(&other[0], &tree, &rows).unwrap_err().to_string();
        assert!(why.contains("no subsystem `Styles` for the suite a"), "{why}");
    }

    /// spec 004 FR25: whoever pins a text says whose it is, where the specs do not.
    #[test]
    fn every_pinned_text_is_of_a_subsystem() {
        let repo = Repo::find().unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        // Without the W3C's list nobody can tell which texts the specs name.
        let Ok(about) = texts::of_specs(&repo) else { return };
        let rows = map::rows(&Tree::load(&repo).unwrap()).unwrap();
        let whose = toml::from_str(&std::fs::read_to_string(repo.path(WHOSE)).unwrap()).unwrap();
        let set = versions.set(DEFAULT_SET).unwrap();
        let found = whose_is_each(&rows, &about, &versions, set, &whose).unwrap();
        assert!(found.len() > 600, "{} texts", found.len());
        // Of those that are here, no file is lost.
        no_text(&Known::of(&repo).unwrap()).unwrap();
        // Or its spec names some that nobody has pinned yet; one whose spec is not written names none.
        for row in &rows {
            let written: Vec<_> = row.specs.iter().filter_map(|spec| about.get(spec)).collect();
            let waits = written.is_empty() || written.iter().any(|about| !about.missing.is_empty());
            assert!(
                waits || found.iter().any(|text| text.subsystem == row.subsystem),
                "{} has no text",
                row.subsystem
            );
        }
    }

    /// spec 004 FR25: a text that is not pinned is named with its subsystem, for it is in no count. So is a subsystem whose spec is not
    /// written.
    #[test]
    fn coverage_shows_texts_not_pinned() {
        let about = |missing: &[&str]| texts::About {
            has_scope: true,
            inputs: BTreeSet::new(),
            missing: missing.iter().map(|name| name.to_string()).collect(),
        };
        let about: BTreeMap<u16, texts::About> = [(1, about(&["RFC 1", "ISO 2"])), (2, about(&[]))].into();
        let mut whose = Whose::default();
        let shown = not_pinned(&rows(), &about, &whose, &[]);
        let lines: Vec<&str> = shown.lines().skip(2).collect();
        assert_eq!(lines, ["- Shapes, 2: ISO 2; RFC 1", "- Nothing yet: its spec is not written"]);
        assert_eq!(not_pinned(&rows(), &about, &whose, &["Words".to_string()]).lines().count(), 2);
        // One that is not pinned on purpose says why, apart from those that somebody still has to pin.
        whose.not_pinned.insert("ISO 2".to_string(), "sold".to_string());
        let shown = not_pinned(&rows(), &about, &whose, &[]);
        assert!(
            shown.contains("- Shapes, 1: RFC 1\n") && shown.ends_with("why:\n- ISO 2: sold\n"),
            "{shown}"
        );
        // One that somebody has bought is to be done, and nobody can fetch it.
        whose.not_pinned.clear();
        whose.held.insert("ISO 2".to_string(), "all of it".to_string());
        let shown = not_pinned(&rows(), &about, &whose, &[]);
        assert!(
            shown.contains("- Shapes, 1: RFC 1\n") && shown.ends_with("counts yet:\n- ISO 2: all of it\n"),
            "{shown}"
        );
    }

    /// spec 004 FR25: every file of an input is in one text, or in one line that says why it is in none.
    #[test]
    fn no_file_of_a_pinned_text_is_lost() {
        let place = std::env::temp_dir().join(format!("lean-web-coverage-files-{}", std::process::id()));
        for name in [
            "one/1/spec.md",
            "one/1/tools/a.py",
            "one/1/LICENSE",
            "one-b/1/doc/spec.md",
            "one-b/1/doc/old/a.md",
            "one-b/1/c.md",
        ] {
            let path = place.join("external").join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, "# x\n").unwrap();
        }
        let input = |name: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n\
                 files = {{ a = \"https://example.com/{name}\" }}\nhash = \"sha256:0\"\nlicense = \"MIT\"\n"
            )
            .replace("sha256:0", &format!("sha256:{}", "0".repeat(64)))
        };
        let sets = "[latest]\none = \"1\"\none-b = \"1\"\n";
        let versions = Versions::parse(&place, &(input("one") + &input("one-b")), sets).unwrap();
        for name in ["one", "one-b"] {
            let stamp = versions::stamp_path(&versions.directory(name, "1"));
            std::fs::write(stamp, format!("sha256:{}\n", "0".repeat(64))).unwrap();
        }
        let of = |whose: &str| -> Result<Vec<(String, usize)>> {
            let whose: Whose = toml::from_str(&format!("{whose}\n[left-out]\n[not-pinned]\n"))?;
            let there = whose_is_each(&rows(), &BTreeMap::new(), &versions, versions.set("latest")?, &whose)?;
            let (tree, about) = (Tree::default(), BTreeMap::new());
            no_text(&Known {
                keeps: None,
                tree,
                rows: rows(),
                versions: versions.clone(),
                about,
                whose,
                there,
                gone: vec![],
            })
        };
        let lines = |lines: &[(&str, usize)]| {
            lines.iter().map(|(name, files)| (name.to_string(), *files)).collect::<Vec<_>>()
        };
        // Nothing is said of parts: all of both is text.
        let whole = "[texts]\n\"Shapes\" = [\"one\", \"one-b\"]\n[no-text]\n";
        assert_eq!(of(whole).unwrap(), []);
        // The rest of `one` is text; of `one-b` only what is named. A line about both is about what nothing says more of.
        let parts = "[texts]\n\"Shapes\" = [\"one\", \"one-b/doc\"]\n[no-text]\n";
        let error = of(parts).unwrap_err().to_string();
        assert!(error.contains("1 files of `one-b` are in no text, and no line says why: c.md"), "{error}");
        let said =
            of(&format!("{parts}one-b = \"a list\"\n\"one*/tools\" = \"x\"\n\"one*/doc/old\" = \"old\"\n"));
        assert_eq!(said.unwrap(), lines(&[("one*/doc/old", 1), ("one*/tools", 1), ("one-b", 1)]));
        let said = of(&format!("{parts}one-b = \"a list\"\n\"one*/doc\" = \"x\"\n"));
        assert!(said.unwrap_err().to_string().contains("`one*/doc` has no file"));
        // Two that say as much, and one that is about nothing.
        let two = "[texts]\n\"Shapes\" = [\"one\", \"one-b/doc\", \"one-b/both\"]\n[parts]\n\"one-b/both\" = [\"doc\"]\n[no-text]\n";
        let error = of(&format!("{two}one-b = \"x\"\n")).unwrap_err().to_string();
        assert!(error.contains("2 files of `one-b` are in `one-b/doc` and in `one-b/both`"), "{error}");
        let error =
            of(&format!("{parts}one-b = \"a list\"\n\"one-b/gone\" = \"x\"\n")).unwrap_err().to_string();
        assert!(error.ends_with("`one-b/gone` has no file"), "{error}");
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR25: a reader says which files of a text it has read, and the others count by their sections: nothing of a text can be left out
    /// by who reads it.
    #[test]
    fn readers_say_what_they_have_read() {
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let own: Vec<&Text> = texts.iter().collect();
        let unit = r#"{"text":"one","unit":"3.1","kind":"algorithm","waits":[]}"#;
        let read = r#"{"text":"one","read":{"a.html":1,"b.html":0}}"#;
        let none = BTreeMap::new();
        let (units, files, wrong) = said("pages", &own, &none, &format!("{unit}\n{read}\n")).unwrap();
        assert_eq!((units.len(), files["one"]["a.html"], wrong.len()), (1, 1, 0));
        // What is wrong with the rules of a text, and not with its reader, is told and counted all the same.
        let wrong = r#"{"text":"one","wrong":["3.1, rule 1 is new"]}"#;
        let (units, _, wrong) = said("pages", &own, &none, &format!("{unit}\n{read}\n{wrong}")).unwrap();
        assert_eq!(
            (units.len(), &wrong[0].path[..], &wrong[0].message[..]),
            (1, "one", "3.1, rule 1 is new")
        );
        // A file of rules is held to its text by who reads it, and who says nothing of it has not done so.
        let rules = "subprojects/crypto/spec-data/one/7/rules.txt";
        let tree = Tree::of(&[(rules, "# x\n"), ("spec-data/two/7/LICENSE.md", "x")]);
        let with_rules = files_of_rules(&tree);
        let held = |line: &str| {
            let lines = format!("{unit}\n{read}\n{line}");
            said("pages", &own, &with_rules, &lines).unwrap().2
        };
        let not_held = held("");
        assert_eq!((not_held.len(), &not_held[0].path[..]), (1, rules));
        assert_eq!(not_held[0].message, "pages does not hold it to its text, as `units::run` does");
        assert_eq!(held(r#"{"text":"one","wrong":[]}"#).len(), 0);
        // Of `two` it says nothing: it could not read it.
        assert!(!files.contains_key("two"));
        for (lines, why) in [
            (unit.to_string(), "pages does not say which files of one it has read"),
            (read.to_string(), "pages has read one, and finds nothing in it"),
            (format!("{unit}\n{read}\n{read}"), "pages says twice what it has read of one"),
            (
                format!("{unit}\n{read}\n{}", read.replace("one", "three")),
                "pages counts `three`, which it was not given",
            ),
            (format!("{unit}\n{}", read.replace("read", "files")), "pages prints"),
            (
                format!("{unit}\n{}", read.replace(":1", ":2")),
                "pages counts 1 units of one, and 2 in its files",
            ),
            (
                format!("{unit}\n{read}\n{}", r#"{"text":"one","unit":"4"}"#),
                "does not say what kind of unit `4` of one is",
            ),
        ] {
            let error = said("pages", &own, &none, &lines).unwrap_err().to_string();
            assert!(error.contains(why), "{error}");
        }
        let place = std::env::temp_dir().join(format!("lean-web-coverage-read-{}", std::process::id()));
        std::fs::create_dir_all(place.join("img")).unwrap();
        for name in ["a.html", "b.html", "img/a.png", "LICENSE", "README.md"] {
            std::fs::write(place.join(name), "x").unwrap();
        }
        let one = Text { directory: place.clone(), ..text("one", "Shapes") };
        let left_by = |read: Option<&[(&str, usize)]>, is_copy: bool| {
            let read =
                read.map(|files| files.iter().map(|(name, units)| (name.to_string(), *units)).collect());
            left_of("pages", &one, read.as_ref(), is_copy)
        };
        let left = |read: Option<&[(&str, usize)]>| left_by(read, false);
        assert_eq!(left(Some(&[("a.html", 3)])).unwrap(), ["b.html"]);
        assert_eq!(left(Some(&[("b.html", 1), ("a.html", 3)])).unwrap(), [""; 0]);
        assert_eq!(left(None).unwrap(), ["a.html", "b.html"]);
        // A copy that changes nothing in a file has nothing of its own there. One that is not said to be read is still left.
        assert_eq!(left_by(Some(&[("a.html", 1), ("b.html", 0)]), true).unwrap(), [""; 0]);
        assert_eq!(left_by(Some(&[("a.html", 1)]), true).unwrap(), ["b.html"]);
        // A text can be in what a repository has for its first page, when a line says so.
        let named = Part { path: "README.md".to_string(), is_of_several: false };
        let in_readme = Text { parts: vec![named], ..one.clone() };
        assert_eq!(in_readme.files().unwrap(), ["README.md"]);
        // The license is no text, so that nothing has to be in it.
        assert_eq!(left(Some(&[("a.html", 3), ("LICENSE", 0)])).unwrap(), ["b.html"]);
        for (wrong, why) in [
            (&[("c.html", 1)][..], "`c.html` of one, which is not there"),
            (&[("LICENSE", 1)], "finds 1 units in `LICENSE` of one, which is no file of that text"),
            (&[("README.md", 1)], "finds 1 units in `README.md` of one, which is no file of that text"),
            (
                &[("a.html", 1), ("b.html", 0)],
                "no line of `[no-text]` in xtask/coverage.toml says why: b.html",
            ),
        ] {
            let error = left(Some(wrong)).unwrap_err().to_string();
            assert!(error.contains(why), "{error}");
        }
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 003 FR14, spec 004 FR25: the file of the rules of a text is in the part of the project that has the spec of its subsystem, or where it
    /// is already; and a unit that is another one than in the file is told.
    #[test]
    fn rules_are_beside_their_spec() {
        let pins = |name: &str| {
            let hash = "0".repeat(64);
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.7]\n\
                 files = {{ a = \"https://example.com/a\" }}\nhash = \"sha256:{hash}\"\nlicense = \"MIT\"\n"
            )
        };
        let versions = Versions::parse(
            Path::new("/nowhere"),
            &(pins("one") + &pins("two") + &pins("three")),
            "[latest]\none = \"7\"\ntwo = \"7\"\nthree = \"7\"\n",
        );
        let spec = "# Spec 1: X\n\n**Status**: DRAFT\n";
        let known = Known {
            keeps: None,
            tree: Tree::of(&[
                ("subprojects/crypto/specs/001-shapes/spec.md", spec),
                ("specs/002-words/spec.md", spec),
                (
                    "subprojects/net/spec-data/three/7/rules.txt",
                    "# x\n1\tall\t5\t0a\n1\t1\t5\t0b\n2\tall\t3\t0c\n4\tall\t3\t0f\n",
                ),
            ]),
            rows: rows(),
            versions: versions.unwrap(),
            about: BTreeMap::new(),
            whose: Whose::default(),
            there: vec![text("one", "Shapes"), text("two", "Words"), text("three", "Shapes")],
            gone: vec![],
        };
        let place = |name: &str| known.place_of(name, "rules.txt").unwrap();
        assert_eq!(place("one"), "subprojects/crypto/spec-data/one/7/rules.txt");
        assert_eq!(place("two"), "spec-data/two/7/rules.txt");
        assert_eq!(place("three"), "subprojects/net/spec-data/three/7/rules.txt");
        let now = "# y\n1\tall\t6\t0d\n1\t1\t5\t0b\n2\tall\t3\t0c\n3\tall\t9\t0e\n";
        let expected = [
            "subprojects/net/spec-data/three/7/rules.txt: 3 units with 1 rules",
            "1 is another one now: `cargo xtask coverage --show three:1` has who names it",
            "4 is gone",
        ];
        assert_eq!(known.what_rules_change("three", &place("three"), now), expected);
        // Some readers have other commands, and what they say of these explains nothing.
        let reader = |package: &str, directory: &str| Reader {
            package: package.into(),
            directory: directory.into(),
            counts: Counts::default(),
        };
        // What `--show` asks for: each text with its units, in one call.
        let words = |words: &[&str]| words.iter().map(ToString::to_string).collect::<Vec<_>>();
        let asked = |first: &str, more: &[&str]| -> Result<Vec<String>> {
            let more = words(more);
            let found = known.texts_asked(first, &more)?;
            Ok(found.into_iter().map(|(text, units)| format!("{text} {}", units.join(" "))).collect())
        };
        assert_eq!(asked("one:5.1", &["5.2", "two:3", "one:4", "7"]).unwrap(), ["one 5.1 5.2 4 7", "two 3"]);
        assert_eq!(asked("one", &["two", "three"]).unwrap(), ["one ", "two ", "three "]);
        // A name of a unit can have such a sign.
        assert_eq!(asked("one", &["filters:dom-2"]).unwrap(), ["one filters:dom-2"]);
        assert!(asked("four:5", &[]).unwrap_err().to_string().contains("no text `four`"));
        let with = Known {
            tree: Tree::of(&[
                ("crates/a/src/texts.rs", "units::run(arguments, read)"),
                ("crates/b/src/main.rs", "tree.beside.answer(readings, &all, asked)"),
                (
                    "crates/c/src/main.rs",
                    "rfc_text::units::of_reading(&text, &rfc, &errata, &tree, &readings, left)",
                ),
                ("crates/notation/src/main.rs", "fn main() {}"),
            ]),
            ..known
        };
        assert!(with.has_the_command(&reader("a", "crates/a/"), "marks", "one").is_ok());
        assert!(with.has_the_command(&reader("c", "crates/c/"), "marks", "one").is_ok());
        let of_b = |command: &str| with.has_the_command(&reader("b", "crates/b/"), command, "one").is_ok();
        assert_eq!([of_b("show"), of_b("sign"), of_b("marks")], [true, true, false]);
        let why = with.has_the_command(&reader("notation", "crates/notation/"), "sign", "fetch").unwrap_err();
        assert!(why.to_string().contains("`notation web units fetch"), "{why}");
        let known = with;
        // A text that nobody can fetch is asked of the person, not of `fetch` alone.
        let by_hand = pins("four")
            .replace("[four.versions.7]", "[four.versions.7]\nby-hand = \"https://example.com/shop\"")
            .replace("a = \"https://example.com/a\"", &format!("a = \"sha256:{}\"", "0".repeat(64)));
        let versions = Versions::parse(Path::new("/nowhere"), &by_hand, "[latest]\nfour = \"7\"\n").unwrap();
        let known = Known { versions, there: vec![], gone: vec![text("four", "Shapes")], ..known };
        let nowhere = Repo { root: "/nowhere".into() };
        let why = known.ask_of(&nowhere, "rules", "four", &[]).unwrap_err().to_string();
        let how = "four is not here: get your own copy from https://example.com/shop, and run `cargo xtask fetch four --from <file>`";
        assert_eq!(why, how);
    }

    /// spec 004 FR25: of a text that is another one with changes in it, the changes count: what is new or has other words, and what it takes out.
    #[test]
    fn copies_count_by_what_they_change() {
        let place = std::env::temp_dir().join(format!("lean-web-coverage-copies-{}", std::process::id()));
        let write = |name: &str, text: &str| {
            let path = place.join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, text).unwrap();
        };
        let page = "Preface.\n\n.. _a:\n\nMemories\n========\n\nA memory is\na vector.\n\nTables\n------\n\nA table.\n\nGlobals\n-------\n\nA global.\n";
        write("old/doc/a.rst", page);
        write("older/doc/a.rst", &page.replace("A table.", "A table, as it was."));
        // Only the lines are other ones; the words are the same. `Tables` is as in the older one.
        write(
            "new/doc/a.rst",
            &(page
                .replace("is\na vector", "is a\nvector")
                .replace("A table.", "A table, as it was.")
                .replace("Globals\n-------\n\nA global.\n", "")
                + "\nThreads\n-------\n\nA thread.\n"),
        );
        // The words of `Tables`, but in another file: a text can say the same in two places.
        write("new/doc/b.rst", "Tables\n------\n\nA table.\n");
        write("new/c.rst", "Not here\n========\n");
        let of = |directory: &str| Text {
            name: "new/doc".into(),
            input: "new".into(),
            parts: vec![part("doc")],
            directory: place.join(directory),
            ..text("new", "Shapes")
        };
        let names = |copied: &[&str]| -> Result<Vec<String>> {
            let (text, copied) = (of("new"), copied.iter().map(|name| place.join(name)).collect::<Vec<_>>());
            Ok(sections(&text, &text.files()?, &copied)?.into_iter().map(|unit| unit.unit).collect())
        };
        assert_eq!(names(&[]).unwrap().len(), 4);
        assert_eq!(
            names(&["old"]).unwrap(),
            [
                "doc/a.rst: Tables",
                "doc/a.rst: Threads",
                "doc/b.rst: Tables",
                "doc/a.rst: Globals, which it takes out"
            ]
        );
        assert_eq!(
            names(&["old", "older"]).unwrap(),
            ["doc/a.rst: Threads", "doc/b.rst: Tables", "doc/a.rst: Globals, which it takes out"]
        );
        // What stands before the first heading is not lost.
        write("older/doc/a.rst", &page.replace("Preface.", "Another preface."));
        write("new/doc/a.rst", &page.replace("Preface.", "A preface."));
        let expected = ["doc/a.rst: Memories", "doc/b.rst: Tables"];
        assert_eq!(names(&["old", "older"]).unwrap(), expected);
        // One of the others has `Globals` no more either: it is the text that has changed.
        write("new/doc/a.rst", &page.replace("Globals\n-------\n\nA global.\n", ""));
        write("older/doc/a.rst", &page.replace("Globals", "Others"));
        assert_eq!(names(&["old", "older"]).unwrap(), ["doc/b.rst: Tables"]);
        std::fs::remove_dir_all(place.join("older/doc")).unwrap();
        assert!(names(&["old", "older"]).unwrap_err().to_string().contains("which has none of its files"));
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 004 FR25: the sections of WebAssembly's documents and the definitions of its source are found, with all of their words.
    #[test]
    fn documents_and_sources_are_cut_into_sections() {
        let of = |path: &str, text: &str| -> Vec<(String, String)> {
            cut(path, text).1.into_iter().map(|(heading, words)| (heading, words.join(" "))).collect()
        };
        let own = |all: &[(&str, &str)]| -> Vec<(String, String)> {
            all.iter().map(|(heading, words)| (heading.to_string(), words.to_string())).collect()
        };
        let page = ".. index:: a\n.. _a:\n\nMemories\n--------\n\nText.\n\n:math:`\\K{a}~x`\n...............\n\n* one\n\n+----+\n| no |\n+----+\n\n   indented\n   --------\n";
        assert_eq!(
            of("a.rst", page),
            own(&[
                ("Memories", ".. index:: a .. _a: Memories -------- Text."),
                (
                    ":math:`\\K{a}~x`",
                    ":math:`\\K{a}~x` ............... * one +----+ | no | +----+ indented --------"
                ),
            ])
        );
        let source = ";; notes\nsyntax N = nat\ndef $min(nat, nat) : nat\ndef $min(i, j) = i\n  -- if i <= j\nrule Step/block:\n  a\nrelation Ok: b\n";
        assert_eq!(
            of("1.spectec", source),
            own(&[
                ("syntax N", ";; notes syntax N = nat"),
                ("def $min", "def $min(nat, nat) : nat def $min(i, j) = i -- if i <= j"),
                ("rule Step/block", "rule Step/block: a"),
                ("relation Ok", "relation Ok: b"),
            ])
        );
        // Code belongs to its section, and has no headings.
        let source = "# One\n\n```\n# no\n```\n## Two\n<h3>Three</h3> more\n";
        assert_eq!(
            of("a.md", source),
            own(&[("One", "# One ``` # no ```"), ("Two", "## Two"), ("Three", "<h3>Three</h3> more")])
        );
        assert_eq!(of("a.dat", "a  b\n"), own(&[("", "a b")]));
    }

    /// spec 006 FR15: what shows the words of a text's units is the reader's own program, or that of another crate whose name stands in front; for a second reader
    /// it is the one that shows the Lean as well, where there is one.
    #[test]
    fn units_are_shown_by_a_program() {
        let reader = |package: &str, entries: &str| Reader {
            directory: String::new(),
            package: package.to_string(),
            counts: toml::from_str(entries).unwrap(),
        };
        let all = [
            reader("rfcs", "words = { \"*\" = [\"show\", \"<text>\"] }"),
            reader(
                "tables",
                "words = { a = [\"rfcs\", \"show\"], b = [\"units\"] }\nbeside = { b = [\"units\", \"--lean\"] }",
            ),
            reader("silent", ""),
        ];
        let of = |package: usize, text: &str, is_beside: bool| {
            let shown = shows(&all, &all[package], text, is_beside);
            shown.map(|(program, words)| format!("{program}: {}", words.join(" ")))
        };
        assert_eq!(of(0, "x", false).unwrap(), "rfcs: show <text>");
        assert_eq!([of(1, "a", false), of(1, "a", true)].map(Option::unwrap), ["rfcs: show", "rfcs: show"]);
        assert_eq!(
            [of(1, "b", false), of(1, "b", true)].map(Option::unwrap),
            ["tables: units", "tables: units --lean"]
        );
        assert_eq!([of(1, "c", false), of(2, "a", true)], [None, None]);
        // Every line of this project says once where the names of the units go.
        for own in readers_in(&Tree::load(&Repo::find().unwrap()).unwrap()).unwrap() {
            for (text, words) in own.counts.words.iter().chain(&own.counts.beside) {
                let places = words.iter().filter(|word| *word == "<units>").count();
                assert_eq!(places, 1, "{} for {text}: {words:?}", own.package);
            }
        }
    }

    /// spec 004 FR25: each text goes to the crate that names it, or to the one that reads all of its kind. No text has two.
    #[test]
    fn each_text_has_one_reader() {
        let reader = |package: &str, inputs: &[&str], every: &[&str]| Reader {
            directory: String::new(),
            package: package.to_string(),
            counts: Counts {
                inputs: inputs.iter().map(|name| name.to_string()).collect(),
                every: every.iter().map(|name| name.to_string()).collect(),
                reads: Vec::new(),
                ..Counts::default()
            },
        };
        let all = [reader("pages", &["odd"], &["*.html"]), reader("rfcs", &["memo"], &["rfc*.txt"])];
        let texts = ["page", "odd", "memo", "rfc", "book"].map(|name| text(name, "Shapes"));
        let files = |text: &Text| {
            let names: &[&str] = match text.name.as_str() {
                "page" => &["spec.html", "LICENSE"],
                "memo" => &["a.html"],
                "rfc" => &["rfc9110.txt"],
                _ => &["a.pdf"],
            };
            Ok(names.iter().map(|name| name.to_string()).collect())
        };
        let (of_each, unread) = readers(&all, &texts, files).unwrap();
        let names = |texts: &[&Text]| texts.iter().map(|text| text.name.clone()).collect::<Vec<_>>();
        assert_eq!(names(&of_each[0].1), ["page", "odd"]);
        assert_eq!(names(&of_each[1].1), ["memo", "rfc"]);
        assert_eq!(names(&unread), ["book"]);
        let two = [
            reader("pages", &[], &["*.html"]),
            reader("others", &["page"], &[]),
            reader("more", &["page"], &[]),
        ];
        let error = readers(&two, &texts, files).unwrap_err().to_string();
        assert_eq!(error, "page is read by others and more: one of them has to");
        // A part of an input is for its own reader.
        let of_page = [Text {
            name: "page/doc".into(),
            input: "page".into(),
            parts: vec![part("doc")],
            ..text("page", "Shapes")
        }];
        assert_eq!(names(&readers(&all, &of_page, files).unwrap().1), ["page/doc"]);
        for (pattern, name, expected) in [
            ("*.html", "spec.html", true),
            ("*.html", ".html", true),
            ("rfc*.txt", "rfc9110.txt", true),
            ("rfc*.txt", "rfc9110.txt.html", false),
            ("draft-*-*.txt", "draft-a.txt", false),
            ("draft-*-*.txt", "draft-a-02.txt", true),
            ("a*a", "a", false),
            ("spec.html", "spec.html", true),
            ("spec.html", "aspec.html", false),
        ] {
            assert_eq!(matches(pattern, name), expected, "{pattern} {name}");
        }
    }

    /// spec 004 FR25: which crate reads what is what the crates of a checkout say. The base is counted by those of the change, and one of them
    /// can be new and take a text over.
    #[test]
    fn readers_are_those_of_a_checkout() {
        let scratch = Scratch::new("coverage-readers");
        for name in ["pages", "other", "new"] {
            std::fs::create_dir_all(scratch.0.path(format!("crates/{name}"))).unwrap();
        }
        let package =
            |name: &str, more: &str| format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\n{more}");
        let pages = package("pages", "[package.metadata.coverage]\nevery = [\"*.html\"]\n");
        let other = package("other", "");
        let texts = [text("page", "Shapes")];
        let who = || -> Vec<String> {
            let all = readers_in(&Tree::load(&scratch.0).unwrap()).unwrap();
            let (of_each, unread) = readers(&all, &texts, |_| Ok(vec!["spec.html".to_string()])).unwrap();
            assert!(unread.is_empty());
            let has_text = of_each.into_iter().filter(|(_, texts)| !texts.is_empty());
            has_text.map(|(reader, _)| reader.package.clone()).collect()
        };
        let files =
            [("crates/pages/Cargo.toml", Some(&pages[..])), ("crates/other/Cargo.toml", Some(&other[..]))];
        scratch.commit(&files, "x");
        assert_eq!(who(), ["pages"]);
        let new = package("new", "[package.metadata.coverage]\ninputs = [\"page\"]\n");
        scratch.commit(&[("crates/new/Cargo.toml", Some(&new[..]))], "y");
        assert_eq!(who(), ["new"]);
    }

    /// spec 004 FR25: a text that no crate reads has a unit for each of its headings, in whatever form it is written, and a file without
    /// any is one. What is beside a text is none.
    #[test]
    fn a_text_without_a_reader_counts_by_its_sections() {
        let shown = |path: &str, text: &str| -> Vec<String> {
            cut(path, text).1.into_iter().map(|(heading, _)| heading).collect()
        };
        let page = "<style>/* <h1>no</h1> */</style><!-- <h2>no</h2> -->\n<h1 title=\"a > b\">The <a href=x>text</a></h1><hr>\n\
                    <H2>1\n Words</H2>\n<h3 id=a>Not closed\n<p>more</p><script>\"<h2>no</h2>\"</script><header>x</header><h2></h2>";
        assert_eq!(shown("spec.html", page), ["The text", "1 Words", "Not closed", "h2"]);
        let source = "---\ntitle: no\nother: no\n---\n# One\n\nText\n====\n\n```\n# no\n```\n## Two ## {#two}\n<h3 id=c>\nThree</h3>\n\n\
                      | a | b |\n|---|---|\nsome words\n---\n\nFour\n---\n#no\n####### no\n";
        assert_eq!(shown("a.md", source), ["One", "Text", "Two", "Three", "Four"]);
        let plain = "1. INTRODUCTION\n\nTable\n1. Introduction ... 1\n2. Words ..... 3\n\n   1. Blocks.\n\n   text\n1. an item\n\n\
                     2.1 Words\n\n   10.2.3. More words\n\n   3. The rest is a sentence that\n   goes on.\n";
        assert_eq!(shown("a.txt", plain), ["1 INTRODUCTION", "1 Blocks.", "2.1 Words", "10.2.3 More words"]);
        assert_eq!(cut("a.pdf", "x"), ("PDFs", vec![(String::new(), vec!["x".to_string()])]));
        for (path, expected) in [
            ("README.md", true),
            ("doc/readme.md", false),
            ("LICENSE", true),
            ("LICENSE-MIT.txt", true),
            ("a/style.css", true),
            ("a/b.png", true),
            (".gitignore", true),
            (".github/workflows/build.yml", true),
            ("src/BUILD.bazel", true),
            ("CONTRIBUTING.md", true),
            ("api/fs.md", false),
            // These say something of the subject.
            ("doc/security-model.md", false),
            ("src/ownership.md", false),
            ("licensed.txt", false),
            ("spec/copyingObjects.html", false),
        ] {
            assert_eq!(is_beside(path), expected, "{path}");
        }
        assert!(is_in("doc/api/fs.md", "doc/api") && is_in("a.md", "*.md") && is_in("a/b", "a/b"));
        assert!(!is_in("doc/apis/fs.md", "doc/api") && !is_in("a.html", "*.md"));

        let place = std::env::temp_dir().join(format!("lean-web-coverage-{}", std::process::id()));
        std::fs::create_dir_all(place.join("doc")).unwrap();
        for (name, text) in [
            ("doc/a.md", "# One\n## Same\n## Same\n"),
            ("doc/b.dat", "x"),
            ("LICENSE", "x"),
            ("c.md", "# No\n"),
        ] {
            std::fs::write(place.join(name), text).unwrap();
        }
        let own = Text { parts: vec![part("doc")], directory: place.clone(), ..text("own", "Shapes") };
        let sections = |text: &Text| sections(text, &text.files().unwrap(), &[]);
        let units = sections(&own).unwrap();
        let names: Vec<&str> = units.iter().map(|unit| unit.unit.as_str()).collect();
        assert_eq!(names, ["doc/a.md: One", "doc/a.md: Same", "doc/a.md: Same (2)", "doc/b.dat"]);
        assert!(units.iter().all(|unit| unit.kind.is_none() && !unit.is_transcribed()));
        assert!(sections(&Text { parts: vec![part("nowhere")], ..own.clone() }).is_err());
        // What of an input is a text of its own is not in the rest of it.
        let rest = Text { parts: vec![part("")], others: vec![part("doc")], ..own };
        let names: Vec<String> = sections(&rest).unwrap().into_iter().map(|unit| unit.unit).collect();
        assert_eq!(names, ["c.md: No"]);
        std::fs::remove_dir_all(&place).unwrap();
    }
}
