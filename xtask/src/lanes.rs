//! What each lane writes, and what comes next there (spec 006 FR14, FR16). `xtask/lanes.toml` has the texts of each lane in the order in which it writes
//! them. A lane writes the first one that has a unit which nobody has written, and what is written of a subsystem is measured when all of its texts are; the texts of
//! the next subsystem come after that (`Lane::at`). `cargo xtask next <lane>` prints the units that come next there, or what is lacking.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::grouped;
use serde::Deserialize;

use crate::callers::Unused;
use crate::cli::{Args, Verdict};
use crate::coverage::{
    self, CALLER, DEFINITION, Explains, Listed, Listing, State, THEOREM, Texts, UNSEEN, what_does_nothing,
};
use crate::measures::{All, Gate, Lack, Measured, Measures, Progress};
use crate::progress;
use crate::repo::Repo;
use crate::tree::Tree;

/// What a relation waits for whose theorem is still to be proved: `a theorem: spec 016 FR16`.
const TO_BE_PROVED: &str = "a theorem: ";

/// Where the order is.
pub const FILE: &str = "xtask/lanes.toml";

/// How many units `next` prints when nobody says how many.
const SHOWN: usize = 40;

/// The lanes, by their names.
#[derive(Debug, PartialEq, Eq, Deserialize)]
#[serde(transparent)]
pub struct Lanes(BTreeMap<String, Lane>);

#[derive(Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lane {
    /// What it writes, one after the other.
    #[serde(default)]
    pub steps: Vec<Step>,
    /// Why it writes none: it builds what the others work with.
    pub free: Option<String>,
}

/// A text, or several that are written together.
#[derive(Debug, PartialEq, Eq, Deserialize)]
#[serde(untagged)]
pub enum Step {
    One(Name),
    Several(Vec<Name>),
}

/// Units by their texts: `av1-spec`, `Codecs: *`, or `Canvas, SVG and frames: html` for what is that subsystem's of a text.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(from = "String")]
pub struct Name {
    subsystem: Option<String>,
    /// The name of a text, where `*` is any part of it.
    text: String,
    /// What other lanes name by itself is theirs, and no part of a `*` here.
    but: Vec<Name>,
}

impl From<String> for Name {
    fn from(name: String) -> Name {
        let (subsystem, text) = match name.split_once(": ") {
            Some((subsystem, text)) => (Some(subsystem.into()), text.into()),
            None => (None, name),
        };
        Name { subsystem, text, but: Vec::new() }
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.subsystem.iter().try_for_each(|subsystem| write!(f, "{subsystem}: "))?;
        write!(f, "{}", self.text)
    }
}

/// The units in the order that they have, cut where another text or another subsystem begins. Which lane's they are is asked for hundreds of thousands of them, again and again, and is the same for all of one text and subsystem.
pub fn of_one_name(all: &[Listed]) -> impl Iterator<Item = &[Listed]> {
    all.chunk_by(|one, next| one.subsystem == next.subsystem && one.text == next.text)
}

impl Name {
    /// Whether it is for a text with units of this subsystem.
    pub fn is_for(&self, text: &str, subsystem: &str) -> bool {
        coverage::matches(&self.text, text)
            && self.subsystem.as_ref().is_none_or(|own| own == subsystem)
            && !self.but.iter().any(|other| other.is_for(text, subsystem))
    }

    /// Whether it is for a text, whatever its units are of.
    pub fn is_for_text(&self, text: &str) -> bool {
        coverage::matches(&self.text, text) && !self.but.iter().any(|other| other.is_for_text(text))
    }

    /// Whether it names one text and not all whose names have a form.
    pub fn is_one(&self) -> bool {
        !self.text.contains('*')
    }
}

impl Step {
    pub fn names(&self) -> &[Name] {
        match self {
            Step::One(name) => std::slice::from_ref(name),
            Step::Several(names) => names,
        }
    }

    fn names_mut(&mut self) -> &mut [Name] {
        match self {
            Step::One(name) => std::slice::from_mut(name),
            Step::Several(names) => names,
        }
    }

    pub fn is_for(&self, text: &str, subsystem: &str) -> bool {
        self.names().iter().any(|name| name.is_for(text, subsystem))
    }

    /// The units that are this step's, in the order of its names, and of each text in the order that its reader has them.
    pub fn units<'a>(&self, all: &'a [Listed]) -> Vec<&'a Listed> {
        let place =
            |text: &str, subsystem: &str| self.names().iter().position(|name| name.is_for(text, subsystem));
        let mut found: Vec<(usize, &[Listed])> =
            of_one_name(all).filter_map(|own| Some((place(&own[0].text, &own[0].subsystem)?, own))).collect();
        found.sort_by_key(|(place, _)| *place);
        found.into_iter().flat_map(|(_, units)| units).collect()
    }
}

impl std::fmt::Display for Step {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let names: Vec<String> = self.names().iter().map(Name::to_string).collect();
        write!(f, "{}", names.join(", "))
    }
}

impl Lanes {
    pub fn read(text: &str) -> Result<Lanes> {
        let mut lanes: Lanes = toml::from_str(text).with_context(|| format!("reading {FILE}"))?;
        for (name, lane) in &lanes.0 {
            let is_one = lane.steps.is_empty() != lane.free.is_none();
            ensure!(is_one, "{FILE}: {name} has either `steps` or `free`, with why it writes no text");
            let empty = lane.steps.iter().any(|step| step.names().is_empty());
            ensure!(!empty, "{FILE}: a step of {name} has no text");
        }
        lanes.leave_to_others();
        Ok(lanes)
    }

    /// A text that a lane names by itself is that lane's, and no part of what another one has by a `*`: when parser has `Web platform: html`, check's
    /// `Web platform: *` is without it. A text that two lanes name is of both.
    fn leave_to_others(&mut self) {
        let mut named: Vec<(String, Name)> = Vec::new();
        for (lane, Lane { steps, .. }) in &self.0 {
            let own = steps.iter().flat_map(Step::names).filter(|name| name.is_one());
            named.extend(own.map(|name| (lane.clone(), name.clone())));
        }
        for (lane, Lane { steps, .. }) in &mut self.0 {
            for name in steps.iter_mut().flat_map(Step::names_mut).filter(|name| !name.is_one()) {
                name.but =
                    named.iter().filter(|(other, _)| other != lane).map(|(_, one)| one.clone()).collect();
            }
        }
    }

    pub fn of(repo: &Repo) -> Result<Lanes> {
        let text = std::fs::read_to_string(repo.path(FILE)).with_context(|| format!("reading {FILE}"))?;
        Lanes::read(&text)
    }

    /// The lanes that another order has and this one does not.
    pub fn add_new(&mut self, other: Lanes) {
        for (name, lane) in other.0 {
            self.0.entry(name).or_insert(lane);
        }
        self.leave_to_others();
    }

    /// All that there are.
    pub fn names(&self) -> BTreeSet<String> {
        self.0.keys().cloned().collect()
    }

    /// The lanes that have texts to write.
    pub fn writing(&self) -> impl Iterator<Item = (&String, &Lane)> {
        self.0.iter().filter(|(_, lane)| lane.free.is_none())
    }

    /// Whether a lane has texts to write.
    pub fn is_writing(&self, name: &str) -> bool {
        self.0.get(name).is_some_and(|lane| lane.free.is_none())
    }

    /// The lanes that write what is a subsystem's of a text.
    pub fn of_text(&self, text: &str, subsystem: &str) -> Vec<&str> {
        let is_its =
            |(_, lane): &(&String, &Lane)| lane.steps.iter().any(|step| step.is_for(text, subsystem));
        self.writing().filter(is_its).map(|(name, _)| name.as_str()).collect()
    }

    pub fn lane(&self, name: &str) -> Result<&Lane> {
        let all = || self.0.keys().map(String::as_str).collect::<Vec<_>>().join(", ");
        self.0.get(name).with_context(|| format!("{FILE} has no lane `{name}`: there are {}", all()))
    }

    /// What is wrong with the names, held against the texts that there are: one that fits none, and one that a lane has twice. It may name a text
    /// first and all of its subsystem later. And what joins two parts, so that somebody could begin the second one before the first is finished (spec 006 FR1, DEC-19).
    pub fn wrong(&self, texts: &Texts) -> Vec<String> {
        let mut found = Vec::new();
        for (lane, Lane { steps, .. }) in &self.0 {
            let mut seen = BTreeSet::new();
            for name in steps.iter().flat_map(Step::names) {
                if !texts.names().any(|(text, subsystem)| name.is_for(text, subsystem)) {
                    found.push(format!("{lane}: `{name}` is no text that `cargo xtask coverage` prints"));
                }
                if !seen.insert(name.to_string()) {
                    found.push(format!("{lane}: `{name}` is there twice"));
                }
            }
            found.extend(joins_parts(lane, steps, texts).into_iter().map(|what| format!("{lane}: {what}")));
        }
        found
    }
}

/// Texts of another subsystem that a lane writes together with its part, for neither can be measured without the other. Nothing else joins two parts, and only vjeux
/// adds to these (spec 006 DEC-19).
const TOGETHER: [(&str, &str, &str); 2] = [
    ("gpu", "webgpu", "one suite is about WGSL and WebGPU"),
    ("intl", "uts10", "ECMA-402 leaves to it how strings are sorted"),
];

/// Where an order lets a lane begin a part before the one in front of it is finished: a step with texts of two subsystems, a `*` for more than one, and a subsystem
/// that others stand between.
fn joins_parts(lane: &str, steps: &[Step], texts: &Texts) -> Vec<String> {
    let mut found = Vec::new();
    let mut parts: Vec<&str> = Vec::new();
    for step in steps {
        let of = |name: &Name| -> BTreeSet<&str> {
            let own = texts.names().filter(|(text, subsystem)| name.is_for(text, subsystem));
            own.map(|(_, subsystem)| subsystem).collect()
        };
        for name in step.names().iter().filter(|name| !name.is_one() && of(name).len() > 1) {
            found.push(format!("`{name}` has texts of more than one subsystem"));
        }
        // The subsystem that most of its names have; of several, the one of the first name.
        let mut all: Vec<&str> = step.names().iter().flat_map(of).collect();
        all.dedup();
        let has = |part: &str| step.names().iter().filter(|name| of(name).contains(part)).count();
        let Some(part) = all.iter().rev().max_by_key(|part| has(part)).copied() else { continue };
        let is_known = |name: &Name| TOGETHER.iter().any(|(own, text, _)| *own == lane && name.text == *text);
        for name in step.names().iter().filter(|name| !of(name).contains(part) && !is_known(name)) {
            found.push(format!(
                "`{name}` is written together with {part}, which has to be finished before anything else begins (spec 006 FR1, DEC-19)"
            ));
        }
        if parts.last() == Some(&part) {
            continue;
        }
        if parts.contains(&part) {
            found.push(format!(
                "`{step}` goes back to {part} after another subsystem, which comes when all of {part} is finished (spec 006 FR1, DEC-19)"
            ));
        }
        parts.push(part);
    }
    found
}

/// How many units there are of each state.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Numbers {
    done: usize,
    read_once: usize,
    /// Those that somebody says to ask for nothing, and that nobody else has read yet.
    nothing_yet: usize,
    left_out: usize,
    to_write: usize,
    /// Those of them that are paragraphs which nobody has looked at.
    unseen: usize,
    /// Those with a mark that nobody has held against the sentence (spec 006 DEC-26).
    marked: usize,
    /// Those that wait for a decision and hold no lane.
    undecided: usize,
    /// Those that are written and that nothing uses, and the relations that no theorem ties to what runs, but for those of which a list says what is to come.
    unused: usize,
    untied: usize,
}

impl Numbers {
    fn of(units: &[&Listed]) -> Numbers {
        let mut all = Numbers::default();
        for unit in units {
            match &unit.state {
                State::Done => all.done += 1,
                State::ReadOnce => all.read_once += 1,
                State::NothingYet => all.nothing_yet += 1,
                State::LeftOut(_) => all.left_out += 1,
                State::Undecided(_) => all.undecided += 1,
                State::Unused { .. } if unit.state.is_to_come() => all.undecided += 1,
                State::Unused { lacks, .. } if lacks.starts_with(THEOREM) => all.untied += 1,
                State::Unused { .. } => all.unused += 1,
                State::ToWrite(_) if unit.state.is_marked() => all.marked += 1,
                State::ToWrite(waits) => {
                    all.to_write += 1;
                    all.unseen += usize::from(waits.contains(UNSEEN));
                }
            }
        }
        all
    }

    /// Those to be written, and of these the ones that nobody has looked at; those with a mark that nobody has held against the sentence; those that nothing uses, and those that no theorem ties to what runs; those that are done, those that are written
    /// and wait for a second reader, those that ask for nothing and wait for one, and those that are left out.
    fn shown(&self) -> [String; 9] {
        let Numbers {
            done, read_once, nothing_yet, left_out, to_write, unseen, marked, unused, untied, ..
        } = *self;
        [to_write, unseen, marked, unused, untied, done, read_once, nothing_yet, left_out].map(grouped)
    }

    /// What a second reader has to read.
    fn unread(&self) -> usize {
        self.read_once + self.nothing_yet + self.marked
    }
}

/// What the texts of a step lack besides their units that a lane has to do, by the names of their entries, and what others do. A text with a unit that nobody has written
/// is not measured yet, nor is what is measured together with it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lacks {
    of: BTreeMap<String, Measured>,
    /// What other lanes do for these texts, by the entry, each with these lanes.
    others: BTreeSet<(String, Lack, String)>,
    /// How many units of each text are written and do nothing, and nobody has said when they will (spec 006 FR17): that is part of what finishes a text, and does not hold back the next one of
    /// the same subsystem.
    unused: BTreeMap<String, usize>,
    /// How many of each have a mark that nobody has held against the sentence (spec 006 DEC-26). That is part of what finishes a text, too, and holds back the next subsystem and not the next text of this one. Of a text that another lane measures they are that lane's.
    marked: BTreeMap<String, usize>,
    /// The entries that nobody measures yet, for a unit of their texts is not written. One that was written before and is not any more lacks nothing by that.
    begun: BTreeSet<String>,
}

/// What these units lack, as the names of things that come further.
const USED: &str = "what uses its units";
const HELD: &str = "its marks, held against their sentences";

/// Whether what comes further is of the text itself, and nothing that measures it.
pub fn is_of_the_text(name: &str) -> bool {
    [USED, HELD].contains(&name)
}

impl Lacks {
    /// Of all texts of a step, as this lane has them.
    pub fn of(lane: &str, step: &Step, all: &[Listed], measured: &All) -> Lacks {
        let mut is_written: BTreeMap<(&str, &str), bool> = BTreeMap::new();
        for unit in step.units(all) {
            *is_written.entry((&unit.text, &unit.subsystem)).or_insert(true) &= !unit.state.is_to_write();
        }
        let own: Vec<(&Measured, bool)> = is_written
            .into_iter()
            .filter_map(|((text, subsystem), is_written)| {
                Some((measured.get(text)?.get(subsystem)?, is_written))
            })
            .collect();
        let is_begun =
            |entry: &str| own.iter().any(|(other, is_written)| other.entry == entry && !is_written);
        let mut lacks = Lacks::default();
        for unit in step.units(all).iter().filter(|unit| unit.state.is_unused() && unit.state.is_to_do()) {
            *lacks.unused.entry(unit.text.clone()).or_default() += 1;
        }
        // Where several lanes write a text, its marks hold the one that measures it.
        let is_own = |unit: &Listed| {
            let measured = measured.get(&unit.text).and_then(|own| own.get(&unit.subsystem));
            measured.and_then(|measured| measured.by.as_ref()).is_none_or(|by| by == lane)
        };
        for unit in step.units(all).iter().filter(|unit| unit.state.is_marked() && is_own(unit)) {
            *lacks.marked.entry(unit.text.clone()).or_default() += 1;
        }
        for (measured, _) in &own {
            if is_begun(&measured.entry) {
                lacks.begun.insert(measured.entry.clone());
                continue;
            }
            let (mine, others) = measured.of_lane(lane);
            let entry = &measured.entry;
            lacks.others.extend(others.into_iter().map(|(lack, whose)| (entry.clone(), lack.clone(), whose)));
            let mine = mine.into_iter().cloned().collect();
            lacks.of.insert(entry.clone(), Measured { lacks: mine, ..(*measured).clone() });
        }
        lacks
    }

    /// What a lane measures of texts that others write (`by-lane` in `xtask/measures.toml`), as far as it is of these entries. It holds that lane nowhere, and what brings it further can land.
    pub fn for_others(name: &str, lane: &Lane, measured: &All, entries: &BTreeSet<&str>) -> Lacks {
        let mut lacks = Lacks::default();
        for (text, subsystems) in measured {
            for (subsystem, measured) in subsystems {
                let is_own = lane.steps.iter().any(|step| step.is_for(text, subsystem));
                if is_own || !entries.contains(measured.entry.as_str()) {
                    continue;
                }
                let is_own = |lack: &&Lack| {
                    let whose = measured.whose.get(lack.name().unwrap_or_default());
                    whose.is_some_and(|whose| whose.contains(name))
                };
                let own: Vec<Lack> = measured.lacks.iter().filter(is_own).cloned().collect();
                if !own.is_empty() {
                    let entry = measured.entry.clone();
                    lacks.of.insert(entry.clone(), Measured { entry, lacks: own, ..Measured::default() });
                }
            }
        }
        lacks
    }

    /// The mutations of what else a lane has written, without these steps, as far as they are of these entries. They hold it nowhere (spec 006 FR16), and what brings them further can land wherever it is.
    pub fn of_mutations(
        name: &str,
        lane: &Lane,
        but: &[&Step],
        all: &Listing,
        entries: &BTreeSet<&str>,
    ) -> Lacks {
        let mut lacks = Lacks::default();
        for step in lane.steps.iter().filter(|step| !but.contains(step)) {
            let own = Lacks::of(name, step, &all.units, &all.measured);
            lacks.begun.extend(own.begun);
            let is_it = |(entry, own): &(String, Measured)| {
                own.mutations.is_some() && entries.contains(entry.as_str())
            };
            lacks.of.extend(own.of.into_iter().filter(is_it).map(|(entry, own)| {
                let only = Measured { entry: own.entry, mutations: own.mutations, ..Measured::default() };
                (entry, only)
            }));
        }
        lacks
    }

    /// Whether the lane has to do something for one of them before its next text.
    pub fn is_open(&self) -> bool {
        !self.unused.is_empty()
            || !self.marked.is_empty()
            || self.of.values().any(|measured| !measured.lacks.is_empty())
    }

    /// Everything that the lane has to do, by the entry and what it is about, with how far that is.
    pub fn by_name(&self) -> BTreeMap<(&str, &str), Vec<Progress>> {
        let of_measures = self.of.iter().flat_map(|(text, own)| {
            own.by_name().into_iter().map(move |(name, how)| ((text.as_str(), name), how))
        });
        let less = |units: usize| vec![(0, -i64::try_from(units).unwrap_or(i64::MAX), 0)];
        of_measures
            .chain(self.unused.iter().map(|(text, units)| ((text.as_str(), USED), less(*units))))
            .chain(self.marked.iter().map(|(text, units)| ((text.as_str(), HELD), less(*units))))
            .collect()
    }

    /// Whether nobody measures this of an entry yet, so that nothing is known of it.
    pub fn is_begun(&self, entry: &str, name: &str) -> bool {
        !is_of_the_text(name) && self.begun.contains(entry)
    }

    /// How many units only have a mark that nobody has held against its sentence, or do nothing and have no line that says when they will.
    pub fn of_the_text(&self) -> usize {
        self.unused.values().chain(self.marked.values()).sum()
    }

    /// How many suites, comparisons and mutations are lacking.
    fn things(&self) -> usize {
        self.of.values().map(|own| own.by_name().values().map(Vec::len).sum::<usize>()).sum()
    }

    /// What is lacking, and beside it what waits for others and what nothing measures.
    pub fn show(&self) -> String {
        let mut out = String::new();
        for (text, Measured { lacks, again, later, none, mutations, .. }) in &self.of {
            if lacks.is_empty()
                && again.is_empty()
                && later.is_empty()
                && none.is_empty()
                && mutations.is_none()
            {
                continue;
            }
            let _ = writeln!(out, "  {text}:");
            for lack in lacks {
                let _ = writeln!(out, "    - {lack}");
            }
            for name in again {
                let _ = writeln!(
                    out,
                    "    - again before the text is through, and nobody waits for it: {name}, whose Lean or an input is another one since it found nothing"
                );
            }
            for (lack, after) in later {
                let _ = writeln!(out, "    - when {after} is written, {lack}");
            }
            for none in none {
                let _ = writeln!(out, "    - {none}");
            }
            if let Some(lack) = mutations {
                let _ = writeln!(
                    out,
                    "    - {lack}, which holds no lane while `cargo xtask mutate` is to be built"
                );
            }
        }
        for (text, units) in &self.unused {
            let _ = writeln!(
                out,
                "  {text}:\n    - {} units are written and do nothing yet, `cargo xtask callers {text}` names them: a program of the library has to come to their Lean, a theorem to tie a relation to what \
                 runs, or a line of `spec-data/callers.txt` says what will",
                grouped(*units)
            );
        }
        for (text, units) in &self.marked {
            let _ = writeln!(
                out,
                "  {text}:\n    - {} units have Lean that nobody has held against them, and are not written: `cargo xtask next <lane> --marks` names them. Each counts when a comment beside the Lean quotes the sentence or has its number, `[{text}: 4.2/3, 5]`, or when \
                 a second reader has signed it",
                grouped(*units)
            );
        }
        for (entry, lack, whose) in &self.others {
            let _ = writeln!(out, "  {entry}, which {whose} does:\n    - {lack}");
        }
        out
    }
}

/// Where a lane is in its order, by the numbers of its steps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct At {
    /// The step that it writes, or the first of those that it measures.
    pub step: usize,
    /// Whether that step has a unit which nobody has written.
    pub writes: bool,
    /// The steps of its subsystem that something has to measure yet, up to the one that it writes.
    pub measures: Vec<usize>,
}

impl Lane {
    /// Where a lane is; none when all of its order is written and measured. It writes every text of a subsystem, one after the other, before it has to measure any of
    /// them, and it measures all of them before it writes the first of another subsystem (spec 006 FR14, FR16). What another lane measures of its texts does not hold it.
    pub fn at(&self, name: &str, all: &[Listed], measured: &All) -> Option<At> {
        let is_to_write = |step: &Step| step.units(all).iter().any(|unit| unit.state.is_to_write());
        let is_beside =
            |one: usize, other: usize| !self.subsystems(one, all).is_disjoint(&self.subsystems(other, all));
        let lacks = |step: &usize| Lacks::of(name, &self.steps[*step], all, measured).is_open();
        let lacking: Vec<usize> = (0..self.steps.len()).filter(lacks).collect();
        let next = self.steps.iter().position(is_to_write);
        let before = |end: usize| lacking.iter().copied().filter(move |step| *step < end);
        if let Some(next) = next.filter(|next| before(*next).all(|step| is_beside(step, *next))) {
            let measures = lacking.iter().copied().filter(|step| *step <= next).collect();
            return Some(At { step: next, writes: true, measures });
        }
        let first = *lacking.first()?;
        let measures =
            before(next.unwrap_or(self.steps.len())).filter(|step| is_beside(first, *step)).collect();
        Some(At { step: first, writes: false, measures })
    }

    fn subsystems<'a>(&self, step: usize, all: &'a [Listed]) -> BTreeSet<&'a str> {
        self.steps[step].units(all).into_iter().map(|unit| unit.subsystem.as_str()).collect()
    }

    /// The part that a lane has to finish before it does anything else (spec 006 FR1, DEC-19): all steps of the subsystem where it is. None when all of its order is
    /// finished.
    pub fn part(&self, name: &str, all: &[Listed], measured: &All) -> Option<Part<'_>> {
        let own = self.subsystems(self.at(name, all, measured)?.step, all);
        let is_own = |step: &usize| !self.subsystems(*step, all).is_disjoint(&own);
        let steps: Vec<&Step> = (0..self.steps.len()).filter(is_own).map(|step| &self.steps[step]).collect();
        let units = steps.iter().flat_map(|step| step.units(all)).collect::<Vec<_>>();
        let left = |is_unused: bool| -> usize {
            let own =
                units.iter().filter(|unit| unit.state.is_to_do() && unit.state.is_unused() == is_unused);
            own.map(|unit| (unit.text.as_str(), unit.unit.as_str())).collect::<BTreeSet<_>>().len()
        };
        let lacks = steps.iter().map(|step| Lacks::of(name, step, all, measured).things()).sum();
        let subsystems = own.iter().copied().collect::<Vec<_>>().join(" with ");
        let first = (0..self.steps.len()).find(is_own).unwrap_or_default();
        let finished = self.steps[..first].iter().collect();
        Some(Part { subsystems, finished, left: left(false), unused: left(true), lacks, steps })
    }
}

/// What a lane has to finish before anything else.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part<'a> {
    /// What it is called: its subsystem, or the two of texts that are measured together.
    pub subsystems: String,
    pub steps: Vec<&'a Step>,
    /// The steps in front of it, which are finished.
    pub finished: Vec<&'a Step>,
    /// How many units of it are to be written, how many are and do nothing, and how many suites, comparisons and mutations it lacks.
    pub left: usize,
    pub unused: usize,
    pub lacks: usize,
}

impl Part<'_> {
    /// Whether what is a subsystem's of a text is in it, or in what the lane has finished before it, where something can be repaired.
    pub fn has(&self, text: &str, subsystem: &str) -> bool {
        self.finished.iter().chain(&self.steps).any(|step| step.is_for(text, subsystem))
    }
}

impl std::fmt::Display for Part<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Part { subsystems, left, unused, lacks, .. } = self;
        let unused = match unused {
            0 => String::new(),
            unused => format!(", {} written ones that do nothing yet", grouped(*unused)),
        };
        write!(
            f,
            "{subsystems}, with {} units to be written{unused} and {lacks} things to be measured",
            grouped(*left)
        )
    }
}

/// `cargo xtask next`: what a lane writes next, or where each of them is.
pub fn next(repo: &Repo, args: &Args) -> Result<Verdict> {
    let lanes = Lanes::of(repo)?;
    let most = match args.value("most") {
        Some(most) => most.parse().with_context(|| format!("`--most {most}` is no number"))?,
        None => SHOWN,
    };
    // Before anything is read: a machine without one of the lane's texts can say this too.
    if let [name] = &args.positional[..]
        && let Some(own) = progress::not_on_main(repo, name)?
    {
        println!("{own}");
    }
    let texts = Texts::of(repo)?;
    let wrong = lanes.wrong(&texts);
    ensure!(wrong.is_empty(), "{FILE}: {}", wrong.join("; "));
    let [name] = &args.positional[..] else {
        ensure!(!args.flag("words"), "`--words` is about the units of one lane");
        let missing = |step: &Step| texts.missing(&|text, subsystem| step.is_for(text, subsystem));
        let (mut all, unused) = (texts.units(repo, &|_, _| true)?, Unused::at(repo, "HEAD")?);
        unused.iter().for_each(|unused| unused.say_of(&mut all));
        lanes.0.iter().try_for_each(|(name, lane)| has_units(name, &lane.steps, &all, &missing))?;
        let each = where_each_is(&lanes, &all, &missing, &gate_of(repo, &texts, &lanes)?.all(&all));
        let line = what_does_nothing(unused.as_ref());
        print!("{each}\n{line}\n{}", nobody_writes(&lanes, &all, &texts));
        return Ok(Verdict::Pass);
    };
    let lane = lanes.lane(name)?;
    if let Some(why) = &lane.free {
        println!("{name} writes no text: {why}");
        return Ok(Verdict::Pass);
    }
    for why in progress::not_counted(repo, name)? {
        println!("NOT COUNTED, so nobody sees what is written there: {why}\n");
    }
    if args.flag("waiting") {
        return waiting(repo, name, lane, &texts, most, args.flag("words"));
    }
    if args.flag("marks") {
        return only_marked(repo, name, lane, &texts, most, args.flag("words"));
    }
    let missing = |step: &Step| texts.missing(&|text, subsystem| step.is_for(text, subsystem));
    let measures = Measures::of(&Tree::load(repo)?)?.unwrap_or_default();
    let unused = Unused::at(repo, "HEAD")?;
    let read = |steps: &[Step]| -> Result<Vec<Listed>> {
        let is_own = |text: &str, subsystem: &str| steps.iter().any(|step| step.is_for(text, subsystem));
        let own = texts.names().filter(|(text, subsystem)| is_own(text, subsystem));
        let waited_for = measures.waited_for(own);
        let is_asked = |text: &str, subsystem: &str| is_own(text, subsystem) || waited_for.contains(text);
        let mut all = texts.units(repo, &is_asked)?;
        unused.iter().for_each(|unused| unused.say_of(&mut all));
        has_units(name, steps, &all, &missing)?;
        Ok(all)
    };
    // What measures the texts needs nothing of their units, and takes as long.
    let (gate, all) = std::thread::scope(|scope| {
        let gate = scope.spawn(|| gate_of(repo, &texts, &lanes));
        // The first step is where a lane is nearly always, and the others are read when nothing of it is to be written.
        let all = read(&lane.steps[..1]).and_then(|all| {
            let is_written = Numbers::of(&lane.steps[0].units(&all)).to_write == 0;
            if is_written && lane.steps.len() > 1 { read(&lane.steps) } else { Ok(all) }
        });
        (gate.join().expect("no thread panicked"), all)
    });
    let (gate, all) = (gate?, all?);
    let measured = gate.all(&all);
    let at = lane.at(name, &all, &measured);
    let end = at.as_ref().map_or(lane.steps.len(), |at| at.step + 1);
    for step in &lane.steps[..end] {
        let missing = missing(step);
        ensure!(missing.is_empty(), "{name} writes {step}: {}", missing.join("; "));
    }
    let measures = |i: &usize| at.as_ref().is_some_and(|at| at.measures.contains(i));
    for (i, step) in lane.steps[..end].iter().enumerate() {
        let (numbers, lacks) = (Numbers::of(&step.units(&all)), Lacks::of(name, step, &all, &measured));
        if numbers.to_write > 0 {
            continue;
        }
        if measures(&i) {
            if at.as_ref().is_some_and(|at| at.writes) {
                println!(
                    "{step} is written. It is measured when every text of its subsystem is written:\n{}",
                    lacks.show()
                );
            }
            continue;
        }
        let waits = match numbers.unread() {
            0 => String::new(),
            count => format!("  {} units wait for a second reader\n", grouped(count)),
        };
        if !waits.is_empty() || !lacks.show().is_empty() {
            print!(
                "{step} is written and measured as far as {name} can. What others do is left:\n{waits}{}\n",
                lacks.show()
            );
        }
    }
    let Some(At { step, writes, measures }) = at else {
        println!("{name} has written and measured every text of its order (spec 006 FR14, FR16)");
        return Ok(Verdict::Pass);
    };
    if !writes {
        let steps: Vec<&Step> = measures.iter().map(|own| &lane.steps[*own]).collect();
        let names = steps.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
        println!("{name} measures {names}: step {} of {}\n", step + 1, lane.steps.len());
        let units: Vec<&Listed> = steps.iter().flat_map(|own| own.units(&all)).collect();
        print!("{}\nWhat it lacks to be through (spec 006 FR16):\n", said(&units));
        steps.iter().for_each(|own| print!("{}", Lacks::of(name, own, &all, &measured).show()));
        return Ok(Verdict::Pass);
    }
    let own = &lane.steps[step];
    let units = own.units(&all);
    println!("{name} writes {own}: step {} of {}\n", step + 1, lane.steps.len());
    let shown = shown(&units, matches!(own, Step::Several(_)), most);
    let unused = unused.map(|unused| unused.in_words(&units)).unwrap_or_default();
    print!("{}{unused}{}", said(&units), shown.text);
    if args.flag("words") {
        print_words(repo, &texts, shown.units, false)?;
    }
    Ok(Verdict::Pass)
}

/// What measures the texts of this checkout.
pub fn gate_of(repo: &Repo, texts: &Texts, lanes: &Lanes) -> Result<Gate> {
    let tree = Tree::load(repo)?;
    let gate = Gate::of(repo, &tree, &Explains::of(&tree))?;
    let wrong: Vec<String> = gate.wrong(repo, texts, lanes)?.iter().map(ToString::to_string).collect();
    ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(gate)
}

/// What these units say, by their texts.
fn print_words(repo: &Repo, texts: &Texts, units: Vec<(&str, Vec<&str>)>, is_beside: bool) -> Result<()> {
    let of_each: Vec<Result<Option<String>>> = std::thread::scope(|scope| {
        let ask = |(text, units): &(&str, Vec<&str>)| texts.words(repo, text, units, is_beside);
        let asked: Vec<_> = units.iter().map(|one| scope.spawn(move || ask(one))).collect();
        asked.into_iter().map(|one| one.join().expect("no thread panicked")).collect()
    });
    for ((text, _), words) in units.into_iter().zip(of_each) {
        match words? {
            Some(words) => println!("\n{}", words.trim_end()),
            None => println!("\nthe reader of {text} has no command that shows what a unit says"),
        }
    }
    Ok(())
}

/// `next --waiting <lane>`: what this lane has written and nobody else has read, for whoever reads for it, in the order of its steps. Whoever has read them signs
/// them with one command, but for those that are wrong.
fn waiting(
    repo: &Repo,
    name: &str,
    lane: &Lane,
    texts: &Texts,
    most: usize,
    with_words: bool,
) -> Result<Verdict> {
    let is_asked = |text: &str, subsystem: &str| lane.steps.iter().any(|step| step.is_for(text, subsystem));
    let mut all = texts.units(repo, &is_asked)?;
    Unused::at(repo, "HEAD")?.iter().for_each(|unused| unused.say_of(&mut all));
    let units = read_once(&lane.steps, &all);
    let nothing = units.iter().filter(|unit| unit.state == State::NothingYet).count();
    let marked = units.iter().filter(|unit| unit.state.is_marked()).count();
    println!(
        "{} units of {name} wait for nothing but a second reader: {} are written, {} are said to ask for nothing, and {} have Lean that nobody has held against them",
        grouped(units.len()),
        grouped(units.len() - nothing - marked),
        grouped(nothing),
        grouped(marked)
    );
    let unused =
        lane.steps.iter().flat_map(|step| step.units(&all)).filter(|unit| unit.state.is_unused()).count();
    if unused > 0 {
        println!(
            "{} more are written and do nothing yet: they are read when something uses them (spec 006 FR17)",
            grouped(unused)
        );
    }
    let by_text = by_text(units.into_iter().take(most));
    for (text, units) in &by_text {
        println!("\n{text}, the first {}:\n    {}", grouped(units.len()), units.join("\n    "));
    }
    if with_words {
        print_words(repo, texts, by_text, true)?;
    }
    Ok(Verdict::Pass)
}

/// `next --marks <lane>`: the units of which nothing but a mark says that they are done (spec 006 DEC-26), by their texts. The lane holds each against its sentence: where the Lean does what that asks for, its number goes beside it, or six words of it in quotation marks; where not, the Lean is repaired, or the
/// mark goes.
fn only_marked(
    repo: &Repo,
    name: &str,
    lane: &Lane,
    texts: &Texts,
    most: usize,
    with_words: bool,
) -> Result<Verdict> {
    let is_asked = |text: &str, subsystem: &str| lane.steps.iter().any(|step| step.is_for(text, subsystem));
    let all = texts.units(repo, &is_asked)?;
    let units: Vec<&Listed> =
        read_once(&lane.steps, &all).into_iter().filter(|unit| unit.state.is_marked()).collect();
    println!(
        "{} units of {name} have Lean that nobody has held against them, and are not written (spec 006 FR14, DEC-26)",
        grouped(units.len())
    );
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    units.iter().for_each(|unit| *counts.entry(&unit.text).or_default() += 1);
    for (text, count) in counts {
        println!("{:>8}  {text}", grouped(count));
    }
    let by_text = by_text(units.into_iter().take(most));
    for (text, units) in &by_text {
        println!("\n{text}, the first {}:\n    {}", grouped(units.len()), units.join("\n    "));
    }
    if with_words {
        print_words(repo, texts, by_text, true)?;
    }
    Ok(Verdict::Pass)
}

/// The units of some steps that wait for nothing but a second reader, each once.
fn read_once<'a>(steps: &[Step], all: &'a [Listed]) -> Vec<&'a Listed> {
    let mut seen = BTreeSet::new();
    let units = steps.iter().flat_map(|step| step.units(all));
    let is_unread = |unit: &&Listed| unit.state.is_unread() && !unit.state.is_unused();
    units.filter(|unit| is_unread(unit) && seen.insert((&unit.text, &unit.unit))).collect()
}

/// The names of units by their texts, both in the order that they come in.
fn by_text<'a>(units: impl Iterator<Item = &'a Listed>) -> Vec<(&'a str, Vec<&'a str>)> {
    let mut by_text: Vec<(&str, Vec<&str>)> = Vec::new();
    for unit in units {
        match by_text.iter_mut().find(|(text, _)| *text == unit.text) {
            Some((_, units)) => units.push(&unit.unit),
            None => by_text.push((&unit.text, vec![&unit.unit])),
        }
    }
    by_text
}

/// Every name of a step has units, or its text is not here. One without any would be passed over as if it were written.
fn has_units(
    lane: &str,
    steps: &[Step],
    all: &[Listed],
    missing: &dyn Fn(&Step) -> Vec<String>,
) -> Result<()> {
    for step in steps {
        let has = |name: &Name| of_one_name(all).any(|own| name.is_for(&own[0].text, &own[0].subsystem));
        let empty = step.names().iter().find(|name| !has(name));
        if let Some(name) = empty.filter(|_| missing(step).is_empty()) {
            bail!("{FILE}: {lane}: `{name}` has no unit, so nobody could say when it is written");
        }
    }
    Ok(())
}

/// The subsystems with units that no lane has: they are to be written as well, and all lanes could be done without them.
fn nobody_writes(lanes: &Lanes, all: &[Listed], texts: &Texts) -> String {
    let has = |units: &&[Listed]| {
        let steps = lanes.0.values().flat_map(|lane| &lane.steps);
        steps.into_iter().any(|step| step.is_for(&units[0].text, &units[0].subsystem))
    };
    let nobody: Vec<&Listed> = of_one_name(all).filter(|units| !has(units)).flatten().collect();
    let mut out = String::new();
    for subsystem in texts.subsystems() {
        let own: Vec<&Listed> = nobody.iter().copied().filter(|unit| unit.subsystem == subsystem).collect();
        let to_write = Numbers::of(&own).to_write;
        if to_write > 0 {
            let of: BTreeSet<&str> = own.iter().map(|unit| unit.text.as_str()).collect();
            let _ = writeln!(out, "- {subsystem}: {} units of {} texts", grouped(to_write), of.len());
        } else if !texts.names().any(|(_, own)| own == subsystem) {
            let _ = writeln!(out, "- {subsystem}: no text of it is pinned");
        }
    }
    if out.is_empty() { out } else { format!("\nTo be written, and in the order of no lane:\n{out}") }
}

/// How far a step is, in a few lines.
fn said(units: &[&Listed]) -> String {
    let numbers = Numbers::of(units);
    let [to_write, unseen, marked, _, _, done, read_once, nothing_yet, left_out] = numbers.shown();
    // What a lane can do nothing for, by what that waits for: who has to call it, a definition of another text, or a decision.
    let mut of_others: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    for unit in units {
        let (State::Undecided(what) | State::Unused { lacks: what, .. }) = &unit.state else { continue };
        for start in [CALLER, DEFINITION, TO_BE_PROVED] {
            if let Some(whose) = what.strip_prefix(start) {
                *of_others.entry((start, whose)).or_default() += 1;
            }
        }
    }
    let count_of = |start: &str| -> usize {
        of_others.iter().filter(|((own, _), _)| *own == start).map(|(_, units)| units).sum()
    };
    let names = |start: &str| {
        let own = of_others.keys().filter(|(own, _)| *own == start).map(|(_, whose)| *whose);
        own.collect::<Vec<_>>().join(", ")
    };
    let mut waiting = String::new();
    let of_decisions = numbers.undecided - of_others.values().sum::<usize>();
    if of_decisions > 0 {
        let _ = writeln!(waiting, "{} wait for a decision, and hold no lane.", grouped(of_decisions));
    }
    for (start, what) in [
        (CALLER, "are written and wait for who has to call them in another text"),
        (DEFINITION, "are called here and defined by another text of ours"),
        (TO_BE_PROVED, "are relations that a theorem will tie to what runs"),
    ] {
        if count_of(start) > 0 {
            let count = grouped(count_of(start));
            let _ = writeln!(waiting, "{count} {what}, and hold no lane: {}.", names(start));
        }
    }
    format!(
        "{to_write} units are to be written, {unseen} of them paragraphs that nobody has looked at. {marked} have Lean that nobody has held against them, and are not written either.\n\
         {done} are done, {read_once} are written and wait for a second reader, {nothing_yet} are said to ask for nothing and wait for one too, and {left_out} are left out with \
         their reasons.\n{waiting}"
    )
}

/// What `next` prints of units, and those that it names, by their texts.
struct Shown<'a> {
    text: String,
    units: Vec<(&'a str, Vec<&'a str>)>,
}

/// What the units that nobody has written wait for, the most first, and the units that come next: of one text in its order; of several that are
/// written together by what they wait for, since they share a notation.
fn shown<'a>(units: &[&'a Listed], is_group: bool, most: usize) -> Shown<'a> {
    let open: Vec<(&'a Listed, &'a BTreeSet<String>)> = units
        .iter()
        .filter_map(|unit| match &unit.state {
            State::ToWrite(waits) => Some((*unit, waits)),
            _ => None,
        })
        .collect();
    let mut held: BTreeMap<&str, usize> = BTreeMap::new();
    for what in open.iter().flat_map(|(_, waits)| waits.iter()) {
        *held.entry(what).or_default() += 1;
    }
    let mut held: Vec<(&str, usize)> = held.into_iter().collect();
    held.sort_by_key(|(what, units)| (std::cmp::Reverse(*units), *what));
    let mut text =
        String::from("\nWhat they wait for, with how many it holds back; a unit can wait for several:\n");
    for (what, units) in &held {
        let _ = writeln!(text, "{:>8}  {what}", grouped(*units));
    }
    let of_several = open.iter().map(|(unit, _)| &unit.text).collect::<BTreeSet<_>>().len() > 1;
    let name =
        |unit: &Listed| if of_several { format!("{}:{}", unit.text, unit.unit) } else { unit.unit.clone() };
    let mut named: Vec<&'a Listed> = Vec::new();
    if is_group {
        let _ = writeln!(text, "\nThe next {}, by what they wait for:", most.min(open.len()));
        let mut seen = BTreeSet::new();
        for (what, _) in &held {
            let own = open.iter().filter(|(_, waits)| waits.iter().any(|own| own == what));
            let own: Vec<&'a Listed> =
                own.map(|(unit, _)| *unit).filter(|unit| !seen.contains(&(&unit.text, &unit.unit))).collect();
            let own = &own[..own.len().min(most - named.len())];
            if own.is_empty() {
                continue;
            }
            let _ = writeln!(text, "  {what}");
            for unit in own {
                let _ = writeln!(text, "    {}", name(unit));
                seen.insert((&unit.text, &unit.unit));
            }
            named.extend(own);
        }
    } else {
        let _ = writeln!(text, "\nThe next {}, in the order of the text:", most.min(open.len()));
        for (unit, waits) in open.iter().take(most) {
            let waits: Vec<&str> = waits.iter().map(String::as_str).collect();
            let _ = writeln!(text, "    {}: {}", name(unit), waits.join("; "));
            named.push(unit);
        }
    }
    Shown { text, units: by_text(named.into_iter()) }
}

/// Where each lane is: its step, and how far that is.
fn where_each_is(
    lanes: &Lanes,
    all: &[Listed],
    missing: &dyn Fn(&Step) -> Vec<String>,
    measured: &All,
) -> String {
    let mut out = String::from(
        "| Lane | Writes | To be written | Of these not looked at | Nobody has held its Lean against it | Written, and nothing uses it yet | Written, and no theorem ties it to what runs | Done | Written, wait for a second reader | \
         Ask for nothing, wait for one | Left out |\n|---|---|---|---|---|---|---|---|---|---|---|\n",
    );
    let empty = " |".repeat(9);
    for (name, lane) in &lanes.0 {
        let Lane { steps, free } = lane;
        if let Some(why) = free {
            let _ = writeln!(out, "| {name} | no text: {why} |{empty}");
            continue;
        }
        let at = lane.at(name, all, measured);
        let gone = steps.iter().map(missing).enumerate().find(|(_, missing)| !missing.is_empty());
        if let Some((i, missing)) = gone.filter(|(i, _)| at.as_ref().is_none_or(|at| *i <= at.step)) {
            let what = missing.join("; ");
            let _ = writeln!(out, "| {name} | {} ({} of {}): {what} |{empty}", steps[i], i + 1, steps.len());
            continue;
        }
        let Some(At { step, measures, .. }) = at else {
            let _ = writeln!(out, "| {name} | every text is written and measured |{empty}");
            continue;
        };
        let things: usize =
            measures.iter().map(|own| Lacks::of(name, &steps[*own], all, measured).things()).sum();
        let lacks = match things {
            0 => String::new(),
            things => format!(", and {things} things have to measure what is written"),
        };
        let numbers = Numbers::of(&steps[step].units(all)).shown().join(" | ");
        let _ = writeln!(
            out,
            "| {name} | {} ({} of {}){lacks} | {numbers} |",
            steps[step],
            step + 1,
            steps.len()
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(place: &str, state: State) -> Listed {
        let (subsystem, rest) = place.split_once('|').unwrap();
        let (text, unit) = rest.split_once(':').unwrap();
        Listed { text: text.into(), unit: unit.into(), subsystem: subsystem.into(), state }
    }

    fn waits(what: &[&str]) -> State {
        State::ToWrite(what.iter().map(ToString::to_string).collect())
    }

    fn units() -> Vec<Listed> {
        vec![
            unit("Codecs|av1:1", waits(&[UNSEEN])),
            unit("Codecs|av1:2", State::Done),
            unit("Codecs|av1:3", waits(&["a formula", "a table"])),
            unit("Codecs|av1:4", State::ReadOnce),
            unit("Codecs|av1:5", State::LeftOut("spec 068 DEC-3".into())),
            unit("Codecs|vp8:1", waits(&["a table"])),
            unit("Codecs|vp8:2", waits(&["a formula"])),
            unit("Web platform|html:1", waits(&["a definition"])),
            unit("Canvas, SVG and frames|html:2", waits(&["a definition"])),
        ]
    }

    /// spec 006 FR14: the order of the texts of each lane, one after the other or several together, whole or what is a subsystem's of them; a lane without any says
    /// why, and a name that is no text of the project is refused.
    #[test]
    fn lanes_have_their_texts_in_order() {
        let all = units();
        let names = |step: &str| -> Vec<String> {
            let lanes = Lanes::read(&format!("[one]\nsteps = [{step}]")).unwrap();
            let step = &lanes.lane("one").unwrap().steps[0];
            step.units(&all).iter().map(|unit| format!("{}:{}", unit.text, unit.unit)).collect()
        };
        assert_eq!(names(r#""av1""#).len(), 5);
        assert_eq!(names(r#""html""#), ["html:1", "html:2"]);
        assert_eq!(names(r#""Canvas, SVG and frames: html""#), ["html:2"]);
        assert_eq!(names(r#""Codecs: *""#).len(), 7);
        // Of several, those of the first name come first, and none comes twice.
        assert_eq!(names(r#"["vp8", "Codecs: *"]"#)[..3], ["vp8:1", "vp8:2", "av1:1"]);
        assert_eq!(names(r#"["vp8", "Codecs: *"]"#).len(), 7);
        for wrong in
            ["[one]", "[one]\nsteps = [\"a\"]\nfree = \"b\"", "[one]\nsteps = [[]]", "[one]\ntexts = []"]
        {
            assert!(Lanes::read(wrong).is_err(), "{wrong}");
        }
        let texts = Texts::of(&Repo::find().unwrap()).unwrap();
        assert_eq!(Lanes::of(&Repo::find().unwrap()).unwrap().wrong(&texts), Vec::<String>::new());
        let of = |steps: &str| Lanes::read(&format!("[one]\nsteps = [{steps}]")).unwrap().wrong(&texts);
        assert_eq!(of(r#""rfc8878", ["rfc7932", "rfc195*"], "Compression: *""#), Vec::<String>::new());
        assert_eq!(of(r#""Canvas, SVG and frames: html", "Web platform: html""#), Vec::<String>::new());
        let wrong = r#""rfc8878", "rfc1", "Nothing: html", "Compression: ecma*", "Shaders: html", "rfc8878""#;
        assert_eq!(of(wrong).len(), 5);
    }

    /// spec 006 FR1: no order lets a lane begin a part before the one in front of it is finished. A step has texts of one subsystem, but for the two that vjeux knows of,
    /// a `*` is for one subsystem, and all steps of a subsystem stand one behind the other.
    #[test]
    fn no_order_joins_two_parts() {
        let texts = Texts::of(&Repo::find().unwrap()).unwrap();
        let of = |lane: &str, steps: &str| {
            Lanes::read(&format!("[{lane}]\nsteps = [{steps}]")).unwrap().wrong(&texts)
        };
        for (lane, steps) in [
            ("one", r#""rfc8878", "Compression: *", "uax29", "Unicode: *""#),
            ("one", r#"["rfc8878", "Compression: *"], ["uax29", "Unicode: *"]"#),
            ("gpu", r#"["wgsl", "webgpu"], "Shaders: *", ["webgl1", "webgl2"], "WebGL and WebGPU: *""#),
            ("intl", r#"["Intl: *", "uts10"]"#),
        ] {
            assert_eq!(of(lane, steps), Vec::<String>::new(), "{lane}: {steps}");
        }
        for (lane, steps, why) in [
            // What was in the order on Dec 30 2026 from 22:37 on.
            (
                "notation",
                r#"["ecma262", "ECMA-262: *", "CSS, layout and rendering: *"]"#,
                "`CSS, layout and rendering: *` is written together with ECMA-262",
            ),
            (
                "notation",
                r#"["ecma262", "css-values-4"]"#,
                "`css-values-4` is written together with ECMA-262",
            ),
            ("one", r#"["wgsl", "webgpu"]"#, "`webgpu` is written together with Shaders"),
            ("gpu", r#"["wgsl", "uts10"]"#, "`uts10` is written together with Shaders"),
            ("one", r#""*""#, "`*` has texts of more than one subsystem"),
            (
                "one",
                r#""geometry", "Raster: *", "Canvas, SVG and frames: *""#,
                "goes back to Canvas, SVG and frames after another subsystem",
            ),
        ] {
            let found = of(lane, steps);
            assert!(found.iter().any(|what| what.contains(why)), "{lane}: {steps}: {found:?}");
        }
    }

    /// spec 006 FR1: the part of a lane is all of the subsystem where it is, whichever of its steps that is, until it is written and measured; then it is the next one.
    #[test]
    fn the_part_of_a_lane_is_finished_first() {
        let lanes = Lanes::read("[a]\nsteps = [\"av1\", \"vp8\", \"html\"]").unwrap();
        let of = |written: [bool; 3], lacking: &[&str]| {
            let texts = ["Codecs|av1:1", "Codecs|vp8:1", "Web platform|html:1"];
            let state = |is_written: bool| if is_written { State::Done } else { waits(&["a table"]) };
            let all: Vec<Listed> =
                texts.iter().zip(written).map(|(place, is_written)| unit(place, state(is_written))).collect();
            let measured = |unit: &Listed| {
                let lacks = if lacking.contains(&unit.text.as_str()) { vec![Lack::Nothing] } else { vec![] };
                let own = Measured { entry: unit.text.clone(), lacks, ..Measured::default() };
                (unit.text.clone(), BTreeMap::from([(unit.subsystem.clone(), own)]))
            };
            let measured: All = all.iter().map(measured).collect();
            let part = lanes.lane("a").unwrap().part("a", &all, &measured)?;
            let has = [("av1", "Codecs"), ("vp8", "Codecs"), ("html", "Web platform")];
            Some((part.to_string(), has.map(|(text, subsystem)| part.has(text, subsystem))))
        };
        let part = |subsystem: &str, left: usize, lacks: usize| {
            format!("{subsystem}, with {left} units to be written and {lacks} things to be measured")
        };
        let all = ["av1", "vp8", "html"];
        // What measures a text is asked for when that is written, and what is finished can still be repaired.
        assert_eq!(of([false; 3], &[]), Some((part("Codecs", 2, 0), [true, true, false])));
        assert_eq!(of([true, false, false], &all), Some((part("Codecs", 1, 1), [true, true, false])));
        assert_eq!(of([true, true, false], &["vp8"]), Some((part("Codecs", 0, 1), [true, true, false])));
        assert_eq!(
            of([true, true, false], &["html"]),
            Some((part("Web platform", 1, 0), [true, true, true]))
        );
        assert_eq!(of([true; 3], &[]), None);
    }

    /// spec 006 FR13, FR14: a text that a lane has by its name is no part of what another one has by a `*`, and one that two lanes name is of both.
    #[test]
    fn a_text_is_of_the_lane_that_names_it() {
        let all = units();
        let order = "[one]\nsteps = [\"av1\", \"Web platform: html\", \"Codecs: *\"]\n[two]\nsteps = [\"av1\", \"Codecs: *\", \"*\"]\n";
        let of = |lanes: &Lanes, lane: &str| -> Vec<Vec<String>> {
            let show = |unit: &&Listed| format!("{}:{}", unit.text, unit.unit);
            let steps = &lanes.lane(lane).unwrap().steps;
            steps.iter().map(|step| step.units(&all).iter().map(show).collect()).collect()
        };
        let lanes = Lanes::read(order).unwrap();
        let sizes = |lane: &str| of(&lanes, lane).iter().map(Vec::len).collect::<Vec<_>>();
        // `Codecs: *` is without AV1 for both, since the other one names it, and neither loses it.
        assert_eq!((sizes("one"), sizes("two")), (vec![5, 1, 2], vec![5, 2, 3]));
        assert_eq!(of(&lanes, "two")[2], ["vp8:1", "vp8:2", "html:2"]);
        // One that comes with a lane that is new here counts, too.
        let mut old = Lanes::read("[two]\nsteps = [\"*\"]").unwrap();
        assert_eq!(of(&old, "two")[0].len(), all.len());
        old.add_new(Lanes::read("[one]\nsteps = [\"html\"]").unwrap());
        assert_eq!(of(&old, "two")[0].len(), all.len() - 2);
    }

    /// spec 006 FR14: a unit that only waits for its second reader is written, and so is one that is left out with its reason; a paragraph that nobody has looked
    /// at is not.
    #[test]
    fn written_is_told_from_read() {
        let mut all = units();
        all.push(unit("Codecs|av1:6", State::NothingYet));
        all.push(unit("Codecs|av1:7", waits(&[coverage::UNHELD])));
        let own: Vec<&Listed> = all.iter().filter(|unit| unit.text == "av1").collect();
        let numbers = Numbers {
            done: 1,
            read_once: 1,
            nothing_yet: 1,
            left_out: 1,
            to_write: 2,
            unseen: 1,
            marked: 1,
            ..Numbers::default()
        };
        assert_eq!(Numbers::of(&own), numbers);
    }

    fn unused(lacks: &str) -> State {
        State::Unused { lacks: lacks.into(), is_read: true }
    }

    /// spec 006 FR17: a unit that nothing uses is not written: a lane has to do something for it before the next part, and for the next text of the same one it need not wait. One of which a
    /// list says what will use it holds nobody.
    #[test]
    fn a_part_is_finished_when_its_units_are_used() {
        let lanes = Lanes::read("[a]\nsteps = [\"av1\", \"vp8\", \"html\"]").unwrap();
        let lane = lanes.lane("a").unwrap();
        let all = |av1: State, vp8: State| {
            vec![
                unit("Codecs|av1:1", av1),
                unit("Codecs|av1:2", State::Done),
                unit("Codecs|vp8:1", vp8),
                unit("Web platform|html:1", waits(&["a table"])),
            ]
        };
        let of = |all: &[Listed]| {
            let at = lane.at("a", all, &All::new()).unwrap();
            let part = lane.part("a", all, &All::new()).unwrap();
            ((at.step, at.writes, at.measures), part.to_string())
        };
        let codecs = |left: usize, unused: &str| {
            format!("Codecs, with {left} units to be written{unused} and 0 things to be measured")
        };
        let one = ", 1 written ones that do nothing yet";
        // VP8 can be written while a unit of AV1 waits for what uses it, and HTML cannot.
        assert_eq!(of(&all(unused("a caller"), waits(&["a table"]))), ((1, true, vec![0]), codecs(1, one)));
        assert_eq!(of(&all(unused("a theorem"), State::Done)), ((0, false, vec![0]), codecs(0, one)));
        let html = "Web platform, with 1 units to be written and 0 things to be measured".to_string();
        for lacks in ["a caller: html#a", "a theorem: spec 016 FR16"] {
            assert_eq!(of(&all(unused(lacks), State::Done)), ((2, true, vec![]), html.clone()), "{lacks}");
        }
        let units = all(unused("a caller"), State::Done);
        let lacks = Lacks::of("a", &lane.steps[0], &units, &All::new());
        assert!(
            lacks.is_open() && lacks.show().contains("av1:\n    - 1 units are written and do nothing yet"),
            "{}",
            lacks.show()
        );
        assert_eq!(lacks.by_name(), BTreeMap::from([(("av1", USED), vec![(0, -1, 0)])]));
        // What `next` says of them: how many, and nothing of those for which others come.
        let several = [
            unused("a caller"),
            unused("a theorem"),
            unused("a caller: html#a"),
            unused("a theorem: spec 016 FR16"),
        ];
        let several: Vec<Listed> = several.into_iter().map(|state| unit("Codecs|av1:1", state)).collect();
        let several: Vec<&Listed> = several.iter().collect();
        let numbers = Numbers::of(&several);
        assert_eq!((numbers.unused, numbers.untied, numbers.undecided, numbers.to_write), (1, 1, 2, 0));
        let said = said(&several);
        for line in [
            "\n1 are written and wait for who has to call them in another text, and hold no lane: html#a.\n",
            "\n1 are relations that a theorem will tie to what runs, and hold no lane: spec 016 FR16.\n",
        ] {
            assert!(said.contains(line), "{line}\n{said}");
        }
    }

    /// spec 006 FR14: a name with no unit at all is refused, or its lane would go past it as if it were written; one whose text is not here is not.
    #[test]
    fn every_name_of_a_step_has_units() {
        let all = units();
        let of = |step: &str, missing: &[&str]| {
            let lanes = Lanes::read(&format!("[one]\nsteps = [{step}]")).unwrap();
            let missing: Vec<String> = missing.iter().map(ToString::to_string).collect();
            has_units("one", &lanes.lane("one").unwrap().steps, &all, &|_| missing.clone())
        };
        assert!(of(r#""av1", ["vp8", "Web platform: html"]"#, &[]).is_ok());
        assert!(of(r#""av1", ["vp8", "Codecs: html"]"#, &[]).is_err());
        assert!(of(r#""av1", "iso""#, &["iso is not here"]).is_ok());
    }

    /// spec 006 FR14: `next` prints the units of a text in its order with what each waits for, and those of several texts that are written together by what they
    /// wait for, what holds back the most first, each once.
    #[test]
    fn next_prints_the_units_that_come_next() {
        let all = units();
        let of = |text: &str| all.iter().filter(|unit| unit.text == text).collect::<Vec<_>>();
        let one = shown(&of("av1"), false, 40);
        let next = "\nThe next 2, in the order of the text:\n    1: somebody to look at it\n    3: a formula; a table\n";
        assert!(one.text.ends_with(next), "{}", one.text);
        assert_eq!(one.units, [("av1", vec!["1", "3"])]);
        assert_eq!(shown(&of("av1"), false, 1).units, [("av1", vec!["1"])]);
        let both: Vec<&Listed> = [of("av1"), of("vp8")].concat();
        let several = shown(&both, true, 3);
        let next =
            "The next 3, by what they wait for:\n  a formula\n    av1:3\n    vp8:2\n  a table\n    vp8:1\n";
        assert!(several.text.ends_with(next), "{}", several.text);
        assert_eq!(several.units, [("av1", vec!["3"]), ("vp8", vec!["2", "1"])]);
    }

    /// spec 006 FR15: who reads for another lane gets what this has written and nobody else has read, in the order of its texts and each once, and nothing that
    /// waits for something else besides.
    #[test]
    fn what_waits_for_a_reader_is_listed() {
        let mut all = units();
        all.push(unit("Codecs|vp8:3", State::ReadOnce));
        all.push(unit("Codecs|vp8:4", waits(&["a second reader", "a table"])));
        all.push(unit("Codecs|vp8:5", State::NothingYet));
        all.push(unit("Codecs|vp8:6", waits(&[coverage::UNHELD])));
        let lanes = Lanes::read("[one]\nsteps = [\"vp8\", \"Codecs: *\"]").unwrap();
        let found = read_once(&lanes.lane("one").unwrap().steps, &all);
        assert_eq!(by_text(found.into_iter()), [("vp8", vec!["3", "5", "6"]), ("av1", vec!["4"])]);
    }

    /// spec 006 FR14, FR16: a lane writes all texts of a subsystem, one after the other, before anything has to measure them, and all of them are measured before the
    /// first text of the next subsystem is written.
    #[test]
    fn a_subsystem_is_written_and_then_measured() {
        let lanes = Lanes::read("[a]\nsteps = [\"av1\", \"vp8\", \"html\", \"dom\"]").unwrap();
        let lane = lanes.lane("a").unwrap();
        let unit = |place: &str, is_written: bool| {
            unit(place, if is_written { State::Done } else { waits(&["a table"]) })
        };
        // Whether AV1, VP8 and HTML are written, and which texts something has to measure yet.
        let at = |written: [bool; 3], lacking: &[&str]| {
            let all = [
                unit("Codecs|av1:1", written[0]),
                unit("Codecs|vp8:1", written[1]),
                unit("Web platform|html:1", written[2]),
                unit("Web platform|dom:1", true),
            ];
            let of = |unit: &Listed| {
                let lacks =
                    if lacking.contains(&unit.text.as_str()) { vec![Lack::Nothing] } else { Vec::new() };
                let own = Measured { entry: unit.text.clone(), lacks, ..Measured::default() };
                (unit.text.clone(), BTreeMap::from([(unit.subsystem.clone(), own)]))
            };
            lane.at("a", &all, &all.iter().map(of).collect()).map(|at| (at.step, at.writes, at.measures))
        };
        let all = ["av1", "vp8", "html", "dom"];
        for (written, lacking, expected) in [
            // What measures a text comes when all of it is written.
            ([false, false, false], &all[..], Some((0, true, vec![]))),
            // VP8 comes next, also when nothing has measured AV1 yet.
            ([true, false, false], &all, Some((1, true, vec![0]))),
            ([true, false, false], &["vp8"], Some((1, true, vec![]))),
            // HTML is of another subsystem: it comes when both are measured.
            ([true, true, false], &all, Some((0, false, vec![0, 1]))),
            ([true, true, false], &["vp8", "html"], Some((1, false, vec![1]))),
            ([true, true, false], &["html"], Some((2, true, vec![]))),
            ([true, true, true], &["av1", "dom"], Some((0, false, vec![0]))),
            ([true, true, true], &["html", "dom"], Some((2, false, vec![2, 3]))),
            // One whose units are open again is written before anything else goes on.
            ([true, false, true], &["html"], Some((1, true, vec![]))),
            ([true, true, true], &[], None),
        ] {
            assert_eq!(at(written, lacking), expected, "{written:?} {lacking:?}");
        }
    }

    /// spec 006 FR14: a lane is at its first step with a unit that nobody has written.
    #[test]
    fn each_lane_is_at_its_first_open_step() {
        let lanes = "[a]\nsteps = [\"av1\", \"vp8\"]\n[b]\nsteps = [\"none\", [\"vp8\", \"html\"]]\n[c]\nfree = \"builds\"\n[d]\nsteps = [\"none\"]";
        let shown = where_each_is(&Lanes::read(lanes).unwrap(), &units(), &|_| Vec::new(), &All::new());
        let rows: Vec<&str> = shown.lines().skip(2).collect();
        let all = [
            "| a | av1 (1 of 2) | 2 | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 1 |",
            "| b | vp8, html (2 of 2) | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |",
            "| c | no text: builds | | | | | | | | | |",
            "| d | every text is written and measured | | | | | | | | | |",
        ];
        assert_eq!(rows, all);
    }

    /// spec 006 FR14, DEC-26: a unit that has only a mark is not written. A lane holds its marks against their sentences before it begins another subsystem, and goes on with the next text of this one meanwhile, as with what nothing uses yet.
    #[test]
    fn marks_are_held_before_the_next_subsystem() {
        let lanes = Lanes::read("[a]\nsteps = [\"av1\", \"vp8\", \"html\"]").unwrap();
        let lane = lanes.lane("a").unwrap();
        let marked = || waits(&[coverage::UNHELD]);
        let of = |states: [State; 3]| {
            let places = ["Codecs|av1:1", "Codecs|vp8:1", "Web platform|html:1"];
            let all: Vec<Listed> =
                places.iter().zip(states).map(|(place, state)| unit(place, state)).collect();
            let at = lane.at("a", &all, &All::new()).map(|at| (at.step, at.writes, at.measures));
            (at, lane.part("a", &all, &All::new()).map(|part| part.to_string()))
        };
        let open = || waits(&["a table"]);
        let (at, part) = of([marked(), open(), open()]);
        assert_eq!(at, Some((1, true, vec![0])));
        assert_eq!(part.unwrap(), "Codecs, with 2 units to be written and 0 things to be measured");
        let (at, part) = of([marked(), State::Done, open()]);
        assert_eq!(at, Some((0, false, vec![0])));
        assert_eq!(part.unwrap(), "Codecs, with 1 units to be written and 0 things to be measured");
        assert_eq!(of([State::ReadOnce, State::Done, open()]).0, Some((2, true, vec![])));
        let lacks = Lacks::of("a", &lane.steps[0], &[unit("Codecs|av1:1", marked())], &All::new());
        assert!(
            lacks.is_open() && lacks.show().contains("1 units have Lean that nobody has held against them"),
            "{}",
            lacks.show()
        );
        assert_eq!(lacks.by_name().into_keys().collect::<Vec<_>>(), [("av1", HELD)]);
        // Where several lanes write a text, they hold the one that measures it: three sentences of ECMA-262 wait for proofs of machine's, and notation goes on with CSS.
        let by = |by: &str| {
            let measured = Measured { entry: "av1".into(), by: Some(by.into()), ..Measured::default() };
            let measured = [("av1".to_string(), [("Codecs".to_string(), measured)].into())].into();
            Lacks::of("a", &lane.steps[0], &[unit("Codecs|av1:1", marked())], &measured).is_open()
        };
        assert_eq!([by("a"), by("b")], [true, false]);
    }
}
