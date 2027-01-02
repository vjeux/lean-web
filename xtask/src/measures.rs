//! What measures each text once it is written, and what of that is still missing (spec 006 FR16). `xtask/measures.toml` has for a text the modules that its Lean is
//! in, its suites and its comparisons. What says how these went is only what commands write: the expectations of a suite (`conformance --update`), and the record of
//! `cargo xtask measure <text>` in `tests/measured/`, which has a number of the Lean and of the inputs that it is about, so that other Lean makes it void.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use std::thread::ScopedJoinHandle;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Cause, Compared, DEPTH, NO_EDITION, NO_TEST, Status, Whole, grouped, is_in};
use processors::in_parallel;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use versions::{DEFAULT_SET, Versions};

use crate::cli::{Args, Verdict};
use crate::coverage::{self, Explains, Listed, State, Texts};
use crate::lanes::{Lanes, Name};
use crate::modules::{self, Module};
use crate::own_suites::OwnSuite;
use crate::repo::Repo;
use crate::same::{self, Same};
use crate::tree::{Finding, Tree};
use crate::{clock, differential, generate, layout, own_comparisons, own_suites, suites};

pub const FILE: &str = "xtask/measures.toml";

/// Where the records are.
const RECORDS: &str = "tests/measured/";
/// The one of an entry that is about mutations, below its name, where those of comparisons are called by these.
const MUTATIONS: &str = "mutations";

/// What begins the reason of a text that nobody has published a suite of, or that nothing does the same as.
const NONE: &str = "none: ";

/// The entries: each by the name of its text, or by a name of its own for texts that are measured together.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(transparent)]
pub struct Measures(BTreeMap<String, Measure>);

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Measure {
    /// The texts that are measured together, by names as in `xtask/lanes.toml`. Without them the entry is for the text that it is called by.
    #[serde(default)]
    texts: Vec<Name>,
    /// The modules that its Lean is in, a prefix for each group of them, `Shaders.Wgsl`: those that a record is about.
    pub lean: Vec<String>,
    /// Every public suite of it, `shaders/cts`, each with how many tests are published, `231,543 cases of …`; or `none: <why>`.
    pub suites: Several,
    /// What it is compared with on inputs that a program makes, `shaders/chromium`, each with what does the same there, and with how many cases at least where these
    /// are fewer than `LEAST`: `200 streams, for each takes a minute: …`; or `none: <why>`.
    pub comparisons: Several,
    /// The suites and comparisons that need another text too, each with that text: they are asked for when that is written.
    #[serde(default)]
    pub after: BTreeMap<String, String>,
    /// The lane that measures it, where several write its text (spec 006 FR16). Without one it is whoever writes the text.
    #[serde(default)]
    by: Option<String>,
    /// The suites and comparisons that another lane does, each with that lane: what it needs is that lane's work.
    #[serde(default, rename = "by-lane")]
    by_lane: BTreeMap<String, String>,
}

/// The lane whose work it is when a run of test262 ends at the limit of its steps, whatever text it is about: how many steps an answer takes is the machine's.
const OF_STEPS: &str = "machine";

/// Names, each with what it is, or the reason why there is none.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(untagged)]
pub enum Several {
    None(String),
    Named(BTreeMap<String, String>),
}

impl Several {
    pub fn named(&self) -> impl Iterator<Item = (&String, &String)> {
        let named = if let Several::Named(named) = self { Some(named) } else { None };
        named.into_iter().flatten()
    }

    fn why_none(&self) -> Option<&str> {
        match self {
            Several::None(why) => why.strip_prefix(NONE).map(str::trim).filter(|why| !why.is_empty()),
            Several::Named(_) => None,
        }
    }
}

impl Measures {
    pub fn read(text: &str) -> Result<Measures> {
        let measures: Measures = toml::from_str(text).with_context(|| format!("reading {FILE}"))?;
        for (text, measure) in &measures.0 {
            ensure!(!measure.lean.is_empty(), "{FILE}: {text} does not say which modules its Lean is in");
            for (what, own) in [("suites", &measure.suites), ("comparisons", &measure.comparisons)] {
                let is_said =
                    own.named().next().is_some() && own.named().all(|(_, what)| !what.trim().is_empty());
                ensure!(
                    is_said || own.why_none().is_some(),
                    "{FILE}: {text}: `{what}` has names, each with what it is, or says why there is none: `{NONE}<why>`"
                );
            }
            for (suite, what) in measure.suites.named() {
                ensure!(
                    number_at_the_start(what).is_some(),
                    "{FILE}: {text}: {suite} begins with how many tests are published, `231,543 cases of …`"
                );
                // `test262/built-ins`, `wpt/html/canvas` and `crypto/cavp/sha2`: what stands behind the name of the suite.
                let slice = layout::uncalled(suite).1.split_once('/').map_or("", |(_, rest)| rest);
                ensure!(
                    slice.split('/').count() <= DEPTH,
                    "{FILE}: {text}: {suite} is more than {DEPTH} directories deep"
                );
            }
            let names: BTreeSet<&String> = measure.names().collect();
            if let Some(other) =
                measure.after.keys().chain(measure.by_lane.keys()).find(|name| !names.contains(name))
            {
                bail!("{FILE}: {text} has no suite and no comparison `{other}` that could wait");
            }
        }
        Ok(measures)
    }

    /// The modules that the Lean of a text is in, where it has an entry.
    pub fn lean_of(&self, text: &str, subsystem: &str) -> Option<&[String]> {
        self.get(text, subsystem).map(|(_, measure)| &measure.lean[..])
    }

    /// Those of a checkout; none from before there was such a file.
    pub fn of(tree: &Tree) -> Result<Option<Measures>> {
        tree.files.get(FILE).map(|text| Measures::read(text)).transpose()
    }

    /// Every name of every entry, with that entry.
    fn each(&self) -> impl Iterator<Item = (Name, (&String, &Measure))> {
        self.0.iter().flat_map(|(entry, measure)| {
            let own = match &measure.texts[..] {
                [] => vec![Name::from(entry.clone())],
                own => own.to_vec(),
            };
            own.into_iter().map(move |name| (name, (entry, measure)))
        })
    }

    /// What the entry of a text is called, or of what is one subsystem's of it.
    pub fn entry_of(&self, text: &str, subsystem: &str) -> Option<&str> {
        self.get(text, subsystem).map(|(entry, _)| entry.as_str())
    }

    /// The lanes whose entry it is: the one that it names, or else whoever writes its texts. None of them signs what it says of its own Lean.
    pub fn lanes_of(&self, entry: &str, lanes: &Lanes, texts: &Texts) -> BTreeSet<String> {
        let is_its =
            |(text, subsystem): &(&str, &str)| self.get(text, subsystem).is_some_and(|(own, _)| own == entry);
        self.lanes_by(entry, lanes, &texts.names().filter(is_its).collect::<Vec<_>>())
    }

    /// The same for an entry of which somebody knows the texts.
    fn lanes_by(&self, entry: &str, lanes: &Lanes, texts: &[(&str, &str)]) -> BTreeSet<String> {
        let by = self.0.get(entry).and_then(|own| own.by.clone());
        let others = texts.iter().flat_map(|(text, subsystem)| lanes.of_text(text, subsystem));
        by.into_iter().chain(others.map(str::to_string)).collect()
    }

    /// Every entry by its name.
    pub fn entries(&self) -> impl Iterator<Item = (&str, &Measure)> {
        self.0.iter().map(|(name, measure)| (name.as_str(), measure))
    }

    /// An entry by its name.
    pub fn get_entry(&self, name: &str) -> Result<&Measure> {
        let all = || self.0.keys().map(String::as_str).collect::<Vec<_>>().join(", ");
        self.0.get(name).with_context(|| format!("{FILE} has no `{name}`: there are {}", all()))
    }

    /// The entry of a text, or of what is one subsystem's of it, with its name. One that names the text itself comes before one for many.
    fn get(&self, text: &str, subsystem: &str) -> Option<(&String, &Measure)> {
        let own = |is_one: bool| {
            self.each().find(|(name, _)| name.is_one() == is_one && name.is_for(text, subsystem))
        };
        own(true).or_else(|| own(false)).map(|(_, entry)| entry)
    }

    /// The texts that something of these texts waits for.
    pub fn waited_for<'a>(&'a self, texts: impl Iterator<Item = (&'a str, &'a str)>) -> BTreeSet<&'a str> {
        let own = texts.filter_map(|(text, subsystem)| self.get(text, subsystem));
        own.flat_map(|(_, measure)| measure.after.values()).map(String::as_str).collect()
    }

    /// The entries of which a lane does something, whoever writes their texts: what `by` and `by-lane` say, and for one lane every entry that test262 measures, for what ends at the limit of its
    /// steps there is its work.
    pub fn done_by(&self, lane: &str) -> BTreeSet<&str> {
        let is_of_it = |measure: &Measure| {
            let is_named =
                measure.by.as_deref() == Some(lane) || measure.by_lane.values().any(|own| own == lane);
            is_named || lane == OF_STEPS && measure.suites.named().any(|(name, _)| is_in(name, TEST262))
        };
        self.0.iter().filter(|(_, measure)| is_of_it(measure)).map(|(entry, _)| entry.as_str()).collect()
    }

    /// Every suite that an entry names, with what it is.
    fn suites(&self) -> impl Iterator<Item = (&String, &String)> {
        self.0.values().flat_map(|measure| measure.suites.named())
    }

    /// What each entry is asked for: its suites with how many tests these have, its comparisons, what of both waits for which text, and the modules that a record is
    /// about.
    pub fn asked(&self) -> Asked {
        let of = |(entry, measure): (&String, &Measure)| {
            let what = |(name, what): (&String, &String)| {
                let after = measure.after.get(name).cloned();
                (name.clone(), (number_at_the_start(what).unwrap_or(0), after))
            };
            let modules = measure.lean.iter().map(|start| (format!("{MODULES}{start}"), (0, None)));
            let named = measure.suites.named().chain(measure.comparisons.named());
            (entry.clone(), named.map(what).chain(modules).collect())
        };
        self.0.iter().map(of).collect()
    }

    /// What is wrong with the lanes that entries name, held against the order of the lanes: one that is none, and a text that several lanes write when its entry does not say
    /// which of them measures it. `texts` has every text, each with a subsystem.
    fn wrong_lanes(&self, lanes: &Lanes, texts: &BTreeSet<(&str, &str)>) -> Vec<String> {
        let mut found = Vec::new();
        let of_each = self.texts_of_each(texts);
        for (entry, measure) in &self.0 {
            for lane in measure.by.iter().chain(measure.by_lane.values()) {
                if !lanes.is_writing(lane) {
                    found.push(format!("{entry}: `{lane}` is no lane that writes texts"));
                }
            }
            let own = of_each.get(entry.as_str()).into_iter().flatten();
            let mut several = own.map(|(text, subsystem)| lanes.of_text(text, subsystem));
            let several = measure.by.is_none().then(|| several.find(|own| own.len() > 1)).flatten();
            if let Some(several) = several {
                found.push(format!(
                    "{entry}: {} write it, so `by` has to say who measures it",
                    several.join(" and ")
                ));
            }
        }
        found
    }

    /// The texts that each entry is for, each with a subsystem: every text is looked for among all names once, and not once for each entry.
    fn texts_of_each<'t>(
        &self,
        texts: &BTreeSet<(&'t str, &'t str)>,
    ) -> BTreeMap<&str, Vec<(&'t str, &'t str)>> {
        let mut found: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new();
        for (text, subsystem) in texts {
            if let Some((entry, _)) = self.get(text, subsystem) {
                found.entry(entry).or_default().push((text, subsystem));
            }
        }
        found
    }

    /// All that is wrong with the entries, held against the texts, the lanes and the modules of this checkout. No suite is asked for that.
    pub fn all_wrong(&self, repo: &Repo, texts: &Texts, lanes: &Lanes) -> Result<Vec<Finding>> {
        let names = texts.names().collect();
        let modules = modules::load(repo)?;
        let mut wrong = self.wrong(&modules, &names);
        wrong.extend(self.wrong_lanes(lanes, &names));
        let mut found: Vec<Finding> =
            wrong.into_iter().map(|what| Finding::new(FILE, 0, format!("{what} (spec 006 FR16)"))).collect();
        // What each entry has signed, with whose it is. Whoever asks what comes next waits for this, so all of it is done side by side.
        let entries: Vec<&String> = self.0.keys().collect();
        let of_each = self.texts_of_each(&names);
        let of_all: Vec<(Same, BTreeSet<String>)> = in_parallel(&entries, |entry| {
            let own = of_each.get(entry.as_str()).map_or(&[][..], Vec::as_slice);
            anyhow::Ok((Same::of(repo, entry)?, self.lanes_by(entry, lanes, own)))
        })
        .into_iter()
        .collect::<Result<_>>()?;
        let numbered: Vec<usize> = (0..entries.len()).collect();
        let too_many = in_parallel(&numbered, |i| -> Result<_> {
            let (entry, (same, own)) = (entries[*i], &of_all[*i]);
            let Some(record) = mutated_of(repo, entry)? else { return Ok(None) };
            let mut signed = same.signed(own).len();
            if record.same > signed {
                signed = self.signed_about(entry, &modules, &of_all);
            }
            Ok(too_many_signed(entry, &record, signed))
        });
        for own in too_many {
            found.extend(own?);
        }
        Ok(found)
    }

    /// How many lines other lanes have signed that are about the Lean of an entry, in whichever file they stand: one in that of another entry with the same module counts for both, as `mutate` counts it.
    fn signed_about(&self, entry: &str, modules: &[Module], of: &[(Same, BTreeSet<String>)]) -> usize {
        let is_own = |module: &&Module| self.0[entry].lean.iter().any(|start| is_within(&module.name, start));
        let own = modules.iter().filter(is_own).flat_map(|module| units::marks::Declared::of(&module.text));
        let own: BTreeSet<String> = own.map(|declared| declared.name).collect();
        let signed = of.iter().flat_map(|(same, lanes)| same.signed(lanes));
        let signed: BTreeSet<&str> =
            signed.filter(|name| own.contains(name.rsplit_once(' ').map_or(*name, |(of, _)| of))).collect();
        signed.len()
    }

    /// What is wrong with the names, held against the texts, each with a subsystem, and the modules that there are.
    fn wrong(&self, modules: &[Module], texts: &BTreeSet<(&str, &str)>) -> Vec<String> {
        let mut found = Vec::new();
        let mut seen = BTreeSet::new();
        for (name, (entry, _)) in self.each() {
            if !texts.iter().any(|(text, subsystem)| name.is_for(text, subsystem)) {
                found.push(format!("{entry}: `{name}` is no text that `cargo xtask coverage` prints"));
            }
            if !seen.insert(name.to_string()) {
                found.push(format!("{entry}: `{name}` has another entry too"));
            }
        }
        let of_each = self.texts_of_each(texts);
        for (entry, measure) in &self.0 {
            let is_none = |start: &&String| !modules.iter().any(|module| is_within(&module.name, start));
            found.extend(
                measure.lean.iter().filter(is_none).map(|start| format!("{entry}: no module `{start}`")),
            );
            let own: Vec<&str> =
                of_each.get(entry.as_str()).into_iter().flatten().map(|(text, _)| *text).collect();
            for (name, after) in &measure.after {
                if own.contains(&after.as_str()) || !texts.iter().any(|(text, _)| text == after) {
                    found.push(format!("{entry}: {name} waits for `{after}`, which is no other text"));
                }
            }
        }
        found
    }
}

/// A record of mutations that counts more of them as signed than other lanes have signed lines of.
fn too_many_signed(entry: &str, record: &Mutated, signed: usize) -> Option<Finding> {
    let why = format!(
        "counts {} mutations as signed, and other lanes have signed {signed} lines about its Lean (spec 004 FR13)",
        record.same
    );
    (record.same > signed).then(|| Finding::new(&format!("{RECORDS}{entry}/{MUTATIONS}.toml"), 0, why))
}

/// What each entry is asked for, by the names of its suites and comparisons: how many tests or cases, and the text that one waits for. Its modules are there as
/// `modules <start>`.
pub type Asked = BTreeMap<String, BTreeMap<String, (usize, Option<String>)>>;

const MODULES: &str = "modules ";

/// What an entry asked for at one commit and does not any more at another: a suite or a comparison that is gone, that has fewer tests, or that waits for a text, and
/// modules whose change made a record void. Who is to be measured does not decide that (spec 006 FR16).
pub fn less_asked(before: &Asked, now: &Asked) -> Vec<String> {
    let mut found = Vec::new();
    for (entry, was) in before {
        for (name, (number, after)) in was {
            // An entry can be put together with others under a new name, and name more modules by the one around them.
            let is_it = |own: &&String| match (name.strip_prefix(MODULES), own.strip_prefix(MODULES)) {
                (Some(start), Some(around)) => is_within(start, around),
                _ => *own == name,
            };
            let of = |own: &'_ BTreeMap<String, (usize, Option<String>)>| {
                own.iter().find(|(own, _)| is_it(own)).map(|(_, asked)| asked.clone())
            };
            let is_now = now.get(entry).and_then(of).or_else(|| now.values().find_map(of));
            found.extend(match &is_now {
                None => Some(format!("{entry} is not asked for {name} any more")),
                Some((now, _)) if now < number => Some(format!(
                    "{entry} is asked for {} of {name}, and was for {}",
                    grouped(*now),
                    grouped(*number)
                )),
                Some((_, later)) if later != after && later.is_some() => Some(format!(
                    "{entry} is not asked for {name} before `{}` is written",
                    later.as_deref().unwrap_or_default()
                )),
                Some(_) => None,
            });
        }
    }
    found
}

impl Measure {
    /// Every suite and comparison.
    pub fn names(&self) -> impl Iterator<Item = &String> {
        self.suites.named().chain(self.comparisons.named()).map(|(name, _)| name)
    }
}

pub fn is_within(module: &str, start: &str) -> bool {
    module.strip_prefix(start).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// The number that the text of an entry begins with: `231,543 cases of …`.
fn number_at_the_start(text: &str) -> Option<usize> {
    let end = text.find(|c: char| !c.is_ascii_digit() && c != ',').unwrap_or(text.len());
    text[..end].replace(',', "").parse().ok()
}

/// What a text still needs to be through besides its units.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Lack {
    /// Nobody has said what measures it.
    Nothing,
    /// A suite or a comparison that no crate has yet, with what it is.
    NotBuilt { name: String, what: String },
    /// A suite whose runs nobody knows here: something that it reads is not there.
    NotKnown { name: String, why: String },
    /// Runs of a suite that do not pass and that nothing explains, those that nobody asks for among them.
    Runs { name: String, open: Open },
    /// A comparison without a record, or with one of other Lean.
    NotCompared { name: String, is_void: bool },
    /// One with fewer cases than its entry asks for.
    TooFew { name: String, cases: usize, least: usize },
    /// Cases of a comparison that differ and that nothing explains.
    Differs { name: String, cases: usize },
    /// No mutation of its Lean was tried, or some of other Lean.
    NotMutated { is_void: bool },
    /// Mutations that nothing notices, and that nobody has said why nobody can tell from the original.
    NotNoticed { open: usize, all: usize },
}

/// How far a suite is, or a slice of one, of all that is published of it.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Open {
    /// How many runs there are, or are published when that is more.
    pub all: usize,
    /// How many of them do not pass and are not explained.
    pub open: usize,
    /// How many of these are asked for: they are in a slice that runs, and no list leaves them out.
    pub asked: usize,
    /// How many of the open ones end at the limit of their steps, in test262: those are one lane's work, whatever text they are about.
    #[serde(default)]
    pub of_steps: usize,
    /// What they say, the most first.
    pub most: Vec<(String, usize)>,
}

/// How far what a lack is about has come; the greater one is further. First what is not there yet, what is there and has not run, and what is left when it runs. Then
/// how many runs pass or are explained, so that whoever runs more is never behind; and then how many are asked for.
pub type Progress = (usize, i64, i64);

impl Lack {
    pub fn progress(&self) -> Progress {
        let number = |count: usize| i64::try_from(count).unwrap_or(i64::MAX);
        match self {
            Lack::Nothing => (0, 0, 0),
            Lack::NotBuilt { .. } => (1, 0, 0),
            Lack::NotKnown { .. }
            | Lack::NotCompared { is_void: false, .. }
            | Lack::NotMutated { is_void: false } => (2, 0, 0),
            Lack::NotCompared { is_void: true, .. } | Lack::NotMutated { is_void: true } => (3, 0, 0),
            Lack::TooFew { cases, .. } => (3, number(*cases), 0),
            Lack::Runs { open: Open { all, open, asked, .. }, .. } => {
                (4, number(*all) - number(*open), number(*asked))
            }
            Lack::Differs { cases, .. } => (4, -number(*cases), 0),
            Lack::NotNoticed { open, all } => (4, number(*all) - number(*open), 0),
        }
    }

    /// The suite or the comparison that it is about.
    pub fn name(&self) -> Option<&str> {
        match self {
            Lack::Nothing => None,
            Lack::NotBuilt { name, .. }
            | Lack::NotKnown { name, .. }
            | Lack::Runs { name, .. }
            | Lack::NotCompared { name, .. }
            | Lack::TooFew { name, .. }
            | Lack::Differs { name, .. } => Some(name),
            Lack::NotMutated { .. } | Lack::NotNoticed { .. } => Some(MUTATIONS),
        }
    }
}

impl std::fmt::Display for Lack {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Lack::Nothing => write!(f, "nobody has said what measures it: an entry in {FILE}"),
            Lack::NotBuilt { name, what } => write!(f, "{name}: it is to be built: {what}"),
            Lack::NotKnown { name, why } => write!(f, "{name}: {why}"),
            Lack::Runs { name, open: Open { all, open, most, .. } } => {
                write!(
                    f,
                    "{name}: {} of {} runs do not pass and nothing explains them",
                    grouped(*open),
                    grouped(*all)
                )?;
                most.iter().try_for_each(|(what, runs)| write!(f, "\n        {:>8}  {what}", grouped(*runs)))
            }
            Lack::NotCompared { name, is_void: false } => write!(f, "{name}: nobody has compared it"),
            Lack::NotCompared { name, is_void: true } => {
                write!(f, "{name}: its Lean or an input is another one since it was compared")
            }
            Lack::TooFew { name, cases, least } => {
                write!(
                    f,
                    "{name}: it was compared on {} cases, and {} is the least",
                    grouped(*cases),
                    grouped(*least)
                )
            }
            Lack::Differs { name, cases } => {
                write!(f, "{name}: {} cases differ and nothing explains them", grouped(*cases))
            }
            Lack::NotMutated { is_void: false } => {
                write!(f, "{MUTATIONS}: nobody has tried one of its Lean (spec 004 FR13)")
            }
            Lack::NotMutated { is_void: true } => {
                write!(f, "{MUTATIONS}: its Lean or an input is another one since they were tried")
            }
            Lack::NotNoticed { open, all } => {
                write!(f, "{MUTATIONS}: {} of {} are noticed by nothing", grouped(*open), grouped(*all))
            }
        }
    }
}

/// What a text lacks, with what waits for another text, and what it has none of.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Measured {
    /// The name of its entry, or its own when it has none.
    pub entry: String,
    pub lacks: Vec<Lack>,
    /// Which lanes do what it lacks, by the names of the suites and comparisons: what stands here holds these lanes and no others, and what does not, whoever writes the
    /// text.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub whose: BTreeMap<String, BTreeSet<String>>,
    /// The lane that measures it, where several write its text: what nobody has held against its sentences holds that one alone.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub by: Option<String>,
    /// The comparisons that found nothing on other Lean than this, or with other inputs: they are to be done again before anybody calls the text through, and nobody waits for that.
    #[serde(default)]
    pub again: Vec<String>,
    /// What it lacks as well, and is not asked for until another text is written: each with that text.
    #[serde(default)]
    pub later: Vec<(Lack, String)>,
    /// Why it has no suites, or no comparisons.
    #[serde(default)]
    pub none: Vec<String>,
    /// What it lacks of its mutations. It isn't through without them, and they hold no lane while `cargo xtask mutate` is to be built.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mutations: Option<Lack>,
}

impl Measured {
    /// How far everything is that is lacking, by its name, the mutations too: they hold no lane, and who builds what tries them says so like the one who builds a suite. A suite and a
    /// comparison can have the same name, as `images/png` has both: each of them counts, and the one that is less far stands first.
    pub fn by_name(&self) -> BTreeMap<&str, Vec<Progress>> {
        let mut found: BTreeMap<&str, Vec<Progress>> = BTreeMap::new();
        for lack in self.lacks.iter().chain(&self.mutations) {
            found.entry(lack.name().unwrap_or_default()).or_default().push(lack.progress());
        }
        found.values_mut().for_each(|own| own.sort_unstable());
        found
    }

    /// What a lane has to do of it, and what it lacks that others do, each with these. Runs of a suite that end at the limit of their steps are one lane's; the others of
    /// that suite are not.
    pub fn of_lane(&self, lane: &str) -> (Vec<&Lack>, Vec<(&Lack, String)>) {
        let (mut own, mut others) = (Vec::new(), Vec::new());
        for lack in &self.lacks {
            let whose = self.whose.get(lack.name().unwrap_or_default());
            match whose.filter(|whose| !whose.contains(lane)) {
                Some(whose) => others.push((lack, whose.iter().cloned().collect::<Vec<_>>().join(" and "))),
                None => own.push(lack),
            }
        }
        (own, others)
    }
}

/// Whether a run that does not pass is as it is meant to be. A wrong answer can be one that the suite has against the text, by a row of the page of the disagreements. A
/// test that was not run is left out since it is none, since no edition has what it is about, or by a decision; what the Lean cannot do yet is left out by a decision
/// alone. One that ends in a crash, or at a limit, is ours whatever explains it.
fn is_meant(cause: &Cause, is_explained: &dyn Fn(&Cause) -> bool) -> bool {
    let by = cause.explained.as_deref().unwrap_or_default();
    let is_a_row = coverage::row_of(by).is_some();
    match cause.status {
        Status::Fail => is_explained(cause),
        Status::Skip if cause.why.starts_with("unsupported") => {
            is_explained(cause) && !is_a_row && ![NO_EDITION, NO_TEST].contains(&by)
        }
        Status::Skip => is_explained(cause) && !is_a_row,
        Status::Pass | Status::Crash | Status::Timeout => false,
    }
}

/// Every run of each suite that is there and that an entry names, or why nobody knows them.
pub type Suites = BTreeMap<String, Result<Whole, String>>;

/// What is known of the suites and the comparisons of a checkout, by their names.
#[derive(Clone, Debug, Default)]
struct There {
    suites: Suites,
    /// Every comparison with the inputs that it reads, each with its version and hash.
    comparisons: BTreeMap<String, BTreeMap<String, String>>,
    /// The records, by the comparison below its entry.
    records: BTreeMap<String, Record>,
    /// Those of mutations, by their entry.
    mutated: BTreeMap<String, Mutated>,
    /// Every input that such a record names, with its version and hash now.
    inputs: BTreeMap<String, String>,
}

/// Ask every suite that is there and that an entry names for all that it has: only a suite knows what its expectations do not say.
fn ask(repo: &Repo, tree: &Tree, measures: &Measures) -> Result<Suites> {
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(DEFAULT_SET)?;
    let is_asked = |suite: &str| measures.suites().any(|(name, _)| is_in(name, suite));
    let own: Vec<OwnSuite> =
        own_suites::all(tree)?.into_iter().filter(|suite| is_asked(&suite.name)).collect();
    std::thread::scope(|scope| {
        let mut all: Vec<_> = own
            .iter()
            .map(|suite| (suite.name.clone(), scope.spawn(|| suite.whole(repo, tree, set))))
            .collect();
        if is_asked(TEST262) {
            all.push((TEST262.to_string(), scope.spawn(|| suites::whole(repo, set))));
        }
        let of = |(name, whole): (String, ScopedJoinHandle<'_, Result<Whole>>)| {
            (name, whole.join().expect("no thread panicked").map_err(|why| format!("{why:#}")))
        };
        Ok(all.into_iter().map(of).collect())
    })
}

/// The suite of the main project.
const TEST262: &str = "test262";

impl There {
    fn of(tree: &Tree, suites: Suites) -> Result<There> {
        let own = comparisons(tree)?.into_iter().map(|(name, inputs)| Ok((name, inputs_of(tree, &inputs)?)));
        let (records, mutated) = (records(tree)?, mutated(tree)?);
        let named: BTreeSet<String> = mutated.values().flat_map(|own| own.inputs.keys().cloned()).collect();
        let inputs = inputs_of(tree, &named.into_iter().collect::<Vec<_>>())?;
        Ok(There { suites, comparisons: own.collect::<Result<_>>()?, records, mutated, inputs })
    }

    /// What is open of a suite or of a slice of one, of which so many tests are published; none when no crate has the suite. `longer` are the slices of it that other
    /// entries have for themselves: `test262/built-ins/Temporal` is no part of `test262`.
    fn open(
        &self,
        name: &str,
        published: usize,
        longer: &[&String],
        is_explained: &dyn Fn(&Cause) -> bool,
    ) -> Option<Result<Open, String>> {
        let (suite, whole) = self.suites.iter().find(|(suite, _)| is_in(name, suite))?;
        let whole = match whole {
            Ok(whole) => whole,
            Err(why) => return Some(Err(why.clone())),
        };
        let is_own = |place: &str| {
            let place = format!("{suite}/{place}");
            is_in(&place, name) && !longer.iter().any(|other| is_in(&place, other))
        };
        let passing: usize =
            whole.passing.iter().filter(|(place, _)| is_own(place)).map(|(_, runs)| runs).sum();
        let mut found = Open { all: passing, asked: passing, ..Open::default() };
        let mut by_what: BTreeMap<String, usize> = BTreeMap::new();
        for (_, cause, runs) in whole.others.iter().filter(|(place, ..)| is_own(place)) {
            found.all += runs;
            // What is on a list of tests that are not run says so by itself, and an answer that is missing comes from the Lean.
            let is_asked = cause.status != Status::Skip || cause.why.starts_with("unsupported");
            if is_meant(cause, is_explained) {
                found.asked += runs;
                continue;
            }
            found.asked += if is_asked { *runs } else { 0 };
            found.open += runs;
            if suite == TEST262 && cause.status == Status::Timeout {
                found.of_steps += runs;
            }
            *by_what.entry(cause.to_string()).or_default() += runs;
        }
        if let Some(missing) = published.checked_sub(found.all).filter(|missing| *missing > 0) {
            let what = format!(
                "the suite has {} of the {} that are published",
                grouped(found.all),
                grouped(published)
            );
            by_what.insert(what, missing);
            found.open += missing;
            found.all = published;
        }
        found.most = by_what.into_iter().collect();
        found.most.sort_by_key(|(_, runs)| std::cmp::Reverse(*runs));
        found.most.truncate(MOST);
        Some(Ok(found))
    }
}

/// Every comparison that somebody has built, with the names of the inputs that it reads.
pub fn comparisons(tree: &Tree) -> Result<BTreeMap<String, Vec<String>>> {
    let mut found = BTreeMap::new();
    for (name, inputs) in differential::OWN {
        found.insert(name.to_string(), inputs.iter().map(ToString::to_string).collect());
    }
    found
        .extend(own_comparisons::all(tree)?.into_iter().map(|own| (own.name.clone(), own.inputs().to_vec())));
    Ok(found)
}

/// The version and the hash of each of these inputs, by the pins of a tree.
pub fn inputs_of(tree: &Tree, names: &[String]) -> Result<BTreeMap<String, String>> {
    let file = |name: &str| tree.files.get(name).with_context(|| format!("no {name}"));
    let (Ok(pins), Ok(sets)) = (file("external.toml"), file("versions.toml")) else {
        return Ok(BTreeMap::new());
    };
    let versions = Versions::parse(Path::new(""), pins, sets)?;
    let set = versions.set(DEFAULT_SET)?;
    let own = set.picks().filter(|(input, ..)| names.iter().any(|name| name == input));
    Ok(own.map(|(input, version, pin)| (input.to_string(), format!("{version} {}", pin.hash))).collect())
}

/// The record of a comparison, `tests/measured/<text>/<name>.toml`: `cargo xtask measure` writes it and nobody else.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    /// A number of the Lean that it is about.
    pub lean: String,
    /// The inputs that it read, each with its version and hash.
    pub inputs: BTreeMap<String, String>,
    pub seed: String,
    pub seconds: u64,
    pub cases: usize,
    /// How many of them differ and are not explained.
    pub differ: usize,
    /// How many differ for a reason that is written down, and how many such reasons there are, 0 too. A record from before Dec 31 2026 doesn't say.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub known: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kinds: Option<usize>,
    /// Of how many such reasons the cases stay away, where they do.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub without: Option<usize>,
    /// When that was, in seconds since 1970.
    pub time: i64,
}

impl Record {
    /// How it went, which is never said without how many cases are known.
    fn shown(&self) -> String {
        match (self.known, self.kinds) {
            (Some(known), Some(kinds)) => {
                let without = self.without.unwrap_or(0);
                Compared { cases: self.cases, differ: self.differ, known, kinds, without }.shown()
            }
            _ => format!("{} of them differ, and nobody has said how many are known", grouped(self.differ)),
        }
    }
}

/// A number of the Lean of an entry as it is here.
pub fn number_of(repo: &Repo, measure: &Measure) -> Result<String> {
    Ok(number_of_lean(&modules::load(repo)?, &measure.lean))
}

/// What the suites and comparisons of an entry read that a crate has, each input with its version and hash.
pub fn inputs_that_are_read(tree: &Tree, measure: &Measure) -> Result<BTreeMap<String, String>> {
    let (suites, comparisons) = (own_suites::all(tree)?, own_comparisons::all(tree)?);
    let suites =
        suites.iter().filter(|suite| measure.suites.named().any(|(name, _)| is_in(name, &suite.name)));
    let comparisons =
        comparisons.iter().filter(|own| measure.comparisons.named().any(|(name, _)| *name == own.name));
    let names = suites.flat_map(|own| own.inputs().to_vec());
    let names: BTreeSet<String> = names.chain(comparisons.flat_map(|own| own.inputs().to_vec())).collect();
    inputs_of(tree, &names.into_iter().collect::<Vec<_>>())
}

pub fn now() -> Result<i64> {
    Ok(i64::try_from(clock::seconds()?)?)
}

/// Write the record of an entry's mutations, and say where that is.
pub fn write_mutated(repo: &Repo, entry: &str, record: &Mutated) -> Result<String> {
    let file = format!("{RECORDS}{entry}/{MUTATIONS}.toml");
    let path = repo.path(&file);
    std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
    let head = format!("# Written by `cargo xtask mutate {entry}` (spec 004 FR13), and by nobody else.\n");
    std::fs::write(&path, head + &toml::to_string(record)?).with_context(|| format!("writing {file}"))?;
    let all: usize = record.places.values().sum();
    Ok(format!("{entry}: {} changes, {} that nothing notices: {file}", grouped(all), grouped(record.open())))
}

/// The entry that a record is of, by its path.
pub fn entry_of_a_record(path: &str) -> Option<&str> {
    path.strip_prefix(RECORDS)?.split_once('/').map(|(entry, _)| entry)
}

/// The record of an entry's mutations, where there is one.
pub fn mutated_of(repo: &Repo, entry: &str) -> Result<Option<Mutated>> {
    let file = format!("{RECORDS}{entry}/{MUTATIONS}.toml");
    match std::fs::read_to_string(repo.path(&file)) {
        Ok(text) => Ok(Some(toml::from_str(&text).with_context(|| format!("reading {file}"))?)),
        Err(why) if why.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(why) => Err(why).with_context(|| format!("reading {file}")),
    }
}

impl Mutated {
    /// How many nothing notices, without those that nobody can tell from the original and those that only theorems could see.
    pub fn open(&self) -> usize {
        self.waits + self.not_reached + self.survived
    }
}

/// The record of an entry's mutations, `tests/measured/<entry>/mutations.toml` (spec 004 FR13): `cargo xtask mutate` writes it and nobody else.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Mutated {
    /// A number of the Lean that it is about.
    pub lean: String,
    /// What the runs read that were asked, each with its version and hash.
    pub inputs: BTreeMap<String, String>,
    pub seed: String,
    /// How many single mutations there are of each kind of FR13, 0 too: a kind that nobody has looked for isn't there.
    pub places: BTreeMap<String, usize>,
    /// How many of them are no program: the Lean with them doesn't type. Nothing was asked of these, and nothing has noticed them.
    pub broken: usize,
    /// How many each suite and comparison noticed, the first that did.
    pub noticed: BTreeMap<String, usize>,
    /// How many have a line that says why nobody can tell them from the original (`same.rs`): one that a second agent has signed, and one that waits for that.
    pub same: usize,
    #[serde(default)]
    pub waits: usize,
    /// How many others are in definitions that only theorems use, so that no run comes to them: what the theorems see of these is a campaign of its own (spec 005 FR13).
    #[serde(default)]
    pub of_theorems: usize,
    /// How many no run comes to, and how many some do and none notices, without all of those.
    pub not_reached: usize,
    pub survived: usize,
    /// When that was, in seconds since 1970.
    pub time: i64,
}

/// The records of a checkout, by the name of the comparison below that of the text.
fn records(tree: &Tree) -> Result<BTreeMap<String, Record>> {
    let own = tree.files.iter().filter_map(|(path, text)| {
        Some((path, path.strip_prefix(RECORDS)?.strip_suffix(".toml")?.to_string(), text))
    });
    let is_of_mutations =
        |path: &str| [same::FILE, "mutations.toml"].contains(&path.rsplit('/').next().unwrap_or_default());
    own.filter(|(path, ..)| !is_of_mutations(path))
        .map(|(path, name, text)| {
            Ok((name, toml::from_str(text).with_context(|| format!("reading {path}"))?))
        })
        .collect()
}

/// The records of mutations in a checkout, by their entries, for the report of a release.
pub fn all_mutated(tree: &Tree) -> Result<BTreeMap<String, Mutated>> {
    mutated(tree)
}

/// The records of mutations in a checkout, by their entries.
fn mutated(tree: &Tree) -> Result<BTreeMap<String, Mutated>> {
    let end = format!("/{MUTATIONS}.toml");
    let own = tree
        .files
        .iter()
        .filter_map(|(path, text)| Some((path, path.strip_prefix(RECORDS)?.strip_suffix(&end)?, text)));
    own.map(|(path, entry, text)| {
        Ok((entry.to_string(), toml::from_str(text).with_context(|| format!("reading {path}"))?))
    })
    .collect()
}

/// How long a comparison looks at least for a record of it to count, and at how many cases where its entry does not say how many.
const SECONDS: u64 = 600;
const LEAST: usize = 10_000;

/// `cargo xtask measure`: compare a text with what does the same, and write down how that went, for `next` and `units-first`. Without a text it says what is wrong
/// with the entries.
pub fn measure(repo: &Repo, args: &Args) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let measures = Measures::of(&tree)?.with_context(|| format!("no {FILE}"))?;
    let names = &args.positional;
    for name in names {
        let all = || measures.0.keys().map(String::as_str).collect::<Vec<_>>().join(", ");
        ensure!(measures.0.contains_key(name), "{FILE} has no `{name}`: there are {}", all());
    }
    let built = comparisons(&tree)?;
    let mut verdict = Verdict::Pass;
    for name in names {
        let measure = &measures.0[name];
        for (comparison, what) in chosen(name, measure, args.value("only"))? {
            let Some(inputs) = built.get(comparison) else {
                println!("{name}: {comparison} is to be built: {what}");
                verdict = Verdict::Fail;
                continue;
            };
            let record = compared(repo, &tree, measure, comparison, inputs)?;
            let file = format!("{RECORDS}{name}/{comparison}.toml");
            let path = repo.path(&file);
            std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
            let text = format!(
                "# Written by `cargo xtask measure {name}` (spec 006 FR16), and by nobody else.\n{}",
                toml::to_string(&record)?
            );
            std::fs::write(&path, text).with_context(|| format!("writing {file}"))?;
            println!("{name}: {} cases with {comparison}, {}: {file}", grouped(record.cases), record.shown());
            if record.differ > 0 {
                verdict = Verdict::Fail;
            }
        }
    }
    Ok(verdict)
}

/// The comparisons of an entry, or the one of them that is asked for.
fn chosen<'a>(name: &str, measure: &'a Measure, only: Option<&str>) -> Result<Vec<(&'a String, &'a String)>> {
    let mut all: Vec<_> = measure.comparisons.named().collect();
    if let Some(only) = only {
        let known = all.iter().map(|(own, _)| own.as_str()).collect::<Vec<_>>().join(", ");
        all.retain(|(own, _)| *own == only);
        ensure!(!all.is_empty(), "`{name}` has no comparison `{only}`: there are {known}");
    }
    Ok(all)
}

/// Compare for as long as a record asks for.
fn compared(repo: &Repo, tree: &Tree, measure: &Measure, name: &str, inputs: &[String]) -> Result<Record> {
    generate::write_silently(repo)?;
    let lean = number_of_lean(&modules::load(repo)?, &measure.lean);
    Compared::forget(&repo.root)?;
    let (seed, seconds) = (differential::now()?, SECONDS.to_string());
    match own_comparisons::is_name(name) {
        true => own_comparisons::find(repo, name)?.run(
            repo,
            DEFAULT_SET,
            &["--seed", &seed, "--seconds", &seconds],
        )?,
        false => differential::compare(repo, DEFAULT_SET, name, &seed, &seconds)?,
    };
    let compared = Compared::read(&repo.root)?;
    ensure!(compared.cases > 0, "{name} has compared nothing");
    ensure!(
        number_of_lean(&modules::load(repo)?, &measure.lean) == lean,
        "its Lean has changed while it was compared"
    );
    Ok(recorded(lean, inputs_of(tree, inputs)?, seed, compared, now()?))
}

/// The record of a comparison that went so.
fn recorded(
    lean: String,
    inputs: BTreeMap<String, String>,
    seed: String,
    compared: Compared,
    time: i64,
) -> Record {
    let Compared { cases, differ, known, kinds, without } = compared;
    let (known, kinds, without) = (Some(known), Some(kinds), Some(without).filter(|without| *without > 0));
    Record { lean, inputs, seed, seconds: SECONDS, cases, differ, known, kinds, without, time }
}

/// How far each text is, by its name and a subsystem.
struct Stands<'a>(BTreeMap<(&'a str, &'a str), Stand>);

/// Whether a text has no unit left that somebody can write, none that nothing uses (spec 006 FR17), and none that waits for a second reader or a decision either.
#[derive(Clone, Copy)]
struct Stand {
    is_written: bool,
    is_used: bool,
    is_read: bool,
}

impl Stands<'_> {
    fn of(units: &[Listed]) -> Stands<'_> {
        let mut all: BTreeMap<(&str, &str), Stand> = BTreeMap::new();
        for Listed { text, subsystem, state, .. } in units {
            let stand = all.entry((text, subsystem)).or_insert(Stand {
                is_written: true,
                is_used: true,
                is_read: true,
            });
            let is_written = !matches!(state, State::ToWrite(_));
            stand.is_written &= is_written;
            stand.is_used &= !state.is_unused();
            stand.is_read &= is_written && !state.is_unread() && !matches!(state, State::Undecided(_));
        }
        Stands(all)
    }

    /// Whether all of a text is written, whatever subsystem it is of.
    fn is_written(&self, text: &str) -> bool {
        let mut own = self.0.iter().filter(|((name, _), _)| *name == text).peekable();
        own.peek().is_some() && own.all(|(_, stand)| stand.is_written)
    }
}

/// What each text lacks, by its name and a subsystem.
pub type All = BTreeMap<String, BTreeMap<String, Measured>>;

/// What measures the texts of a checkout.
#[derive(Default)]
pub struct Gate {
    pub measures: Measures,
    /// A commit from before there was such a file asks for nothing.
    asks: bool,
    there: There,
    /// The runs that are as they are meant to be, by what explains them.
    explained: BTreeSet<String>,
    /// A number of the Lean of each entry that is compared with something or has a record of its mutations.
    lean: BTreeMap<String, String>,
}

impl Gate {
    /// That of a checkout, whose generated modules are there.
    pub fn of(repo: &Repo, tree: &Tree, explains: &Explains) -> Result<Gate> {
        let Some(measures) = Measures::of(tree)? else { return Ok(Gate::default()) };
        let suites = ask(repo, tree, &measures)?;
        Gate::with(tree, measures, suites, &modules::load(repo)?, explains)
    }

    fn with(
        tree: &Tree,
        measures: Measures,
        suites: Suites,
        modules: &[Module],
        explains: &Explains,
    ) -> Result<Gate> {
        let there = There::of(tree, suites)?;
        let causes =
            there.suites.values().flatten().flat_map(|whole| &whole.others).map(|(_, cause, _)| cause);
        let explained = causes
            .filter(|cause| explains.is_meant(cause))
            .filter_map(|cause| cause.explained.clone())
            .collect();
        let is_asked = |entry: &String, own: &Measure| {
            own.comparisons.named().next().is_some() || there.mutated.contains_key(entry)
        };
        let asked: Vec<_> = measures.0.iter().filter(|(entry, own)| is_asked(entry, own)).collect();
        let number =
            |(entry, own): &(&String, &Measure)| ((*entry).clone(), number_of_lean(modules, &own.lean));
        let lean = in_parallel(&asked, number).into_iter().collect();
        Ok(Gate { measures, asks: true, there, explained, lean })
    }

    /// What each entry is asked for.
    pub fn asked(&self) -> Asked {
        self.measures.asked()
    }

    /// What is wrong with the entries, held against the texts, each with a subsystem, and the modules of this checkout.
    pub fn wrong(&self, repo: &Repo, texts: &Texts, lanes: &Lanes) -> Result<Vec<Finding>> {
        self.measures.all_wrong(repo, texts, lanes)
    }

    /// What each text lacks, by its name and a subsystem. Another text is written when no unit of it is to be written, as far as these units say.
    pub fn all(&self, units: &[Listed]) -> All {
        let stands = Stands::of(units);
        let mut all = All::new();
        for (text, subsystem) in stands.0.keys() {
            let measured = self.measured((text, subsystem), &|text| stands.is_written(text));
            all.entry(text.to_string()).or_default().insert(subsystem.to_string(), measured);
        }
        all
    }

    /// What a text lacks, or what is one subsystem's of it.
    fn measured(&self, (text, subsystem): (&str, &str), is_written: &dyn Fn(&str) -> bool) -> Measured {
        let Some((entry, measure)) = self.measures.get(text, subsystem) else {
            let lacks = if self.asks { vec![Lack::Nothing] } else { Vec::new() };
            return Measured { entry: text.to_string(), lacks, ..Measured::default() };
        };
        self.lacks(entry, measure, is_written)
    }

    /// For `coverage`: every text whose units are all written, with what it lacks to be through, what waits for another text, and what nothing measures.
    pub fn show(&self, units: &[Listed], named: &[String]) -> String {
        let stands = Stands::of(units);
        let is_asked = |subsystem: &str| named.is_empty() || named.iter().any(|name| name == subsystem);
        let mut out = String::from(
            "\nWhich texts are through (spec 006 FR16): written, used and read, their suites run, compared, and each mutation noticed:\n\n",
        );
        out.push_str(
            "| Subsystem | Texts | Written | Read | All but mutations | Through |\n|---|---|---|---|---|---|\n",
        );
        let mut by_subsystem: BTreeMap<&str, [usize; 5]> = BTreeMap::new();
        let (mut open, mut later, mut none) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        let mut done = BTreeSet::new();
        for (&(text, subsystem), stand) in stands.0.iter().filter(|((_, subsystem), _)| is_asked(subsystem)) {
            let measured = self.measured((text, subsystem), &|text| stands.is_written(text));
            let Measured { entry, lacks, again, later: waits, none: nothing, whose, mutations, .. } =
                &measured;
            let is_used = stand.is_written && stand.is_used;
            let is_read = stand.is_read && is_used;
            let is_measured = is_read && lacks.is_empty() && again.is_empty() && waits.is_empty();
            let is_through = is_measured && mutations.is_none();
            let counts = by_subsystem.entry(subsystem).or_default();
            for (count, is_so) in counts.iter_mut().zip([true, is_used, is_read, is_measured, is_through]) {
                *count += usize::from(is_so);
            }
            let own = self.there.records.iter().filter_map(|(name, record)| {
                Some((name.strip_prefix(entry.as_str())?.strip_prefix('/')?, record))
            });
            done.extend(own.map(|(name, record)| {
                format!("{entry}: {} cases with {name}, {}", grouped(record.cases), record.shown())
            }));
            if stand.is_written {
                open.extend(lacks.iter().map(|lack| match whose.get(lack.name().unwrap_or_default()) {
                    Some(lanes) => {
                        let lanes = lanes.iter().map(String::as_str).collect::<Vec<_>>().join(" and ");
                        format!("{entry}, which {lanes} does: {lack}")
                    }
                    None => format!("{entry}: {lack}"),
                }));
                open.extend(again.iter().map(|name| {
                    format!("{entry}: {name} is to be compared again, for its Lean is another one since")
                }));
            }
            // Of those that lack nothing else: for all others it's no news.
            open.extend(mutations.iter().filter(|_| is_measured).map(|lack| format!("{entry}: {lack}")));
            later.extend(
                waits.iter().map(|(lack, after)| format!("{entry}: when {after} is written, {lack}")),
            );
            none.extend(nothing.iter().map(|why| format!("{entry}: {why}")));
        }
        for (subsystem, counts) in by_subsystem {
            let _ = writeln!(out, "| {subsystem} | {} |", counts.map(grouped).join(" | "));
        }
        for (what, all) in [
            ("What texts lack that are written", open),
            ("Suites and comparisons that wait for another text, so that nobody measures them yet", later),
            ("What was compared, and how that went", done),
            ("What nothing measures, and why", none),
        ] {
            if !all.is_empty() {
                let _ = writeln!(out, "\n{what}:");
                all.iter().for_each(|line| out.push_str(&format!("- {line}\n")));
            }
        }
        out
    }
}

/// A number of the modules that begin so, by their names, their code and their literals. Comments change nothing of what a comparison finds.
fn number_of_lean(modules: &[Module], starts: &[String]) -> String {
    let mut own: Vec<&Module> =
        modules.iter().filter(|module| starts.iter().any(|start| is_within(&module.name, start))).collect();
    own.sort_by(|a, b| a.name.cmp(&b.name));
    let mut hash = Sha256::new();
    let mut add = |part: &str| {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    };
    for Module { name, text, .. } in own {
        let split = units::lean::split(text);
        add(name);
        split.code.lines().map(str::trim_end).filter(|line| !line.is_empty()).for_each(&mut add);
        split.literals.iter().for_each(|literal| add(&literal.text));
    }
    hash.finalize().iter().take(16).map(|byte| format!("{byte:02x}")).collect()
}

/// How many of the things that runs say are shown.
const MOST: usize = 5;

impl Gate {
    /// What a text lacks, by its entry and what is there. `is_written` says of another text whether every unit of it is written.
    fn lacks(&self, entry: &str, measure: &Measure, is_written: &dyn Fn(&str) -> bool) -> Measured {
        let mut out = Measured { entry: entry.to_string(), ..Measured::default() };
        let mut found = Vec::new();
        let not_built =
            |(name, what): (&String, &String)| Lack::NotBuilt { name: name.clone(), what: what.clone() };
        let is_explained =
            |cause: &Cause| cause.explained.as_ref().is_some_and(|by| self.explained.contains(by));
        for (name, what) in measure.suites.named() {
            let longer: Vec<&String> = self
                .measures
                .suites()
                .map(|(other, _)| other)
                .filter(|other| *other != name && is_in(other, name))
                .collect();
            let published = number_at_the_start(what).unwrap_or(0);
            found.extend(match self.there.open(name, published, &longer, &is_explained) {
                None => Some(not_built((name, what))),
                Some(Err(why)) => Some(Lack::NotKnown { name: name.clone(), why }),
                Some(Ok(open)) if open.open == 0 && open.all > 0 => None,
                Some(Ok(open)) => Some(Lack::Runs { name: name.clone(), open }),
            });
        }
        for (name, what) in measure.comparisons.named() {
            let Some(inputs) = self.there.comparisons.get(name) else {
                found.push(not_built((name, what)));
                continue;
            };
            let least = number_at_the_start(what).unwrap_or(LEAST);
            let name = || name.clone();
            let Some(record) = self.there.records.get(&format!("{entry}/{}", name())) else {
                found.push(Lack::NotCompared { name: name(), is_void: false });
                continue;
            };
            let is_of_this = self.lean.get(entry) == Some(&record.lean) && record.inputs == *inputs;
            let Record { cases, differ, seconds, .. } = *record;
            if seconds < SECONDS {
                found.push(Lack::NotCompared { name: name(), is_void: false });
            } else if !is_of_this && differ > 0 {
                found.push(Lack::NotCompared { name: name(), is_void: true });
            } else if cases < least {
                found.push(Lack::TooFew { name: name(), cases, least });
            } else if differ > 0 {
                found.push(Lack::Differs { name: name(), cases: differ });
            } else if !is_of_this {
                out.again.push(name());
            }
        }
        for lack in found {
            let name = lack.name().unwrap_or_default();
            // `by` is for all of an entry, `by-lane` for one of its names. What only steps hold back is the machine's, whoever measures the rest.
            let by = measure.by_lane.get(name).or(measure.by.as_ref());
            let mut whose: Option<BTreeSet<String>> = by.map(|lane| BTreeSet::from([lane.clone()]));
            if let Lack::Runs { open, .. } = &lack
                && open.of_steps == open.open
            {
                whose = Some(BTreeSet::from([OF_STEPS.to_string()]));
            }
            let after = measure.after.get(name).filter(|text| !is_written(text));
            match after {
                Some(text) => out.later.push((lack, text.clone())),
                None => {
                    out.whose.extend(whose.map(|whose| (name.to_string(), whose)));
                    out.lacks.push(lack);
                }
            }
        }
        out.mutations = self.lacks_mutations(entry);
        out.by = measure.by.clone();
        let none = [("suites", &measure.suites), ("comparisons", &measure.comparisons)];
        out.none
            .extend(none.iter().filter_map(|(what, own)| Some(format!("no {what}: {}", own.why_none()?))));
        out
    }

    /// What an entry lacks of its mutations. A record counts for the Lean that it is about, and for what its suites and comparisons read now.
    fn lacks_mutations(&self, entry: &str) -> Option<Lack> {
        let Some(record) = self.there.mutated.get(entry) else {
            return Some(Lack::NotMutated { is_void: false });
        };
        // An input that nobody reads any more is one that no run was asked for.
        let is_as_now = |(input, version): (&String, &String)| self.there.inputs.get(input) == Some(version);
        if self.lean.get(entry) != Some(&record.lean) || !record.inputs.iter().all(is_as_now) {
            return Some(Lack::NotMutated { is_void: true });
        }
        let open = record.open();
        (open > 0).then(|| Lack::NotNoticed { open, all: record.places.values().sum() })
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use conformance::NOT_ASKED;

    const MEASURES: &str = "[av1]\nlean = [\"Codecs.Av1\"]\n[av1.suites]\n\"codecs/av1\" = \"120 streams, at the publisher's\"\n\
        [av1.comparisons]\n\"codecs/dav1d\" = \"random streams in dav1d\"\n\
        [vp8]\nlean = [\"Codecs.Vp8\"]\nsuites = \"none: nobody has published any\"\ncomparisons = \"none: nothing reads them\"\n";
    const CRATE: &str = "[package]\nname = \"codecs-tests\"\n[package.metadata.comparisons.dav1d]\nrunner = \"r\"\ninputs = [\"dav1d\"]\n";
    const RECORD: &str = "tests/measured/av1/codecs/dav1d.toml";
    const LEAN: &str = "subprojects/codecs/lean/Codecs/Av1/Decode.lean";
    const SPEC: &str = "# Spec\n\n- **FR1 — A.** A MUST b.\n\n## Decision log\n\n### DEC-3 — What is left out\n\nFilm grain.\n";
    const PINS: &str = "[dav1d]\ntitle = \"x\"\nused-by = [\"differential codecs/dav1d\"]\nlatest = { fixed = \"x\" }\n\
        [dav1d.versions.1]\nfiles = { \"a\" = \"https://x.org/a\" }\n\
        hash = \"sha256:0000000000000000000000000000000000000000000000000000000000000000\"\nlicense = \"MIT\"\n";

    /// When something was compared.
    const BEFORE: i64 = 1_799_996_400;

    /// What a checkout with these files and no suite says of its texts. A path that is there twice has what stands last.
    pub fn gate(files: &[(&str, &str)]) -> Gate {
        gate_of(
            &files.iter().map(|(path, text)| (*path, text.to_string())).collect::<Vec<_>>(),
            &Suites::new(),
        )
    }

    /// The same with these suites.
    pub fn gate_of(files: &[(&str, String)], suites: &Suites) -> Gate {
        let all = [
            (FILE, MEASURES),
            (LEAN, "def a := 1\n"),
            ("subprojects/codecs/crates/codecs-tests/Cargo.toml", CRATE),
            ("external.toml", PINS),
            ("versions.toml", "[latest]\ndav1d = \"1\"\n"),
            (coverage::DISAGREEMENTS, "| Case | What |\n|---|---|\n| `a-case` | the suite wants 4 |\n"),
            ("subprojects/codecs/specs/068-a/spec.md", SPEC),
        ];
        let all: Vec<(&str, &str)> =
            all.into_iter().chain(files.iter().map(|(path, text)| (*path, text.as_str()))).collect();
        let modules: Vec<Module> = all
            .iter()
            .rev()
            .filter(|(path, _)| path.ends_with(".lean"))
            .take(1)
            .map(|(path, text)| Module::new(path, text))
            .collect();
        let tree = Tree::of(&all);
        let measures = Measures::of(&tree).unwrap().unwrap();
        Gate::with(&tree, measures, suites.clone(), &modules, &Explains::of(&tree)).unwrap()
    }

    /// AV1's suite, of which so many of 120 runs pass and so many others do not, and the rest are asked for by nobody.
    pub fn suite(passing: usize, open: usize) -> Suites {
        whole("codecs/av1", passing, &[("all", "fail: x", open), ("all", NOT_ASKED, 120 - passing - open)])
    }

    /// A suite with what its other runs say, each with its place: `fail (docs/disagreements.md, a-case): x`.
    fn whole(name: &str, passing: usize, others: &[(&str, &str, usize)]) -> Suites {
        let cause = |line: &str| match line {
            NOT_ASKED => Cause::left_out(NOT_ASKED, None),
            line => {
                let expected = conformance::Expectations::read(&format!("run a\n\n{line}\n  a/b\n")).unwrap();
                expected.listed().next().unwrap().1.clone()
            }
        };
        let others: Vec<_> = others
            .iter()
            .filter(|(.., runs)| *runs > 0)
            .map(|(place, line, runs)| (place.to_string(), cause(line), *runs))
            .collect();
        let runs = passing + others.iter().map(|(.., runs)| runs).sum::<usize>();
        [(name.to_string(), Ok(Whole { runs, passing: [("all".to_string(), passing)].into(), others }))]
            .into()
    }

    pub fn through() -> Gate {
        gate_of(&[compared()], &suite(120, 0))
    }

    /// The record of AV1's comparison that is good.
    pub fn compared() -> (&'static str, String) {
        (RECORD, record(LEAST, 0))
    }

    /// The entries with something more for AV1.
    pub fn by_lane(more: &str) -> String {
        MEASURES.replace("[vp8]", &format!("{more}[vp8]"))
    }

    /// spec 006 FR16: how many cases are known goes from what a comparison says into its record, 0 too, and stands wherever the record is shown; one from before that was
    /// said stands, and says so.
    #[test]
    fn what_is_known_stands_in_the_record() {
        let with = |known: usize, kinds: usize, without: usize| {
            let compared = Compared { cases: LEAST, differ: 0, known, kinds, without };
            recorded("1".into(), BTreeMap::new(), "1".into(), compared, BEFORE)
        };
        let of = |known: usize, kinds: usize| with(known, kinds, 0);
        // What programs leave out is said where there is something.
        let text = toml::to_string(&with(0, 0, 24)).unwrap();
        assert!(text.contains("known = 0\nkinds = 0\nwithout = 24\n"), "{text}");
        assert_eq!(toml::from_str::<Record>(&text).unwrap(), with(0, 0, 24));
        assert_eq!(
            with(0, 0, 24).shown(),
            "0 of them differ, 0 are known in 0 kinds, and 24 kinds are left out"
        );
        assert!(!toml::to_string(&of(0, 0)).unwrap().contains("without"));
        let text = toml::to_string(&of(2_230, 3)).unwrap();
        assert!(text.contains("differ = 0\nknown = 2230\nkinds = 3\n"), "{text}");
        assert!(toml::to_string(&of(0, 0)).unwrap().contains("known = 0\nkinds = 0\n"));
        assert_eq!(toml::from_str::<Record>(&text).unwrap(), of(2_230, 3));
        assert_eq!(of(2_230, 3).shown(), "0 of them differ, 2,230 are known in 3 kinds");
        let old: Record = toml::from_str(&record(LEAST, 0)).unwrap();
        assert_eq!(old.shown(), "0 of them differ, and nobody has said how many are known");
        assert_eq!(lacks(&through()), [""; 0]);
        let state = State::Undecided("1".into());
        let units = [Listed { text: "av1".into(), unit: "1".into(), subsystem: "Codecs".into(), state }];
        let shown = through().show(&units, &[]);
        assert!(shown.contains("\n- av1: 10,000 cases with codecs/dav1d, 0 of them differ, and nobody has said how many are known\n"), "{shown}");
    }

    /// spec 006 FR16: one comparison of an entry can be done again by itself, and a name that the entry has not is refused.
    #[test]
    fn one_comparison_can_be_asked_for() {
        let measures: Measures = toml::from_str(
            "[ecma262]\nlean = [\"Ecma\"]\nsuites = \"none: x\"\n[ecma262.comparisons]\nnode = \"a\"\nparse = \"b\"\n",
        )
        .unwrap();
        let measure = &measures.0["ecma262"];
        let names = |only| -> Vec<&str> {
            chosen("ecma262", measure, only).unwrap().into_iter().map(|(own, _)| own.as_str()).collect()
        };
        assert_eq!((names(None), names(Some("parse"))), (vec!["node", "parse"], vec!["parse"]));
        let refused = chosen("ecma262", measure, Some("chromium")).unwrap_err().to_string();
        assert!(refused.contains("there are node, parse"), "{refused}");
    }

    /// spec 006 FR16: an entry can say which lane measures it, where several write its text, or which does one of its suites; and a run of test262 that ends at the limit of
    /// its steps is machine's. All of it stays open.
    #[test]
    fn a_suite_can_be_of_another_lane() {
        let of = |gate: &Gate, lane: &str| -> (Vec<String>, Vec<String>) {
            let measured = gate.measured(("av1", "Codecs"), &|_| true);
            let (own, others) = measured.of_lane(lane);
            let name = |lack: &Lack| lack.name().unwrap_or_default().to_string();
            (
                own.into_iter().map(name).collect(),
                others.into_iter().map(|(lack, whose)| format!("{}: {whose}", name(lack))).collect(),
            )
        };
        let names = |all: &[&str]| all.iter().map(ToString::to_string).collect::<Vec<_>>();
        let gate = |more: &str| gate_of(&[(FILE, by_lane(more))], &suite(100, 20));
        let plain = gate("");
        assert_eq!(of(&plain, "media"), (names(&["codecs/av1", "codecs/dav1d"]), vec![]));
        let one = gate("[av1.by-lane]\n\"codecs/av1\" = \"check\"\n");
        assert_eq!(of(&one, "media"), (names(&["codecs/dav1d"]), names(&["codecs/av1: check"])));
        assert_eq!(of(&one, "check"), (names(&["codecs/av1", "codecs/dav1d"]), vec![]));
        // Whoever does something of an entry has it counted, whose texts it is about.
        let done = |gate: &Gate, lane: &str| {
            gate.measures.done_by(lane).into_iter().map(str::to_string).collect::<Vec<_>>()
        };
        assert_eq!(
            [done(&one, "check"), done(&one, "media"), done(&plain, "check")],
            [names(&["av1"]), vec![], vec![]]
        );
        let by = MEASURES.replace("[av1]\n", "[av1]\nby = \"machine\"\n");
        let all = gate_of(&[(FILE, by.clone())], &suite(100, 20));
        assert_eq!([done(&all, "machine"), done(&all, "check")], [names(&["av1"]), vec![]]);
        assert_eq!(of(&all, "notation").0, [""; 0]);
        assert_eq!(of(&all, "machine").0.len(), 2);
        // Of test262, runs that end at the limit of their steps, when nothing else is left.
        let steps =
            "[av1]\nlean = [\"Codecs\"]\ncomparisons = \"none: a\"\n[av1.suites]\ntest262 = \"10 runs\"\n";
        let runs = |others: &[(&str, &str, usize)]| {
            gate_of(&[(FILE, steps.to_string())], &whole("test262", 5, others))
        };
        let slow = runs(&[("built-ins", "timeout: out of steps", 5)]);
        assert_eq!([done(&slow, "machine"), done(&slow, "parser")], [names(&["av1"]), vec![]]);
        assert_eq!(of(&slow, "parser"), (vec![], names(&["test262: machine"])));
        let wrong = runs(&[("built-ins", "timeout: out of steps", 4), ("built-ins", "fail: 3", 1)]);
        assert_eq!(of(&wrong, "parser"), (names(&["test262"]), vec![]));
        let crash =
            gate_of(&[(FILE, MEASURES.into())], &whole("codecs/av1", 100, &[("a", "timeout: a", 20)]));
        assert_eq!(of(&crash, "media").0[0], "codecs/av1");
        // Several lanes write a text: its entry says who measures it, and names a lane that there is.
        let lanes = Lanes::read(
            "[notation]\nsteps = [\"av1\"]\n[machine]\nsteps = [\"av1\"]\n[media]\nsteps = [\"vp8\"]",
        )
        .unwrap();
        let texts = BTreeSet::from([("av1", "Codecs"), ("vp8", "Codecs")]);
        let wrong = |text: &str| Measures::read(text).unwrap().wrong_lanes(&lanes, &texts);
        assert_eq!(
            wrong(MEASURES),
            ["av1: machine and notation write it, so `by` has to say who measures it"]
        );
        assert_eq!(wrong(&by), [""; 0]);
        assert_eq!(
            wrong(&by.replace("\"machine\"", "\"nobody\"")),
            ["av1: `nobody` is no lane that writes texts"]
        );
        assert!(Measures::read(&by_lane("[av1.by-lane]\nother = \"check\"\n")).is_err());
    }

    fn record(cases: usize, differ: usize) -> String {
        let lean = number_of_lean(&[Module::new(LEAN, "def a := 1\n")], &["Codecs.Av1".to_string()]);
        format!(
            "lean = \"{lean}\"\nseed = \"1\"\nseconds = {SECONDS}\ncases = {cases}\ndiffer = {differ}\ntime = {BEFORE}\n[inputs]\n\
             dav1d = \"1 sha256:0000000000000000000000000000000000000000000000000000000000000000\"\n"
        )
    }

    /// What AV1 lacks there.
    fn lacks(gate: &Gate) -> Vec<String> {
        gate.measured(("av1", "Codecs"), &|_| false).lacks.iter().map(ToString::to_string).collect()
    }

    /// spec 006 FR16: what a text lacks is what commands have found: a suite or a comparison that no crate has, one that cannot run, runs that do not pass, a comparison
    /// without a record, and one of other Lean or other inputs.
    #[test]
    fn next_names_what_a_text_still_needs() {
        let nothing = lacks(&gate(&[(
            "subprojects/codecs/crates/codecs-tests/Cargo.toml",
            "[package]\nname = \"codecs-tests\"\n",
        )]));
        assert_eq!(nothing[0], "codecs/av1: it is to be built: 120 streams, at the publisher's");
        assert_eq!(nothing[1], "codecs/dav1d: it is to be built: random streams in dav1d");
        let not_known = [("codecs/av1".to_string(), Err("an input is not here".to_string()))].into();
        let not_known = lacks(&gate_of(&[], &not_known));
        assert_eq!(not_known, ["codecs/av1: an input is not here", "codecs/dav1d: nobody has compared it"]);
        assert_eq!(lacks(&through()), [""; 0]);
        assert_eq!(gate(&[]).measured(("opus", "Codecs"), &|_| true).lacks, [Lack::Nothing]);
        // Other Lean, but for its comments, and another input: what found nothing is to be done again, and holds nobody, however old it is. One that differs is none that passes, and one of few cases
        // neither.
        let with = |files: &[(&str, String)]| {
            gate_of(&[&[(RECORD, record(LEAST, 0))], files].concat(), &suite(120, 0))
        };
        assert_eq!(lacks(&with(&[(LEAN, "-- one\ndef a := 1\n".into())])), [""; 0]);
        for (path, text) in [(LEAN, "def a := 2\n".to_string()), ("external.toml", PINS.replace(":0", ":1"))]
        {
            let new = with(&[(path, text.clone())]);
            assert_eq!(lacks(&new), [""; 0]);
            let measured = new.measured(("av1", "Codecs"), &|_| true);
            assert_eq!(measured.again, ["codecs/dav1d"]);
            let found = lacks(&with(&[(path, text.clone()), (RECORD, record(LEAST, 3))]));
            assert!(found.len() == 1 && found[0].contains("another one since it was compared"), "{found:?}");
        }
        assert_eq!(
            lacks(&with(&[(RECORD, record(LEAST, 3))])),
            ["codecs/dav1d: 3 cases differ and nothing explains them"]
        );
        assert_eq!(
            lacks(&with(&[(RECORD, record(1, 0))])),
            ["codecs/dav1d: it was compared on 1 cases, and 10,000 is the least"]
        );
        // Where each case takes long, the entry says how many are enough.
        let few = MEASURES.replace("random streams", "200 streams, for each takes a minute:");
        assert_eq!(lacks(&with(&[(RECORD, record(200, 0)), (FILE, few.clone())])), [""; 0]);
        assert_eq!(lacks(&with(&[(RECORD, record(199, 0)), (FILE, few)])).len(), 1);
    }

    /// spec 004 FR13: a record counts no more mutations as signed than another lane has signed lines of, whoever has written it.
    #[test]
    fn a_record_counts_what_is_signed() {
        let same = Same::read(
            "\"A.f step/1\" = { was = \"a\", now = \"\", why = \"b\", by = \"crypto\", number = \"00ff\" }\n\
             \"A.f step/2\" = { was = \"a\", now = \"\", why = \"b\", by = \"net\", number = \"00ff\" }\n\
             \"A.f step/3\" = { was = \"a\", now = \"\", why = \"b\" }\n",
        )
        .unwrap();
        let signed = same.signed(&BTreeSet::from(["net".to_string()])).len();
        let of = |same: usize| {
            let text = format!(
                "lean = \"1\"\nseed = \"1\"\nbroken = 0\nsame = {same}\nnot-reached = 0\nsurvived = 0\ntime = 1\n[inputs]\n[places]\n[noticed]\n"
            );
            too_many_signed("a", &toml::from_str(&text).unwrap(), signed).map(|own| (own.path, own.message))
        };
        assert_eq!([of(0), of(1)], [None, None]);
        let (path, why) = of(2).unwrap();
        assert_eq!(path, "tests/measured/a/mutations.toml");
        assert!(why.contains("other lanes have signed 1 lines about its Lean"), "{why}");
    }

    /// spec 004 FR13: a line about a module that two entries have counts for both, in whichever file it stands, and one about another module doesn't.
    #[test]
    fn a_line_counts_for_every_entry_with_its_module() {
        let entry =
            |lean: &str| format!("lean = [{lean}]\nsuites = \"none: no\"\ncomparisons = \"none: no\"\n");
        let measures = format!("[a]\n{}[b]\n{}", entry("\"A\", \"C\""), entry("\"B\", \"C\""));
        let measures: Measures = toml::from_str(&measures).unwrap();
        let module = |name: &str| {
            Module::new(
                &format!("lean/{name}.lean"),
                &format!("namespace {name}\n\ndef f := 1\n\nend {name}\n"),
            )
        };
        let line = |name: &str, by: &str| {
            format!(
                "\"{name}.f step/1\" = {{ was = \"a\", now = \"\", why = \"b\", by = \"{by}\", number = \"00ff\" }}\n"
            )
        };
        let of = |text: String, lane: &str| (Same::read(&text).unwrap(), BTreeSet::from([lane.to_string()]));
        let lines = [
            of(line("A", "net") + &line("C", "net"), "css"),
            // The line about `C` again, which is one change, and one that its own lane has signed.
            of(line("C", "crypto") + &line("B", "net"), "net"),
        ];
        let modules = ["A", "B", "C"].map(module);
        assert_eq!(["a", "b"].map(|entry| measures.signed_about(entry, &modules, &lines)), [2, 1]);
    }

    /// spec 006 FR16, spec 004 FR13: a text that lacks nothing else is not through before every mutation of its Lean is noticed, or a second agent has signed why nobody can tell it from the original: a record of other Lean or of other
    /// inputs says nothing, one that no run comes to is open as much as one that all runs pass with, one whose line waits for that agent too, and what is no program was never tried. Until the command is there it holds no lane.
    #[test]
    fn a_text_is_not_through_before_its_mutations_are() {
        let path = "tests/measured/av1/mutations.toml";
        let lean = number_of_lean(&[Module::new(LEAN, "def a := 1\n")], &["Codecs.Av1".to_string()]);
        let with = |waits: usize, not_reached: usize, survived: usize| {
            let record = Mutated {
                lean: lean.clone(),
                inputs: [("dav1d".to_string(), format!("1 sha256:{}", "0".repeat(64)))].into(),
                seed: "1".into(),
                places: [("condition".to_string(), 6), ("step".to_string(), 4)].into(),
                broken: 1,
                noticed: [("codecs/av1".to_string(), 7 - waits - not_reached - survived)].into(),
                same: 1,
                waits,
                of_theorems: 1,
                not_reached,
                survived,
                time: BEFORE,
            };
            (path, toml::to_string(&record).unwrap())
        };
        let of = |not_reached: usize, survived: usize| with(0, not_reached, survived);
        let gate = |files: &[(&str, String)]| gate_of(&[&[compared()], files].concat(), &suite(120, 0));
        let lack = |files: &[(&str, String)]| {
            let measured = gate(files).measured(("av1", "Codecs"), &|_| true);
            assert_eq!((measured.lacks, measured.again), (vec![], vec![]));
            measured.mutations.map(|lack| lack.to_string()).unwrap_or_default()
        };
        assert_eq!(lack(&[]), "mutations: nobody has tried one of its Lean (spec 004 FR13)");
        assert_eq!(lack(&[of(0, 0)]), "");
        for open in [of(2, 0), of(0, 2), of(1, 1), with(1, 1, 0)] {
            assert_eq!(lack(&[open]), "mutations: 2 of 10 are noticed by nothing");
        }
        let (_, good) = of(0, 0);
        assert!(lack(&[(path, good.replace(&lean, "0"))]).contains("another one since they were tried"));
        assert!(
            lack(&[(path, good.replace("\"1 sha", "\"2 sha"))]).contains("another one since they were tried")
        );
        // The table says how many lack nothing else, and never calls these through.
        let units =
            [Listed { text: "av1".into(), unit: "1".into(), subsystem: "Codecs".into(), state: State::Done }];
        let shown = |files: &[(&str, String)]| gate(files).show(&units, &[]);
        let before = shown(&[]);
        assert!(before.contains("| Codecs | 1 | 1 | 1 | 1 | 0 |"), "{before}");
        assert!(before.contains("- av1: mutations: nobody has tried one"), "{before}");
        assert!(shown(&[of(0, 0)]).contains("| Codecs | 1 | 1 | 1 | 1 | 1 |"));
        // No lane waits for it, and it can come further.
        let measured = gate(&[]).measured(("av1", "Codecs"), &|_| true);
        assert_eq!((measured.by_name().len(), measured.of_lane("media").0.len()), (1, 0));
    }

    /// spec 006 FR16: a suite and a comparison with the same name are two things that are lacking.
    #[test]
    fn two_things_can_have_one_name() {
        let built = |name: &str| Lack::NotBuilt { name: name.into(), what: "files".into() };
        let runs =
            Lack::Runs { name: "a/b".into(), open: Open { all: 9, open: 2, asked: 2, ..Open::default() } };
        let own = Measured { lacks: vec![runs, built("a/b"), built("a/c")], ..Measured::default() };
        assert_eq!(
            own.by_name(),
            BTreeMap::from([("a/b", vec![(1, 0, 0), (4, 7, 2)]), ("a/c", vec![(1, 0, 0)])])
        );
    }

    /// spec 006 FR16: a suite has run when all that is published of it has: what no slice of the expectations has is open, and so are tests that the suite does not know.
    #[test]
    fn all_of_a_suite_has_to_run() {
        let of = |suites: &Suites| {
            let found =
                gate_of(&[(RECORD, record(LEAST, 0))], suites).measured(("av1", "Codecs"), &|_| true).lacks;
            found
                .into_iter()
                .map(|lack| if let Lack::Runs { open, .. } = lack { (open.open, open.all) } else { (0, 0) })
                .collect::<Vec<_>>()
        };
        assert_eq!(of(&suite(120, 0)), []);
        assert_eq!(of(&suite(0, 0)), [(120, 120)]);
        assert_eq!(of(&suite(100, 2)), [(20, 120)]);
        // The suite has fewer than are published, or more.
        assert_eq!(of(&whole("codecs/av1", 80, &[])), [(40, 120)]);
        assert_eq!(of(&whole("codecs/av1", 200, &[])), []);
        assert_eq!(of(&whole("codecs/av1", 0, &[])), [(120, 120)]);
    }

    /// spec 006 FR16: a page explains a wrong answer of a suite, and never a crash, a limit, or what the Lean cannot do yet, which are ours. A test that is not run is
    /// explained when it is none, when no edition has what it is about, or by a decision that leaves it out.
    #[test]
    fn only_wrong_answers_can_be_explained() {
        let runs = |line: &str| {
            lacks(&gate_of(&[(RECORD, record(LEAST, 0))], &whole("codecs/av1", 118, &[("all", line, 2)])))
        };
        for line in [
            "fail (docs/disagreements.md, a-case): 3 for 4",
            "skip (spec 068 DEC-3): unsupported: a profile that nobody has",
            "skip (no test): a picture",
            "skip (spec 004 FR16): a proposal",
        ] {
            assert_eq!(runs(line), [""; 0], "{line}");
        }
        for line in [
            "fail: 3 for 4",
            "fail (docs/other.md): 3 for 4",
            "fail (docs/disagreements.md): 3 for 4",
            "fail (docs/disagreements.md, no-case): 3 for 4",
            "crash (docs/disagreements.md, a-case): out of memory",
            "timeout (docs/disagreements.md, a-case): out of time",
            "skip: unsupported: the machine",
            "skip (docs/disagreements.md, a-case): unsupported: the machine",
            "skip (docs/disagreements.md, a-case): a list",
            "skip (spec 004 FR16): unsupported: the machine",
            "skip: ECMA-402 comes later",
        ] {
            let found = runs(line);
            assert!(
                found.len() == 1 && found[0].contains("2 of 120 runs do not pass and nothing explains them"),
                "{line}: {found:?}"
            );
        }
    }

    /// spec 006 FR16: a slice of a suite is one text's and no part of what another text has of that suite; a suite waits only as long as the text that it needs is
    /// to be written.
    #[test]
    fn a_suite_can_be_of_several_texts() {
        let measures = "[js]\nlean = [\"Codecs\"]\ncomparisons = \"none: a\"\n[js.suites]\ntest262 = \"1 run\"\n\
            [dates]\nlean = [\"Codecs\"]\ncomparisons = \"none: a\"\n[dates.suites]\n\"test262/built-ins/Dates\" = \"1 run\"\n\
            \"test262/more\" = \"7 runs\"\n[dates.after]\n\"test262/more\" = \"js\"\n";
        let suites = whole(
            "test262",
            5,
            &[
                ("built-ins/Dates/a.js", "fail: a", 1),
                ("built-ins/Map", "fail: a", 2),
                ("more", "skip: a list", 7),
            ],
        );
        let gate = gate_of(&[(FILE, measures.to_string())], &suites);
        let of = |text: &str, is_written: bool| gate.measured((text, "x"), &|_| is_written);
        let open =
            |lack: &Lack| if let Lack::Runs { open, .. } = lack { (open.open, open.all) } else { (0, 0) };
        assert_eq!(of("js", true).lacks.iter().map(open).collect::<Vec<_>>(), [(2, 7)]);
        let dates = of("dates", false);
        assert_eq!(dates.lacks.iter().map(open).collect::<Vec<_>>(), [(1, 1)]);
        assert_eq!(
            dates.later.iter().map(|(lack, after)| (open(lack), after.as_str())).collect::<Vec<_>>(),
            [((7, 7), "js")]
        );
        assert_eq!((of("dates", true).lacks.len(), of("dates", true).later.len()), (2, 0));
        assert_eq!(gate.measures.waited_for([("dates", "x")].into_iter()), ["js"].into());
    }

    /// spec 006 FR16: an entry says which modules it is about, and what measures them, how much that is, or why nothing does; what waits is one of these.
    #[test]
    fn entries_say_what_measures_a_text() {
        assert!(Measures::read(MEASURES).is_ok());
        for (from, to) in [
            ("lean = [\"Codecs.Av1\"]", "lean = []"),
            ("none: nobody has published any", "none:"),
            ("none: nobody has published any", "nobody has published any"),
            ("120 streams, at the publisher's", ""),
            ("120 streams, at the publisher's", "streams, at the publisher's"),
            ("codecs/av1", "codecs/av1/a/b/c/d/e"),
            ("[av1.comparisons]", "[av1.after]\nother = \"vp8\"\n[av1.comparisons]"),
            ("[av1.comparisons]", "[av1.comparison]"),
        ] {
            assert!(MEASURES.contains(from) && Measures::read(&MEASURES.replace(from, to)).is_err(), "{to}");
        }
        let texts = BTreeSet::from([("av1", "Codecs"), ("vp8", "Codecs"), ("html", "Web")]);
        let wrong = |measures: &str| {
            let modules = [LEAN, "subprojects/codecs/lean/Codecs/Vp8.lean"].map(|path| Module::new(path, ""));
            Measures::read(measures).unwrap().wrong(&modules, &texts)
        };
        assert_eq!(wrong(MEASURES), [""; 0]);
        assert_eq!(wrong(&MEASURES.replace("Codecs.Vp8", "Codecs.Vp")), ["vp8: no module `Codecs.Vp`"]);
        assert_eq!(wrong(&MEASURES.replace("[vp8]", "[vp9]")).len(), 1);
        assert_eq!(wrong(&MEASURES.replace("[vp8]", "[pair]\ntexts = [\"vp8\", \"Web: html\"]")), [""; 0]);
        assert_eq!(wrong(&MEASURES.replace("[vp8]", "[pair]\ntexts = [\"vp8\", \"av1\"]")).len(), 1);
        // An entry can be for all texts whose names have a form, but for those that have one of their own.
        let all = MEASURES.replace("[vp8]", "[rest]\ntexts = [\"Codecs: *\"]");
        assert_eq!(wrong(&all), [""; 0]);
        let all = Measures::read(&all).unwrap();
        let entry = |text: &str, subsystem: &str| all.get(text, subsystem).map(|(entry, _)| entry.clone());
        assert_eq!(
            [entry("av1", "Codecs"), entry("vp8", "Codecs")],
            [Some("av1".into()), Some("rest".into())]
        );
        assert_eq!(entry("html", "Web"), None);
    }
}
