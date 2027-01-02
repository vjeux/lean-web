//! What a branch has of all texts, for who counts many of them (`progress.rs`; spec 006 FR13, FR15). A commit of yesterday has yesterday's readers, and these can mean something else by the same word: until Dec 30 2026 a
//! mark that says that there is nothing to do counted as something that is written, and on Dec 31 two branches from before that added 7,800 units to the count which nobody had written.
//!
//! So this checkout's readers read the branch, and the commit at which it left main: a unit is something else there only when both say so by one rule. A branch that is making a reader better finds more than ours do,
//! and what its own reader says counts too, of the texts of that reader: for a unit of which it says more than ours, that is another one since the branch has left main, and as long as its reader knows every rule
//! that there is (`RULES`). Where ours cannot read the branch, its own stands alone, and is held to ours where the branch has left main: when it calls something there more than ours does, it goes by an older rule.
//! What cannot be counted by today's rules is in no number, and is named with its reason.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, PoisonError};

use anyhow::{Context as _, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use versions::Versions;

use crate::answers::{Asked, number_of_asked};
use crate::coverage::{
    Cannot, Keeps, Known, Listed, Reader, Start, State, Tally, add_pins, files_of, inputs_there, readers,
    readers_in, text_of,
};
use crate::programs::Programs;
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{counts, fetch, generate, reach, second_tree};

/// Where these counts are, by the trees of the commits.
pub const COUNTED: &str = "target/coverage/branches";

/// Where what readers have said of them is: what a branch's own say, for each tree a file for each reader; and what ours say, for all trees together, each with what it has asked for (`answers.rs`).
const SAID: &str = "target/coverage/branches/said";
const ANSWERS: &str = "target/coverage/branches/answers";

/// What a word means is a rule, and each has come with something in the sources of the readers: what it says, the file, and words in it, or none where the file came with the rule. Whoever changes what a unit counts as adds
/// a line here, so that no reader from before is believed about it.
const RULES: [(&str, &str, &str); 4] = [
    ("each sentence is a unit", "crates/units/src/scope.rs", ""),
    (
        "what a mark says to ask for nothing is not written",
        "crates/units/src/marks.rs",
        "a second reader of what asks for nothing",
    ),
    ("what a comment quotes waits for a second reader", "crates/units/src/beside.rs", ""),
    ("a mark alone is not written", "crates/units/src/marks.rs", "somebody to hold the Lean against it"),
];

/// The rules that the readers of a commit do not know.
fn unknown_rules(tree: &Tree) -> Vec<&'static str> {
    let knows = |path: &str, words: &str| tree.files.get(path).is_some_and(|text| text.contains(words));
    RULES.into_iter().filter(|(_, path, words)| !knows(path, words)).map(|(rule, ..)| rule).collect()
}

/// What readers have said of a commit, by its tree: whatever they can see is in that, and in the inputs that it pins. So nobody asks one again that is built from the same sources, whoever counts and by whatever rules.
#[derive(Clone, Debug)]
pub struct ByTree {
    /// The repository whose git has what they said, for all of it together has gigabytes, and most of it is the same for many commits.
    repo: Repo,
    tree: String,
}

impl ByTree {
    /// The file with the hash of what a reader said.
    fn path(&self, what: &Asked) -> Option<PathBuf> {
        let name = format!(
            "{}-{}-{}",
            what.package,
            &what.sources[..16.min(what.sources.len())],
            number_of_asked(what)?
        );
        Some(self.repo.path(SAID).join(&self.tree).join(name))
    }

    /// What it said of them, when that is kept.
    pub fn of(&self, what: &Asked) -> Result<Option<String>> {
        let Some(hash) = self.path(what).and_then(|path| std::fs::read_to_string(path).ok()) else {
            return Ok(None);
        };
        // Git forgets what nothing leads to, after weeks.
        Ok(counts::file(&self.repo, hash.trim()).ok())
    }

    pub fn keep(&self, what: &Asked, said: &str) -> Result<()> {
        let Some(path) = self.path(what) else { return Ok(()) };
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        let part = path.with_extension(format!("part-{}", std::process::id()));
        std::fs::write(&part, said)?;
        let own = part.to_str().context("a path in UTF-8")?;
        let hash = repo::output(self.repo.command("git").args(["hash-object", "-w", "--no-filters", own]))?;
        std::fs::write(&part, hash)?;
        std::fs::rename(&part, &path).with_context(|| format!("writing {}", path.display()))
    }
}

/// This checkout as it counts others.
pub struct Ours<'a> {
    repo: &'a Repo,
    known: Known,
    readers: Vec<Reader>,
    /// A number for all that decides a count here: this program and its readers.
    rules: String,
    /// Those that somebody counts now: many branches have left main at one commit, and whoever comes second waits for the first.
    waiting: Mutex<BTreeMap<PathBuf, Arc<Mutex<()>>>>,
}

/// The units of texts, by the text and the name.
type Units = BTreeMap<String, BTreeMap<String, Listed>>;

/// What some readers say of a commit, as it is kept.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Said {
    counts: Tally,
    /// The texts that their reader could not read, each with why.
    unread: BTreeMap<String, String>,
}

impl Said {
    fn units(&self) -> Result<Units> {
        let mut found = Units::new();
        for unit in self.counts.listed().context("it says how far each unit is")?.units {
            found.entry(unit.text.clone()).or_default().insert(unit.unit.clone(), unit);
        }
        Ok(found)
    }
}

/// What main has, for the branches that are counted on top of it.
pub struct OfMain {
    commit: String,
    said: Said,
    /// The readers of which this checkout has another one than main.
    others: BTreeSet<String>,
}

impl OfMain {
    pub fn units(&self) -> Result<Vec<Listed>> {
        Ok(flat(self.said.units()?))
    }

    /// The texts that are not on this machine.
    pub fn gone(&self) -> BTreeSet<String> {
        self.said.counts.gone.iter().map(|name| text_of(name).to_string()).collect()
    }
}

/// How far the units of main are with what a branch has changed, and how far they are without that, both by today's rules.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OfBranch {
    pub then: Vec<Listed>,
    pub now: Vec<Listed>,
    /// The texts of which its own reader counts too, for the branch has changed that.
    pub by_its_own: BTreeSet<String>,
    /// What is in no number, each with why.
    pub left_out: Vec<String>,
}

/// What the branch's own readers say of the texts that they read, where the branch left main and now; and the rules that they do not know.
struct Theirs {
    texts: BTreeSet<String>,
    then: Units,
    now: Units,
    unknown: Vec<&'static str>,
}

impl<'a> Ours<'a> {
    pub fn of(repo: &'a Repo) -> Result<Ours<'a>> {
        let known = Known::of(repo)?;
        let readers = readers_in(&known.tree)?;
        let mut hash = Sha256::new();
        for package in readers.iter().map(|reader| &reader.package[..]).chain([reach::TOOLS]) {
            hash.update(format!("{package} {}\n", reach::number_of(&known.tree, package)?));
        }
        let rules = hash.finalize().iter().take(8).map(|byte| format!("{byte:02x}")).collect();
        Ok(Ours { repo, known, readers, rules, waiting: Mutex::default() })
    }

    /// What main has by this checkout's readers, which have to read all of it.
    pub fn of_main(&self, directory: &str, commit: &str) -> Result<OfMain> {
        let there = second_tree::open(self.repo, directory)?;
        let said = self.by_ours(&there, commit)?;
        ensure!(
            said.unread.is_empty(),
            "main does not count here: {}",
            unread(&said.unread, &BTreeSet::new()).join("; ")
        );
        let of_main = numbers(&tree_of(self.repo, &there, commit)?)?;
        let ours = numbers(&self.known.tree)?;
        let others = of_main.into_iter().filter(|(name, number)| ours.get(name) != Some(number));
        Ok(OfMain { commit: commit.to_string(), said, others: others.map(|(name, _)| name).collect() })
    }

    /// What main has with what a branch has changed (`on_main.rs`), and what it has without that.
    pub fn of_branch(&self, directory: &str, commit: &str, main: &OfMain) -> Result<OfBranch> {
        let there = second_tree::open(self.repo, directory)?;
        let now = self.by_ours(&there, commit)?;
        let changed = changed(self.repo, &there, commit, &main.commit)?;
        // Of a text that ours cannot read its own reader knows at least whether anything is another one there.
        let unread: BTreeSet<String> = now.unread.keys().cloned().collect();
        let theirs = match changed.is_empty() && unread.is_empty() {
            true => Ok(None),
            false => self.by_theirs(&there, commit, main, (&changed, &unread)).map(Some),
        };
        join(&main.said, &now, theirs)
    }

    /// What this checkout's readers say of a commit. One that cannot read its texts there says nothing of them, and why.
    fn by_ours(&self, there: &Repo, commit: &str) -> Result<Said> {
        self.kept(there, commit, "ours", |_| {
            let mut known = Known::of(there)?.read_by(there, &self.known)?;
            known.keeps = Some(Keeps::ByQuestions(self.repo.path(ANSWERS)));
            // What a reader is given beside the texts can be younger than they are. Of other inputs it knows those of the commit, whatever is pinned here since.
            let is_read = |name: &str| {
                self.readers.iter().any(|reader| reader.counts.reads.iter().any(|own| own == name))
            };
            add_pins(self.repo, there, &is_read)?;
            fetch::lend(self.repo, there)?;
            known.versions = Versions::load(&there.root)?;
            let start = |packages: &BTreeSet<String>| {
                self.write(there)?;
                let ours = Programs::build_these(self.repo, packages)?;
                Ok(Programs::at(there, packages.iter().map(|package| (package.clone(), ours.path(package)))))
            };
            let count = |known: &Known| {
                let mut unread: BTreeMap<String, String> = BTreeMap::new();
                let cannot: &mut Cannot<'_> = &mut |reader, texts, why| {
                    let why =
                        format!("today's {} cannot read it: {}", reader.package, end_of(&format!("{why:#}")));
                    unread.extend(texts.iter().map(|text| (text.name.clone(), why.clone())));
                    Ok(())
                };
                let of_ours = (&start as &Start<'_>, &self.known.tree);
                let (units, _) = known.count_with(there, &self.readers, of_ours, cannot)?;
                anyhow::Ok((units, unread))
            };
            let (mut units, mut unread) = count(&known)?;
            let is_ours = |name: &String| self.known.there.iter().any(|text| text.name == *name);
            let new: BTreeMap<String, String> = unread
                .iter()
                .filter(|(name, _)| !is_ours(name))
                .map(|(name, why)| (name.clone(), why.clone()))
                .collect();
            if !new.is_empty() && new.len() < unread.len() {
                // A text that came with the branch can stop a reader that knows all the others.
                known.there.retain(|text| !new.contains_key(&text.name));
                known.whose.units.values_mut().for_each(|all| all.retain(|text, _| !new.contains_key(text)));
                (units, unread) = count(&known)?;
                unread.extend(new);
            }
            Ok(Said { counts: Tally::of_units(&known, &units)?, unread })
        })
    }

    /// What the readers of a branch that it has changed say, of the texts that they read there, and what its readers say of those that ours cannot read.
    fn by_theirs(
        &self,
        there: &Repo,
        commit: &str,
        main: &OfMain,
        (changed, unread): (&BTreeSet<String>, &BTreeSet<String>),
    ) -> Result<Theirs> {
        let unknown = unknown_rules(&tree_of(self.repo, there, commit)?);
        let of = |commit: &str, texts: Option<&BTreeSet<String>>| {
            let which: Vec<&str> =
                changed.iter().chain(unread).chain(texts.into_iter().flatten()).map(String::as_str).collect();
            let which = Sha256::digest(which.join(" "))
                .iter()
                .take(4)
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>();
            self.kept(there, commit, &format!("own-{which}"), |by_tree| {
                let mut known = Known::of(there)?;
                known.keeps = Some(Keeps::ByTree(by_tree));
                let mut all = readers_in(&known.tree)?;
                let of_each: Vec<(String, BTreeSet<String>)> = readers(&all, &known.there, files_of)?
                    .0
                    .into_iter()
                    .map(|(reader, own)| {
                        (reader.package.clone(), own.iter().map(|text| text.name.clone()).collect())
                    })
                    .collect();
                let texts: BTreeSet<String> = match texts {
                    Some(texts) => texts.clone(),
                    // Also those of them that nobody reads there.
                    None => {
                        let own = of_each.iter().filter(|(package, _)| changed.contains(package));
                        own.flat_map(|(_, own)| own).chain(unread).cloned().collect()
                    }
                };
                // Where the branch left main another reader can have had such a text, or none.
                let asked: BTreeSet<&String> = of_each
                    .iter()
                    .filter(|(_, own)| !own.is_disjoint(&texts))
                    .map(|(package, _)| package)
                    .collect();
                all.retain(|reader| asked.contains(&reader.package));
                // Nothing that lands rests on this, so such a reader may open whatever there is, whether its manifest says so or not.
                let everything: BTreeSet<&str> =
                    known.tree.files.keys().filter_map(|path| path.split('/').next()).collect();
                let everything: Vec<String> = everything.into_iter().map(str::to_string).collect();
                for reader in &mut all {
                    reader.counts.sees.clone_from(&everything);
                    // A manifest from before says nothing of the memory: as much as the same reader takes here.
                    let ours = self.readers.iter().find(|own| own.package == reader.package);
                    reader.counts.takes = reader.counts.takes.or(ours.and_then(|own| own.counts.takes));
                }
                known.there.retain(|text| texts.contains(&text.name));
                known.whose.units.values_mut().for_each(|all| all.retain(|text, _| texts.contains(text)));
                let start = |packages: &BTreeSet<String>| {
                    self.write(there)?;
                    Programs::kept_of(self.repo, there, packages)
                };
                let (units, _) = known.count(there, &all, &start)?;
                let mut counts = Tally::of_units(&known, &units)?;
                counts.gone.clear();
                Ok(Said { counts, unread: texts.into_iter().map(|text| (text, String::new())).collect() })
            })
        };
        let now = of(commit, None)?;
        let texts: BTreeSet<String> = now.unread.keys().cloned().collect();
        // Main's own are this checkout's, unless that has changed some.
        let then = match main.others.is_disjoint(changed) {
            true => main.said.units()?.into_iter().filter(|(text, _)| texts.contains(text)).collect(),
            false => of(&main.commit, Some(&texts))?.units()?,
        };
        Ok(Theirs { texts, then, now: now.units()?, unknown })
    }

    /// Have the generated Lean of a tree be there, for a reader that has to run: as it is committed, or, for a commit from before Dec 31 2026, which has none, as its generators make it.
    fn write(&self, there: &Repo) -> Result<()> {
        if generate::is_committed(there)? {
            return Ok(());
        }
        generate::write_by(there, &|packages| Programs::kept_of(self.repo, there, packages))
    }

    /// What somebody has found of a commit by these rules, or what is found now, in its own tree. What did not count will not count now, as long as the same inputs are here: a lane has to push
    /// something else.
    fn kept(
        &self,
        there: &Repo,
        commit: &str,
        by: &str,
        count: impl Fn(ByTree) -> Result<Said>,
    ) -> Result<Said> {
        let git = |args: &[&str]| repo::output(self.repo.command("git").args(args));
        let tree = git(&["rev-parse", "--verify", &format!("{commit}^{{tree}}")])?.trim().to_string();
        let place = self.repo.path(COUNTED).join(format!("{tree}.{by}.json"));
        let own = self
            .waiting
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(place.clone())
            .or_default()
            .clone();
        let _own = own.lock().unwrap_or_else(PoisonError::into_inner);
        second_tree::go_to(self.repo, there, commit)?;
        let from = format!("{} {}", self.rules, inputs_there(there)?);
        if let Some((before, said)) = std::fs::read_to_string(&place).unwrap_or_default().split_once('\n')
            && before == from
        {
            let said: Result<Said, String> = serde_json::from_str(said).context("reading a count")?;
            return said.map_err(anyhow::Error::msg);
        }
        let by_tree = ByTree { repo: self.repo.clone(), tree };
        let said = count(by_tree).map_err(|why| format!("{why:#}"));
        std::fs::create_dir_all(self.repo.path(COUNTED))?;
        // There whole, or not at all.
        let part = place.with_extension(format!("part-{}", std::process::id()));
        std::fs::write(&part, format!("{from}\n{}", serde_json::to_string(&said)?))?;
        std::fs::rename(&part, &place).with_context(|| format!("writing {}", place.display()))?;
        said.map_err(anyhow::Error::msg)
    }
}

/// The tree of a commit, checked out there.
fn tree_of(repo: &Repo, there: &Repo, commit: &str) -> Result<Tree> {
    second_tree::go_to(repo, there, commit)?;
    Tree::load(there)
}

/// The readers of a commit that are built from something else than at an older one, or that this did not have.
fn changed(repo: &Repo, there: &Repo, commit: &str, older: &str) -> Result<BTreeSet<String>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let of_crates =
        ["crates", "subprojects/*/crates", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", ".cargo"];
    if git(&[&["diff", "--name-only", older, commit, "--"], &of_crates[..]].concat())?.trim().is_empty() {
        return Ok(BTreeSet::new());
    }
    let then = numbers(&tree_of(repo, there, older)?)?;
    let now = numbers(&tree_of(repo, there, commit)?)?;
    Ok(now
        .into_iter()
        .filter(|(name, number)| then.get(name) != Some(number))
        .map(|(name, _)| name)
        .collect())
}

/// Every reader of a tree, with a number for what it is built from.
fn numbers(tree: &Tree) -> Result<BTreeMap<String, String>> {
    let all = readers_in(tree)?.into_iter();
    all.map(|own| Ok((own.package.clone(), reach::number_of(tree, &own.package)?))).collect()
}

/// The readers that main has changed since this checkout left it: what only these find would be missing in every count that is made here, and would look like something that a lane has lost.
pub fn newer(repo: &Repo, directory: &str, main: &str) -> Result<BTreeSet<String>> {
    let left = repo::output(repo.command("git").args(["merge-base", "HEAD", main]))?;
    if left.trim() == main {
        return Ok(BTreeSet::new());
    }
    changed(repo, &second_tree::open(repo, directory)?, main, left.trim())
}

/// The end of what a program has said, on a line: that is where it says what stopped it, behind how it was called.
fn end_of(why: &str) -> String {
    let last = why.lines().rfind(|line| !line.trim().is_empty()).unwrap_or(why).replace('|', " ");
    let last = last
        .rsplit_once("` failed (")
        .and_then(|(_, how)| how.split_once("): "))
        .map_or(last.clone(), |(_, said)| said.to_string());
    let start = last.char_indices().rev().nth(249).map_or(0, |(at, _)| at);
    if start == 0 { last } else { format!("… {}", &last[start..]) }
}

fn flat(units: Units) -> Vec<Listed> {
    units.into_values().flat_map(BTreeMap::into_values).collect()
}

fn is_open(state: &State) -> bool {
    matches!(state, State::ToWrite(_) | State::Undecided(_))
}

/// Whether one state claims more than another.
fn is_more(one: &State, other: &State) -> bool {
    let rank = |state: &State| match state {
        State::Done => 4,
        State::ReadOnce | State::Unused { .. } => 3,
        State::LeftOut(_) => 2,
        State::NothingYet => 1,
        State::ToWrite(_) | State::Undecided(_) => 0,
    };
    rank(one) > rank(other)
}

/// The texts that nobody could read, by why, but for these.
fn unread(all: &BTreeMap<String, String>, but: &BTreeSet<String>) -> Vec<String> {
    let mut by_why: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (text, why) in all.iter().filter(|(text, _)| !but.contains(*text)) {
        by_why.entry(why).or_default().push(text);
    }
    by_why.into_iter().map(|(why, texts)| format!("{}: {why}", some(&texts))).collect()
}

/// Some names, and how many there are.
fn some(names: &[&str]) -> String {
    let shown = names[..names.len().min(4)].join(", ");
    if names.len() > 4 { format!("{shown} and {} more texts", names.len() - 4) } else { shown }
}

/// Of each unit what today's rules make of it: `then` and `now` are what this checkout's readers say of the commit at which a branch left main and of its own, and `theirs` what its own say, where it has changed them.
fn join(then: &Said, now: &Said, theirs: Result<Option<Theirs>>) -> Result<OfBranch> {
    let (mut old, mut new) = (then.units()?, now.units()?);
    let mut found = OfBranch::default();
    let theirs = theirs.unwrap_or_else(|why| {
        found.left_out.push(format!(
            "what only its own readers find, which it has changed: they do not count here: {}",
            end_of(&format!("{why:#}"))
        ));
        None
    });
    // What only its own reader says, and by an older rule.
    let mut by_older: BTreeMap<String, usize> = BTreeMap::new();
    let mut unknown = Vec::new();
    // Of these nothing is missing: its own reader says of them what it said where the branch left main.
    let mut without_news = BTreeSet::new();
    if let Some(mut theirs) = theirs {
        unknown = theirs.unknown;
        for text in theirs.texts {
            let own_then = theirs.then.remove(&text).unwrap_or_default();
            let own_now = theirs.now.remove(&text).unwrap_or_default();
            let is_new = |unit: &Listed| own_then.get(&unit.unit).is_none_or(|was| was.state != unit.state);
            // Whether it went by our rules where the branch left main: it said nothing more there than ours do. Of a text that came with the branch it said nothing.
            let is_held = own_then.is_empty() && !then.unread.contains_key(&text)
                || old.get(&text).is_some_and(|ours| {
                    let is_more = |own: &Listed, our: &Listed| is_more(&own.state, &our.state);
                    !own_then.values().any(|own| ours.get(&own.unit).is_some_and(|our| is_more(own, our)))
                });
            if now.unread.contains_key(&text) || then.unread.contains_key(&text) {
                let news = own_now.values().filter(|unit| is_new(unit)).count();
                if news == 0 {
                    without_news.insert(text);
                } else if is_held && unknown.is_empty() {
                    found.by_its_own.insert(text.clone());
                    old.insert(text.clone(), own_then);
                    new.insert(text, own_now);
                } else {
                    by_older.insert(text, news);
                }
                continue;
            }
            let mut ours = new.remove(&text).unwrap_or_default();
            // How a text is taken apart is the branch's to say only when it has changed that.
            let is_cut = own_then.keys().ne(own_now.keys());
            let mut both = if is_cut { own_now.clone() } else { ours.clone() };
            for (name, unit) in &mut both {
                let our = ours.remove(name);
                let own = own_now.get(name);
                let says_more = |own: &Listed| {
                    our.as_ref()
                        .is_none_or(|our| is_open(&our.state) || is_held && is_more(&own.state, &our.state))
                };
                match own.filter(|own| says_more(own) && is_new(own) && !is_open(&own.state)) {
                    Some(_) if !unknown.is_empty() => {
                        *by_older.entry(text.clone()).or_default() += 1;
                        unit.state = our.map_or_else(|| State::ToWrite(BTreeSet::new()), |our| our.state);
                    }
                    Some(own) => {
                        unit.state = own.state.clone();
                        found.by_its_own.insert(text.clone());
                    }
                    None => unit.state = our.map_or_else(|| unit.state.clone(), |our| our.state),
                }
            }
            new.insert(text, both);
        }
    }
    if !by_older.is_empty() {
        let texts: Vec<&str> = by_older.keys().map(String::as_str).collect();
        let why = match &unknown[..] {
            [] => "calls something more than today's does where the branch left main".to_string(),
            rules => format!("does not know that {}", rules.join(", nor that ")),
        };
        found.left_out.push(format!(
            "{} units of {}: only its own reader finds them, and that {why}",
            by_older.values().sum::<usize>(),
            some(&texts)
        ));
    }
    let nobody: BTreeMap<String, String> =
        then.unread.iter().chain(&now.unread).map(|(text, why)| (text.clone(), why.clone())).collect();
    let spoken: BTreeSet<String> =
        found.by_its_own.iter().chain(by_older.keys()).chain(&without_news).cloned().collect();
    found.left_out.extend(unread(&nobody, &spoken));
    // Of these main has the last word.
    for text in nobody.keys().filter(|text| !found.by_its_own.contains(*text)) {
        old.remove(text);
        new.remove(text);
    }
    (found.then, found.now) = (flat(old), flat(new));
    if found.now.is_empty() && !nobody.is_empty() {
        bail!("{}", found.left_out.join("; "));
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coverage::states_of;
    use crate::repo::Scratch;

    fn to_write() -> State {
        State::ToWrite(["a table".to_string()].into())
    }

    /// Units of texts, `<text>/<unit>`, with their states.
    fn units(all: &[(&str, State)]) -> Vec<Listed> {
        let one = |(name, state): &(&str, State)| {
            let (text, unit) = name.split_once('/').unwrap();
            Listed { text: text.into(), unit: unit.into(), subsystem: "Shapes".into(), state: state.clone() }
        };
        all.iter().map(one).collect()
    }

    fn said(all: &[(&str, State)], unread: &[&str]) -> Said {
        let mut counts = Tally::default();
        counts.states = Some(states_of(&units(all)));
        Said {
            counts,
            unread: unread.iter().map(|text| (text.to_string(), "no such mark".to_string())).collect(),
        }
    }

    fn theirs(
        texts: &[&str],
        then: &[(&str, State)],
        now: &[(&str, State)],
        unknown: Vec<&'static str>,
    ) -> Result<Option<Theirs>> {
        let of = |all| said(all, &[]).units().unwrap();
        Ok(Some(Theirs {
            texts: texts.iter().map(ToString::to_string).collect(),
            then: of(then),
            now: of(now),
            unknown,
        }))
    }

    /// spec 006 FR13, FR15: a branch whose readers know only `a second reader` says of a mark that asks for nothing that it is written. By today's readers it is not, and what only its own reader finds is in no number and
    /// is named with the rule that this does not know.
    #[test]
    fn a_branch_is_counted_by_the_rules_of_today() {
        let files = |marks: &str, more: &[&str]| {
            let all = [("crates/units/src/marks.rs", marks), ("crates/units/src/scope.rs", "x")];
            let more = more.iter().map(|path| (path.to_string(), "x".to_string()));
            Tree {
                files: all.map(|(path, text)| (path.into(), text.into())).into_iter().chain(more).collect(),
                ..Tree::default()
            }
        };
        let old = files("pub const SECOND: &str = \"a second reader\";", &[]);
        assert_eq!(unknown_rules(&old).len(), 3);
        let yesterday = "\"a second reader of what asks for nothing\"";
        let of_yesterday = files(yesterday, &["crates/units/src/beside.rs"]);
        assert_eq!(unknown_rules(&of_yesterday), ["a mark alone is not written"]);
        let new = format!("{yesterday} \"somebody to hold the Lean against it\"");
        assert!(unknown_rules(&files(&new, &["crates/units/src/beside.rs"])).is_empty());
        // Every rule is one that this checkout's readers know.
        assert_eq!(unknown_rules(&Tree::load(&Repo::find().unwrap()).unwrap()), [""; 0]);

        let then = [("a/1", to_write()), ("a/2", to_write()), ("a/3", to_write())];
        let by_ours = [("a/1", State::NothingYet), ("a/2", State::ReadOnce), ("a/3", to_write())];
        let by_its_own = [("a/1", State::ReadOnce), ("a/2", State::ReadOnce), ("a/3", State::ReadOnce)];
        let own = theirs(&["a"], &then, &by_its_own, unknown_rules(&old));
        let found = join(&said(&then, &[]), &said(&by_ours, &[]), own).unwrap();
        assert_eq!((found.then, found.now), (units(&then), units(&by_ours)));
        assert!(found.by_its_own.is_empty());
        assert!(
            found.left_out.len() == 1
                && found.left_out[0].starts_with("2 units of a: only its own reader finds them, and that does not know that what a mark says to ask for nothing is not written, nor that what a comment"),
            "{:?}",
            found.left_out
        );
        // One that knows them all is believed.
        let own = theirs(&["a"], &then, &by_its_own, vec![]);
        let found = join(&said(&then, &[]), &said(&by_ours, &[]), own).unwrap();
        assert_eq!(found.now, units(&by_its_own));
        assert!(found.left_out.is_empty() && found.by_its_own == ["a".to_string()].into());
        // But not about what ours reads otherwise, when it called something more there than ours did already.
        let of_them = [("a/1", to_write()), ("a/2", State::Done), ("a/3", to_write())];
        let own = theirs(&["a"], &of_them, &by_its_own, vec![]);
        let found = join(&said(&then, &[]), &said(&by_ours, &[]), own).unwrap();
        assert_eq!(
            found.now,
            units(&[("a/1", State::NothingYet), ("a/2", State::ReadOnce), ("a/3", State::ReadOnce)])
        );
    }

    /// spec 006 FR13: where today's readers cannot read a branch, its own count as long as they say no more than ours where it left main; and else its text is in no number, and named.
    #[test]
    fn what_cannot_be_read_today_is_named() {
        let then = [("a/1", State::ReadOnce), ("a/2", to_write()), ("b/1", State::Done)];
        let now = [("b/1", State::Done)];
        let own_now = [("a/1", State::ReadOnce), ("a/2", State::ReadOnce)];
        let of = |own_then: &[(&str, State)], unknown: Vec<&'static str>| {
            join(&said(&then, &[]), &said(&now, &["a"]), theirs(&["a"], own_then, &own_now, unknown)).unwrap()
        };
        let found = of(&then[..2], vec![]);
        assert_eq!(found.now, units(&[&own_now[..], &now].concat()));
        assert!(found.left_out.is_empty() && found.by_its_own.contains("a"));
        // It called something done there that waits for a second reader today.
        for found in
            [of(&[("a/1", State::Done), ("a/2", to_write())], vec![]), of(&then[..2], vec!["a table is one"])]
        {
            assert_eq!((found.then, found.now), (units(&then[2..]), units(&now)));
            assert!(
                found.left_out.len() == 1 && found.left_out[0].contains("units of a: only its own"),
                "{:?}",
                found.left_out
            );
        }
        // One that came with the branch was called nothing there.
        let own = theirs(&["c"], &[], &[("c/1", State::ReadOnce)], vec![]);
        let found = join(&said(&then, &[]), &said(&then, &["c"]), own).unwrap();
        assert!(found.by_its_own.contains("c") && found.now.len() == 4 && found.left_out.is_empty());
        // Where its own reader says nothing new, nothing is missing.
        let own = theirs(&["a"], &[("a/1", State::Done)], &[("a/1", State::Done)], vec![]);
        let found = join(&said(&then, &[]), &said(&now, &["a"]), own).unwrap();
        assert!(found.now == units(&now) && found.left_out.is_empty(), "{:?}", found.left_out);
        // Nor where nobody reads it there.
        let found = join(&said(&then, &[]), &said(&now, &["a"]), theirs(&["a"], &[], &[], vec![])).unwrap();
        assert!(found.now == units(&now) && found.left_out.is_empty(), "{:?}", found.left_out);
        // Without a reader of its own nobody can say anything of it.
        let found = join(&said(&then, &[]), &said(&now, &["a"]), Ok(None)).unwrap();
        assert_eq!((found.now, found.left_out), (units(&now), vec!["a: no such mark".to_string()]));
        assert!(join(&said(&[], &[]), &said(&[], &["a"]), Ok(None)).is_err());
        // Its own readers do not build: ours stand, and that is said.
        let found =
            join(&said(&then, &[]), &said(&then, &[]), Err(anyhow::anyhow!("no such crate"))).unwrap();
        assert!(
            found.now == units(&then) && found.left_out[0].ends_with("no such crate"),
            "{:?}",
            found.left_out
        );
    }

    /// spec 006 FR13: main is not counted by readers that are older than its own: what only these find would look like something that was lost. A checkout that has changed a reader itself counts main all the same, and so does
    /// one that main has left behind with nothing but other things.
    #[test]
    fn main_is_not_counted_by_older_readers() {
        let reader = |name: &str, says: &str| {
            let manifest = format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[package.metadata.coverage]\ninputs = [\"{name}\"]\n"
            );
            [
                (format!("crates/{name}/Cargo.toml"), manifest),
                (format!("crates/{name}/src/main.rs"), says.to_string()),
            ]
        };
        let scratch = Scratch::new("newer-readers");
        let commit = |files: &[(String, String)], message: &str| {
            let files: Vec<(&str, Option<&str>)> =
                files.iter().map(|(path, text)| (path.as_str(), Some(text.as_str()))).collect();
            scratch.commit(&files, message)
        };
        let workspace = [
            ("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\nresolver = \"3\"\n"),
            (
                "Cargo.lock",
                "version = 4\n\n[[package]]\nname = \"one\"\nversion = \"0.1.0\"\n\n[[package]]\nname = \"two\"\nversion = \"0.1.0\"\n",
            ),
            (".gitignore", "target/\n"),
        ];
        let workspace = workspace.map(|(path, text)| (path.to_string(), text.to_string()));
        let left = commit(
            &[
                workspace.to_vec(),
                reader("one", "fn main() {}\n").to_vec(),
                reader("two", "fn main() {}\n").to_vec(),
            ]
            .concat(),
            "Readers",
        );
        let others = commit(&[("docs/a.md".to_string(), "a\n".to_string())], "Another page");
        let main = commit(&reader("two", "fn main() { print!(\"more\") }\n"), "A better reader");
        let newer = |at: &str, main: &str| {
            scratch.git(&["checkout", "--quiet", "--detach", at]);
            newer(&scratch.0, "target/main", main).unwrap().into_iter().collect::<Vec<_>>()
        };
        assert_eq!(newer(&left, &main), ["two"]);
        assert_eq!([newer(&left, &others), newer(&main, &main)], [[""; 0], [""; 0]]);
        scratch.git(&["checkout", "--quiet", "--detach", &left]);
        let own = commit(&reader("one", "fn main() { print!(\"other\") }\n"), "A reader of ours");
        assert_eq!([newer(&own, &others), newer(&own, &left)], [[""; 0], [""; 0]]);
        assert_eq!(newer(&own, &main), ["two"]);
    }

    /// spec 006 FR15: why a text does not count is what its reader says, and not how it was called.
    #[test]
    fn a_reader_says_why() {
        let long = "x".repeat(400);
        let why = format!(
            "rfc-text counts its texts: `rfc-text coverage --input a={long}` failed (exit status: 2): rfc-text: rfc2782 has no sections\n"
        );
        assert_eq!(end_of(&why), "rfc-text: rfc2782 has no sections");
        assert_eq!(end_of("one\ntwo | three\n\n"), "two   three");
        assert!(end_of(&long).starts_with("… x") && end_of(&long).chars().count() == 252);
    }

    /// spec 006 FR15: a text that a branch takes apart in another way is as it has it, and one that it only has an older reader for is as today's takes it apart.
    #[test]
    fn a_text_is_taken_apart_as_whoever_changed_it_does() {
        let ours = [("a/1", State::Done), ("a/2", to_write())];
        let old = [("a/1-2", to_write())];
        let found = join(&said(&ours, &[]), &said(&ours, &[]), theirs(&["a"], &old, &old, vec![])).unwrap();
        assert!(found.now == units(&ours) && found.by_its_own.is_empty());
        let cut = [("a/1", State::ReadOnce), ("a/2/1", State::ReadOnce), ("a/2/2", to_write())];
        let found = join(&said(&ours, &[]), &said(&ours, &[]), theirs(&["a"], &old, &cut, vec![])).unwrap();
        assert_eq!(
            found.now,
            units(&[("a/1", State::Done), ("a/2/1", State::ReadOnce), ("a/2/2", to_write())])
        );
    }
}
