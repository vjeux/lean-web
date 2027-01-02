//! Which modules take more memory than a small machine has when Lean builds them (spec 003 FR17). `lake build Crypto` was killed on a machine with 6 GB on Dec 31 2026, for one module took 12:
//! with a single one of these nobody there can build the library that it is in. They come one at a time, each a theorem by `decide` that got longer, and nobody sees it on a machine with 200 GB.
//!
//! So a build by stock Lean, which has a process for each module, sees what each takes. `xtask/large.toml` has those that were above the limit when this began, and gets no new name: a module that is
//! too large is cut, and whoever cuts one of these takes its line out. What a module took is kept until it is built again, for only then somebody sees it.
//!
//! The same goes for its time. Lean looks at a module from its beginning to its end, so no number of processors helps, and all that imports it waits: on the same day one `#guard`, which asked for the same
//! things thousands of times, kept each landing that reached it waiting for three minutes, and everybody else who built its library.
//!
//! Where every processor is busy a module takes up to two and a half times of what it takes by itself: with that, on the same day, a landing refused two that needed 101 seconds together. So one that is over the limit
//! beside others is built once more when they are done (`Alone`), and what it takes then counts. A landing leaves that to the cycle (`Held::later`): on Jan 1 2027 two of them waited for one module each at their end, 42 and 117 seconds
//! with a whole machine, and both modules were fast enough by themselves.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::UNIX_EPOCH;

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};

use crate::fetch;
use crate::processes::Size;
use crate::repo::{self, Repo};
use crate::tree::{Finding, Tree};

/// The list.
pub const LIST: &str = "xtask/large.toml";

/// How much one may take, in MiB.
pub const MOST: u64 = 4_096;

/// What one of the list takes less than when it was cut: it takes some more or less each time.
const CUT: u64 = MOST / 4 * 3;

/// How long a processor may be at one, in seconds. A minute is what it should take (spec 003 FR17); the same module takes a third more on one machine than on another, and nobody is held back by that. On
/// Dec 31 2026 the longest took 81 s by itself.
const LONGEST: u64 = 120;

/// What one may take beside others, in seconds: two and a half times as long. Whoever is above that takes too long by itself as well, and nobody has to measure it.
const LONGEST_BESIDE: u64 = LONGEST * 5 / 2;

/// How a line begins that says which module the cycle has to measure: a landing says it again at its end, and goes on.
pub const TO_BE_MEASURED: &str = "left for the cycle to measure: ";

/// What each module took when it was built last, by its name: only those that somebody could ask about.
const RECORD: &str = "target/stock/memory.json";
const KEPT: u64 = 1_024;
const KEPT_SECONDS: u64 = 30;

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct List {
    /// Each with what it took, in MiB.
    modules: BTreeMap<String, u64>,
}

impl List {
    fn read(text: &str) -> Result<List> {
        toml::from_str(text).with_context(|| format!("reading {LIST}"))
    }

    fn of(tree: &Tree) -> Result<List> {
        tree.files.get(LIST).map_or_else(|| Ok(List::default()), |text| List::read(text))
    }
}

/// What a module took, and when what came of it was written: with another time it was built again.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Took {
    megabytes: u64,
    #[serde(default)]
    milliseconds: u64,
    written: u128,
    /// Whether its time is what it took by itself.
    #[serde(default)]
    is_alone: bool,
    /// Of what its time by itself was measured.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    measured: Option<Measured>,
}

/// The module as it was when somebody measured it by itself.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Measured {
    /// A number of its source.
    source: String,
    /// What it had taken beside others just before, in milliseconds.
    beside: u64,
}

impl Measured {
    /// Whether one with this source that took so long beside others now can be as quick by itself as it was then. Something below it can have become slower, which shows beside others too.
    fn is_as_before(&self, source: &str, beside: u64) -> bool {
        self.source == source && beside <= self.beside + self.beside / 4
    }
}

impl Took {
    fn size(&self) -> Size {
        Size { megabytes: self.megabytes, milliseconds: self.milliseconds }
    }
}

/// Whether somebody could ask about a module that takes so much.
fn is_kept(size: &Size) -> bool {
    size.megabytes >= KEPT || size.milliseconds >= KEPT_SECONDS * 1_000
}

/// What each of these modules takes when it is built, or replayed, by itself, and nothing else beside it.
pub type Alone<'a> = dyn Fn(&str) -> Result<Size> + 'a;

/// Whether a module took longer than one may.
fn is_slow(size: &Size) -> bool {
    size.milliseconds > LONGEST * 1_000
}

/// What is wrong with the modules that a build has made, and what has to be said of those that nobody has measured by themselves yet.
#[derive(Debug, Default)]
pub struct Held {
    pub wrong: Vec<Finding>,
    pub later: Vec<String>,
}

/// Of those that took too long beside others, and that nobody measures now: which the cycle has to measure, and which are too slow whoever measures them.
pub fn later(slow: &BTreeMap<String, Size>, beside: usize) -> Held {
    let mut held = Held::default();
    for (module, size) in slow {
        let seconds = size.milliseconds / 1_000;
        if seconds >= LONGEST_BESIDE {
            let what = format!(
                "took {seconds} s of a processor beside {beside} others, which is more than {LONGEST_BESIDE}, two and a half times of the {LONGEST} that one may take by itself (spec 003 FR17): everybody who \
                 builds its library waits for it, and every landing that reaches it. `lean -Dprofiler=true` says what in it takes so long: have a `#guard` ask for each thing once, or cut the module up"
            );
            held.wrong.push(Finding::new(module, 0, what));
        } else {
            held.later.push(format!(
                "{TO_BE_MEASURED}{module} took {seconds} s of a processor beside {beside} others, and {LONGEST} are the most that one may take by itself (spec 003 FR17): cut it up before the cycle refuses it"
            ));
        }
    }
    held
}

/// Measure those again that took too long, by themselves, one after the other: beside others nobody can tell a slow module from a busy machine.
fn alone(sizes: &mut BTreeMap<String, Size>, beside: usize, by_itself: &Alone) -> Result<()> {
    for (module, size) in sizes.iter_mut().filter(|(_, size)| is_slow(size)) {
        let own = by_itself(module).with_context(|| format!("measuring {module} by itself"))?;
        println!(
            "{module} took {} s of a processor beside {beside} others, and {} s by itself, which counts",
            size.milliseconds / 1_000,
            own.milliseconds / 1_000
        );
        size.milliseconds = own.milliseconds;
    }
    Ok(())
}

/// Hold what a build has made in this directory of modules to the limit: `took` is what was seen of those that were built now. What is wrong with others that were built before is said again, once they were
/// measured by themselves too: what an earlier check saw of them can be what they took beside others. Without `by_itself` nobody measures them now, and it is said of each of those that the cycle has to (`later`): what they took beside others stays in
/// the record until somebody does. What one with the same source took by itself before counts for it then, for nearly every landing builds some module again that takes long and is as it was; whoever measures, the cycle among them, does
/// that again.
pub fn hold(
    repo: &Repo,
    modules: &Path,
    libraries: &[&str],
    took: &BTreeMap<String, Size>,
    by_itself: Option<&Alone>,
) -> Result<Held> {
    let record = repo.path(RECORD);
    let written = |module: &str| written(modules, module);
    // Another commit can have left what is of a library that this build did not ask for, and what has no source any more.
    let sources: BTreeMap<String, String> =
        crate::modules::load(repo)?.into_iter().map(|module| (module.name, module.text)).collect();
    let source = |module: &str| sources.get(module).map(|text| fetch::sha256(text.as_bytes()));
    let before = recorded(repo);
    let mut now = kept(repo, modules);
    for (module, size) in took.iter().filter(|(_, size)| is_kept(size)) {
        if let Some(written) = written(module) {
            let Size { megabytes, milliseconds } = *size;
            let mut own = Took { megabytes, milliseconds, written, is_alone: false, measured: None };
            let known = before.get(module).filter(|_| by_itself.is_none() && is_slow(size));
            if let Some((known, measured)) = known.and_then(|known| Some((known, known.measured.as_ref()?)))
                && source(module).is_some_and(|source| measured.is_as_before(&source, milliseconds))
            {
                own = Took {
                    milliseconds: known.milliseconds,
                    is_alone: true,
                    measured: known.measured.clone(),
                    ..own
                };
            }
            now.insert(module.clone(), own);
        }
    }
    let is_own = |module: &str| {
        let is_asked = libraries.is_empty() || libraries.iter().any(|library| is_of(module, library));
        is_asked && sources.contains_key(module)
    };
    // One that was measured by itself already is as slow as it was then.
    let mut slow: BTreeMap<String, Size> = now
        .iter()
        .filter(|(module, own)| !own.is_alone && is_own(module))
        .map(|(module, own)| (module.clone(), own.size()))
        .collect();
    slow.retain(|_, size| is_slow(size));
    if let Some(by_itself) = by_itself {
        alone(&mut slow, took.len().saturating_sub(1), by_itself)?;
        for (module, size) in std::mem::take(&mut slow) {
            let source = source(&module);
            now.entry(module).and_modify(|own| {
                own.measured = source.map(|source| Measured { source, beside: own.milliseconds });
                (own.milliseconds, own.is_alone) = (size.milliseconds, true);
            });
        }
    }
    let mut held = later(&slow, took.len().saturating_sub(1));
    if let Some(directory) = record.parent().filter(|_| !now.is_empty()) {
        std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
        std::fs::write(&record, serde_json::to_string(&now)?)
            .with_context(|| format!("writing {}", record.display()))?;
    }
    let kept = now.iter().filter(|(module, _)| is_own(module));
    let of = |module: &str, size: Size| match slow.contains_key(module) {
        true => Size { milliseconds: 0, ..size },
        false => size,
    };
    let kept = kept.map(|(module, took)| (module.as_str(), of(module, took.size())));
    let small = took.iter().filter(|(module, size)| !is_kept(size) && written(module).is_some());
    let small = small.map(|(module, size)| (module.as_str(), *size));
    let sizes: Vec<(&str, Size)> = kept.chain(small).collect();
    held.wrong.extend(judge(&List::of(&Tree::load(repo)?)?, &sizes));
    Ok(held)
}

fn recorded(repo: &Repo) -> BTreeMap<String, Took> {
    let text = std::fs::read_to_string(repo.path(RECORD)).unwrap_or_default();
    serde_json::from_str(&text).unwrap_or_default()
}

/// What the record has of the modules that are as they were built then.
fn kept(repo: &Repo, modules: &Path) -> BTreeMap<String, Took> {
    let mut all = recorded(repo);
    all.retain(|module, took| written(modules, module) == Some(took.written));
    all
}

/// When what came of a module was written.
fn written(modules: &Path, module: &str) -> Option<u128> {
    let path = modules.join(module.replace('.', "/")).with_extension("olean");
    let time = std::fs::metadata(path).ok()?.modified().ok()?;
    Some(time.duration_since(UNIX_EPOCH).ok()?.as_nanos())
}

/// Whether a module is one of a library, or of what a build is told beside those: `Pdf`, or `Pdf.Text`.
fn is_of(module: &str, library: &str) -> bool {
    module.strip_prefix(library).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// Take out those that took too long, each with what it took; what it took of memory stays, for nobody shares that.
pub fn take_slow(sizes: &mut BTreeMap<String, Size>) -> BTreeMap<String, Size> {
    let slow: BTreeMap<String, Size> = sizes
        .iter()
        .filter(|(_, size)| is_slow(size))
        .map(|(module, size)| (module.clone(), *size))
        .collect();
    sizes
        .iter_mut()
        .filter(|(module, _)| slow.contains_key(*module))
        .for_each(|(_, size)| size.milliseconds = 0);
    slow
}

/// The modules that stock Lean's kernel took more memory or more time for than one may take, and that the list does not have: what `replay` finds. One that took too long beside others is replayed once more by
/// itself.
pub fn above(repo: &Repo, sizes: &mut BTreeMap<String, Size>, by_itself: &Alone) -> Result<Vec<Finding>> {
    alone(sizes, sizes.len().saturating_sub(1), by_itself)?;
    let is_fine = |size: &Size| size.megabytes <= MOST && !is_slow(size);
    if sizes.values().all(is_fine) {
        return Ok(Vec::new());
    }
    let list = List::of(&Tree::load(repo)?)?;
    Ok(sizes.iter().flat_map(|(module, size)| too_much(&list, module, size)).collect())
}

/// What `build --stock --changed` says before a hand-off of the modules that take more memory than one may: what the landing would refuse, which has every one of them built by stock Lean beside the others of its
/// library. Their time is said there, and judged by the landing, which measures a slow one by itself.
pub fn too_large(repo: &Repo, sizes: &[(&str, Size)]) -> Result<Vec<String>> {
    if sizes.iter().all(|(_, size)| size.megabytes <= MOST) {
        return Ok(Vec::new());
    }
    let list = List::of(&Tree::load(repo)?)?;
    let of_memory = |size: &Size| Size { megabytes: size.megabytes, milliseconds: 0 };
    let found = sizes.iter().flat_map(|(module, size)| too_much(&list, module, &of_memory(size)));
    Ok(found.map(|own| own.to_string()).collect())
}

/// What is wrong with a module that takes so much: more memory than one may take, when the list does not have it, or more time.
fn too_much(list: &List, module: &str, size: &Size) -> Vec<Finding> {
    let Size { megabytes, milliseconds } = *size;
    let mut found = Vec::new();
    if megabytes > MOST && !list.modules.contains_key(module) {
        let what = format!(
            "takes {megabytes} MB, and {MOST} are the most (spec 003 FR17): nobody can build its library on a small machine. Cut it up: a theorem over many cases in one for each part of them, and a \
             long module in several"
        );
        found.push(Finding::new(module, 0, what));
    }
    let seconds = milliseconds / 1_000;
    if is_slow(size) {
        let what = format!(
            "takes {seconds} s of a processor by itself, and {LONGEST} are the most (spec 003 FR17): everybody who builds its library waits for it, and every landing that reaches it. `lean -Dprofiler=true` says \
             what in it takes so long: have a `#guard` ask for each thing once, or cut the module up"
        );
        found.push(Finding::new(module, 0, what));
    }
    found
}

fn judge(list: &List, sizes: &[(&str, Size)]) -> Vec<Finding> {
    let mut found = Vec::new();
    for (module, size) in sizes {
        found.extend(too_much(list, module, size));
        if size.megabytes < CUT && list.modules.contains_key(*module) {
            let what = format!("{module} takes {} MB now: take its line out", size.megabytes);
            found.push(Finding::new(LIST, 0, what));
        }
    }
    found
}

/// What is wrong with the list by itself, and with what a change has done to it: nothing is added, and what goes out was built again, for something of the Lean is another one. A name of no module is
/// refused.
pub fn check(repo: &Repo, base: &str, tree: &Tree) -> Result<Vec<Finding>> {
    let list = List::of(tree)?;
    let show = format!("{base}:{LIST}");
    let before = repo::output(repo.command("git").args(["show", &show])).ok();
    let before = before.map(|text| List::read(&text)).transpose()?;
    let modules: BTreeSet<String> =
        crate::modules::load(repo)?.into_iter().map(|module| module.name).collect();
    let changed = repo::output(repo.command("git").args(["diff", "--name-only", base]))?;
    let is_built = changed.lines().any(|path| path.ends_with(".lean") || path == "lean-toolchain");
    Ok(wrong(&list, before.as_ref(), &modules, is_built))
}

fn wrong(list: &List, before: Option<&List>, modules: &BTreeSet<String>, is_built: bool) -> Vec<Finding> {
    let mut found = Vec::new();
    let gone = before.iter().flat_map(|before| before.modules.keys());
    for module in gone.filter(|module| !list.modules.contains_key(*module)) {
        if modules.contains(module) && !is_built {
            let what =
                format!("{module} went out, and nothing of the Lean is another one: it takes what it took");
            found.push(Finding::new(LIST, 0, what));
        }
    }
    for module in list.modules.keys() {
        if !modules.contains(module) {
            found.push(Finding::new(LIST, 0, format!("there is no module {module}: take its line out")));
        } else if before.is_some_and(|before| !before.modules.contains_key(module)) {
            let what = format!(
                "{module} is new there, and the list gets no new name (spec 003 FR17): cut the module up"
            );
            found.push(Finding::new(LIST, 0, what));
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    fn list(modules: &[&str]) -> List {
        List { modules: modules.iter().map(|module| (module.to_string(), 9_000)).collect() }
    }

    /// Whether the record has a module that took too long beside others, and that nobody has measured by itself since.
    fn has_slow(repo: &Repo, modules: &Path) -> bool {
        kept(repo, modules).values().any(|took| !took.is_alone && is_slow(&took.size()))
    }

    /// spec 003 FR17: a module that takes more than a small machine has is refused, unless the list has it, and one of the list that was cut goes out of it. The list gets no new name.
    #[test]
    fn no_module_takes_more_than_a_small_machine_has() {
        let of = |list: &List, sizes: &[(&str, u64)]| -> Vec<String> {
            let sizes: Vec<(&str, Size)> =
                sizes.iter().map(|(module, megabytes)| (*module, size(*megabytes, 0))).collect();
            judge(list, &sizes).iter().map(ToString::to_string).collect()
        };
        let found = of(&list(&["A.B"]), &[("A.B", 9_000), ("A.C", MOST), ("A.D", MOST + 1)]);
        assert!(found.len() == 1 && found[0].starts_with("A.D: takes 4097 MB, and"), "{found:?}");
        // Some more or less each time says nothing of one of the list.
        assert_eq!(of(&list(&["A.B"]), &[("A.B", MOST - 1)]), [""; 0]);
        let found = of(&list(&["A.B"]), &[("A.B", 900)]);
        assert!(
            found.len() == 1 && found[0].ends_with("A.B takes 900 MB now: take its line out"),
            "{found:?}"
        );
        let modules: BTreeSet<String> = ["A.B", "A.C"].map(str::to_string).into();
        let of = |now: &[&str], before: Option<&[&str]>, is_built: bool| {
            wrong(&list(now), before.map(list).as_ref(), &modules, is_built).len()
        };
        assert_eq!(of(&["A.B", "A.C"], None, false), 0);
        assert_eq!(
            (of(&["A.B"], Some(&["A.B", "A.C"]), true), of(&["A.B"], Some(&["A.B", "A.C"]), false)),
            (0, 1)
        );
        assert_eq!(of(&["A.B", "A.C"], Some(&["A.B"]), true), 1);
        assert_eq!(of(&["A.B", "A.Gone"], Some(&["A.B", "A.Gone"]), true), 1);
        assert_eq!(of(&["A.B"], Some(&["A.B", "A.Gone"]), false), 0);
    }

    /// spec 003 FR17: what a landing would refuse for its memory is known before a hand-off; the list holds there too, and how long a module takes beside others is only said.
    #[test]
    fn a_hand_off_says_which_modules_are_too_large() {
        let repo = Repo::find().unwrap();
        let listed = List::of(&Tree::load(&repo).unwrap()).unwrap();
        let known = listed.modules.keys().next().map_or("A.B", String::as_str);
        let sizes = [("A.C", size(MOST, 900_000)), ("A.D", size(23_099, 0)), (known, size(MOST + 30, 0))];
        let found = too_large(&repo, &sizes).unwrap();
        assert!(found[0].starts_with("A.D: takes 23099 MB, and 4096 are the most"), "{found:?}");
        assert_eq!(found.len(), if listed.modules.is_empty() { 2 } else { 1 }, "{found:?}");
        assert_eq!(too_large(&repo, &sizes[..1]).unwrap(), [""; 0]);
    }

    fn size(megabytes: u64, milliseconds: u64) -> Size {
        Size { megabytes, milliseconds }
    }

    /// spec 003 FR17, spec 004 FR10: a module that a processor is at for longer than one may take is refused, by a build and by `replay`, and no list forgives that.
    #[test]
    fn no_module_keeps_everybody_waiting() {
        let of = |megabytes: u64, milliseconds: u64| -> Vec<String> {
            let found = judge(&list(&["A.B"]), &[("A.B", size(megabytes, milliseconds))]);
            found.iter().map(ToString::to_string).collect()
        };
        assert_eq!(of(4_000, LONGEST * 1_000), [""; 0]);
        let found = of(9_000, LONGEST * 1_000 + 1);
        assert!(
            found.len() == 1 && found[0].starts_with("A.B: takes 120 s of a processor by itself, and"),
            "{found:?}"
        );
        let scratch = Scratch::new("long");
        scratch.commit(&[(LIST, Some("[modules]\n"))], "One");
        let above = |megabytes: u64, milliseconds: u64| {
            let mut sizes = [("A.B".to_string(), size(megabytes, milliseconds))].into();
            let as_slow = |_: &str| Ok(size(megabytes, milliseconds));
            super::above(&scratch.0, &mut sizes, &as_slow).unwrap().len()
        };
        assert_eq!([above(MOST, 9_000), above(MOST + 1, 9_000), above(9, 200_000)], [0, 1, 1]);
        assert_eq!(above(9_000, 200_000), 2);
    }

    /// spec 003 FR17, spec 004 FR10: where every processor is busy a module takes more than twice of what it takes by itself, so one that took too long beside others is built, or replayed, by itself once more, and is
    /// refused by what it takes then. Others are not, and nor is one again that was already.
    #[test]
    fn a_module_is_refused_by_what_it_takes_by_itself() {
        let scratch = Scratch::new("alone");
        let repo = &scratch.0;
        let sources =
            [(".gitignore", Some("target/")), ("lean/A/B.lean", Some("")), ("lean/A/C.lean", Some(""))];
        scratch.commit(&sources, "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        for module in ["A/B.olean", "A/C.olean"] {
            std::fs::write(built.join(module), "built").unwrap();
        }
        let asked = std::cell::RefCell::new(Vec::new());
        let by_itself = |module: &str| {
            asked.borrow_mut().push(module.to_string());
            Ok(size(1, if module == "A.B" { 60_000 } else { 121_000 }))
        };
        let of = |sizes: [u64; 2]| -> BTreeMap<String, Size> {
            ["A.B", "A.C"].map(str::to_string).into_iter().zip(sizes.map(|own| size(100, own))).collect()
        };
        let mut both = of([150_000, 130_000]);
        let found = super::above(repo, &mut both, &by_itself).unwrap();
        assert!(found.len() == 1 && found[0].path == "A.C", "{found:?}");
        assert!(found[0].message.contains("takes 121 s of a processor by itself"), "{found:?}");
        assert_eq!(asked.take(), ["A.B", "A.C"]);
        // What it took of memory is what it took beside others: nobody shares that.
        assert_eq!(both["A.B"], size(100, 60_000));
        assert!(super::above(repo, &mut of([1_000, 119_000]), &by_itself).unwrap().is_empty());
        // Whoever leaves them to somebody else keeps what they took, and goes on with the others.
        let mut sizes = of([150_000, 119_000]);
        assert_eq!(take_slow(&mut sizes), [("A.B".to_string(), size(100, 150_000))].into());
        assert_eq!((sizes["A.B"], sizes["A.C"]), (size(100, 0), size(100, 119_000)));
        let hold = |took: &BTreeMap<String, Size>| {
            let held = super::hold(repo, &built, &[], took, Some(&by_itself)).unwrap();
            assert!(held.later.is_empty(), "somebody measures them now: {:?}", held.later);
            held.wrong.iter().map(|own| own.path.clone()).collect::<Vec<_>>()
        };
        assert_eq!((hold(&of([150_000, 130_000])), asked.take().len()), (vec!["A.C".to_string()], 2));
        // It is refused again without being built again.
        assert_eq!((hold(&BTreeMap::new()), asked.take().len()), (vec!["A.C".to_string()], 0));
        // What a check of before Dec 31 2026 has kept does not say how it was measured.
        let record = repo.path(RECORD);
        let text = std::fs::read_to_string(&record).unwrap().replace(",\"is_alone\":true", "");
        std::fs::write(&record, text).unwrap();
        assert_eq!(
            (hold(&BTreeMap::new()), asked.take()),
            (vec!["A.C".to_string()], vec!["A.C".to_string()])
        );
        // Nobody can say how long one takes that does not build.
        let fails = |_: &str| anyhow::bail!("it does not build");
        let why = super::hold(repo, &built, &[], &of([150_000, 1]), Some(&fails)).unwrap_err();
        assert_eq!(format!("{why:#}"), "measuring A.B by itself: it does not build");
        // A build that leaves it to somebody else says which they are and passes, but refuses what takes too much memory as ever; and whoever measures them later finds them in the record.
        std::fs::remove_file(&record).unwrap();
        let said = |took: &BTreeMap<String, Size>| super::hold(repo, &built, &[], took, None).unwrap();
        let later = |took: &BTreeMap<String, Size>| said(took).wrong;
        assert!(!has_slow(repo, &built));
        let held = said(&of([150_000, 130_000]));
        assert_eq!((held.wrong.len(), asked.take().len()), (0, 0));
        let starts = ["A.B took 150 s", "A.C took 130 s"].map(|own| format!("{TO_BE_MEASURED}{own}"));
        assert!(
            held.later.len() == 2 && held.later.iter().zip(&starts).all(|(line, own)| line.starts_with(own)),
            "{held:?}"
        );
        assert!(has_slow(repo, &built));
        assert_eq!(later(&BTreeMap::new()).len(), 0);
        let too_large = [("A.B".to_string(), size(MOST + 1, 150_000))].into();
        let found = later(&too_large);
        assert!(found.len() == 1 && found[0].message.contains("nobody can build its library"), "{found:?}");
        assert_eq!(later(&of([150_000, 130_000])).len(), 0);
        assert_eq!(
            (hold(&BTreeMap::new()), asked.take()),
            (vec!["A.C".to_string()], vec!["A.B".to_string(), "A.C".to_string()])
        );
        assert_eq!((later(&BTreeMap::new()).len(), asked.take().len()), (1, 0));
        assert!(!has_slow(repo, &built));
    }

    /// spec 003 FR17, spec 004 FR10: nobody waits in a landing until a module that took too long beside others is measured by itself: it is said, and the cycle does that. One that took more than two and a half times of what it may is refused at once, for no machine is so busy.
    #[test]
    fn a_landing_leaves_slow_modules_to_the_cycle() {
        let of = |seconds: u64| {
            let held = super::later(&[("A.B".to_string(), size(100, seconds * 1_000))].into(), 7);
            (held.wrong.len(), held.later)
        };
        let (wrong, said) = of(LONGEST_BESIDE - 1);
        assert!(wrong == 0 && said.len() == 1, "{said:?}");
        assert!(
            said[0].starts_with(TO_BE_MEASURED)
                && said[0].contains("A.B took 299 s of a processor beside 7 others")
        );
        assert_eq!(of(LONGEST_BESIDE), (1, vec![]));
        let scratch = Scratch::new("for-the-cycle");
        let repo = &scratch.0;
        scratch.commit(&[(".gitignore", Some("target/")), ("lean/A/B.lean", Some(""))], "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        std::fs::write(built.join("A/B.olean"), "built").unwrap();
        let hold = |seconds: u64| {
            let took = [("A.B".to_string(), size(100, seconds * 1_000))].into();
            let held = super::hold(repo, &built, &[], &took, None).unwrap();
            (held.wrong.len(), held.later.len())
        };
        assert_eq!([hold(119), hold(200), hold(400)], [(0, 0), (0, 1), (1, 0)]);
    }

    /// spec 003 FR17, spec 004 FR10: in a landing, one that takes long and has the same source as when it was measured by itself is as quick as it was then, unless it takes more than a quarter longer beside others than then. Whoever
    /// measures does it again.
    #[test]
    fn what_a_module_took_by_itself_stands_as_long_as_its_source() {
        let scratch = Scratch::new("as-before");
        let repo = &scratch.0;
        scratch.commit(&[(".gitignore", Some("target/")), ("lean/A/B.lean", Some("def a := 1"))], "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        let path = built.join("A/B.olean");
        let count = std::cell::Cell::new(0);
        let by_itself = |_: &str| {
            count.set(count.get() + 1);
            Ok(size(100, 90_000))
        };
        // Each build writes it at another time.
        let build = |at: u64, milliseconds: u64, by_itself: Option<&Alone>| {
            std::fs::write(&path, "built").unwrap();
            let time = UNIX_EPOCH + std::time::Duration::from_secs(at);
            std::fs::File::options().write(true).open(&path).unwrap().set_modified(time).unwrap();
            let took = [("A.B".to_string(), size(100, milliseconds))].into();
            let held = super::hold(repo, &built, &[], &took, by_itself).unwrap();
            let is_slow = has_slow(repo, &built);
            assert!(held.wrong.is_empty() && held.later.len() == usize::from(is_slow), "{held:?}");
            is_slow
        };
        let measure = || {
            let held = super::hold(repo, &built, &[], &BTreeMap::new(), Some(&by_itself)).unwrap();
            assert!(held.wrong.is_empty() && held.later.is_empty(), "{held:?}");
        };
        // Nobody knows it yet; then somebody measures it.
        assert!(build(1, 200_000, None));
        measure();
        assert_eq!((has_slow(repo, &built), count.get()), (false, 1));
        assert!(!build(2, 240_000, None) && !build(3, 250_000, None));
        // Much longer beside others than when it was measured.
        assert!(build(4, 251_000, None));
        measure();
        // Another source.
        std::fs::write(repo.path("lean/A/B.lean"), "def a := 2").unwrap();
        assert!(build(5, 200_000, None));
        measure();
        assert!(!build(6, 200_000, None));
        assert_eq!(count.get(), 3);
        // A build that measures at once does so again.
        assert!(!build(7, 200_000, Some(&by_itself)));
        assert_eq!(count.get(), 4);
    }

    /// Nobody asks for a module by itself here.
    fn nobody(module: &str) -> Result<Size> {
        anyhow::bail!("{module} was fast enough")
    }

    /// spec 003 FR17: what a module took is said again until it is built again, for a second build sees nothing of what is built already.
    #[test]
    fn what_a_module_took_is_kept_until_it_is_built_again() {
        let scratch = Scratch::new("large");
        let repo = &scratch.0;
        let sources =
            [(".gitignore", Some("target/")), ("lean/A/B.lean", Some("")), ("lean/A/C.lean", Some(""))];
        scratch.commit(&sources, "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        let build = |module: &str, at: u64| {
            let path = built.join(module.replace('.', "/")).with_extension("olean");
            std::fs::write(&path, "built").unwrap();
            let time = UNIX_EPOCH + std::time::Duration::from_secs(at);
            std::fs::File::options().write(true).open(&path).unwrap().set_modified(time).unwrap();
        };
        let hold = |took: &[(&str, u64)]| {
            let took = took.iter().map(|(module, own)| (module.to_string(), size(*own, 1_000))).collect();
            super::hold(repo, &built, &[], &took, Some(&nobody)).unwrap().wrong.len()
        };
        build("A.B", 1);
        build("A.C", 1);
        assert_eq!(hold(&[("A.B", 5_000), ("A.C", 2_000)]), 1);
        assert_eq!(hold(&[]), 1);
        // It is built again, and went by too quickly for anybody to see it.
        build("A.B", 2);
        assert_eq!(hold(&[]), 0);
        build("A.C", 3);
        assert_eq!(hold(&[("A.C", 6_000)]), 1);
        assert_eq!(hold(&[]), 1);
        // The same for one that is small and takes long.
        build("A.C", 4);
        let long = [("A.C".to_string(), size(90, 200_000))].into();
        let as_slow = |_: &str| Ok(size(90, 200_000));
        assert_eq!(super::hold(repo, &built, &[], &long, Some(&as_slow)).unwrap().wrong.len(), 1);
        assert_eq!(hold(&[]), 1);
    }

    /// spec 003 FR17: a build says nothing of a module that it was not asked for, nor of one that has no source: another commit left them there, and nobody knows how they are here.
    #[test]
    fn what_another_commit_left_is_not_judged() {
        let scratch = Scratch::new("large-left");
        let repo = &scratch.0;
        scratch.commit(&[(".gitignore", Some("target/")), ("lean/A/B.lean", Some(""))], "One");
        let built = repo.path("target/built");
        std::fs::create_dir_all(built.join("A")).unwrap();
        for module in ["B", "Gone"] {
            std::fs::write(built.join("A").join(module).with_extension("olean"), "built").unwrap();
        }
        let took: BTreeMap<String, Size> = [("A.B", 5_000), ("A.Gone", 9_000)]
            .map(|(module, own)| (module.to_string(), size(own, 1)))
            .into();
        let of = |libraries: &[&str]| -> Vec<String> {
            super::hold(repo, &built, libraries, &took, Some(&nobody))
                .unwrap()
                .wrong
                .iter()
                .map(|found| found.path.clone())
                .collect()
        };
        let own = vec!["A.B".to_string()];
        assert_eq!((of(&[]), of(&["A"]), of(&["A.B"])), (own.clone(), own.clone(), own));
        assert_eq!(of(&["B", "Ab"]), Vec::<String>::new());
        // Nor is one measured by itself that nobody asked for: it can be one that does not build here.
        let slow = [("A.B".to_string(), size(5, 900_000)), ("A.Gone".to_string(), size(5, 900_000))].into();
        assert!(super::hold(repo, &built, &["B"], &slow, Some(&nobody)).unwrap().wrong.is_empty());
        assert!(super::hold(repo, &built, &["A"], &slow, Some(&nobody)).is_err());
    }
}
