//! How far the whole project is (spec 006 FR13, FR15): `cargo xtask progress`. What a lane writes is on its branch long before it lands, so every branch is
//! counted, by the readers and the rules of this checkout (`branches.rs`), and all of them become one count, unit by unit. What a branch says of a unit is what it has changed there since it left main, and
//! main has the rest: so a unit that main has opened again is not done because an old branch still has it so. Where several branches change a unit, the lane decides
//! that its text belongs to by `xtask/lanes.toml`, or else the newest one. What cannot be counted is named with why, and the command fails.
//!
//! Every count goes to the branch `counted` with its time, and `--since` holds the one of now against the one of then.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::process::Stdio;
use std::sync::Mutex;

use anyhow::{Context as _, Result, ensure};
use conformance::grouped;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use units::scope;

use crate::branches::{self, OfBranch, OfMain, Ours};
use crate::callers::Unused;
use crate::cli::{Args, Verdict};
use crate::coverage::{
    self, AllStates, AllUndone, Listed, State, THEOREM, Texts, UNHELD, UNSEEN, what_does_nothing,
};
use crate::kinds::{self, Did};
use crate::landed::{Landed, OnMain};
use crate::lanes::{self, Lane, Lanes, Part, Step};
use crate::on_main::{self, Put};
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::written::{self, Cites, FIRST_ENTRY, Homes, Moved, by_name};
use crate::{clock, counts, going, map, reach, room};

/// Where the branches of all lanes are, unless somebody says another place.
const REFS: &str = "refs/remotes/hub/";

/// The remote of that.
pub const HUB: &str = "hub";

/// What has landed.
const MAIN: &str = "origin/main";

/// A text and the name of a unit in it.
type Name<'a> = (&'a str, &'a str);

fn name(unit: &Listed) -> Name<'_> {
    (&unit.text, &unit.unit)
}

fn is_open(state: &State) -> bool {
    matches!(state, State::ToWrite(_) | State::Undecided(_))
}

/// A lane's branch, or one of them, by what it brings to main.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Branch {
    lane: String,
    /// `state/fonts`.
    name: String,
    /// The commit that was counted, and when it was made.
    commit: String,
    time: u64,
    brings: Brings,
    /// The units that main has opened again since (`Undone:`): what an older branch has of these says nothing. Of a part of a text that is so for all of it, for who has the Lean that main has thrown away has it from before.
    opened: AllUndone,
}

/// What the units of main are with a branch on it, where they are others.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Brings {
    /// The units that are something else there than on main.
    changed: Vec<Change>,
    /// The texts that it takes apart in another way.
    cut: BTreeMap<String, Cut>,
    /// The texts that its own readers count too.
    by_its_own: BTreeSet<String>,
    /// The files in which main has changed the same lines, so that they are as main has them.
    stays: BTreeSet<String>,
}

/// What a branch says of a unit.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Change {
    /// How far main has it without the branch; none when it is not there.
    was: Option<State>,
    unit: Listed,
    /// A commit of the branch says that it was found wrong, and it is open.
    is_undone: bool,
}

/// A text of which a branch has other units than main: the names that this has, and all that it has itself.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Cut {
    then: BTreeSet<String>,
    now: Vec<Listed>,
}

/// Which lanes write what is a subsystem's of a text.
#[derive(Debug, Default)]
struct Owners(BTreeMap<(String, String), Vec<String>>);

impl Owners {
    fn of<'a>(lanes: &Lanes, units: impl Iterator<Item = &'a Listed>) -> Owners {
        let all: BTreeSet<(&str, &str)> =
            units.map(|unit| (unit.text.as_str(), unit.subsystem.as_str())).collect();
        let of_one = |(text, subsystem): (&str, &str)| {
            let own = lanes
                .writing()
                .filter(|(_, lane)| lane.steps.iter().any(|step| step.is_for(text, subsystem)));
            ((text.to_string(), subsystem.to_string()), own.map(|(name, _)| name.clone()).collect())
        };
        Owners(all.into_iter().map(of_one).collect())
    }

    fn lanes(&self, unit: &Listed) -> &[String] {
        self.0.get(&(unit.text.clone(), unit.subsystem.clone())).map_or(&[], Vec::as_slice)
    }
}

impl Brings {
    /// What is another one with the branch than without it. `undone` are the units that commits of it call wrong.
    fn compare(&mut self, then: &[Listed], now: Vec<Listed>, undone: &AllUndone) {
        let old = by_name(then);
        let mut names: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
        for unit in then {
            names.entry(&unit.text).or_default().insert(unit.unit.clone());
        }
        let mut texts: BTreeMap<String, Vec<Listed>> = BTreeMap::new();
        for unit in now {
            texts.entry(unit.text.clone()).or_default().push(unit);
        }
        for (text, units) in texts {
            let then = names.get(&text[..]).cloned().unwrap_or_default();
            for unit in &units {
                let was = old.get(&name(unit)).copied();
                if was != Some(&unit.state) {
                    let is_said = undone.has_opened(unit, was);
                    self.changed.push(Change {
                        was: was.cloned(),
                        is_undone: is_said && is_open(&unit.state),
                        unit: unit.clone(),
                    });
                }
            }
            if units.len() != then.len() || !units.iter().all(|unit| then.contains(&unit.unit)) {
                self.cut.insert(text, Cut { then, now: units });
            }
        }
    }
}

/// What main and all branches have together, each unit with the branch that says so, or none for main. How a text is taken apart comes from one place, so that nothing
/// counts twice: from the branch that decides of the text when it takes it apart in another way, unless main does so too since then and has more of it written.
///
/// Of a unit the lane decides that its text belongs to. Where that says nothing, or another one has written a unit that it has left open, the newest that has it written
/// does; for a unit is open again only when a commit says so (`Undone:`), or when its own lane has it so and nobody else has written it.
fn joined<'a>(
    main: &'a [Listed],
    branches: &'a [Branch],
    owners: &Owners,
) -> Vec<(&'a Listed, Option<usize>)> {
    let of_main: BTreeMap<Name<'_>, &Listed> = main.iter().map(|unit| (name(unit), unit)).collect();
    let is_own = |i: usize, unit: &Listed| owners.lanes(unit).contains(&branches[i].lane);
    let mut texts: BTreeMap<&str, (Option<usize>, Vec<&Listed>)> = BTreeMap::new();
    main.iter().for_each(|unit| texts.entry(&unit.text).or_default().1.push(unit));
    let mut cuts: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, branch) in branches.iter().enumerate() {
        branch.brings.cut.keys().for_each(|text| cuts.entry(text).or_default().push(i));
    }
    for (text, all) in cuts {
        let rank = |i: &usize| (is_own(*i, &branches[*i].brings.cut[text].now[0]), branches[*i].time, *i);
        let i = all.into_iter().max_by_key(rank).expect("a branch does so");
        let Cut { then, now } = &branches[i].brings.cut[text];
        let own = texts.get(text).map(|(_, own)| own.clone()).unwrap_or_default();
        let is_as_then = own.len() == then.len() && own.iter().all(|unit| then.contains(&unit.unit));
        let written = |units: &[&Listed]| units.iter().filter(|unit| !is_open(&unit.state)).count();
        let now: Vec<&Listed> = now.iter().collect();
        if is_as_then || written(&now) > written(&own) {
            texts.insert(text, (Some(i), now));
        }
    }
    let mut said: BTreeMap<Name<'_>, Vec<(usize, &Change)>> = BTreeMap::new();
    for (i, branch) in branches.iter().enumerate() {
        for change in &branch.brings.changed {
            // Main has gone on with it since, or has found it wrong.
            let has_moved = of_main.get(&name(&change.unit)).is_some_and(|own| {
                Some(&own.state) != change.was.as_ref() && !is_open(&own.state) && !change.is_undone
            });
            if !has_moved && !branch.opened.has(&change.unit) {
                said.entry(name(&change.unit)).or_default().push((i, change));
            }
        }
    }
    let mut found = Vec::new();
    for (by, units) in texts.into_values() {
        for unit in units {
            let rank = |(i, change): &&(usize, &Change)| {
                let is_written = !is_open(&change.unit.state);
                (change.is_undone && is_own(*i, unit), is_written, is_own(*i, unit), branches[*i].time, *i)
            };
            let best = said.get(&name(unit)).and_then(|all| all.iter().max_by_key(rank));
            let own = of_main.get(&name(unit)).copied();
            // Another lane does not open what main has written, unless a commit of its says why.
            let is_believed = |(i, change): &&(usize, &Change)| {
                let is_written_there = own.is_some_and(|own| !is_open(&own.state));
                !is_open(&change.unit.state) || !is_written_there || change.is_undone || is_own(*i, unit)
            };
            found.push(match (best.filter(is_believed), own) {
                (Some((i, change)), _) => (&change.unit, Some(*i)),
                (None, Some(own)) => (own, None),
                (None, None) => (unit, by),
            });
        }
    }
    found
}

/// How many units there are of each kind, of a subsystem or of all.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Numbers {
    done: usize,
    read_once: usize,
    /// Left out since they ask for nothing: whoever has looked at them says so, or the text does.
    nothing: usize,
    /// Those of which one agent says so, and that nobody else has read yet.
    nothing_yet: usize,
    /// Left out since their section does not count: by a decision, or by a line of `spec-data/scope.txt`.
    apart: usize,
    left: usize,
    /// Those of them that are paragraphs which nobody has looked at, and those with a mark that nobody has held against the sentence (spec 006 DEC-26).
    unseen: usize,
    marked: usize,
    /// Those that are written and that nothing uses, whoever is to come, and the relations that no theorem ties to what runs (spec 006 FR17).
    unused: usize,
    untied: usize,
}

impl Numbers {
    fn of<'a>(units: impl IntoIterator<Item = &'a Listed>) -> Numbers {
        let mut all = Numbers::default();
        for unit in units {
            match &unit.state {
                State::Done => all.done += 1,
                State::ReadOnce => all.read_once += 1,
                State::NothingYet => all.nothing_yet += 1,
                State::LeftOut(why) if coverage::is_apart(why) => all.apart += 1,
                State::LeftOut(_) => all.nothing += 1,
                State::Undecided(_) if unit.state.is_to_come() => all.unused += 1,
                State::Undecided(_) => all.left += 1,
                State::Unused { lacks, .. } if lacks.starts_with(THEOREM) => all.untied += 1,
                State::Unused { .. } => all.unused += 1,
                State::ToWrite(waits) => {
                    all.left += 1;
                    all.unseen += usize::from(waits.contains(UNSEEN));
                    all.marked += usize::from(unit.state.is_marked());
                }
            }
        }
        all
    }

    /// What somebody has looked at: how many of these ask for nothing says how much of the rest will.
    fn shown(&self) -> String {
        let Numbers { done, read_once, nothing, nothing_yet, apart, left, unseen, marked, unused, untied } =
            *self;
        let share = |part: usize, all: usize| {
            let share = part * 1000 / all.max(1);
            format!("{}.{} %", share / 10, share % 10)
        };
        let (written, nothing) = (done + read_once, nothing + nothing_yet);
        let to_do = unused + untied + left;
        let seen = written + nothing + to_do - unseen;
        let all = written + nothing + apart + to_do;
        let cells =
            [all, written, read_once, unused, untied, nothing, nothing_yet, apart, left, marked, unseen];
        format!(
            "{} | {} | {} |",
            cells.map(grouped).join(" | "),
            share(written, written + to_do),
            share(nothing, seen)
        )
    }
}

/// The texts that no program reads and that have no sections by which they could be counted: one unit stands for all of each, and says nothing of how much there is.
fn not_taken_apart(units: &[Listed]) -> BTreeSet<&str> {
    let mut texts: BTreeMap<&str, Vec<&Listed>> = BTreeMap::new();
    units.iter().for_each(|unit| texts.entry(&unit.text).or_default().push(unit));
    let is_one = |units: &[&Listed]| {
        let is_read =
            |waits: &BTreeSet<String>| !waits.iter().all(|what| what.starts_with(coverage::NO_READER));
        matches!(units, [Listed { state: State::ToWrite(waits), .. }] if !is_read(waits))
    };
    texts.into_iter().filter(|(_, units)| is_one(units)).map(|(text, _)| text).collect()
}

/// A row for each subsystem of the map, those without a unit too, and one for all of them; of which commit it is known what nothing uses; and the texts that are in no row.
fn table(subsystems: &[String], units: &[Listed], unused: Option<&Unused>) -> String {
    let mut out = String::from(
        "| Subsystem | Units | Written | Of these read once | Written, and nothing uses it yet | Written, and no theorem ties it to what runs | Ask for nothing | Of these read once | \
         Do not count | To be written | Of these with Lean that nobody has held against it | Of these not looked at | Written of what counts | Of what was looked at, asks for nothing |\n\
         |---|---|---|---|---|---|---|---|---|---|---|---|---|---|\n",
    );
    let apart = not_taken_apart(units);
    let counted = || units.iter().filter(|unit| !apart.contains(unit.text.as_str()));
    for subsystem in subsystems {
        let own = counted().filter(|unit| unit.subsystem == *subsystem);
        let _ = writeln!(out, "| {subsystem} | {}", Numbers::of(own).shown());
    }
    let _ = writeln!(out, "| **All** | {}", Numbers::of(counted()).shown());
    let _ = writeln!(out, "\n{}", what_does_nothing(unused));
    if !apart.is_empty() {
        let mut of_each: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for unit in units.iter().filter(|unit| apart.contains(unit.text.as_str())) {
            of_each.entry(&unit.subsystem).or_default().push(&unit.text);
        }
        let _ = writeln!(
            out,
            "\nIn no number, for no program reads them yet, so that nobody knows how much they say: {} texts.",
            apart.len()
        );
        for (subsystem, texts) in of_each {
            let _ = writeln!(out, "- {subsystem}: {}", texts.join(", "));
        }
    }
    // A line of `spec-data/scope.txt` is seen by what it leaves out: a subsystem without any has not said yet which sections of its texts count.
    let has_a_line = |own: &[&Listed]| {
        own.iter().any(|unit| matches!(&unit.state, State::LeftOut(why) if scope::is_a_reason_of_a_line(why)))
    };
    let mut owes = Vec::new();
    for subsystem in subsystems {
        let own: Vec<&Listed> = counted().filter(|unit| unit.subsystem == *subsystem).collect();
        let numbers = Numbers::of(own.iter().copied());
        if numbers.left > 0 && !has_a_line(&own) {
            owes.push((numbers, subsystem));
        }
    }
    owes.sort_by_key(|(numbers, subsystem)| (std::cmp::Reverse(numbers.left), subsystem.as_str()));
    if !owes.is_empty() {
        let all: usize = owes.iter().map(|(numbers, _)| numbers.left).sum();
        let _ = writeln!(
            out,
            "\nWithout a line that says which sections count (`spec-data/scope.txt`), so that this may be less: {} of what is to be written.",
            grouped(all)
        );
        for (Numbers { left, unseen, .. }, subsystem) in owes {
            let _ =
                writeln!(out, "- {subsystem}: {}, {} of them not looked at", grouped(left), grouped(unseen));
        }
    }
    out
}

/// Where the trees of the branches are, `<number>` for each that is counted at the same time, and `main`.
const TREES: &str = "target/lanes";

/// How many branches are counted at once: each starts all readers of texts. And of how many it's asked at once what they bring to main: for that git alone is started.
const AT_ONCE: usize = 8;
const MANY: usize = 32;

/// What a branch takes in this program while it is counted, in MiB: its files, and what its units and those of the commit are at which it left main.
const A_BRANCH: u64 = 1_800;

/// How many commits of a branch are tried until one counts: what a lane pushes in the middle of its work may not build, or be refused by its reader.
const TRIED: usize = 6;

/// A branch that a lane works on, before it is counted.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Ref {
    lane: String,
    name: String,
    commit: String,
    time: u64,
}

/// One that cannot be counted, or whose newest commit cannot: why, and what stands for it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Uncounted {
    lane: String,
    branch: String,
    commit: String,
    time: u64,
    why: String,
    /// The commit before it that was counted instead, and when that was made.
    instead: Option<(String, u64)>,
}

fn git(repo: &Repo, args: &[&str]) -> Result<String> {
    Ok(repo::output(repo.command("git").args(args))?.trim().to_string())
}

/// Where the hand-offs are that wait for their landing.
const HANDED: &str = "ready/";

/// Of these commits the ones that no other of them has in it.
fn newest(repo: &Repo, commits: &[&str]) -> Result<BTreeSet<String>> {
    if commits.len() < 2 {
        return Ok(commits.iter().map(ToString::to_string).collect());
    }
    let list = git(repo, &[&["merge-base", "--independent"], commits].concat())?;
    Ok(list.lines().map(str::to_string).collect())
}

/// The branches of the lanes that write texts and that main does not have: `state/<lane>` and `state/<lane>-<more>`, and where a lane has no such branch at all, the one
/// with the newest commit that names it. And what a lane has handed over and nobody has landed yet: each `ready/<what>` whose newest commit names the lane, but for one that another of these has in it. A branch that comes from no commit of main's is something else that a lane keeps there,
/// such as the programs that it helps itself with (`state/parser-tools`): nobody can say what it has changed.
fn branches(repo: &Repo, lanes: &Lanes, refs: &str) -> Result<Vec<Ref>> {
    const FORMAT: &str = "--format=%(objectname) %(committerdate:unix) %(refname) %(contents:trailers:key=Lane,valueonly,separator=%x2C)";
    let list = git(repo, &["for-each-ref", "--sort=-committerdate", FORMAT, "--no-merged", MAIN, refs])?;
    let mut all: Vec<(Ref, &str)> = Vec::new();
    for line in list.lines() {
        let mut words = line.splitn(4, ' ');
        let mut next = || words.next().unwrap_or_default();
        let (commit, time, name, lane) = (next().to_string(), next(), next(), next().trim());
        let name = name.strip_prefix(refs).unwrap_or(name).to_string();
        all.push((Ref { lane: String::new(), name, commit, time: time.parse()? }, lane));
    }
    let is_ours = |own: &Ref| {
        repo::run(repo.command("git").args(["merge-base", MAIN, &own.commit]).stdout(Stdio::null()))
    };
    let mut found = Vec::new();
    for (lane, _) in lanes.writing() {
        let state = format!("state/{lane}");
        // `state/check-2` is check's as long as no lane is called so.
        let is_own = |name: &str| match name.strip_prefix(&state) {
            Some("") => true,
            Some(more) => more.starts_with('-') && !lanes.is_writing(&format!("{lane}{more}")),
            None => false,
        };
        let mut own: Vec<&Ref> = all.iter().map(|(own, _)| own).filter(|own| is_own(&own.name)).collect();
        if own.is_empty() && git(repo, &["for-each-ref", &format!("{refs}{state}")])?.is_empty() {
            let is_it = |(own, said): &&(Ref, &str)| *said == lane && !own.name.starts_with("state/");
            own.extend(all.iter().find(is_it).map(|(own, _)| own));
        }
        let handed = all.iter().filter(|(own, said)| *said == lane && own.name.starts_with(HANDED));
        own.extend(handed.map(|(own, _)| own));
        // Of two that stand on each other the newer one says all, and of two names of one commit the first.
        let commits: Vec<&str> = own.iter().map(|own| own.commit.as_str()).collect();
        let mut newest = newest(repo, &commits)?;
        for own in own.into_iter().filter(|own| newest.remove(&own.commit)) {
            if is_ours(own)? {
                found.push(Ref { lane: lane.clone(), ..own.clone() });
            }
        }
    }
    Ok(found)
}

/// Where what a commit has changed begins: where its branch left main, or the last of the commits right behind that which main has too under other names. A lane goes on
/// working on commits that have landed.
fn left_main(repo: &Repo, main: &str, commit: &str) -> Result<String> {
    let mut base = git(repo, &["merge-base", main, commit])?;
    for line in git(repo, &["cherry", main, commit, &base])?.lines() {
        match line.split_once(' ') {
            Some(("-", own)) => base = own.to_string(),
            _ => break,
        }
    }
    Ok(base)
}

/// Do something for each of these, so many at the same time: with which of so many it is.
fn at_once<T: Sync, R: Send>(all: &[T], most: usize, each: &(dyn Fn(&T, usize) -> R + Sync)) -> Vec<R> {
    let waiting = Mutex::new((0..all.len()).collect::<VecDeque<_>>());
    let done = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for place in 0..most.min(all.len()) {
            let (waiting, done) = (&waiting, &done);
            scope.spawn(move || {
                loop {
                    let next = waiting.lock().expect("no thread panicked").pop_front();
                    let Some(i) = next else { break };
                    let result = each(&all[i], place);
                    done.lock().expect("no thread panicked").insert(i, result);
                }
            });
        }
    });
    done.into_inner().expect("no thread panicked").into_values().collect()
}

/// The first of some commits that can be counted, with its count, and why the first one cannot when it is another. When none can, it is that error.
fn newest_that_counts<T>(
    commits: &[String],
    count: &dyn Fn(&str) -> Result<T>,
) -> Result<(String, T, Option<anyhow::Error>)> {
    let mut why = None;
    for commit in commits {
        match count(commit) {
            Ok(counted) => return Ok((commit.clone(), counted, why)),
            Err(e) => drop(why.get_or_insert(e)),
        }
    }
    Err(why.unwrap_or_else(|| anyhow::anyhow!("there is no commit")))
}

/// The end of what a program has said, on a line: that is where it says what stopped it.
fn end_of(why: &str) -> String {
    const MOST: usize = 300;
    let line = why.replace(['\n', '|'], " ");
    let start = line.char_indices().rev().nth(MOST - 1).map_or(0, |(at, _)| at);
    if start == 0 { line } else { format!("… {}", &line[start..]) }
}

/// The readings that a commit has, each line with its file: `<unit> <number> <lane>`.
fn readings(repo: &Repo, commit: &str) -> Result<String> {
    let found = repo
        .command("git")
        .args(["grep", "--fixed-strings", "-e", "", commit, "--", ":(glob)**/spec-data/**/readings.txt"])
        .output()
        .context("running git")?;
    // It ends with 1 when there is none.
    ensure!(
        matches!(found.status.code(), Some(0 | 1)),
        "git grep: {}",
        String::from_utf8_lossy(&found.stderr)
    );
    let text = String::from_utf8(found.stdout).context("readings are in UTF-8")?;
    Ok(text
        .lines()
        .filter_map(|line| Some(line.strip_prefix(commit)?.strip_prefix(':')?.to_string() + "\n"))
        .collect())
}

/// What each lane has signed there, by a number for each signature: one of the same unit in another form is another one.
fn signed(readings: &str) -> BTreeMap<String, BTreeSet<String>> {
    let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for line in readings.lines() {
        let Some((_, said)) = line.split_once(':').filter(|(_, said)| !said.starts_with('#')) else {
            continue;
        };
        if let Some((_, lane)) = said.rsplit_once(' ') {
            let number = Sha256::digest(line).iter().take(6).map(|byte| format!("{byte:02x}")).collect();
            found.entry(lane.to_string()).or_default().insert(number);
        }
    }
    found
}

/// How far the project was at some time, as it is kept.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Count {
    time: u64,
    /// Whether every text that can be taken apart into sentences was: one from before that has other units, and nobody can say by it what was done since.
    #[serde(default)]
    is_by_sentences: bool,
    /// The commit of main, and the branches that were counted with it.
    main: String,
    branches: Vec<Counted>,
    uncounted: Vec<Uncounted>,
    /// The texts that nobody could count, each with the time of the count that stands for it here, or none when no count ever had it.
    missing: BTreeMap<String, Option<u64>>,
    /// Those that a lane has counted itself, for nobody else has them, each with the lane and when it gave that.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    given: BTreeMap<String, (String, u64)>,
    states: AllStates,
    /// What each lane has signed on any branch, by a number for each signature.
    signed: BTreeMap<String, BTreeSet<String>>,
    /// The lane whose branch says how far a unit is, where that is not what main has.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty", with = "by_texts")]
    by: BTreeMap<(String, String), String>,
    /// Where every branch was, also those that nobody counts.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    tips: BTreeMap<String, String>,
    /// The texts of the part that each lane has to finish before anything else (spec 006 FR1), so that whoever looks at what an agent does between two pushes knows them.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    parts: BTreeMap<String, BTreeSet<String>>,
    /// What is written on main and does nothing, which `states` does not say: no branch is built for a count.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    unused: Option<Unused>,
}

/// Whose branch has each unit, as it is written: the units by text and lane.
mod by_texts {
    use std::collections::BTreeMap;

    use serde::{Deserialize as _, Deserializer, Serialize as _, Serializer};

    type By = BTreeMap<(String, String), String>;
    type Written = BTreeMap<String, BTreeMap<String, Vec<String>>>;

    pub fn serialize<S: Serializer>(by: &By, serializer: S) -> Result<S::Ok, S::Error> {
        let mut all = Written::new();
        for ((text, unit), lane) in by {
            all.entry(text.clone()).or_default().entry(lane.clone()).or_default().push(unit.clone());
        }
        all.serialize(serializer)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<By, D::Error> {
        let mut by = By::new();
        for (text, lanes) in Written::deserialize(deserializer)? {
            for (lane, units) in lanes {
                by.extend(units.into_iter().map(|unit| ((text.clone(), unit), lane.clone())));
            }
        }
        Ok(by)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Counted {
    lane: String,
    name: String,
    commit: String,
    time: u64,
    /// How many units it has changed since it left main.
    changed: usize,
    /// In how many files it has changed the same lines as main, so that main's stay (`on_main.rs`): nobody counts what it has there.
    #[serde(default, skip_serializing_if = "is_zero")]
    stays: usize,
    /// The texts of which its own readers count what today's leave open: it has changed these.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    by_its_own: BTreeSet<String>,
}

fn is_zero(number: &usize) -> bool {
    *number == 0
}

/// A unit with what the next count needs of its state: whether it is open and has a reader, whether somebody has looked at it, and why it does not count.
fn plain(unit: &Listed) -> Listed {
    let state = match &unit.state {
        State::ToWrite(waits) => {
            let is_first_entry = waits.len() == 1 && waits.contains(FIRST_ENTRY);
            // One that no program reads is in no number, and is named.
            let reader =
                waits.iter().find(|_| waits.iter().all(|what| what.starts_with(coverage::NO_READER)));
            let what = match reader {
                Some(reader) => reader,
                None if waits.contains(UNSEEN) => UNSEEN,
                // What there is to do for it is another thing than to write it, and has a column of its own.
                None if unit.state.is_marked() => UNHELD,
                None if is_first_entry => FIRST_ENTRY,
                None => "something",
            };
            State::ToWrite([what.to_string()].into())
        }
        // Only what does not count says why, for that has a column of its own, and shows which subsystems have said it.
        State::LeftOut(why) if coverage::is_apart(why) => State::LeftOut(why.clone()),
        State::LeftOut(_) => State::LeftOut(String::new()),
        other => other.clone(),
    };
    Listed { state, ..unit.clone() }
}

/// Main, as the branches are counted: itself, what it has, and its files for who puts a branch on it.
struct Base<'a> {
    commit: &'a str,
    has: OfMain,
    files: on_main::Main<'a>,
    /// When this is, in seconds, and a number for what decides whether a unit is written, and for the texts that are here: see `Kept`.
    clock: u64,
    rules: String,
}

/// What was found of a branch when it was counted. That holds as long as it stays where it is: main may have gone on, and where it has a unit now, main's counts anyway (`joined`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Kept {
    /// The sources of `units`, which every reader has: they say what the words mean (`branches::RULES`).
    rules: String,
    /// The commit that counted, and when it was made.
    commit: String,
    time: u64,
    brings: Brings,
    /// What could not be counted, and why.
    why: Option<String>,
}

/// Where that is, by the newest commit of the branch; and for how many seconds.
const KEPT_OF_BRANCHES: &str = "target/coverage/branches/brought";
const FOR: u64 = 3 * 24 * 3600;

/// How long a branch has to stand still, in seconds, until nobody tries again what could not be counted, or asks by other rules for one that has brought nothing.
const LONG: u64 = 12 * 3600;

impl Kept {
    /// What was found of this branch, when it holds at a time and by these rules.
    fn of(repo: &Repo, own: &Ref, rules: &str, clock: u64) -> Result<Option<Kept>> {
        let path = repo.path(KEPT_OF_BRANCHES).join(format!("{}.json", own.commit));
        let Ok(text) = std::fs::read_to_string(&path) else { return Ok(None) };
        let kept: Kept =
            serde_json::from_str(&text).with_context(|| format!("reading {}", path.display()))?;
        let is_old = own.time + LONG < clock;
        let is_nothing = kept.brings.changed.is_empty() && kept.brings.cut.is_empty();
        let holds = (kept.rules == rules || is_nothing && is_old) && (kept.why.is_none() || is_old);
        Ok(holds.then_some(kept))
    }

    fn keep(&self, repo: &Repo, own: &Ref) -> Result<()> {
        let place = repo.path(KEPT_OF_BRANCHES);
        std::fs::create_dir_all(&place)?;
        // There whole, or not at all.
        let part = place.join(format!(".{}-{}", own.commit, std::process::id()));
        std::fs::write(&part, serde_json::to_string(self)?)?;
        std::fs::rename(&part, place.join(format!("{}.json", own.commit)))
            .context("keeping what a branch brings")
    }

    /// Remove what was found long ago.
    fn forget(repo: &Repo) -> Result<()> {
        for entry in std::fs::read_dir(repo.path(KEPT_OF_BRANCHES)).into_iter().flatten() {
            let entry = entry?;
            if entry.metadata()?.modified()?.elapsed().is_ok_and(|age| age.as_secs() > FOR) {
                std::fs::remove_file(entry.path())?;
            }
        }
        Ok(())
    }
}

/// What a commit of a branch brings to main, and the commit at which it left it; none when main has all of it.
fn brought(repo: &Repo, base: &Base, commit: &str) -> Result<(String, Option<Put>)> {
    let left = left_main(repo, base.commit, commit)?;
    let put = base.files.with(&left, commit)?;
    Ok((left, put))
}

/// Count a branch: the newest of its commits that can be counted, on main. When its newest cannot, that is said, and when none can, only that. None when main has all of it.
fn count(
    repo: &Repo,
    ours: &Ours,
    own: &Ref,
    base: &Base,
    last: Option<&Count>,
    place: usize,
) -> (Option<Branch>, Option<Uncounted>) {
    let not_so = |why: String, instead: Option<(String, u64)>| Uncounted {
        lane: own.lane.clone(),
        branch: own.name.clone(),
        commit: own.commit.clone(),
        time: own.time,
        why,
        instead,
    };
    let said = |why: anyhow::Error| end_of(&format!("{why:#}"));
    let undone = |from: &str, to: &str| -> Result<AllUndone> {
        let log = git(repo, &["log", "--format=%B%x01", &format!("{from}..{to}")])?;
        Ok(AllUndone::of(log.split('\u{1}')))
    };
    let of_commit = |commit: &str, time: u64, left: &str, brings: Brings| -> Result<Branch> {
        let opened = undone(left, base.commit)?;
        let (lane, name) = (own.lane.clone(), own.name.clone());
        Ok(Branch { lane, name, commit: commit.to_string(), time, brings, opened })
    };
    let of_branch = || -> Result<Option<(Branch, Option<Uncounted>)>> {
        if let Some(Kept { commit, time, brings, why, .. }) = Kept::of(repo, own, &base.rules, base.clock)? {
            let left = left_main(repo, base.commit, &commit)?;
            let branch = of_commit(&commit, time, &left, brings)?;
            return Ok(Some((branch, why.map(|why| not_so(why, Some((commit, time)))))));
        }
        let tree = format!("{TREES}/{place}");
        let log = git(repo, &["log", "--first-parent", "--format=%H", &format!("-{TRIED}"), &own.commit])?;
        let mut commits: Vec<String> = log.lines().map(str::to_string).collect();
        // What stood for it the last time can be further back.
        let before = last.and_then(|last| last.branches.iter().find(|before| before.name == own.name));
        commits.extend(before.map(|before| before.commit.clone()));
        let (commit, counted, why) = newest_that_counts(&commits, &|commit| {
            let (left, put) = brought(repo, base, commit)?;
            let of_put = |put: Put| anyhow::Ok((ours.of_branch(&tree, &put.commit, &base.has)?, put.stays));
            Ok((left, put.map(of_put).transpose()?))
        })?;
        let (left, Some((OfBranch { then, now, by_its_own, left_out }, stays))) = counted else {
            return Ok(None);
        };
        let time = git(repo, &["show", "--no-patch", "--format=%ct", &commit])?.parse()?;
        let mut brings = Brings { by_its_own, stays, ..Brings::default() };
        brings.compare(&then, now, &undone(&left, &commit)?);
        let in_part = (!left_out.is_empty())
            .then(|| format!("It left main at {}. {}", &left[..left.len().min(10)], left_out.join("; ")));
        // What stands for a commit is the commit itself, where only some of it does not count.
        let why = why.map(said).or(in_part);
        let kept = Kept { rules: base.rules.clone(), commit, time, brings, why };
        kept.keep(repo, own)?;
        let Kept { commit, brings, why, .. } = kept;
        let branch = of_commit(&commit, time, &left, brings)?;
        Ok(Some((branch, why.map(|why| not_so(why, Some((commit, time)))))))
    };
    match of_branch() {
        Ok(Some((branch, uncounted))) => (Some(branch), uncounted),
        Ok(None) => (None, None),
        Err(why) => (None, Some(not_so(said(why), None))),
    }
}

/// Remove the trees that nobody uses any more: until Dec 31 2026 each lane had one, with all that was built there.
fn forget_others(repo: &Repo) -> Result<()> {
    let is_used = |name: &str| name == "main" || name.parse::<usize>().is_ok_and(|place| place < AT_ONCE);
    for entry in std::fs::read_dir(repo.path(TREES)).into_iter().flatten() {
        let entry = entry?;
        if !is_used(&entry.file_name().to_string_lossy()) {
            std::fs::remove_dir_all(entry.path())
                .with_context(|| format!("removing {}", entry.path().display()))?;
        }
    }
    git(repo, &["worktree", "prune"]).map(drop)
}

impl Count {
    /// When what it says of a text was counted.
    fn when(&self, text: &str) -> u64 {
        let given = self.given.get(text).map(|(_, time)| *time);
        given.or_else(|| self.missing.get(text).copied().flatten()).unwrap_or(self.time)
    }

    /// Count main and these branches, with what of it only a branch has. What cannot be counted stands here as the last count has it.
    fn of(
        repo: &Repo,
        lanes: &Lanes,
        time: u64,
        main: &str,
        refs: &[Ref],
        last: Option<&Count>,
    ) -> Result<(Count, Landed)> {
        forget_others(repo)?;
        Kept::forget(repo)?;
        let newer = branches::newer(repo, &format!("{TREES}/main"), main)?;
        ensure!(
            newer.is_empty(),
            "main has other readers than this checkout since that has left it ({}), and what only they find would be missing: bring main into it first",
            newer.into_iter().collect::<Vec<_>>().join(", ")
        );
        // Main first: what it has built, most branches need too.
        let ours = &Ours::of(repo)?;
        let has = ours.of_main(&format!("{TREES}/main"), main)?;
        let (now_on_main, gone) = (has.units()?, has.gone());
        let gone_here = gone.iter().map(String::as_str).collect::<Vec<_>>().join(" ");
        let rules = format!("{} without {gone_here}", reach::number_of(&Tree::load(repo)?, "units")?);
        let base = Base { commit: main, has, files: on_main::Main::of(repo, main)?, clock: time, rules };
        // Most have landed, or stand within another one: these are left out before anything is checked out.
        let brings = at_once(refs, MANY, &|own, _| Ok(brought(repo, &base, &own.commit)?.1.is_some()));
        let brings: Vec<bool> = brings.into_iter().collect::<Result<_>>()?;
        let refs: Vec<&Ref> =
            refs.iter().zip(brings).filter(|(_, brings)| *brings).map(|(own, _)| own).collect();
        let most = room::at_once(AT_ONCE, A_BRANCH);
        let found = at_once(&refs, most, &|own, place| count(repo, ours, own, &base, last, place));
        let (mut branches, mut uncounted) = (Vec::new(), Vec::new());
        for (branch, not) in found {
            branches.extend(branch);
            uncounted.extend(not);
        }
        let changed =
            branches.iter().flat_map(|branch| branch.brings.changed.iter().map(|change| &change.unit));
        let owners = Owners::of(lanes, now_on_main.iter().chain(changed));
        let (mut units, mut by) = (Vec::new(), BTreeMap::new());
        let together = joined(&now_on_main, &branches, &owners);
        let unused = Unused::at(repo, main)?;
        let mut on_main = now_on_main.clone();
        unused.iter().for_each(|unused| unused.say_of(&mut on_main));
        let whose = |i: usize| (branches[i].lane.as_str(), branches[i].name.as_str());
        let mut landed =
            Landed::of(main, &on_main, together.iter().map(|(unit, own)| (*unit, own.map(whose))));
        for (unit, whose) in together {
            units.push(plain(unit));
            if let Some(i) = whose {
                by.insert((unit.text.clone(), unit.unit.clone()), branches[i].lane.clone());
            }
        }
        let mut count =
            Count { time, is_by_sentences: true, main: main.to_string(), uncounted, by, ..Count::default() };
        count.unused = unused;
        count.states = coverage::states_of(&units);
        // Of a text that is not on this machine, what a lane has counted itself, or else what the last count had.
        let given = coverage::given_by_lanes(repo, &|lane| lanes.is_writing(lane))?;
        let gone: Vec<&String> =
            gone.iter().filter(|text| !now_on_main.iter().any(|unit| unit.text == **text)).collect();
        for text in gone.iter().copied() {
            let of_lane = given.iter().find_map(|(lane, time, units)| {
                let own: Vec<Listed> = units.iter().filter(|unit| unit.text == *text).map(plain).collect();
                (!own.is_empty()).then(|| (lane.clone(), *time, own))
            });
            let before = last.and_then(|last| Some((last, last.states.get(text)?.clone())));
            let since = before.as_ref().map(|(last, _)| last.when(text));
            // The newest of both: another machine can have the text, and has counted it since.
            if let Some((lane, time, own)) =
                of_lane.filter(|(_, time, _)| since.is_none_or(|since| since <= *time))
            {
                count.states.extend(coverage::states_of(&own));
                count.given.insert(text.clone(), (lane, time));
                continue;
            }
            count.missing.insert(text.clone(), since);
            count.states.extend(before.map(|(_, states)| (text.clone(), states)));
        }
        for text in gone {
            let own = count.states.get(text).map(|own| [(text.clone(), own.clone())].into());
            landed.not_known(&own.map(|own| coverage::units_of(&own)).unwrap_or_default());
        }
        let commits: Vec<&str> = branches.iter().map(|branch| branch.commit.as_str()).chain([main]).collect();
        for signed in at_once(&commits, MANY, &|commit, _| anyhow::Ok(signed(&readings(repo, commit)?))) {
            for (lane, own) in signed? {
                count.signed.entry(lane).or_default().extend(own);
            }
        }
        let shown = |own: Branch| Counted {
            lane: own.lane,
            name: own.name,
            commit: own.commit,
            time: own.time,
            changed: own.brings.changed.len(),
            stays: own.brings.stays.len(),
            by_its_own: own.brings.by_its_own,
        };
        count.branches = branches.into_iter().map(shown).collect();
        Ok((count, landed))
    }

    /// Every unit, with what main's Lean does not use.
    fn units(&self) -> Vec<Listed> {
        let mut units = coverage::units_of(&self.states);
        self.unused.iter().for_each(|unused| unused.say_of(&mut units));
        units
    }

    /// Hold an earlier count to a later one by one rule for what does nothing. Where nobody had found that yet, or had by another one, the earlier goes by what the later one says: nothing has
    /// got its first use between them then, as far as anybody can tell.
    fn by_the_rule_of(self, now: &Count) -> (Count, bool) {
        let rule = |count: &'_ Count| count.unused.as_ref().map(|unused| unused.rule.clone());
        if rule(&self) == rule(now) {
            return (self, true);
        }
        (Count { unused: now.unused.clone(), ..self }, false)
    }
}

/// The name of what is on main, among what somebody has worked on.
const LANDED: &str = "main";

/// Whether a changed program has found a unit of a text that nobody has touched, or the Lean of another text says of it that it is written: that is nobody's work, and nobody's pace. By the branches
/// of the lane whose branch has the unit, for what another one does there is not this one's; and by what has landed where main has it.
fn is_along(worked_on: &[Worked], count: &Count, unit: &Listed) -> bool {
    let lane = count.by.get(&(unit.text.clone(), unit.unit.clone()));
    let is_own = |own: &&Worked| match lane {
        Some(lane) => own.lane.as_ref() == Some(lane),
        None => own.branch == LANDED,
    };
    let own: Vec<&Worked> = worked_on.iter().filter(is_own).collect();
    own.iter().any(|own| own.has_new_code || own.cited.contains(&unit.text))
        && !own.iter().any(|own| own.texts.contains(&unit.text))
}

/// Where the counts are, here, and as a fetch from another repository names it: a file `<time>.json` for each. What could not be counted stands in one of its own, which
/// a lane reads at each `next`.
const HERE: &str = "refs/heads/counted";
const THERE: &str = "refs/remotes/*/counted";
const NOT_COUNTED: &str = "not-counted";
/// What only the branches of the lanes have (`landed.rs`), as the newest count has found it, for these lanes too.
const NOT_ON_MAIN: &str = "not-on-main";

/// How many of the newest stay, and how long after one the next is kept: a count every ten minutes stays for a day and a half.
const KEPT: usize = 200;
const APART: u64 = 8 * 60;

/// The counts that somebody has kept, by their times.
fn kept(repo: &Repo) -> Result<BTreeMap<u64, String>> {
    let mut found = BTreeMap::new();
    for branch in git(repo, &["for-each-ref", "--format=%(refname)", HERE, THERE])?.lines() {
        // What stands there for the lanes has a word for its name.
        let all = counts::files(repo, branch)?.into_iter();
        found.extend(all.filter_map(|(time, hash)| Some((time.parse().ok()?, hash))));
    }
    Ok(found)
}

/// What the newest count could not count of a lane's branches, for the lane: a mark of a unit that is gone, or a reader that does not build, is found by whoever counts,
/// and the lane has to hear of it.
pub fn not_counted(repo: &Repo, lane: &str) -> Result<Vec<String>> {
    let mut found: Vec<Uncounted> = Vec::new();
    for branch in
        git(repo, &["for-each-ref", "--sort=-committerdate", "--format=%(refname)", HERE, THERE])?.lines()
    {
        if let Some(hash) = counts::files(repo, branch)?.get(NOT_COUNTED) {
            found = serde_json::from_str(&git(repo, &["cat-file", "blob", hash])?).context("reading it")?;
            break;
        }
    }
    let own = found.into_iter().filter(|own| own.lane == lane);
    let say = |own: Uncounted| {
        format!("{} {} does not count: {}", own.branch, &own.commit[..10.min(own.commit.len())], own.why)
    };
    Ok(own.map(say).collect())
}

/// What the newest count has found that only this lane's branches have, held to main as it is here; none when that is nothing, or nobody has counted yet. How far main is comes from whoever has landed it: where nobody
/// has given that away, it stands as the count has found it.
pub fn not_on_main(repo: &Repo, lane: &str) -> Result<Option<String>> {
    let list = git(repo, &["for-each-ref", "--sort=-committerdate", "--format=%(refname)", HERE, THERE])?;
    for branch in list.lines() {
        if let Some(hash) = counts::files(repo, branch)?.get(NOT_ON_MAIN) {
            let landed: Landed =
                serde_json::from_str(&git(repo, &["cat-file", "blob", hash])?).context("reading it")?;
            let on_main = coverage::given_of(repo, MAIN)?.unwrap_or_default();
            return Ok(landed.of_lane(lane, &OnMain::of(&on_main)));
        }
    }
    Ok(None)
}

fn read_kept(repo: &Repo, hash: &str) -> Result<Count> {
    serde_json::from_str(&git(repo, &["cat-file", "blob", hash])?)
        .with_context(|| format!("reading the count {hash}"))
}

/// Keep a count beside the others. The newest one stands for all that come right after it.
fn keep(repo: &Repo, mut all: BTreeMap<u64, String>, count: &Count, landed: &Landed) -> Result<()> {
    let newest: Vec<u64> = all.keys().rev().take(2).copied().collect();
    if let [last, before] = newest[..]
        && last < before + APART
    {
        all.remove(&last);
    }
    let own = |text: String| -> Result<String> {
        let path = repo.path("target/progress.json");
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        std::fs::write(&path, text).context("writing the count")?;
        git(repo, &["hash-object", "-w", "--no-filters", path.to_str().context("a path in UTF-8")?])
    };
    all.insert(count.time, own(serde_json::to_string(count)?)?);
    let newest = all.into_iter().rev().take(KEPT).map(|(time, hash)| (time.to_string(), hash));
    let not_counted = (NOT_COUNTED.to_string(), own(serde_json::to_string(&count.uncounted)?)?);
    let not_on_main = (NOT_ON_MAIN.to_string(), own(serde_json::to_string(landed)?)?);
    let files = newest.chain([not_counted, not_on_main]).collect();
    counts::put(repo, HERE, &files, "How far the project was, by its time")
}

/// When `--since` begins: a time such as `2 hours ago`, or that of a commit.
fn time_of(repo: &Repo, when: &str, clock: u64) -> Result<u64> {
    let commit = format!("{when}^{{commit}}");
    let time = match git(repo, &["rev-parse", "--verify", "--quiet", "--end-of-options", &commit]) {
        Ok(commit) => git(repo, &["show", "--no-patch", "--format=%ct", &commit])?,
        // Git reads `30 minutes ago` and `09:00`, and takes what is no time for now.
        Err(_) => git(repo, &["rev-parse", &format!("--since={when}")])?.replace("--max-age=", ""),
    };
    let time = time.parse().with_context(|| format!("`{when}` is no time"))?;
    ensure!(time + 60 <= clock, "`{when}` is no commit, and no time before now: `30 minutes ago`");
    Ok(time)
}

/// What has become of the units of each lane from one count to another, over the texts that both have, and an hour of that; and what its commits were since. `is_known` says whether both know by one rule
/// what does nothing.
fn rate(
    then: &Count,
    now: &Count,
    lanes: &Lanes,
    worked_on: &[Worked],
    did: &BTreeMap<String, Did>,
    asked: u64,
    is_known: bool,
) -> String {
    let (minutes, clock) = (now.time.saturating_sub(then.time) / 60, now.time);
    let (old, new) = (then.units(), now.units());
    let is_in_both = |unit: &&Listed| {
        [then, now]
            .iter()
            .all(|count| count.states.contains_key(&unit.text) && !count.missing.contains_key(&unit.text))
    };
    let owners = Owners::of(lanes, old.iter().chain(&new));
    // Whose branch it is, or else whose text.
    let whose = |unit: &Listed| -> String {
        let of = |count: &Count| count.by.get(&(unit.text.clone(), unit.unit.clone())).cloned();
        of(now).or_else(|| of(then)).unwrap_or_else(|| owners.lanes(unit).join(", "))
    };
    let mut of_lane: BTreeMap<String, [Vec<&Listed>; 2]> = BTreeMap::new();
    let was_open: BTreeSet<Name<'_>> = old.iter().filter(|unit| is_open(&unit.state)).map(name).collect();
    let mut found: BTreeMap<String, usize> = BTreeMap::new();
    let mut texts: BTreeMap<&str, usize> = BTreeMap::new();
    let mut is_found = |unit: &Listed| {
        let is_one =
            !is_open(&unit.state) && was_open.contains(&name(unit)) && is_along(worked_on, now, unit);
        if is_one {
            *found.entry(whose(unit)).or_default() += 1;
        }
        is_one
    };
    let new: Vec<&Listed> = new.iter().filter(is_in_both).collect();
    let (along, new): (Vec<&Listed>, Vec<&Listed>) = new.into_iter().partition(|unit| is_found(unit));
    along.iter().for_each(|unit| *texts.entry(&unit.text).or_default() += 1);
    let lane_of: BTreeMap<Name<'_>, String> = new.iter().map(|unit| (name(unit), whose(unit))).collect();
    for unit in old.iter().filter(is_in_both) {
        let lane = lane_of.get(&name(unit)).cloned().unwrap_or_else(|| owners.lanes(unit).join(", "));
        of_lane.entry(lane).or_default()[0].push(unit);
    }
    for unit in new {
        of_lane.entry(lane_of[&name(unit)].clone()).or_default()[1].push(unit);
    }
    let signed = |lane: &str| {
        let of = |count: &Count| count.signed.get(lane).cloned().unwrap_or_default();
        of(now).difference(&of(then)).count()
    };
    let mut out = format!(
        "From {} minutes ago{}, by what is on all branches:\n\n",
        minutes,
        if then.time.abs_diff(asked) > 600 { ", the nearest count that was kept" } else { "" }
    );
    out.push_str("| Lane | Written | Held | Now used | Said to ask for nothing | Left out | Looked at | Found by a reader | Open again | Signed for others | Commits |\n|---|---|---|---|---|---|---|---|---|---|---|\n");
    let mut sums = [0; 9];
    // Of a text that is not on this machine nobody knows here what has become of it, so a row with nothing in it says nothing of its lane.
    let is_for =
        |lane: &Lane, text: &str| lane.steps.iter().flat_map(Step::names).any(|name| name.is_for_text(text));
    let not_counted: Vec<&str> = now.missing.keys().chain(now.given.keys()).map(String::as_str).collect();
    let mut not_here: BTreeMap<&str, String> = BTreeMap::new();
    for (name, lane) in lanes.writing() {
        let texts: Vec<&str> = not_counted.iter().copied().filter(|text| is_for(lane, text)).collect();
        if !texts.is_empty() {
            not_here.insert(name, texts.join(", "));
        }
    }
    // Who writes texts has a row also when nothing has come of it.
    let writing = lanes.writing().map(|(lane, _)| lane);
    let names: BTreeSet<&str> = of_lane
        .keys()
        .chain(now.signed.keys())
        .chain(found.keys())
        .chain(writing)
        .chain(did.keys())
        .map(String::as_str)
        .collect();
    // What a lane had done before the first count and that count did not see is no work of the time between them.
    let was_not_seen: BTreeMap<&str, &Uncounted> =
        then.uncounted.iter().map(|own| (own.lane.as_str(), own)).collect();
    for lane in names {
        let [then, now] = of_lane.get(lane).cloned().unwrap_or_default();
        let moved = Moved::of(&by_name(then), &by_name(now));
        let Moved { written, held, used, left_out, marked, seen, taken, new, back, .. } = moved;
        let found = found.get(lane).copied().unwrap_or_default();
        let cells =
            [written - held, held, used, marked, left_out, seen, taken + new + found, back, signed(lane)];
        let is_seen = !was_not_seen.contains_key(lane);
        if cells != [0; 9] || lanes.is_writing(lane) || did.contains_key(lane) {
            let mut shown = match (lane, is_seen) {
                ("", _) => "nobody's".to_string(),
                (lane, true) => lane.to_string(),
                (lane, false) => format!("{lane}, and more than in this time"),
            };
            if let Some(texts) = not_here.get(lane) {
                shown += &format!(", without what it did in {texts}");
            }
            let did = did.get(lane).map_or("none".to_string(), |did| did.show(&|time| ago(clock, time)));
            let _ = writeln!(out, "| {shown} | {} | {did} |", cells.map(grouped).join(" | "));
        }
        for (sum, own) in sums.iter_mut().zip(cells).filter(|_| is_seen) {
            *sum += own;
        }
    }
    let _ = writeln!(out, "| **All** | {} | {} |", sums.map(grouped).join(" | "), Did::of_all(did));
    let mut an_hour = sums.map(|sum| grouped(sum * 60 / (minutes.max(1) as usize)));
    // Their Lean was written before, and one program can bring a thousand of them at once.
    an_hour[2] = "-".to_string();
    let _ = writeln!(out, "| **An hour** | {} | |", an_hour.join(" | "));
    if !along.is_empty() {
        let mut texts: Vec<(&str, usize)> = texts.into_iter().collect();
        texts.sort_by_key(|(_, units)| std::cmp::Reverse(*units));
        let shown = texts.iter().take(5).map(|(text, units)| format!("{} of {text}", grouped(*units)));
        let _ = writeln!(
            out,
            "\n{} of what a reader has found is in texts that whoever changed the program has not touched, so it is nobody's work: {}{}.",
            grouped(along.len()),
            shown.collect::<Vec<_>>().join(", "),
            if texts.len() > 5 { format!(" and more in {} texts", texts.len() - 5) } else { String::new() }
        );
    }
    if !is_known {
        out.push_str(
            "\nWhat nothing used then is not known by the rule of now, so both counts go by what nothing uses now, and `Now used` says nothing.\n",
        );
    }
    if !not_here.is_empty() {
        out.push_str("\nWhere a row says `without`, the text is not on this machine, and the row says nothing of it: 0 is no zero there.\n");
    }
    for own in was_not_seen.values() {
        let _ = writeln!(
            out,
            "\n{} is in neither of the last two rows: {} could not be counted then, so nobody knows what of this it had done before.",
            own.lane, own.branch
        );
    }
    for own in now.uncounted.iter().filter(|own| !was_not_seen.contains_key(own.lane.as_str())) {
        let _ = writeln!(out, "\n{} has done more than that: {} does not count now.", own.lane, own.branch);
    }
    out
}

/// How long ago something was: `12 min`, `3 h 05`.
pub fn ago(clock: u64, time: u64) -> String {
    let minutes = clock.saturating_sub(time) / 60;
    if minutes < 60 { format!("{minutes} min") } else { format!("{} h {:02}", minutes / 60, minutes % 60) }
}

/// Some names, and how many more there are.
fn some(names: &BTreeSet<String>) -> String {
    let shown = names.iter().take(3).cloned().collect::<Vec<_>>().join(", ");
    if names.len() > 3 { format!("{shown} and {} more", names.len() - 3) } else { shown }
}

/// The texts of which less is written than an earlier count had, each with who had it then: a branch that is cut anew can have lost it, and no total says so. What nothing uses is no loss, and nor is what main has opened again.
fn lost(then: &Count, now: &Count) -> Vec<String> {
    let written = |count: &Count| -> BTreeMap<(String, String), Listed> {
        let is_one = |unit: &Listed| matches!(unit.state, State::Done | State::ReadOnce);
        let all = coverage::units_of(&count.states).into_iter().filter(is_one);
        all.map(|unit| ((unit.text.clone(), unit.unit.clone()), unit)).collect()
    };
    let (old, new) = (written(then), written(now));
    let mut texts: BTreeMap<&str, (usize, BTreeSet<&str>)> = BTreeMap::new();
    for (key, unit) in
        old.iter().filter(|(key, _)| !new.contains_key(*key) && !now.missing.contains_key(&key.0))
    {
        let (units, whose) = texts.entry(&unit.text).or_default();
        *units += 1;
        whose.insert(then.by.get(key).map_or("main", String::as_str));
    }
    let has = |all: &BTreeMap<(String, String), Listed>, text: &str| {
        all.keys().filter(|(own, _)| own == text).count()
    };
    let found = texts.into_iter().filter_map(|(text, (units, whose))| {
        let (before, after) = (has(&old, text), has(&new, text));
        let whose = whose.into_iter().collect::<Vec<_>>().join(", ");
        // One that is taken apart in another way has other names, and nothing less.
        (after < before).then(|| {
            format!(
                "{text}: {} written, and {} {} ago; {} of these are not there now, which {whose} had",
                grouped(after),
                grouped(before),
                ago(now.time, then.time),
                grouped(units)
            )
        })
    });
    found.collect()
}

/// What was counted, and what could not be.
fn sources(count: &Count) -> String {
    let short = |commit: &str| commit[..10.min(commit.len())].to_string();
    let mut out = String::from(
        "\nWhat each branch brings to main. Where both have changed the same lines of a file, main's stay and nobody counts the branch's: its lane has to bring it onto main.\n\n\
         | Branch | Commit | How old | Changes | Files that stay as main has them | Counted by the readers of today, and by its own |\n|---|---|---|---|---|---|\n",
    );
    let _ = writeln!(out, "| main | {} | | | | |", short(&count.main));
    for own in &count.branches {
        let changed = grouped(own.changed);
        let _ = writeln!(
            out,
            "| {} | {} | {} | {changed} | {} | {} |",
            own.name,
            short(&own.commit),
            ago(count.time, own.time),
            grouped(own.stays),
            some(&own.by_its_own)
        );
    }
    if let Some(oldest) = count.branches.iter().min_by_key(|own| own.time) {
        let _ = writeln!(
            out,
            "\nThe oldest branch in this is {}, {} old.",
            oldest.name,
            ago(count.time, oldest.time)
        );
    }
    for (text, (lane, time)) in &count.given {
        let _ = writeln!(out, "{text} is as {lane} has counted it {} ago.", ago(count.time, *time));
    }
    if !count.uncounted.is_empty() || !count.missing.is_empty() {
        out.push_str("\nNOT COUNTED:\n");
    }
    for Uncounted { branch, commit, time, why, instead, .. } in &count.uncounted {
        let stands = match instead {
            Some((other, _)) if other == commit => "not all of it counts, and main has the rest".to_string(),
            Some((other, when)) => {
                format!("{} of {} ago stands for it", short(other), ago(count.time, *when))
            }
            None => "nothing stands for it, and what it has changed is missing here".to_string(),
        };
        let _ =
            writeln!(out, "- {branch}, {} of {} ago: {stands}. {why}", short(commit), ago(count.time, *time));
    }
    for (text, since) in &count.missing {
        let stands = match since {
            Some(time) => format!("the count of {} ago stands for it", ago(count.time, *time)),
            None => "nobody has ever counted it, and its units are missing here".to_string(),
        };
        let _ = writeln!(
            out,
            "- the text {text} is not on this machine: {stands}. A lane that has it gives its count with `cargo xtask coverage --share --by <lane>`"
        );
    }
    out
}

/// What somebody has done on a branch since an earlier count, or has landed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Worked {
    /// The lane that writes texts and whose branch it is; none where nobody says it, and for what is on main.
    lane: Option<String>,
    /// `wip/css-marks`, or `main`.
    branch: String,
    /// The texts of which files are other ones, or of which a module of Lean that is about them cites another place.
    texts: BTreeSet<String>,
    /// The texts that another module cites at another place: units of them can be written by that, and nobody has worked on them.
    cited: BTreeSet<String>,
    /// Whether the code of a program is another one, which can find more in texts that nobody touches.
    has_new_code: bool,
}

/// The branches below `refs` that main does not have, each with its commit and when that was made.
fn tips(repo: &Repo, refs: &str) -> Result<Vec<(String, String, u64)>> {
    const FORMAT: &str = "--format=%(objectname) %(committerdate:unix) %(refname)";
    let list = git(repo, &["for-each-ref", FORMAT, "--no-merged", MAIN, refs])?;
    let one = |line: &str| -> Result<(String, String, u64)> {
        let mut words = line.splitn(3, ' ');
        let mut next = || words.next().unwrap_or_default();
        let (commit, time, name) = (next(), next().parse()?, next());
        Ok((name.strip_prefix(refs).unwrap_or(name).to_string(), commit.to_string(), time))
    };
    list.lines().map(one).collect()
}

/// The newest commit of a branch that is not older than where it left main, and older than a time in seconds. Git takes a number of one or two digits for a day of this month, and only
/// one behind `@` and with a zone for what it is.
fn last_before(repo: &Repo, time: u64, commit: &str, from: &str) -> Result<Option<String>> {
    let last = ["rev-list", "-1", &format!("--before=@{time} +0000"), commit, &format!("^{from}")];
    Ok(Some(git(repo, &last)?).filter(|last| !last.is_empty()))
}

/// What was done since an earlier count on every branch, whatever it is called, and what has landed: what is neither as it was then nor as main has it. Whoever is not to go on at
/// `state/<lane>` could go on beside it, and nobody would see it.
fn worked_on(
    repo: &Repo,
    lanes: &Lanes,
    homes: &Homes,
    then: Option<&Count>,
    main: &str,
    tips: &[(String, String, u64)],
) -> Result<Vec<Worked>> {
    let since = then.map_or(0, |then| then.time);
    let between = |old: &str, from: &str, to: &str| -> Result<Worked> {
        let changed = |from: &str| -> Result<BTreeSet<String>> {
            let files = git(repo, &["diff", "--name-only", "--no-renames", from, to])?;
            Ok(files.lines().map(str::to_string).collect())
        };
        let (new, mut files) = (changed(old)?, changed(from)?);
        files.retain(|file| new.contains(file));
        let texts = files.iter().filter_map(|file| written::text_of(file)).map(str::to_string).collect();
        let has_new_code = files.iter().any(|file| file.contains("crates/"));
        let mut worked = Worked { texts, has_new_code, ..Worked::default() };
        for file in files.iter().filter(|file| file.ends_with(".lean")) {
            // One that is new had nothing.
            let at = |rev: &str| git(repo, &["show", &format!("{rev}:{file}")]).unwrap_or_default();
            let Cites { own, others } = homes.cites(file, &[at(old), at(from)], &at(to));
            worked.texts.extend(own);
            worked.cited.extend(others);
        }
        Ok(worked)
    };
    let is_here = |commit: &str| git(repo, &["cat-file", "-e", &format!("{commit}^{{commit}}")]).is_ok();
    let mut found = Vec::new();
    if let Some(old) = then.map(|then| then.main.as_str()).filter(|old| *old != main && is_here(old)) {
        found.push(Worked { branch: LANDED.to_string(), ..between(old, old, main)? });
    }
    // One git behind another for hundreds of branches takes minutes.
    let of_one = |(name, commit, time): &(String, String, u64), _: usize| -> Result<Option<Worked>> {
        // The branch with the counts comes from no commit of main's.
        let Ok(from) = left_main(repo, main, commit) else { return Ok(None) };
        let before = then.and_then(|then| {
            let counted =
                then.branches.iter().find(|before| before.name == *name).map(|before| &before.commit);
            then.tips.get(name).or(counted)
        });
        let old = match before {
            Some(before) if before == commit => return Ok(None),
            // One whose commit is not here any more counts whole.
            Some(before) => {
                if is_here(before) {
                    before.clone()
                } else {
                    from.clone()
                }
            }
            None if *time < since => return Ok(None),
            None if then.is_none() => from.clone(),
            // One that nobody had seen counts by its commits since then.
            None => last_before(repo, since, commit, &from)?.unwrap_or_else(|| from.clone()),
        };
        let worked = between(&old, &from, commit)?;
        let said = git(
            repo,
            &["log", "--format=%(trailers:key=Lane,valueonly,separator=%x2C)", &format!("{from}..{commit}")],
        )?;
        let said = said.lines().map(str::trim).find(|lane| !lane.is_empty()).unwrap_or_default();
        let lane = lane_of(lanes, name).or(Some(said).filter(|lane| lanes.is_writing(lane)));
        Ok(Some(Worked { lane: lane.map(str::to_string), branch: name.clone(), ..worked }))
    };
    for own in at_once(tips, MANY, &of_one) {
        found.extend(own?);
    }
    Ok(found)
}

/// The lane that writes texts and whose branch this is by its name: `state/<lane>` or `state/<lane>-<more>`.
fn lane_of<'a>(lanes: &'a Lanes, branch: &str) -> Option<&'a str> {
    let of_name = lanes.writing().map(|(lane, _)| lane.as_str()).filter(|lane| {
        let more = branch.strip_prefix("state/").and_then(|name| name.strip_prefix(lane));
        more.is_some_and(|more| more.is_empty() || more.starts_with('-'))
    });
    of_name.max_by_key(|lane| lane.len())
}

/// Who has worked on something else than the part that they have to finish first (spec 006 FR1, DEC-19), since an earlier count: units of another text that they have
/// written or said to ask for nothing, on a branch or on main, whoever landed them, and texts that come later in their own order. Reading for others is no such work.
///
/// Where a branch says no lane that writes texts, what it changes is told to the lane that has the text and is not at it yet. What a changed program has found in a text that
/// nobody has touched is nobody's work, and neither is what the Lean of another text says of it.
fn outside(
    lanes: &Lanes,
    parts: &BTreeMap<&str, Part<'_>>,
    then: &Count,
    now: &Count,
    worked_on: &[Worked],
) -> Vec<String> {
    let (old, new) = (then.units(), now.units());
    let was_open: BTreeSet<Name<'_>> = old.iter().filter(|unit| is_open(&unit.state)).map(name).collect();
    let owners = Owners::of(lanes, new.iter());
    let has = |lane: &str, unit: &Listed| {
        // One that has finished all of its order has no part to leave.
        parts.get(lane).is_none_or(|part| part.has(&unit.text, &unit.subsystem))
    };
    let mut written: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    for unit in &new {
        let is_written = matches!(unit.state, State::Done | State::ReadOnce | State::NothingYet);
        if !is_written || !was_open.contains(&name(unit)) || is_along(worked_on, now, unit) {
            continue;
        }
        let of = |count: &'_ Count| count.by.get(&(unit.text.clone(), unit.unit.clone())).cloned();
        // Where main has it now, it is the work of the lane that has the text.
        let whose = of(now).or_else(|| of(then)).map_or_else(|| owners.lanes(unit).to_vec(), |own| vec![own]);
        if whose.iter().any(|lane| has(lane, unit)) {
            continue;
        }
        for lane in whose.iter().filter_map(|lane| parts.get_key_value(lane.as_str())).map(|(lane, _)| *lane)
        {
            *written.entry(lane).or_default().entry(unit.text.as_str()).or_default() += 1;
        }
    }
    let mut found = Vec::new();
    for (lane, part) in parts {
        let steps = &lanes.lane(lane).map(|lane| lane.steps.as_slice()).unwrap_or_default();
        let is_later = |text: &str| {
            let of = |unit: &&Listed| unit.text == text;
            let is_in = |step: &Step, unit: &Listed| step.is_for(&unit.text, &unit.subsystem);
            let own: Vec<&Listed> = new.iter().filter(of).collect();
            !own.iter().any(|unit| has(lane, unit))
                && own.iter().any(|unit| steps.iter().any(|step| is_in(step, unit)))
        };
        let units = written.remove(lane).unwrap_or_default();
        // By the branches where it is, those of nobody and what has landed only where no lane that has the text is at it.
        let mut files: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for own in worked_on.iter().filter(|own| own.lane.as_ref().is_none_or(|own| own == lane)) {
            let is_nobodys = |text: &str| {
                own.lane.is_some()
                    || !parts.keys().any(|other| {
                        new.iter().any(|unit| {
                            unit.text == text
                                && has(other, unit)
                                && owners.lanes(unit).iter().any(|own| own == other)
                        })
                    })
            };
            let texts = own.texts.iter().map(String::as_str);
            let texts = texts.filter(|text| is_later(text) && !units.contains_key(text) && is_nobodys(text));
            let texts: Vec<&str> = texts.collect();
            if !texts.is_empty() {
                files.insert(&own.branch, texts);
            }
        }
        let mut units: Vec<(&str, usize)> = units.into_iter().collect();
        units.sort_by_key(|(_, units)| std::cmp::Reverse(*units));
        let more = units.split_off(units.len().min(5));
        let mut what: Vec<String> =
            units.iter().map(|(text, units)| format!("{} units of {text}", grouped(*units))).collect();
        if !more.is_empty() {
            let units = more.iter().map(|(_, units)| units).sum();
            what.push(format!("{} units of {} more texts", grouped(units), more.len()));
        }
        for (branch, texts) in &files {
            let more = if texts.len() > 5 {
                format!(" and {} more texts", grouped(texts.len() - 5))
            } else {
                String::new()
            };
            what.push(format!("files of {}{more} on {branch}", texts[..texts.len().min(5)].join(", ")));
        }
        if !what.is_empty() {
            found.push(format!(
                "{lane} has to finish {part}. Since then it has worked on {}",
                what.join(", ")
            ));
        }
    }
    found
}

/// `cargo xtask progress`: how far everything is, and with `--since` what has been done since. Who works outside of their part comes first.
pub fn progress(repo: &Repo, args: &Args) -> Result<Verdict> {
    let (clock, lanes) = (clock::seconds()?, Lanes::of(repo)?);
    let all = kept(repo)?;
    let since = args.value("since").map(|when| time_of(repo, when, clock)).transpose()?;
    let last = all.last_key_value().map(|(_, hash)| read_kept(repo, hash)).transpose()?;
    let main = git(repo, &["rev-parse", MAIN])?;
    let refs = branches(repo, &lanes, args.value("refs").unwrap_or(REFS))?;
    let (mut now, landed) = Count::of(repo, &lanes, clock, &main, &refs, last.as_ref())?;
    let subsystems: Vec<String> =
        map::rows(&Tree::load(repo)?)?.into_iter().map(|row| row.subsystem).collect();
    let units = now.units();
    // The nearest one that counted by the same units.
    let mut then = None;
    let mut times: Vec<(&u64, &String)> = all.iter().collect();
    times.sort_by_key(|(time, _)| time.abs_diff(since.unwrap_or(clock)));
    for (_, hash) in times {
        let one = read_kept(repo, hash)?;
        if one.is_by_sentences {
            then = Some(one);
            break;
        }
    }
    let (then, is_known) = match then {
        Some(then) => {
            let (then, is_known) = then.by_the_rule_of(&now);
            (Some(then), is_known)
        }
        None => (None, true),
    };
    let measured = lanes::gate_of(repo, &Texts::of(repo)?, &lanes)?.all(&units);
    let parts: BTreeMap<&str, Part<'_>> = lanes
        .writing()
        .filter_map(|(name, lane)| Some((name.as_str(), lane.part(name, &units, &measured)?)))
        .collect();
    for (lane, part) in &parts {
        let own = units.iter().filter(|unit| part.has(&unit.text, &unit.subsystem));
        now.parts.insert(lane.to_string(), own.map(|unit| unit.text.clone()).collect());
    }
    let tips = tips(repo, args.value("refs").unwrap_or(REFS))?;
    let worked_on = worked_on(repo, &lanes, &Homes::of(repo)?, then.as_ref(), &now.main, &tips)?;
    let of_branch = |branch: &str| lane_of(&lanes, branch).map(str::to_string);
    let did =
        then.as_ref().map(|then| kinds::since(repo, then.time, &tips, &now.main, &of_branch)).transpose()?;
    now.tips = tips.into_iter().map(|(name, commit, _)| (name, commit)).collect();
    println!("{}", landed.show());
    if let (Some(then), Some(did)) = (&then, &did) {
        println!("{}", rate(then, &now, &lanes, &worked_on, did, since.unwrap_or(then.time), is_known));
    } else {
        println!(
            "No count of these units was kept before this one, so nobody can say what has been done since.\n"
        );
    }
    let nothing = Count { states: now.states.clone(), unused: now.unused.clone(), ..Count::default() };
    let outside = outside(&lanes, &parts, then.as_ref().unwrap_or(&nothing), &now, &worked_on);
    match &outside[..] {
        [] => println!("Everybody is at the part that they have to finish (spec 006 FR1, DEC-19).\n"),
        all => println!(
            "OUTSIDE OF THEIR PART, which comes to its end before anything else, suites included (spec 006 FR1, DEC-19):\n- {}\n",
            all.join("\n- ")
        ),
    }
    print!("{}{}", table(&subsystems, &units, now.unused.as_ref()), sources(&now));
    let lost =
        last.as_ref().filter(|last| last.is_by_sentences).map(|last| lost(last, &now)).unwrap_or_default();
    if !lost.is_empty() {
        println!("\nLESS IS WRITTEN than at the last count, of these texts:\n- {}", lost.join("\n- "));
    }
    let left = going::left(&Tree::load(repo)?)?;
    if !left.is_empty() {
        print!("\n{left}");
    }
    keep(repo, all, &now, &landed)?;
    println!("\nKept on {HERE}: `git push <the hub> counted` gives it to everybody.");
    // What stands for something else says how old it is; the total is right only without it.
    Ok(Verdict::pass_if(now.uncounted.is_empty() && now.missing.is_empty() && outside.is_empty()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kinds::Kind;
    use crate::repo::Scratch;

    const LANES: &str = "[media]\nsteps = [\"av1\"]\n[net]\nsteps = [\"rfc1\"]\n[check]\nsteps = [\"Web: html\"]\n\
        [parser]\nsteps = [\"html\"]\n[tooling]\nfree = \"tools\"";

    /// `av1:1 done`, `av1:2 a table`, `av1:3 -` for a paragraph that nobody has looked at, `av1:4 out`, `av1:5 once`.
    fn units(lines: &[&str]) -> Vec<Listed> {
        let one = |line: &&str| {
            let (place, state) = line.split_once(' ').unwrap();
            let (text, unit) = place.split_once(':').unwrap();
            let state = match state {
                "done" => State::Done,
                "once" => State::ReadOnce,
                "nothing" => State::NothingYet,
                "out" => State::LeftOut("spec 001 DEC-3".into()),
                "asked" => State::Undecided("vjeux".into()),
                "-" => State::ToWrite([UNSEEN.to_string()].into()),
                waits => State::ToWrite([waits.to_string()].into()),
            };
            let subsystem = if text == "html" { "Web" } else { "Codecs" };
            Listed { text: text.into(), unit: unit.into(), subsystem: subsystem.into(), state }
        };
        lines.iter().map(one).collect()
    }

    fn branch(lane: &str, time: u64, then: &[&str], now: &[&str], undone: &[(&str, &str)]) -> Branch {
        let mut own = Branch {
            lane: lane.into(),
            name: format!("state/{lane}"),
            commit: "1".into(),
            time,
            brings: Brings::default(),
            opened: AllUndone::default(),
        };
        own.brings.compare(&units(then), units(now), &wrong(undone));
        own
    }

    /// What a commit opens again that says so of these units: `1`, or `2.*` for all whose names begin so.
    fn wrong(undone: &[(&str, &str)]) -> AllUndone {
        let of = |(text, unit): &(&str, &str)| {
            let count = if unit.ends_with('*') { "1 unit: " } else { "" };
            format!("Take it out\n\nUndone: {text}:{unit}: {count}a program made it\n")
        };
        AllUndone::of(undone.iter().map(of).collect::<Vec<_>>().iter().map(String::as_str))
    }

    /// What all have together, as `units` reads it, each with the lane that says so.
    fn together(main: &[&str], branches: &[Branch]) -> Vec<String> {
        let main = units(main);
        let all = branches.iter().flat_map(|branch| branch.brings.changed.iter().map(|change| &change.unit));
        let owners = Owners::of(&Lanes::read(LANES).unwrap(), main.iter().chain(all));
        let show = |(unit, by): (&Listed, Option<usize>)| {
            let state = match &unit.state {
                State::Done => "done".to_string(),
                State::ReadOnce => "once".to_string(),
                State::NothingYet => "nothing".to_string(),
                State::LeftOut(_) => "out".to_string(),
                State::Undecided(_) => "asked".to_string(),
                State::Unused { lacks, .. } => lacks.clone(),
                State::ToWrite(waits) => waits.iter().cloned().collect::<Vec<_>>().join(", "),
            };
            let by = by.map_or("main", |i| branches[i].lane.as_str());
            format!("{}:{} {state} {by}", unit.text, unit.unit)
        };
        joined(&main, branches, &owners).into_iter().map(show).collect()
    }
    /// spec 006 FR15: the units of the project are those of main with what each branch has changed there since it left main. A branch that is behind says nothing of what
    /// others have written since, and what main has opened again stays open. Where several say something of a unit, it is the lane that the text belongs to, and else the
    /// newest; but what one of them has written is not open since another one has it so.
    #[test]
    fn a_unit_is_what_its_branches_make_of_it() {
        let table = "a table";
        // One branch: it writes, looks at, and leaves out; what it has not touched is main's, also when that has gone on.
        let then = ["av1:1 a table", "av1:2 -", "av1:3 -", "av1:4 a table", "av1:5 done"];
        let own = branch(
            "media",
            9,
            &then,
            &["av1:1 once", "av1:2 a table", "av1:3 out", "av1:4 a table", "av1:5 done"],
            &[],
        );
        let main = ["av1:1 a table", "av1:2 -", "av1:3 -", "av1:4 once", "av1:5 a figure"];
        assert_eq!(
            together(&main, &[own]),
            [
                "av1:1 once media",
                "av1:2 a table media",
                "av1:3 out media",
                "av1:4 once main",
                "av1:5 a figure main"
            ]
        );
        // Main has read it a second time since, and has found one wrong that the branch had written.
        let mut old = branch("media", 9, &["av1:1 -", "av1:2 -"], &["av1:1 once", "av1:2 once"], &[]);
        assert_eq!(
            together(&["av1:1 done", "av1:2 a table"], &[old.clone()]),
            ["av1:1 done main", "av1:2 once media"]
        );
        for opened in ["2", "2*", "*"] {
            old.opened = wrong(&[("av1", opened)]);
            assert_eq!(
                together(&["av1:1 done", "av1:2 a table"], &[old.clone()]),
                ["av1:1 done main", "av1:2 a table main"],
                "{opened}"
            );
        }
        old.opened = wrong(&[("av1", "1*"), ("html", "*")]);
        assert_eq!(together(&["av1:1 done", "av1:2 a table"], &[old])[1], "av1:2 once media");
        // Two branches: the text is media's, and html what two lanes write.
        let said = |media: (u64, &str), net: (u64, &str), undone: &[(&str, &str)]| {
            let of = |lane: &str, (time, state): (u64, &str), undone: &[(&str, &str)]| {
                branch(lane, time, &["av1:1 a figure"], &[&format!("av1:1 {state}")], undone)
            };
            let both = [of("media", media, undone), of("net", net, &[])];
            together(&["av1:1 a figure"], &both)[0].clone()
        };
        assert_eq!(said((1, "once"), (2, "done"), &[]), "av1:1 once media");
        assert_eq!(said((1, table), (2, "done"), &[]), "av1:1 done net");
        assert_eq!(said((1, table), (2, "done"), &[("av1", "1")]), "av1:1 a table media");
        assert_eq!(said((1, "a figure"), (2, table), &[]), "av1:1 a table net");
        let both = |check: u64, parser: u64| {
            let of = |lane: &str, time: u64, state: &str| {
                branch(lane, time, &["html:1 -"], &[&format!("html:1 {state}")], &[])
            };
            together(&["html:1 -"], &[of("check", check, "once"), of("parser", parser, "out")])[0].clone()
        };
        assert_eq!((both(1, 2), both(2, 1)), ("html:1 out parser".into(), "html:1 once check".into()));
        // Nobody opens what main has written, but the lane of the text, or who says what is wrong with it.
        let opens = |lane: &str, undone: &[(&str, &str)]| {
            let own = branch(lane, 1, &["av1:1 done"], &["av1:1 a table"], undone);
            together(&["av1:1 done"], &[own])[0].clone()
        };
        assert_eq!(opens("net", &[]), "av1:1 done main");
        for undone in ["1", "1*", "*"] {
            assert_eq!(opens("net", &[("av1", undone)]), "av1:1 a table net", "{undone}");
        }
        assert_eq!(opens("net", &[("av1", "2*"), ("html", "*")]), "av1:1 done main");
        // What nobody had written there was not taken back: another lane has written it since.
        let of_both = [
            branch("net", 2, &["av1:1 a table"], &["av1:1 a figure"], &[("av1", "*")]),
            branch("parser", 1, &["av1:1 a table"], &["av1:1 once"], &[]),
        ];
        assert_eq!(together(&["av1:1 a table"], &of_both), ["av1:1 once parser"]);
        assert_eq!(opens("media", &[]), "av1:1 a table media");
    }

    /// spec 006 FR15: how a text is taken apart into units comes from one place, so that none counts twice, and none is lost.
    #[test]
    fn a_text_is_taken_apart_once() {
        let then = ["av1:all a reader of PDFs", "rfc1:1 -"];
        let reads = |lane: &str, time: u64, names: &[&str]| {
            branch(lane, time, &then, &[names, &["rfc1:1 -"]].concat(), &[])
        };
        let by_sections = reads("media", 1, &["av1:1 done", "av1:2 -"]);
        let by_words = reads("net", 2, &["av1:one done", "av1:two done", "av1:three -"]);
        assert_eq!(
            together(&then, &[by_sections.clone(), by_words]),
            ["av1:1 done media", "av1:2 - media", "rfc1:1 - main"]
                .map(|line| line.replace(" - ", &format!(" {UNSEEN} ")))
        );
        // What another branch has written under these names counts too, and what is only there under the old ones does not.
        let other = branch("net", 3, &["av1:1 -", "av1:2 -"], &["av1:1 -", "av1:2 once"], &[]);
        assert_eq!(
            together(&then, &[by_sections.clone(), other])[..2],
            ["av1:1 done media", "av1:2 once net"]
        );
        // Main takes it apart so too since then, and has as much of it written: then main says how.
        let main = ["av1:1 done", "av1:2 -", "av1:3 once"];
        assert_eq!(together(&main, &[by_sections])[2], "av1:3 once main");
    }

    /// spec 006 FR13, FR15: every subsystem has its row, those without a text too, and the rows add up to the total. What is kept of a count makes the same table.
    #[test]
    fn the_rows_add_up() {
        let mut all = units(&[
            "av1:1 done",
            "av1:2 once",
            "av1:3 out",
            "av1:4 -",
            "av1:5 asked",
            "html:1 a table",
            "html:2 done",
            "h264:h264.pdf a reader of PDFs",
            "csv:1 a reader of data",
            "csv:2 a reader of data",
            "av1:6 nothing",
        ]);
        all.push(Listed { state: State::LeftOut("people do it: others".into()), ..all[2].clone() });
        all[11].unit = "9".into();
        all[2].state = State::LeftOut("it explains, and asks for nothing".into());
        let rows = ["Codecs", "Web", "Nothing"].map(str::to_string);
        // What is written and does nothing has columns of its own: a unit that waits for its caller, one whose caller is to come, and a relation without its theorem.
        for (place, state) in [
            ("html:3", State::Undecided("a caller: dom#a".into())),
            ("html:4", State::Unused { lacks: "a caller".into(), is_read: true }),
            ("html:5", State::Unused { lacks: "a theorem: spec 016 FR16".into(), is_read: false }),
        ] {
            all.push(Listed { state, ..units(&[&format!("{place} done")]).remove(0) });
        }
        let out = table(&rows, &all, None);
        let lines: Vec<&str> = out.lines().skip(2).collect();
        // One unit stands for all of a text that no program can take apart: it is no number, and is named. What one agent says to ask for nothing is not written.
        assert_eq!(
            lines,
            [
                "| Codecs | 9 | 2 | 1 | 0 | 0 | 2 | 1 | 1 | 4 | 0 | 1 | 33.3 % | 28.5 % |",
                "| Web | 5 | 1 | 0 | 2 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 20.0 % | 0.0 % |",
                "| Nothing | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0.0 % | 0.0 % |",
                "| **All** | 14 | 3 | 1 | 2 | 1 | 2 | 1 | 1 | 5 | 0 | 1 | 27.2 % | 16.6 % |",
                "",
                &what_does_nothing(None),
                "",
                "In no number, for no program reads them yet, so that nobody knows how much they say: 1 texts.",
                "- Codecs: h264",
                "",
                "Without a line that says which sections count (`spec-data/scope.txt`), so that this may be less: 1 of what is to be written.",
                "- Web: 1, 0 of them not looked at",
            ]
        );
        // What is kept of a count says the same.
        assert_eq!(table(&rows, &all.iter().map(plain).collect::<Vec<_>>(), None), out);
        // What has only a mark is to be written, and has its column (spec 006 DEC-26).
        let marked: Vec<Listed> = all.iter().cloned().chain(units(&[&format!("av1:7 {UNHELD}")])).collect();
        for units in [marked.clone(), marked.iter().map(plain).collect()] {
            let out = table(&rows, &units, None);
            assert!(
                out.contains("| Codecs | 10 | 2 | 1 | 0 | 0 | 2 | 1 | 1 | 5 | 1 | 1 | 28.5 % | 25.0 % |"),
                "{out}"
            );
        }
        // One whose lines are none, though a decision leaves a section out, owes them; the largest comes first.
        all[11].state = State::LeftOut("spec 001 DEC-3".into());
        let out = table(&rows, &all, None);
        assert!(
            out.ends_with(
                "written.\n- Codecs: 4, 1 of them not looked at\n- Web: 1, 0 of them not looked at\n"
            ),
            "{out}"
        );
    }

    /// spec 006 FR15: a lane's work is on `state/<lane>` and beside it on `state/<lane>-<more>`, or else on the branch with the newest commit that names the lane, as long
    /// as that has not landed. What a branch has changed begins behind the commits that main has too under other names.
    #[test]
    fn a_lanes_work_is_on_its_branches() {
        let scratch = Scratch::new("progress");
        let repo = &scratch.0;
        let lanes = Lanes::read("[gpu]\nsteps = [\"wgsl\"]\n[media]\nsteps = [\"av1\"]\n[media-c]\nsteps = [\"c\"]\n[tooling]\nfree = \"a\"").unwrap();
        let commit = |file: &str, message: &str| {
            scratch.commit(&[(file, Some(file))], message);
            scratch.git(&["rev-parse", "HEAD"]).trim().to_string()
        };
        let set = |name: &str, commit: &str| {
            scratch.git(&["update-ref", &format!("refs/remotes/{name}"), commit]);
        };
        let of = |lane: &str| -> Vec<(String, String)> {
            let all = branches(repo, &lanes, REFS).unwrap().into_iter().filter(|own| own.lane == lane);
            all.map(|own| (own.name, own.commit)).collect()
        };
        let main = commit("1", "One");
        set("origin/main", &main);
        assert_eq!(of("gpu"), []);
        let wip = commit("2", "Two\n\nLane: gpu");
        set("hub/wip/gpu-types", &wip);
        let state = commit("3", "Three\n\nLane: media");
        set("hub/state/media", &state);
        set("hub/state/media-2", &wip);
        set("hub/state/media-c", &state);
        assert_eq!(of("gpu"), [("wip/gpu-types".to_string(), wip.clone())]);
        // What comes from no commit of main's is none of the project.
        let tree = scratch.git(&["rev-parse", "HEAD^{tree}"]).trim().to_string();
        let tools = scratch.git(&["commit-tree", &tree, "-m", "Tools"]).trim().to_string();
        set("hub/state/media-tools", &tools);
        // `state/media-2` is within the newer one.
        assert_eq!(of("media"), [("state/media".to_string(), state.clone())]);
        assert_eq!(of("media-c").len(), 1);
        // What stands beside it counts, too.
        scratch.git(&["checkout", "--quiet", "--detach", &wip]);
        let beside = commit("7", "Seven\n\nLane: media");
        set("hub/state/media-beside", &beside);
        scratch.git(&["checkout", "--quiet", "--detach", &state]);
        // What it has handed over counts as well, once: not what stands on its own branch already, and of two on top of each other the newer one.
        let first = commit("5", "Five\n\nLane: media");
        let second = commit("6", "Six\n\nLane: media");
        set("hub/ready/media-first", &first);
        set("hub/ready/media-second", &second);
        set("hub/ready/media-old", &state);
        let mut own: Vec<String> = of("media").into_iter().map(|(name, _)| name).collect();
        own.sort();
        assert_eq!(own, ["ready/media-second", "state/media-beside"]);
        scratch.git(&["update-ref", "-d", "refs/remotes/hub/state/media-beside"]);
        for name in ["first", "second", "old"] {
            scratch.git(&["update-ref", "-d", &format!("refs/remotes/hub/ready/media-{name}")]);
        }
        assert_eq!(left_main(repo, &main, &state).unwrap(), main);
        // The first of the two lands under another name, with something of others before it.
        scratch.git(&["checkout", "--quiet", "--detach", &main]);
        commit("4", "Four");
        scratch.git(&["cherry-pick", &wip]);
        let new = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        set("origin/main", &new);
        assert_eq!(left_main(repo, &new, &state).unwrap(), wip);
        // What has landed is on main, and a lane whose own branch has landed has none.
        set("hub/state/media", &main);
        set("hub/state/media-2", &main);
        assert_eq!(of("media"), []);
    }

    /// spec 006 FR15: what a branch brings is found once for its newest commit, as long as the words mean the same and the same texts are here. What could not be counted is tried again, and by other rules it's
    /// asked for again; but not for a branch that stands still for half a day.
    #[test]
    fn what_a_branch_brings_is_found_once() {
        let scratch = Scratch::new("brought-to-main");
        let own = Ref { lane: "media".into(), name: "state/media".into(), commit: "c1".into(), time: 1000 };
        let of = |own: &Ref, rules: &str, clock: u64| Kept::of(&scratch.0, own, rules, clock).unwrap();
        assert_eq!(of(&own, "one", 1000), None);
        let brings = branch("media", 1, &["av1:1 a table"], &["av1:1 done"], &[]).brings;
        let kept = |brings: &Brings, why: Option<&str>| Kept {
            rules: "one".into(),
            commit: "c0".into(),
            time: 900,
            brings: brings.clone(),
            why: why.map(str::to_string),
        };
        kept(&brings, None).keep(&scratch.0, &own).unwrap();
        let late = 1000 + LONG + 1;
        assert_eq!(of(&own, "one", 1000), Some(kept(&brings, None)));
        assert_eq!(of(&own, "two", late), None);
        assert_eq!(of(&Ref { commit: "c2".into(), ..own.clone() }, "one", 1000), None);
        kept(&Brings::default(), None).keep(&scratch.0, &own).unwrap();
        assert_eq!(of(&own, "two", 1000), None);
        assert_eq!(of(&own, "two", late), Some(kept(&Brings::default(), None)));
        kept(&brings, Some("it does not build")).keep(&scratch.0, &own).unwrap();
        assert_eq!(of(&own, "one", 1000), None);
        assert_eq!(of(&own, "one", late), Some(kept(&brings, Some("it does not build"))));
        Kept::forget(&scratch.0).unwrap();
        assert!(of(&own, "one", late).is_some());
    }

    /// spec 006 FR15: a commit that does not count, for it is in the middle of something, is no reason to know nothing of its branch: the one before it counts, and that is
    /// said, with why and how old each is. When none does, that is said, too.
    #[test]
    fn what_is_not_counted_is_said() {
        let commits = ["c", "b", "a"].map(str::to_string);
        let of = |good: &'static str| {
            newest_that_counts(&commits, &move |commit: &str| {
                ensure!(good.contains(commit), "{commit} does not build");
                Ok(commit.len())
            })
        };
        let (commit, _, why) = of("abc").unwrap();
        assert!(commit == "c" && why.is_none());
        let (commit, _, why) = of("a").unwrap();
        assert_eq!((commit.as_str(), why.unwrap().to_string()), ("a", "c does not build".to_string()));
        assert_eq!(of("").unwrap_err().to_string(), "c does not build");
        assert!(newest_that_counts(&[], &|_| Ok(())).is_err());
        assert_eq!(end_of("a\nb | c"), "a b   c");
        let long = end_of(&format!("{}the end", "é ".repeat(400)));
        assert!(long.starts_with("… ") && long.ends_with(" the end") && long.chars().count() == 302);
        let not = |name: &str, instead: Option<(String, u64)>| Uncounted {
            lane: "a".into(),
            branch: name.into(),
            commit: "c".into(),
            time: 100_000 - 600,
            why: "c does not build".into(),
            instead,
        };
        let count = Count {
            time: 100_000,
            uncounted: vec![not("state/a", Some(("b".into(), 100_000 - 7500))), not("state/b", None)],
            missing: [("iso1".to_string(), Some(100_000 - 1200)), ("iso2".to_string(), None)].into(),
            ..Count::default()
        };
        let said = sources(&count);
        for line in [
            "- state/a, c of 10 min ago: b of 2 h 05 ago stands for it. c does not build",
            "- state/b, c of 10 min ago: nothing stands for it, and what it has changed is missing here. c does not build",
            "- the text iso1 is not on this machine: the count of 20 min ago stands for it.",
            "- the text iso2 is not on this machine: nobody has ever counted it",
        ] {
            assert!(said.contains(line), "{line}\n{said}");
        }
        assert!(!sources(&Count::default()).contains("NOT COUNTED"));
    }

    /// spec 006 FR13: a text of which less is written than at the last count is named, with who had it: the total falls by it without a word, and rises by what others do.
    #[test]
    fn what_was_lost_is_named() {
        let count = |time: u64, all: &[&str], by: &[(&str, &str, &str)]| Count {
            time,
            states: coverage::states_of(&units(all)),
            by: by
                .iter()
                .map(|(text, unit, lane)| ((text.to_string(), unit.to_string()), lane.to_string()))
                .collect(),
            ..Count::default()
        };
        let then = count(
            600,
            &["webrtc:1 done", "webrtc:2 once", "webrtc:3 -", "html:1 done", "vp8:1 once"],
            &[("webrtc", "2", "net")],
        );
        let now = |all: &[&str]| lost(&then, &count(2_400, all, &[]));
        assert_eq!(
            now(&["webrtc:1 done", "webrtc:2 done", "webrtc:3 once", "html:1 once", "vp8:1 once"]),
            [""; 0]
        );
        // More of another text does not hide it.
        assert_eq!(
            now(&["webrtc:1 done", "webrtc:2 -", "html:1 done", "html:2 done", "html:3 done", "vp8:1 once"]),
            ["webrtc: 1 written, and 2 30 min ago; 1 of these are not there now, which net had"]
        );
        assert_eq!(now(&["html:1 done", "vp8:1 once"]).len(), 1);
        // Taken apart in another way it has other names.
        assert_eq!(now(&["webrtc:1 done", "webrtc:2/1 once", "html:1 done", "vp8:1 once"]), [""; 0]);
        // Of a text that is not here nobody knows it.
        let gone = Count {
            missing: [("webrtc".to_string(), None)].into(),
            ..count(2_400, &["html:1 done", "vp8:1 once"], &[])
        };
        assert_eq!(lost(&then, &gone), [""; 0]);
    }

    /// spec 006 FR1: who works on something else than the part that they have to finish is named, by the units that they have written there, by the files of a text that
    /// comes later in their order, and also where somebody else has landed it. Reading for others, and what is written of one's own part, is not.
    #[test]
    fn who_leaves_a_part_is_named() {
        let order =
            "[media]\nsteps = [\"av1\", \"html\"]\n[net]\nsteps = [\"rfc1\"]\n[tooling]\nfree = \"tools\"";
        let lanes = Lanes::read(order).unwrap();
        let count = |lines: &[&str], by: &[(&str, &str, &str)]| Count {
            states: coverage::states_of(&units(lines).iter().map(plain).collect::<Vec<_>>()),
            by: by
                .iter()
                .map(|(text, unit, lane)| ((text.to_string(), unit.to_string()), lane.to_string()))
                .collect(),
            ..Count::default()
        };
        let then = count(&["av1:1 a table", "av1:2 a table", "html:1 -", "html:2 -", "rfc1:1 -"], &[]);
        let of_code = |now: &Count, files: &[(&str, &str)], has_new_code: bool| {
            let own = now.units();
            let measured = crate::measures::All::new();
            let parts = lanes
                .writing()
                .filter_map(|(name, lane)| Some((name.as_str(), lane.part(name, &own, &measured)?)));
            let one = |(lane, text): &(&str, &str)| Worked {
                lane: Some(lane.to_string()).filter(|lane| !lane.is_empty()),
                branch: if lane.is_empty() { "wip/a".to_string() } else { format!("state/{lane}") },
                texts: [text.to_string()].into(),
                has_new_code,
                ..Worked::default()
            };
            let mut worked_on: Vec<Worked> = files.iter().map(one).collect();
            worked_on.push(Worked { branch: "main".to_string(), has_new_code, ..Worked::default() });
            outside(&lanes, &parts.collect(), &then, now, &worked_on)
        };
        let of = |now: &Count, files: &[(&str, &str)]| of_code(now, files, false);
        let part = "media has to finish Codecs, with 1 units to be written and 0 things to be measured. Since then it has worked on";
        // On its branch: AV1 is its part, and HTML is not.
        let now = ["av1:1 done", "av1:2 a table", "html:1 once", "html:2 nothing", "rfc1:1 -"];
        let by = [("av1", "1", "media"), ("html", "1", "media"), ("html", "2", "media")];
        assert_eq!(of(&count(&now, &by), &[]), [format!("{part} 2 units of html")]);
        // The same when it has landed, by whoever that was.
        assert_eq!(of(&count(&now, &[]), &[]), [format!("{part} 2 units of html")]);
        // Files alone, before anything counts; those of a text that is not in its order, or of its part, say nothing.
        let half = ["av1:1 done", "av1:2 a table", "html:1 -", "html:2 a figure", "rfc1:1 -"];
        let files = [("media", "html"), ("media", "av1"), ("media", "rfc1"), ("net", "html")];
        assert_eq!(of(&count(&half, &[]), &files), [format!("{part} files of html on state/media")]);
        assert_eq!(of(&count(&half, &[]), &files[1..]), [""; 0]);
        // A branch that says nobody's name is told to the lane that has the text and is not at it; of a text of somebody's part it says nothing.
        let nobodys = [("", "html"), ("", "av1"), ("", "rfc1"), ("", "wgsl")];
        assert_eq!(of(&count(&half, &[]), &nobodys), [format!("{part} files of html on wip/a")]);
        assert_eq!(of(&count(&half, &[]), &nobodys[1..]), [""; 0]);
        // What a changed program finds in a text that nobody has touched is nobody's work, and neither is what another text's Lean says of it.
        assert_eq!(of_code(&count(&now, &by), &[("media", "av1")], true), [""; 0]);
        // Whether somebody has touched it, that lane's own branches say, and no other one: a reader of media's that learned something finds two units of HTML, while net marks something there,
        // for which HTML is no text at all, or a lane whose part it is.
        assert_eq!(of_code(&count(&now, &by), &[("media", "av1"), ("net", "html")], true), [""; 0]);
        assert_eq!(
            of_code(&count(&now, &by), &[("media", "av1"), ("", "html")], true),
            [format!("{part} files of html on wip/a")]
        );
        // The one who has touched it is named where it is a later part of theirs, whoever else has changed a program.
        let by_media = of_code(&count(&now, &by), &[("net", "rfc1"), ("media", "html")], true);
        assert_eq!(by_media, [format!("{part} 2 units of html")]);
        let cited = |texts: &[&str]| {
            let (now, measured) = (count(&now, &[]), crate::measures::All::new());
            let own = now.units();
            let parts = lanes
                .writing()
                .filter_map(|(name, lane)| Some((name.as_str(), lane.part(name, &own, &measured)?)));
            let parts: BTreeMap<&str, Part<'_>> = parts.collect();
            let texts = texts.iter().map(|text| text.to_string()).collect();
            let worked = Worked {
                branch: "main".into(),
                cited: ["html".to_string()].into(),
                texts,
                ..Worked::default()
            };
            outside(&lanes, &parts, &then, &now, &[worked])
        };
        assert_eq!(cited(&["av1"]), [""; 0]);
        assert_eq!(cited(&["html"]), [format!("{part} 2 units of html")]);
        assert_eq!(
            of_code(&count(&now, &by), &[("media", "html")], true),
            [format!("{part} 2 units of html")]
        );
        // Who helps another lane before its own part is finished.
        let helped = ["av1:1 a table", "av1:2 a table", "html:1 -", "html:2 -", "rfc1:1 done"];
        let found = of(&count(&helped, &[("rfc1", "1", "media")]), &[]);
        assert!(found.len() == 1 && found[0].ends_with("worked on 1 units of rfc1"), "{found:?}");
        // One that is through with its part goes on to the next.
        let through = ["av1:1 done", "av1:2 done", "html:1 once", "html:2 -", "rfc1:1 -"];
        assert_eq!(of(&count(&through, &[("html", "1", "media")]), &[("media", "html")]), [""; 0]);
    }

    /// spec 006 FR1: a time is in seconds on every day. Git reads `--before=1` as the first day of this month, so the next test, which has such small times, failed on that day; a real
    /// one has ten digits, and git took those right.
    #[test]
    fn times_are_no_days_of_a_month() {
        let scratch = Scratch::new("times");
        let repo = &scratch.0;
        scratch.commit(&[("a", Some("1"))], "One");
        let main = git(repo, &["rev-parse", "HEAD"]).unwrap();
        scratch.commit(&[("a", Some("2"))], "Two");
        let head = git(repo, &["rev-parse", "HEAD"]).unwrap();
        // One of these is the day on which this runs.
        for day in 1..=31 {
            assert_eq!(last_before(repo, day, &head, &main).unwrap(), None, "{day}");
        }
        let later = clock::seconds().unwrap() + 60;
        assert_eq!(last_before(repo, later, &head, &main).unwrap(), Some(head));
    }

    /// spec 006 FR1: the texts that a branch has worked on since the last count are those of files that are not as they were then and not as main has them.
    #[test]
    fn what_a_branch_works_on_is_in_its_files() {
        let scratch = Scratch::new("worked-on");
        let repo = &scratch.0;
        let (one, two) = ("spec-data/av1/1/marks.txt", "subprojects/a/spec-data/html/1/marks.txt");
        scratch.commit(&[(one, Some("1")), (two, Some("1"))], "One");
        let head = || git(repo, &["rev-parse", "HEAD"]).unwrap();
        let main = head();
        scratch.commit(&[(one, Some("2"))], "Two");
        let then = head();
        scratch.commit(
            &[
                (two, Some("2")),
                ("spec-data/rfc1/1/readings.txt", Some("a")),
                ("spec-data/scope.txt", Some("a")),
            ],
            "Three",
        );
        let of = |commit: &str| Counted {
            lane: "media".into(),
            name: "state/media".into(),
            commit: commit.into(),
            time: 1,
            changed: 0,
            stays: 0,
            by_its_own: BTreeSet::new(),
        };
        let count =
            |commit: &str| Count { main: main.clone(), branches: vec![of(commit)], ..Count::default() };
        let lanes =
            Lanes::read("[media]\nsteps = [\"av1\"]\n[net]\nsteps = [\"rfc1\"]\n[tooling]\nfree = \"tools\"")
                .unwrap();
        let homes = Homes::at(&[("vp9", "Codecs.Vp9"), ("h273", "subprojects/raster/")]);
        let worked = |then: Option<&Count>, tips: &[(&str, &str, u64)]| {
            let tips: Vec<_> = tips
                .iter()
                .map(|(name, commit, time)| (name.to_string(), commit.to_string(), *time))
                .collect();
            worked_on(repo, &lanes, &homes, then, &main, &tips).unwrap()
        };
        let shown = |all: Vec<Worked>| -> Vec<(Option<String>, String, String)> {
            let one =
                |own: Worked| (own.lane, own.branch, own.texts.into_iter().collect::<Vec<_>>().join(" "));
            all.into_iter().map(one).collect()
        };
        let own = |lane: &str, branch: &str, texts: &str| {
            (Some(lane.to_string()).filter(|lane| !lane.is_empty()), branch.to_string(), texts.to_string())
        };
        let now = head();
        let state = [("state/media", now.as_str(), 9)];
        assert_eq!(shown(worked(Some(&count(&then)), &state)), [own("media", "state/media", "html")]);
        assert_eq!(shown(worked(None, &state)), [own("media", "state/media", "av1 html")]);
        let gone = count("0123456789abcdef0123456789abcdef01234567");
        assert_eq!(shown(worked(Some(&gone), &state)), [own("media", "state/media", "av1 html")]);
        // Nothing has moved since; and what has landed since then is looked at too.
        assert_eq!(worked(Some(&count(&now)), &state), []);
        let landed = Count { main: main.clone(), ..count(&now) };
        let with_main = worked_on(repo, &lanes, &homes, Some(&landed), &now, &[]).unwrap();
        assert_eq!(shown(with_main), [own("", "main", "av1 html")]);
        // Beside `state/<lane>`: whose a branch is, its name or one of its commits says, or nobody. One that somebody saw at the last count counts from there.
        let named = scratch.commit(&[("spec-data/rfc1/1/marks.txt", Some("a"))], "Four\n\nLane: net");
        let tips = [
            ("wip/x", now.as_str(), 9),
            ("state/media-2", now.as_str(), 9),
            ("wip/net", named.as_str(), 9),
            ("dev/old", now.as_str(), 0),
        ];
        let then = Count { time: 1, tips: [("wip/net".to_string(), now.clone())].into(), ..count(&then) };
        assert_eq!(
            shown(worked(Some(&then), &tips)),
            [
                own("", "wip/x", "av1 html"),
                own("media", "state/media-2", "av1 html"),
                own("net", "wip/net", "rfc1")
            ]
        );
        // The Lean of VP9 cites H.273, and that is work on VP9 alone.
        let levels = "subprojects/codecs/lean/Codecs/Vp9/Levels.lean";
        let space = "subprojects/raster/lean/Raster/Space.lean";
        let cites = "/-! # Levels -/\n/-- ITU-T H.273, 8.3 -/ def a := 1";
        let cited = scratch.commit(&[(levels, Some(cites))], "Five\n\nLane: media");
        let then = Count { time: 1, tips: [("wip/a".to_string(), named.clone())].into(), ..Count::default() };
        let found = worked(Some(&then), &[("wip/a", cited.as_str(), 9)]);
        assert_eq!((found[0].texts.len(), &found[0].cited), (0, &["h273".to_string()].into()));
        let both = scratch.commit(&[(space, Some(cites))], "Six\n\nLane: media");
        let found = worked(Some(&then), &[("wip/a", both.as_str(), 9)]);
        assert_eq!(found[0].texts, ["h273".to_string()].into());
    }

    /// spec 006 FR15: counts are kept with their times on a branch that comes with a fetch: one that is made right after another takes its place, and the newest stay.
    #[test]
    fn counts_are_kept_with_their_times() {
        let scratch = Scratch::new("counted");
        let repo = &scratch.0;
        scratch.commit(&[("a", Some("1"))], "One");
        let landed = Landed::default();
        let keep = |time: u64| {
            keep(repo, kept(repo).unwrap(), &Count { time, ..Count::default() }, &landed).unwrap()
        };
        let times = || kept(repo).unwrap().into_keys().collect::<Vec<_>>();
        assert!(times().is_empty());
        for time in [1000, 1060, 1120, 1600, 1660] {
            keep(time);
        }
        // The first one stays for whoever asks from then on.
        assert_eq!(times(), [1000, 1600, 1660]);
        assert_eq!(read_kept(repo, &kept(repo).unwrap()[&1600]).unwrap().time, 1600);
        // What could not be counted is there for its lane, and only that of the newest.
        let not = |lane: &str| Uncounted {
            lane: lane.into(),
            branch: format!("state/{lane}"),
            commit: "abc".into(),
            time: 1,
            why: "marks name what is not there".into(),
            instead: None,
        };
        let by: BTreeMap<_, _> = [(("av1".to_string(), "1".to_string()), "media".to_string())].into();
        let count = Count {
            time: 1700,
            uncounted: vec![not("fonts"), not("net")],
            by: by.clone(),
            ..Count::default()
        };
        super::keep(repo, kept(repo).unwrap(), &count, &landed).unwrap();
        assert_eq!(read_kept(repo, &kept(repo).unwrap()[&1700]).unwrap().by, by);
        assert_eq!(
            not_counted(repo, "net").unwrap(),
            ["state/net abc does not count: marks name what is not there"]
        );
        assert_eq!(not_counted(repo, "gpu").unwrap(), [""; 0]);
        // So is what only its branches have.
        assert_eq!(not_on_main(repo, "media").unwrap(), None);
        let (main, media) = (units(&["av1:1 -"]), units(&["av1:1 done"]));
        let own = media.iter().map(|unit| (unit, Some(("media", "state/media"))));
        super::keep(repo, kept(repo).unwrap(), &count, &Landed::of("1", &main, own)).unwrap();
        let said = not_on_main(repo, "media").unwrap().unwrap();
        assert!(said.ends_with("- state/media: 1 written (av1 1)\n"), "{said}");
        assert_eq!(not_on_main(repo, "net").unwrap(), None);
        keep(1750);
        assert_eq!(not_counted(repo, "net").unwrap(), [""; 0]);
        scratch.git(&["update-ref", "refs/remotes/hub/counted", HERE]);
        scratch.git(&["update-ref", "-d", HERE]);
        assert_eq!(times(), [1000, 1600, 1750]);
        let time = |when: &str| time_of(repo, when, clock::seconds().unwrap());
        assert_eq!(time("@1700000000").unwrap(), 1_700_000_000);
        // Git takes what is no time for now.
        assert!(time("nothing").is_err());
    }

    /// spec 006 FR15: what has been done since is told by two counts, over the texts that both have: what each lane has written, left out, looked at and signed, what a
    /// reader has found, and what is open again.
    #[test]
    fn the_rate_is_between_two_counts() {
        let count = |time: u64, lines: &[&str], missing: &[&str], signed: &[(&str, &str)]| Count {
            time,
            states: coverage::states_of(&units(lines).iter().map(plain).collect::<Vec<_>>()),
            missing: missing.iter().map(|text| (text.to_string(), None)).collect(),
            signed: signed
                .iter()
                .map(|(lane, own)| (lane.to_string(), own.split(' ').map(str::to_string).collect()))
                .collect(),
            ..Count::default()
        };
        let lanes = Lanes::read(LANES).unwrap();
        let then = count(
            3600,
            &["av1:1 a table", "av1:2 -", "av1:3 -", "av1:4 done", "av1:5 -", "rfc1:1 -", "iso:1 -"],
            &["iso"],
            &[("net", "a b")],
        );
        let mut now = count(
            7200,
            &[
                "av1:1 done",
                "av1:2 a table",
                "av1:3 out",
                "av1:4 a figure",
                "av1:5 nothing",
                "rfc1:1 once",
                "iso:1 done",
                "new:1 done",
            ],
            &[],
            &[("net", "b c d"), ("media", "e")],
        );
        now.by = [(("rfc1".to_string(), "1".to_string()), "media".to_string())].into();
        let did =
            BTreeMap::from([("net".to_string(), Did::made(&[(Kind::Text, 3), (Kind::Suite, 1)], 7080))]);
        let of = |then: &Count, now: &Count, worked_on: &[Worked], asked: u64| {
            rate(then, now, &lanes, worked_on, &did, asked, true)
        };
        let said = of(&then, &now, &[], 3600);
        for line in [
            "From 60 minutes ago, by what is on all branches:",
            // What somebody says to ask for nothing is not written.
            "| media | 2 | 0 | 0 | 1 | 1 | 1 | 0 | 1 | 1 | none |",
            "| net | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 4: 3 text, 1 suite; the last 2 min ago |",
            // Who writes texts has a row, whatever has come of it.
            "| parser | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | none |",
            "| **All** | 2 | 0 | 0 | 1 | 1 | 1 | 0 | 1 | 3 | 4: 3 text, 1 suite |",
            "| **An hour** | 2 | 0 | - | 1 | 1 | 1 | 0 | 1 | 3 | |",
        ] {
            assert!(said.contains(line), "{line}\n{said}");
        }
        assert!(
            !said.contains("nobody's work") && !said.contains("is not known by the rule of now"),
            "{said}"
        );
        assert!(of(&then, &now, &[], 1200).contains("the nearest count that was kept"));
        // A text that is not here is in no row, and the row of whose it is says so.
        let without = Count { missing: [("rfc1".to_string(), None)].into(), ..now.clone() };
        let said = of(&then, &without, &[], 3600);
        assert!(said.contains("| net, without what it did in rfc1 | 0 |"), "{said}");
        assert!(said.contains("0 is no zero there") && said.contains("| media |"), "{said}");
        assert!(!of(&then, &now, &[], 3600).contains("without what it did"));
        // What a changed program has found in a text that its lane has not touched is nobody's pace, whoever else has touched it.
        let changed = |lane: Option<&str>, branch: &str, text: &str| Worked {
            lane: lane.map(str::to_string),
            branch: branch.into(),
            texts: [text.to_string()].into(),
            has_new_code: true,
            ..Worked::default()
        };
        let work = [
            changed(Some("media"), "state/media", "h264"),
            changed(Some("net"), "state/net", "rfc1"),
            changed(None, LANDED, "av1"),
        ];
        let said = of(&then, &now, &work, 3600);
        for line in [
            "| media | 1 | 0 | 0 | 1 | 1 | 1 | 1 | 1 | 1 |",
            "| **An hour** | 1 | 0 | - | 1 | 1 | 1 | 1 | 1 | 3 |",
            "\n1 of what a reader has found is in texts that whoever changed the program has not touched, so it is nobody's work: 1 of rfc1.\n",
        ] {
            assert!(said.contains(line), "{line}\n{said}");
        }
        // A lane whose branch could not be counted then may have done all of this before: it is said, and in no sum.
        let not = |lane: &str| Uncounted {
            lane: lane.into(),
            branch: format!("state/{lane}"),
            commit: "abc".into(),
            time: 1,
            why: "it does not build".into(),
            instead: None,
        };
        let before = Count { uncounted: vec![not("media")], ..then };
        now.uncounted = vec![not("media"), not("net")];
        let said = of(&before, &now, &[], 3600);
        for line in [
            "| media, and more than in this time | 2 | 0 | 0 | 1 | 1 | 1 | 0 | 1 | 1 |",
            "| **An hour** | 0 | 0 | - | 0 | 0 | 0 | 0 | 0 | 2 |",
            "media is in neither of the last two rows: state/media could not be counted then",
            "net has done more than that: state/net does not count now.",
        ] {
            assert!(said.contains(line), "{line}\n{said}");
        }
    }

    /// spec 006 FR17: a unit that something uses now was written before, so it is in the total and in nobody's pace. Two counts are only compared by one rule for what does nothing: an earlier one
    /// that knows none goes by what the later one says.
    #[test]
    fn what_gets_a_caller_is_nobodys_pace() {
        let count = |time: u64, lines: &[&str], unused: Option<&str>| Count {
            time,
            states: coverage::states_of(&units(lines).iter().map(plain).collect::<Vec<_>>()),
            unused: unused.map(|json| serde_json::from_str(json).unwrap()),
            ..Count::default()
        };
        let lanes = Lanes::read(LANES).unwrap();
        let lines = ["av1:1 done", "av1:2 once", "av1:3 a table", "av1:4 done"];
        let of = |rule: &str, units: &str| {
            format!(
                r#"{{"commit": "0123456789ab", "rule": "{rule}", "units": {{"av1": {{"a caller": [{units}]}}}}}}"#
            )
        };
        let then = || count(3600, &lines, Some(&of("one", r#""1", "2", "4""#)));
        let written = ["av1:1 done", "av1:2 once", "av1:3 once", "av1:4 done"];
        let now = count(7200, &written, Some(&of("one", r#""4""#)));
        let (before, is_known) = then().by_the_rule_of(&now);
        assert!(is_known && before == then());
        assert_eq!(before.units().iter().filter(|unit| unit.state.is_unused()).count(), 3);
        let none = BTreeMap::new();
        let said = rate(&before, &now, &lanes, &[], &none, 3600, is_known);
        assert!(said.contains("| media | 1 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |"), "{said}");
        assert!(said.contains("| **An hour** | 1 | 0 | - | 0 |"), "{said}");
        // What a mark had said already, and somebody has held against the sentence since, is no new Lean.
        let marked = [format!("av1:1 {UNHELD}"), "av1:2 a table".to_string()];
        let marked = count(3600, &marked.each_ref().map(String::as_str), None);
        let held = count(7200, &["av1:1 once", "av1:2 once"], None);
        let said = rate(&marked, &held, &lanes, &[], &none, 3600, true);
        assert!(said.contains("| media | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |"), "{said}");
        // By another rule, or before there was one.
        for old in [count(3600, &lines, Some(&of("another", r#""1", "2""#))), count(3600, &lines, None)] {
            let (before, is_known) = old.by_the_rule_of(&now);
            assert!(!is_known && before.unused == now.unused);
            let said = rate(&before, &now, &lanes, &[], &none, 3600, is_known);
            assert!(said.contains("| media | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |"), "{said}");
            assert!(said.contains("What nothing used then is not known by the rule of now"), "{said}");
        }
        // One that waits is neither written nor to be written in the table.
        let row = Numbers::of(&now.units());
        assert_eq!((row.done, row.read_once, row.unused, row.left), (1, 2, 1, 0));
    }

    /// spec 006 FR15: a signature is a line of a file of readings, by whoever has read the unit as it was then.
    #[test]
    fn signatures_are_counted_by_lane() {
        let of = |text: &str| signed(text);
        let then = of(
            "a/readings.txt:# unit number lane\na/readings.txt:1 00ff wasm\na/readings.txt:2 00aa check\n",
        );
        assert_eq!((then["wasm"].len(), then["check"].len(), then.len()), (1, 1, 2));
        let now = of("a/readings.txt:1 00fe wasm\na/readings.txt:2 00aa check\nb/readings.txt:1 00fe wasm\n");
        assert_eq!(now["wasm"].difference(&then["wasm"]).count(), 2);
        assert_eq!(now["check"], then["check"]);
    }
}
