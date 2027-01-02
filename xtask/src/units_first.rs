//! Whether what a lane hands over writes units of its text (spec 006 FR14, DEC-11, DEC-15): `cargo xtask units-first`, a step of every landing. Where a lane is goes by
//! the order, the counts and the files of the commit that the hand-off starts from (`Lane::at`). While a text of its subsystem has a unit that nobody has written, what the
//! lane hands over writes some, or each of its commits has a line that says what else it is, and that is held to the counts too. What measures a text, a suite, a row, a record or a
//! comparison, carries nothing then, and neither does a repair of what the lane has found by comparing. When all texts of the subsystem are written and something has to measure them (FR16), the lane
//! brings some of that further, and units of the next subsystem carry nothing.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;
use conformance::grouped;

use crate::callers::Unused;
use crate::citations::{self, Item};
use crate::cli::{Args, Verdict};
use crate::commits::{self, Commit};
use crate::coverage::{self, Listed, Listing, Opened, State, Texts, Undone};
use crate::lanes::{self, At, Lacks, Lane, Lanes, Part, Step};
use crate::measures::{self, Lack, Measures, Progress};
use crate::repo::{self, Repo};
use crate::tree::{self, Finding, Tree};
use crate::written::{self, Homes, Moved, by_name};
use crate::{examples, layout, ports};

/// `cargo xtask units-first`.
pub fn units_first(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))?;
    let commits = commits::since(repo, &base)?;
    let Some(lanes) = order_at(repo, &base)? else {
        println!("without an order of texts: {base} has no {}", lanes::FILE);
        return Ok(Verdict::Pass);
    };
    let (handed, mut findings) = by_lanes(&commits, &lanes);
    let of_texts: Vec<_> = handed.iter().filter(|(name, _)| lanes.is_writing(name)).collect();
    for (name, own) in handed.iter().filter(|(name, _)| !lanes.is_writing(name)) {
        println!("{name}: {} commits, of a lane that writes no text", own.len());
    }
    let work = Work::of(repo, &commits)?;
    if commits.iter().any(|commit| commit.changed.iter().any(|path| path == lanes::FILE)) {
        let wrong = Lanes::of(repo)?.wrong(&Texts::of(repo)?);
        findings.extend(wrong.into_iter().map(|what| Finding::new(lanes::FILE, 0, what)));
    }
    if of_texts.is_empty() && work.0.is_empty() {
        return Ok(tree::report("units first", &mut findings));
    }
    let Some(before) = coverage::listed_at(repo, &base)? else {
        println!("without the counts of {base}: its own program does not say yet how far each unit is");
        return Ok(tree::report("units first", &mut findings));
    };
    let mut before = coverage::listed_as_here(repo, &base, before)?;
    // What nothing uses is not written (spec 006 FR17). In a landing `callers` has just said it of this commit.
    let [unused_before, unused_now] = Unused::between(repo, &base, "HEAD")?;
    if let Some(unused) = &unused_now
        && let Some(what) = of_another_commit(repo, unused, &commits)?
    {
        println!("{what}");
    }
    unused_before.iter().for_each(|unused| unused.say_of(&mut before.units));
    let texts = Texts::of(repo)?;
    let mut subsystems: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    texts.names().for_each(|(text, subsystem)| subsystems.entry(text).or_default().push(subsystem));
    // What each text is asked for, and not how far it is: `coverage` has said that of this commit.
    let entries = Measures::of(&Tree::load(repo)?)?.unwrap_or_default();
    findings.extend(entries.all_wrong(repo, &texts, &lanes)?);
    findings.extend(less_asked(&commits, &before, &entries));
    // The texts that decide: those of the steps that each lane writes or measures, those that something of these waits for, and those that somebody says to have read
    // for others.
    let steps = of_texts.iter().map(|(name, _)| {
        let lane = lanes.lane(name)?;
        let at = lane.at(name, &before.units, &before.measured);
        let own = at.into_iter().flat_map(|at| at.measures.into_iter().chain([at.step]));
        Ok(own.map(|own| &lane.steps[own]).collect::<Vec<_>>())
    });
    let steps: Vec<&Step> = steps.collect::<Result<Vec<_>>>()?.into_iter().flatten().collect();
    // A lane that measures what is written writes nothing of the later steps: these are counted, too.
    let later: Vec<&Step> = of_texts
        .iter()
        .filter_map(|(name, _)| Some((name, lanes.lane(name).ok()?)))
        .filter_map(|(name, lane)| {
            let at = lane.at(name, &before.units, &before.measured)?;
            (!at.writes).then(|| &lane.steps[at.step + 1..])
        })
        .flatten()
        .collect();
    let own = texts.names().filter(|(text, subsystem)| steps.iter().any(|step| step.is_for(text, subsystem)));
    let waited_for = entries.waited_for(own);
    let read = |way: Way| match way {
        Way::SecondReading(text) => Some(text),
        Way::Undone(undone) => Some(undone.text),
        _ => None,
    };
    let read: BTreeSet<String> =
        commits.iter().flat_map(|commit| Way::of(&commit.message).0).filter_map(read).collect();
    // What is said of an entry, or recorded of it, is about each of its texts. And so is what a lane measures of a text that others write: a landing has counted everything, and sees what comes further there.
    let mut of_entries = entries_of(&commits);
    let done = of_texts.iter().flat_map(|(name, _)| entries.done_by(name));
    of_entries.extend(done.map(str::to_string));
    let is_asked = |text: &str, subsystem: &str| {
        let entry = entries.entry_of(text, subsystem);
        read.contains(text)
            || entry.is_some_and(|entry| read.contains(entry) || of_entries.contains(entry))
            || waited_for.contains(text)
            || work.0.contains_key(text)
            || steps.iter().chain(&later).any(|step| step.is_for(text, subsystem))
    };
    let mut now = coverage::listed_here(repo, &texts, &is_asked)?;
    unused_now.iter().for_each(|unused| unused.say_of(&mut now.units));
    findings.extend(ahead_of_its_lane(&work, &commits, &lanes, &before, &now));
    if let Some(names) = of_one_text(&of_texts, &lanes, &before) {
        println!("{names} write the same: what one of them wrote counts for each");
    }
    for (name, own) in of_texts {
        let earlier: &Earlier<'_> = &|text, what| unlocked_before(repo, &base, name, text, what);
        let lane = lanes.lane(name)?;
        let judged = Judge { name, lane, lanes: &lanes, before: &before, now: &now, subsystems: &subsystems }
            .judge(own, earlier)?;
        judged.says.iter().for_each(|line| println!("{line}"));
        findings.extend(judged.findings);
    }
    Ok(tree::report("units first", &mut findings))
}

/// The entries of `xtask/measures.toml` that some commits bring a record of, or say that they unlock something of.
fn entries_of(commits: &[Commit]) -> BTreeSet<String> {
    let of = |commit: &Commit| {
        let records = commit.changed.iter().filter_map(|path| measures::entry_of_a_record(path));
        let ways = Way::of(&commit.message).0.into_iter();
        let unlocks =
            ways.filter_map(|way| if let Way::Unlocks(entry, _) = way { Some(entry) } else { None });
        records.map(str::to_string).chain(unlocks).collect::<Vec<_>>()
    };
    commits.iter().flat_map(of).collect()
}

/// What to say when nobody knows of this commit what nothing uses, and some of its commits change Lean: what one of them ties to what runs is not counted then. A theorem that took 23 lines out of `callers.txt` was told that it writes no
/// unit, for `callers` had been asked for one text, and that is not kept (Jan 1 2027).
fn of_another_commit(repo: &Repo, unused: &Unused, commits: &[Commit]) -> Result<Option<String>> {
    let has_lean = commits.iter().flat_map(|commit| &commit.changed).any(|path| path.ends_with(".lean"));
    if !has_lean
        || repo.tree_of(&unused.commit).is_ok_and(|tree| repo.tree_of("HEAD").is_ok_and(|own| own == tree))
    {
        return Ok(None);
    }
    Ok(Some(format!(
        "what nothing uses is known of {}, and not of this commit: a unit that a caller or a theorem ties here for the first time does not count before `cargo xtask callers` has run on it, without the name of a text and with nothing that is in no commit",
        unused.commit.get(..11).unwrap_or(&unused.commit)
    )))
}

/// The texts that some commits work on, each with the last commit that does: by a file of its transcription or its marks, `spec-data/css-values-4/20240312/marks.txt`, or by a
/// module of Lean that is about it and cites a place of it which it did not cite before. A text that only a changed reader finds more of is none of them.
#[derive(Debug, Default)]
struct Work(BTreeMap<String, String>);

impl Work {
    fn of(repo: &Repo, commits: &[Commit]) -> Result<Work> {
        let has_lean = commits.iter().flat_map(|commit| &commit.changed).any(|path| path.ends_with(".lean"));
        Work::with(repo, commits, &if has_lean { Homes::of(repo)? } else { Homes::default() })
    }

    fn with(repo: &Repo, commits: &[Commit], homes: &Homes) -> Result<Work> {
        let mut found = Work::default();
        for commit in commits {
            found.add(
                commit,
                &commit
                    .changed
                    .iter()
                    .filter_map(|path| written::text_of(path))
                    .map(str::to_string)
                    .collect(),
            );
            for path in commit.changed.iter().filter(|path| path.ends_with(".lean")) {
                let at = |rev: &str| {
                    // One that is new had nothing, and one that is gone has nothing.
                    repo::output(repo.command("git").args(["show", &format!("{rev}:{path}")]))
                        .unwrap_or_default()
                };
                let old = at(&format!("{}^", commit.hash));
                found.add(commit, &homes.cites(path, &[old], &at(&commit.hash)).own);
            }
        }
        Ok(found)
    }

    fn add(&mut self, commit: &Commit, texts: &BTreeSet<String>) {
        self.0.extend(texts.iter().map(|text| (text.clone(), commit.hash.clone())));
    }
}

/// What a hand-off brings of a text whose own lane has something to finish before it, whoever lands it, the coordinator and another lane that writes texts among them: nobody
/// begins a part before the one in front of it is finished (spec 006 FR1, DEC-19).
fn ahead_of_its_lane(
    work: &Work,
    commits: &[Commit],
    lanes: &Lanes,
    before: &Listing,
    now: &Listing,
) -> Vec<Finding> {
    let mut found = Vec::new();
    let mut parts: BTreeMap<&str, Option<Part<'_>>> = BTreeMap::new();
    for (text, hash) in &work.0 {
        let text = text.as_str();
        let of = |all: &'_ Listing| -> Vec<Listed> {
            all.units.iter().filter(|unit| unit.text == text).cloned().collect()
        };
        let (old, new) = (of(before), of(now));
        let subsystems: BTreeSet<&str> = new.iter().map(|unit| unit.subsystem.as_str()).collect();
        for subsystem in subsystems {
            let own = |all: &'_ [Listed]| -> Vec<Listed> {
                all.iter().filter(|unit| unit.subsystem == subsystem).cloned().collect()
            };
            let (old, new) = (own(&old), own(&new));
            let moved = Moved::of(&by_name(&old), &by_name(&new));
            let written = moved.written + moved.marked;
            let whose = lanes.of_text(text, subsystem);
            for lane in &whose {
                let of_lane = || lanes.lane(lane).ok()?.part(lane, &before.units, &before.measured);
                parts.entry(lane).or_insert_with(of_lane);
            }
            let is_there = |lane: &&str| parts[*lane].as_ref().is_none_or(|part| part.has(text, subsystem));
            // What a lane brings of its own later steps is told with what it has to do first (`Judged::later`).
            let of_itself = |commit: &&Commit| {
                let named = commits::labelled(&commit.message, "Lane:");
                named.iter().any(|name| whose.contains(&name.as_str()))
            };
            let last = commits.iter().rev().find(|commit| commit.hash == *hash);
            if written == 0
                || whose.is_empty()
                || whose.iter().any(is_there)
                || last.as_ref().is_some_and(of_itself)
            {
                continue;
            }
            let lane = whose[0];
            let part = parts[lane].as_ref().map(ToString::to_string).unwrap_or_default();
            found.extend(last.map(|commit| {
                let what = format!(
                    "writes {} units of {text}, which {lane} begins when its part is finished: {part}. That holds for whoever lands it (spec 006 FR1, DEC-19)",
                    grouped(written)
                );
                self::found(commit, what)
            }));
        }
    }
    found
}

/// What is asked of a text no more, without a commit that says that the coordinator has read it: who is to be measured does not say by what.
fn less_asked(commits: &[Commit], before: &Listing, now: &Measures) -> Vec<Finding> {
    let is_read = |commit: &Commit| {
        commit.changed.iter().any(|path| path == measures::FILE)
            && commits::is_read_by(commit, "coordinator", measures::FILE)
    };
    if commits.iter().any(is_read) {
        return Vec::new();
    }
    let say = |what| {
        let what = format!(
            "{what}: that is for a commit which the coordinator has read, `Read-by: coordinator` (spec 006 FR16)"
        );
        Finding::new(measures::FILE, 0, what)
    };
    measures::less_asked(&before.asked, &now.asked()).into_iter().map(say).collect()
}

/// The lanes of a landing that are at the same step. The counts do not say whose a unit is.
fn of_one_text(handed: &[(&String, &Vec<&Commit>)], lanes: &Lanes, before: &Listing) -> Option<String> {
    let mut at: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for (name, _) in handed {
        let lane = lanes.lane(name).ok();
        let step =
            lane.and_then(|lane| Some(&lane.steps[lane.at(name, &before.units, &before.measured)?.step]));
        at.entry(step.map(Step::to_string).unwrap_or_default()).or_default().push(name);
    }
    let same = at.into_iter().find(|(step, names)| !step.is_empty() && names.len() > 1);
    same.map(|(_, names)| names.join(" and "))
}

/// The order at the commit that a hand-off starts from, so that nobody passes by another order of their own. A lane that is new has its texts here only.
/// None from before there was one.
fn order_at(repo: &Repo, base: &str) -> Result<Option<Lanes>> {
    let place = format!("{base}:{}", lanes::FILE);
    let exists = repo::output(repo.command("git").args(["ls-tree", "--name-only", base, lanes::FILE]))?;
    if exists.trim().is_empty() {
        return Ok(None);
    }
    let mut lanes = Lanes::read(&repo::output(repo.command("git").args(["show", &place]))?)?;
    lanes.add_new(Lanes::of(repo)?);
    Ok(Some(lanes))
}

/// Whether a landing has to know the counts: when a lane that writes texts hands something over, or another one changes what is written of a text. Where `coverage --check` makes
/// them, only a text with its first marks is counted again.
pub fn needs_counts(repo: &Repo, base: &str, is_counted: bool) -> Result<bool> {
    let Some(lanes) = order_at(repo, base)? else { return Ok(false) };
    let commits = commits::since(repo, base)?;
    let (handed, _) = by_lanes(&commits, &lanes);
    let is_judged =
        handed.keys().any(|name| lanes.is_writing(name)) || !Work::of(repo, &commits)?.0.is_empty();
    Ok(is_judged && (!is_counted || coverage::has_first_marks(repo, base)?))
}

/// What each commit has to say, by itself: `cargo xtask pre-push` asks for it too, with the form of the lines that say what it does besides writing units.
pub fn check_named(repo: &Repo, base: &str, commits: &[Commit]) -> Result<Vec<Finding>> {
    let order = order_at(repo, base)?;
    let of_lanes = order.as_ref().map(|lanes| by_lanes(commits, lanes).1).unwrap_or_default();
    // Without an order there are no lanes that somebody could name.
    let of_finders = order.map(|lanes| without_a_finder(commits, &lanes.names())).unwrap_or_default();
    Ok(of_lanes.into_iter().chain(without_a_form(commits)).chain(of_finders).collect())
}

/// The form of the line that says who found what a commit repairs.
const FOUND_BY: &str = "`Found-by: <another lane, or coordinator>, <how>`, `Found-by: a suite, <which one of others>`, `Found-by: a report, <whose>`, or of a lane itself `Found-by: this lane, by <its text, a theorem, an example or a comparison>: <how>`";

/// By what a lane finds a mistake of its own.
const BY_ITSELF: [&str; 4] = ["its text", "a theorem", "an example", A_COMPARISON];
const A_COMPARISON: &str = "a comparison";

/// From Jan 2 2027, 12:00 UTC, by the date of its author, nothing that measures a text lands while its subsystem has a unit to write (DEC-28). Until then a suite that somebody had begun did when it had come further.
const TEXT_FROM: u64 = 1_798_891_200;

/// From Jan 2 2027, 15:00 UTC, by the date of its author, a repair says who found it in this form.
const FOUND_FROM: u64 = 1_798_902_000;

/// Whether a line says who found what a commit of this lane repairs, and if so whether the lane did by comparing with a program.
fn is_by_a_comparison(line: &str, lane: &str, names: &BTreeSet<String>) -> Option<bool> {
    let (who, how) = line.split_once(", ").map(|(who, how)| (who.trim(), how.trim()))?;
    if who == "this lane" {
        let (by, how) = how.strip_prefix("by ")?.split_once(": ")?;
        let by = BY_ITSELF.into_iter().find(|own| by == *own || by.starts_with(&format!("{own} ")))?;
        return (!how.trim().is_empty() && !how.starts_with('<')).then_some(by == A_COMPARISON);
    }
    let is_other = who != lane && (names.contains(who) || who == "coordinator");
    let is_outside = ["a suite", "a report"].contains(&who);
    ((is_other || is_outside) && !how.is_empty() && !how.starts_with('<')).then_some(false)
}

/// The lines `Found-by:` of a commit that repairs something, each with whether it says who did.
fn finders(commit: &Commit, names: &BTreeSet<String>) -> Vec<(String, Option<bool>)> {
    let lane = commits::labelled(&commit.message, "Lane:").into_iter().next().unwrap_or_default();
    let lines = commits::labelled(&commit.message, "Found-by:").into_iter();
    lines.map(|line| (line.clone(), is_by_a_comparison(&line, &lane, names))).collect()
}

/// The repairs that don't say who found them (DEC-26): a lane that looks for its mistakes with a program, while sentences of its text wait to be written, goes from the code to the text.
fn without_a_finder(commits: &[Commit], names: &BTreeSet<String>) -> Vec<Finding> {
    let of = |commit: &Commit| {
        let (ways, _) = Way::of(&commit.message);
        if commit.written < FOUND_FROM || !ways.iter().any(|way| matches!(way, Way::Repair)) {
            return Vec::new();
        }
        let lines = finders(commit, names);
        let wrong = lines.iter().filter(|(_, says)| says.is_none());
        let wrong =
            wrong.map(|(line, _)| format!("`Found-by: {line}` is not {FOUND_BY} (spec 006 FR14, DEC-26)"));
        let none = lines.is_empty().then(|| {
            format!("repairs something and doesn't say who found it: {FOUND_BY} (spec 006 FR14, DEC-26)")
        });
        wrong.chain(none).map(|what| found(commit, what)).collect()
    };
    commits.iter().flat_map(of).collect()
}

/// How many lines of Lean go out at least for each that comes, where a commit says that no unit goes with them. What called them changes with them.
const OUT_FOR_EACH: usize = 10;

/// The lines `Repair:`, `Unlocks:`, `Undone:` and `Second-reading:` that don't have their form; and those that take out Lean of which no unit was written, in a commit that does something else.
fn without_a_form(commits: &[Commit]) -> Vec<Finding> {
    let of = |commit: &Commit| {
        let (ways, wrong) = Way::of(&commit.message);
        let is_of_none = ways.iter().any(|way| matches!(way, Way::Undone(undone) if undone.is_of_none()));
        let (added, out) = commit.lean;
        let is_other = is_of_none && (out == 0 || added * OUT_FOR_EACH > out);
        let other = is_other.then(|| {
            format!(
                "says `0 units` in an `Undone:` line, which is for a commit that takes Lean out of which no unit was written, and it adds {} lines of Lean and takes out {}: at least {OUT_FOR_EACH} go for each that comes (spec 006 DEC-27)",
                grouped(added),
                grouped(out)
            )
        });
        wrong.into_iter().chain(other).map(|what| found(commit, what)).collect::<Vec<_>>()
    };
    commits.iter().flat_map(of).collect()
}

/// The commits of each lane, the oldest first, and what is wrong with how they name it.
fn by_lanes<'a>(commits: &'a [Commit], lanes: &Lanes) -> (BTreeMap<String, Vec<&'a Commit>>, Vec<Finding>) {
    let mut handed: BTreeMap<String, Vec<&Commit>> = BTreeMap::new();
    let mut findings = Vec::new();
    for commit in commits {
        let mut find =
            |what: String| findings.push(Finding::new(&format!("commit {}", commit.hash), 0, what));
        let named = commits::labelled(&commit.message, "Lane:");
        let [name] = &named[..] else {
            find(format!("says {} times whose it is: `Lane: <name>`, once (spec 006 FR14)", named.len()));
            continue;
        };
        if lanes.lane(name).is_err() {
            find(format!("is of the lane `{name}`, which {} does not have (spec 006 FR14)", lanes::FILE));
            continue;
        }
        for file in [lanes::FILE, coverage::UNDECIDED] {
            if commit.changed.iter().any(|path| path == file) && lanes.is_writing(name) {
                find(format!(
                    "changes {file}, which only the tooling lane and the coordinator do (spec 006 FR14, FR16)"
                ));
            }
        }
        handed.entry(name.clone()).or_default().push(commit);
    }
    (handed, findings)
}

/// What a commit says that it does besides writing units.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Way {
    /// It repairs a wrong answer: `<what was asked> gave <what came>; <text, section> says <what>`.
    Repair,
    /// It brings what units of a text wait for: `<text>: <what>`.
    Unlocks(String, String),
    /// It says of units of a text that somebody else wrote that they are right, or what is not.
    SecondReading(String),
    /// It counts a text in another way, `<text>: <change>: <why>`: `coverage --check` holds the change to the counts. Units that are cut in another way have other
    /// names, and nobody can say of them what was written.
    Recounted(String),
    /// It takes back what was written and is not what the text says: one unit, or the whole of a part of a text whose Lean came from elsewhere (spec 006 DEC-27). `coverage --check` holds the number to the counts.
    Undone(Undone),
}

impl Way {
    /// The ways that a commit names, and the lines that do not have the form.
    fn of(message: &str) -> (Vec<Way>, Vec<String>) {
        let (mut ways, mut wrong) = (Vec::new(), Vec::new());
        for line in commits::labelled(message, "Repair:") {
            match is_repair(&line) {
                true => ways.push(Way::Repair),
                false => wrong.push(format!(
                    "`Repair: {line}` is not `Repair: <what was asked> gave <what came>; <text>, <section> says <what>`"
                )),
            }
        }
        for line in commits::labelled(message, "Unlocks:") {
            match line
                .split_once(": ")
                .filter(|(text, what)| !text.trim().is_empty() && !what.trim().is_empty())
            {
                Some((text, what)) => ways.push(Way::Unlocks(text.trim().into(), what.trim().into())),
                None => wrong
                    .push(format!("`Unlocks: {line}` is not `Unlocks: <text>: <what its units wait for>`")),
            }
        }
        // `coverage --check` says what is wrong with such a line.
        let recounted = commits::labelled(message, "Recounted:");
        ways.extend(
            recounted.iter().filter_map(|line| Some(Way::Recounted(line.split_once(": ")?.0.trim().into()))),
        );
        for line in commits::labelled(message, "Undone:") {
            match Undone::of(&line) {
                Some(undone) => ways.push(Way::Undone(undone)),
                None => wrong.push(format!("`Undone: {line}` is not {}", Undone::FORM)),
            }
        }
        for line in commits::labelled(message, "Second-reading:") {
            match line.split_whitespace().collect::<Vec<_>>()[..] {
                [text] => ways.push(Way::SecondReading(text.into())),
                _ => wrong.push(format!("`Second-reading: {line}` is not `Second-reading: <text>`")),
            }
        }
        (ways, wrong)
    }
}

/// Whether a line has all three: what was asked, what came, and what the text says at a place in it.
fn is_repair(line: &str) -> bool {
    let parts = || {
        let (asked, rest) = line.split_once(" gave ")?;
        let (came, rest) = rest.split_once("; ")?;
        let (place, says) = rest.split_once(" says ")?;
        let (text, section) = place.split_once(", ")?;
        Some([asked, came, text, section, says].map(str::trim))
    };
    parts().is_some_and(|parts| parts.iter().all(|part| !part.is_empty() && !part.starts_with('<')))
}

/// How many commits a step carries that has moved so. A unit that was written carries one, and so does each that something uses now, that waits for less or that somebody has looked at. What
/// a new reader brings, whose units have other names, carries all that came with it; and what a reader takes by itself carries nothing.
fn carries(moved: &Moved) -> usize {
    let Moved { written, used, left_out, marked, waits_less, seen, has_reader, .. } = *moved;
    if has_reader > 0 { usize::MAX } else { written + used + left_out + marked + waits_less + seen }
}

fn show(moved: &Moved) -> String {
    let Moved { written, held, used, left_out, marked, waits_less, seen, taken, new, back, has_reader, left } =
        *moved;
    let mut said = vec![
        format!("{} units written", grouped(written)),
        format!("{} said to ask for nothing", grouped(marked)),
        format!("{} left out", grouped(left_out)),
        format!("{} wait for less", grouped(waits_less)),
        format!("{} paragraphs looked at", grouped(seen)),
    ];
    let others = [
        (held, "of the written ones had a mark already, and it is held to the sentence now"),
        (used, "were written before, and something uses them now"),
        (taken, "are taken by the reader itself since something of their text is transcribed"),
        (new, "are found written under names that were not there"),
        (back, "are open again or gone"),
        (has_reader, "texts have a reader now"),
    ];
    said.extend(
        others
            .iter()
            .filter(|(count, _)| *count > 0)
            .map(|(count, what)| format!("{} {what}", grouped(*count))),
    );
    format!("{}; {} units are left", said.join("; "), grouped(left))
}

/// One lane's part of a landing.
struct Judge<'a> {
    name: &'a str,
    lane: &'a Lane,
    /// The order of all lanes.
    lanes: &'a Lanes,
    before: &'a Listing,
    now: &'a Listing,
    /// Every text with the subsystems that it has units of.
    subsystems: &'a BTreeMap<&'a str, Vec<&'a str>>,
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Judged {
    says: Vec<String>,
    findings: Vec<Finding>,
}

impl Judged {
    /// Units of a later step are refused while the lane is not there, whatever else comes with them and whatever line says what it is: a text is written to its end before
    /// the next, and a subsystem is measured before the next. What a program has read along in another text is no work on that one, and is only said.
    fn later(&mut self, judge: &Judge<'_>, at: &At, commits: &[&Commit]) {
        // Whoever has written this step to its end in the same hand-off is at the next one, or measures it with those before it.
        let Judge { name, lane, now, .. } = *judge;
        let of = |at: At| at.measures.last().copied().unwrap_or(at.step).max(at.step);
        let is_now = lane.at(name, &now.units, &now.measured).map_or(lane.steps.len(), of);
        let end = at.step.max(is_now);
        let Later { written, along } = judge.of_later_steps(end, commits);
        let show = |units: &BTreeMap<String, usize>| {
            let each = units.iter().map(|(text, units)| format!("{} of {text}", grouped(*units)));
            each.collect::<Vec<_>>().join(", ")
        };
        if let Some(commit) = commits.last().filter(|_| !written.is_empty()) {
            let step = lane.steps.get(end).map(Step::to_string).unwrap_or_default();
            let left = lane.steps.get(end).map(|step| step.units(&now.units)).unwrap_or_default();
            let left = left.iter().filter(|unit| matches!(unit.state, State::ToWrite(_))).count();
            let why = match left {
                0 => format!(
                    "{step} has to be measured first, with all that is written of its subsystem, and the next one comes after that (spec 006 FR16). It lacks:\n{}",
                    at.measures
                        .iter()
                        .map(|own| Lacks::of(name, &lane.steps[*own], &now.units, &now.measured).show())
                        .collect::<String>()
                ),
                left => format!(
                    "{step} is not written to its end, and the next text comes after that (spec 006 FR14). {} units of it are to be written",
                    grouped(left)
                ),
            };
            self.findings
                .push(found(commit, format!("comes with units of a later step: {}. {why}", show(&written))));
        }
        if !along.is_empty() {
            let name = judge.name;
            self.says.push(format!(
                "{name}: a reader that is changed here has read along, in later steps: {}",
                show(&along)
            ));
        }
    }
}

/// How many units of the lane's later steps were to be written and are not any more, by their texts.
#[derive(Debug, Default, PartialEq, Eq)]
struct Later {
    written: BTreeMap<String, usize>,
    /// Of texts of which the hand-off changes no file, by a hand-off that changes the code of a program.
    along: BTreeMap<String, usize>,
}

/// The newest earlier commit of the same lane that unlocked the same, by the text and the words, with how far each unit and what measures them was there; none when
/// there is no such commit.
type Earlier<'a> = dyn Fn(&str, &str) -> Result<Option<Unlocked>> + 'a;

/// An earlier commit that brought what something waits for.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Unlocked {
    commit: String,
    then: Listing,
}

/// Whether fewer mutations of a text's Lean are open than before, or of the entry that is called so: somebody has signed that nobody can tell them from the original (spec 004 FR13).
fn has_read_mutations(name: &str, before: &Listing, now: &Listing) -> bool {
    let of = |all: &Listing| {
        let own = all.measured.iter().flat_map(|(text, by)| by.values().map(move |own| (text, own)));
        let own = own.filter(|(text, own)| *text == name || own.entry == name);
        own.filter_map(|(_, own)| own.mutations.as_ref()).map(Lack::progress).min()
    };
    let mut counted = now.measured.iter().flat_map(|(text, by)| by.values().map(move |own| (text, own)));
    let is_counted = counted.any(|(text, own)| *text == name || own.entry == name);
    is_counted && of(before).is_some_and(|old| of(now).is_none_or(|new| new > old))
}

/// Whether a commit does nothing but say which sections of texts do not count.
fn is_only_of_scope(commit: &Commit) -> bool {
    let is_one = |path: &String| layout::part(path).1.strip_prefix("spec-data/") == Some(units::scope::FILE);
    !commit.changed.is_empty() && commit.changed.iter().all(is_one)
}

/// Whether a commit can stand before the units that it is for, and writes none: it says which sections do not count, how something is to be done, or what a text asks for by example. Examples come before the Lean that they are about, and how
/// they went the first time does, too (FR17, DEC-27), so that whoever brings them can't say yet what they repair. And a theorem that a requirement of the specs asks for by its name is asked for before the next unit rests on it (FR14).
fn is_by_itself(commit: &Commit) -> bool {
    let is_of_examples = || {
        commit.changed.iter().all(|path| match commit.written < TEXT_FROM {
            true => examples::is_of_examples(path),
            false => examples::is_of_a_text(path),
        })
    };
    is_only_of_scope(commit)
        || is_a_decision(commit)
        || !commit.proved.is_empty()
        || !commit.changed.is_empty() && is_of_examples()
}

/// Whether a commit brings nothing but rows of `tests/programs/`, cases of `tests/profiles/` with their rows, or calls of a library that Node has, and one behind it in the same hand-off the Lean that they are about: they come first (FR17, DEC-27), and that other one says what it is for. By
/// themselves they are what a comparison has found, which waits until a text is written like every other one.
fn comes_before_its_lean(commit: &Commit, all: &[&Commit]) -> bool {
    let is_example = |path: &String| {
        examples::is_case(path) || examples::is_of_examples(path) || layout::inside(path, SENTENCES).is_some()
    };
    let is_one = |path: &String| is_example(path) || path == examples::DISAGREEMENTS;
    let mut behind = all.iter().skip_while(|one| one.hash != commit.hash).skip(1);
    commit.changed.iter().any(is_example)
        && commit.changed.iter().all(is_one)
        && behind.any(|one| one.changed.iter().any(|path| commits::is_lean_by_hand(path)))
}

/// Examples of sentences that a lane has in a form of its own, for a program that draws.
const SENTENCES: &str = "tests/sentences/";

/// What is wrong with a commit that only tests, whatever else comes with it.
const ONLY_TESTS: &str = "only tests: it brings nothing but a suite, cases, rows, links or records";

/// Whether a commit brings nothing but what shows whether something is right: what is below `tests/` and in crates that run suites and comparisons, the rows of what somebody does otherwise, and the links of a module to the files that it follows. What is said about that in specs and pages goes
/// with it.
pub fn only_tests(changed: &[String]) -> bool {
    let is_one = |path: &String| {
        let inside = layout::part(path).1;
        let of_a_crate = inside.strip_prefix("crates/").and_then(|inside| inside.split('/').next());
        inside.starts_with("tests/")
            || of_a_crate.is_some_and(|name| name.ends_with("-tests") || name.ends_with("-check"))
            || [examples::DISAGREEMENTS, measures::FILE, ports::FILE].contains(&path.as_str())
    };
    let is_about_it = |path: &String| {
        let inside = layout::part(path).1;
        inside.starts_with("specs/")
            || inside.starts_with("docs/")
            || inside.ends_with(".md")
            || ["Cargo.lock", "Cargo.toml", "external.toml", "versions.toml"].contains(&inside)
    };
    changed.iter().any(is_one) && changed.iter().all(|path| is_one(path) || is_about_it(path))
}

/// The page of what the texts leave open.
const OPEN_POINTS: &str = "docs/open-points.md";

/// Whether a commit says how something is to be done, before somebody does it (spec 002 FR14): it changes nothing but specs, and what a text leaves open of what it decides, and names the decision in `Requirements:`, as `spec 021 DEC-16`. (On Jan 2 2027 such a commit failed a landing
/// with four others, for it writes no unit, and it is not to.)
fn is_a_decision(commit: &Commit) -> bool {
    let is_a_spec = |path: &String| layout::part(path).1.starts_with("specs/");
    let is_open = |path: &String| path == OPEN_POINTS;
    let named = commits::labelled(&commit.message, "Requirements:");
    let names_one = named
        .iter()
        .any(|line| citations::citations(line).iter().any(|own| matches!(own.item, Some(Item::Decision(_)))));
    names_one
        && commit.changed.iter().any(is_a_spec)
        && commit.changed.iter().all(|path| is_a_spec(path) || is_open(path))
}

/// What some steps lack to be measured, before a hand-off and after it, and what else the lane measures: suites of texts that others write, and the mutations of what it has written besides.
struct Measuring<'a> {
    name: &'a str,
    lane: &'a Lane,
    steps: Vec<&'a Step>,
    old: Vec<Lacks>,
    new: Vec<Lacks>,
}

impl<'a> Measuring<'a> {
    fn of(
        name: &'a str,
        lane: &'a Lane,
        steps: Vec<&'a Step>,
        before: &Listing,
        now: &Listing,
    ) -> Measuring<'a> {
        // Of the texts of other steps only those are counted now that this hand-off says something of: nothing is known of the others, and nothing of them has come further.
        let counted: BTreeSet<&str> =
            now.measured.values().flat_map(BTreeMap::values).map(|own| own.entry.as_str()).collect();
        let of = |all: &Listing| -> Vec<Lacks> {
            let own = steps.iter().map(|step| Lacks::of(name, step, &all.units, &all.measured));
            let others = [
                Lacks::for_others(name, lane, &all.measured, &counted),
                Lacks::of_mutations(name, lane, &steps, all, &counted),
            ];
            own.chain(others).collect()
        };
        let (old, new) = (of(before), of(now));
        Measuring { name, lane, steps, old, new }
    }

    fn by_name(lacks: &[Lacks]) -> BTreeMap<(&str, &str), Vec<Progress>> {
        lacks.iter().flat_map(Lacks::by_name).collect()
    }

    /// What has come further. A text whose units are open again is not measured now, and nothing of it has come further by that.
    fn further(&self, is_it: &dyn Fn(&str) -> bool) -> Vec<String> {
        let mut old = Self::by_name(&self.old);
        old.retain(|(entry, name), _| is_it(name) && !self.new.iter().any(|own| own.is_begun(entry, name)));
        further(&old, &Self::by_name(&self.new))
    }

    /// Of the texts themselves: a mark that somebody has held against its sentence is written by that (DEC-26), and so is what something uses now (FR17).
    fn written(&self) -> Vec<String> {
        self.further(&lanes::is_of_the_text)
    }

    /// Of what shows whether they are right: suites, comparisons and mutations.
    fn measured(&self) -> Vec<String> {
        self.further(&|name| !lanes::is_of_the_text(name))
    }

    /// How many units of them only have a mark, or do nothing.
    fn to_finish(&self) -> usize {
        self.old.iter().map(Lacks::of_the_text).sum()
    }

    /// How many of these are held or used now.
    fn finished(&self) -> usize {
        self.to_finish().saturating_sub(self.new.iter().map(Lacks::of_the_text).sum())
    }

    fn lacked(&self, entry: &str, what: &str) -> bool {
        !lanes::is_of_the_text(what) && Self::by_name(&self.old).contains_key(&(entry, what))
    }

    /// What is wrong with a commit that says that it builds what a suite or a comparison needs, `Unlocks: <entry>: <suite>`: nothing lacks that, or an earlier commit
    /// said the same and it has come no further since.
    fn is_not_so(&self, entry: &str, what: &str, earlier: &Earlier<'_>) -> Result<Option<String>> {
        let old = Self::by_name(&self.old);
        let Some(was) = old.get(&(entry, what)) else {
            return Ok(Some(format!("says that it unlocks {what} of {entry}, which does not lack that")));
        };
        Ok(earlier(entry, what)?.and_then(|Unlocked { commit, then }| {
            let then = Measuring::of(self.name, self.lane, self.steps.clone(), &then, &then);
            let is_same = Self::by_name(&then.old).get(&(entry, what)) == Some(was);
            is_same.then(|| {
                format!("unlocks {what} of {entry} again: {commit} did, and it has come no further since")
            })
        }))
    }
}

impl std::fmt::Display for Measuring<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.steps.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "))
    }
}

impl Judge<'_> {
    fn judge(&self, commits: &[&Commit], earlier: &Earlier<'_>) -> Result<Judged> {
        let Judge { name, lane, before, now, .. } = *self;
        let mut judged = Judged::default();
        let ways: Vec<Vec<Way>> = commits
            .iter()
            .map(|commit| {
                let (ways, wrong) = Way::of(&commit.message);
                judged
                    .findings
                    .extend(wrong.into_iter().map(|what| found(commit, format!("{what} (spec 006 FR14)"))));
                ways
            })
            .collect();
        let is_gone = |step: &Step| {
            let gone = before.gone.union(&now.gone);
            let is_it = |text: &&String| {
                let own = self.subsystems.get(text.as_str()).into_iter().flatten();
                own.into_iter().any(|subsystem| step.is_for(text, subsystem))
            };
            gone.filter(is_it).cloned().collect::<Vec<_>>()
        };
        let at = lane.at(name, &before.units, &before.measured);
        let mut gone = lane.steps.iter().enumerate().map(|(i, step)| (i, step, is_gone(step)));
        let gone = gone.find(|(.., gone)| !gone.is_empty());
        if let Some((_, step, gone)) = gone.filter(|(i, ..)| at.as_ref().is_none_or(|at| *i <= at.step)) {
            let gone = gone.join(", ");
            judged
                .says
                .push(format!("without a judgment on {name}, which writes {step}: {gone} is not here"));
            return Ok(judged);
        }
        let Some(at) = at else {
            judged.says.push(format!("{name} had written and measured every text of its order"));
            return Ok(judged);
        };
        judged.later(self, &at, commits);
        let step = &lane.steps[at.step];
        let steps = at.measures.iter().map(|own| &lane.steps[*own]).collect();
        let measuring = Measuring::of(name, lane, steps, before, now);
        if !at.writes {
            let measured = self.measures(&measuring, commits, &ways, earlier)?;
            judged.says.extend(measured.says);
            judged.findings.extend(measured.findings);
            return Ok(judged);
        }
        let (old, new) = (step.units(&before.units), step.units(&now.units));
        let moved = Moved::of(&by_name(old.iter().copied()), &by_name(new.iter().copied()));
        judged.says.push(format!("{name}: {step}: {}", show(&moved)));
        let left = grouped(old.iter().filter(|unit| matches!(unit.state, State::ToWrite(_))).count());
        // What the lane looks for with a program waits until no sentence of its subsystem does (FR14): so it is with the mistakes that it has found in that way.
        let names = self.lanes.names();
        // What was written before that was so is not thrown away.
        let is_from_before = |commit: &Commit| commit.written < TEXT_FROM;
        let is_compared = |commit: &Commit| {
            !is_from_before(commit) && finders(commit, &names).iter().any(|(_, by)| *by == Some(true))
        };
        let (written, measured) = (measuring.written(), measuring.measured());
        for (how, further) in [("written", &written), ("measured", &measured)] {
            if !further.is_empty() {
                judged.says.push(format!("{name}: {how} further: {}", further.join(", ")));
            }
        }
        // A line is for its own commit: one repair would carry fifty commits of something else.
        let mut unlocked = BTreeSet::new();
        let mut late = Vec::new();
        let mut without: Vec<&Commit> = Vec::new();
        for (commit, ways) in commits.iter().zip(&ways).rev() {
            if ways.contains(&Way::Repair) && is_compared(commit) {
                late.push(found(
                    commit,
                    format!(
                        "repairs what {name} has found itself by {A_COMPARISON} with a program, while {left} units of {step} are to be written: until none is, it looks for no mistake in that way. \
                         What is known to be wrong is open again, {}, and is written from its sentence when its turn comes (spec 006 FR14)",
                        Undone::FORM
                    ),
                ));
            }
            for way in ways {
                let wrong = match way {
                    Way::Unlocks(entry, what) if measuring.lacked(entry, what) && is_from_before(commit) => {
                        measuring.is_not_so(entry, what, earlier)?
                    }
                    Way::Unlocks(entry, what) if measuring.lacked(entry, what) => Some(format!(
                        "builds what {what} of {entry} needs, while {left} units of {step} are to be written: what measures a text comes when none is left in its subsystem"
                    )),
                    way => {
                        let earlier = (carries(&moved) == 0).then_some(earlier);
                        self.is_not_so(way, &old, earlier, &mut unlocked)?
                    }
                };
                late.extend(wrong.map(|what| found(commit, format!("{what} (spec 006 FR14)"))));
            }
            // What only says which sections do not count writes no unit, and is no less needed: how much is left is not known without it. A second agent reads it.
            // A theorem that a requirement of the specs asks for by its name is asked for before the next unit rests on it (FR14).
            if !ways.is_empty() || is_by_itself(commit) || comes_before_its_lean(commit, commits) {
                continue;
            }
            if !is_from_before(commit) && only_tests(&commit.changed) {
                late.push(found(
                    commit,
                    format!(
                        "{}, while {left} units of {step} are to be written (spec 006 FR14, DEC-28)",
                        ONLY_TESTS
                    ),
                ));
            } else if measured.is_empty() || !is_from_before(commit) {
                without.push(commit);
            }
        }
        // One unit does not carry a hundred commits of something else, and neither does one that was held against its sentence, or that something uses now.
        let carries = carries(&moved).saturating_add(measuring.finished());
        if without.len() > carries {
            let count = match carries {
                0 => "writes no unit".to_string(),
                carries => format!(
                    "is one of {} that say nothing else, and together they write {} units",
                    without.len(),
                    grouped(carries)
                ),
            };
            for commit in without {
                late.push(found(
                    commit,
                    format!(
                        "{count}: {name} writes {step}, of which {left} are to be written. `cargo xtask next {name}` shows them. Suites, rows, records, comparisons \
                         and speed come when none is left in the subsystem. What else can land has a line that says so: `Unlocks: <text>: <what its units wait for>`, \
                         `Repair: <what was asked> gave <what came>; <text>, <section> says <what>`, `Second-reading: <text>`, or {} for what is taken out (spec 006 FR14)",
                        Undone::FORM
                    ),
                ));
            }
        }
        judged.findings.extend(late.into_iter().rev());
        Ok(judged)
    }

    /// The same for a subsystem whose texts are all written and that something has to measure yet (FR16): what is handed over brings some of that further, or repairs
    /// what a suite has found, or reads for others, or builds what a suite needs, `Unlocks: <entry>: <suite>`, once until that has come further. Units of the next
    /// subsystem are refused, whatever else is brought.
    fn measures(
        &self,
        measuring: &Measuring<'_>,
        commits: &[&Commit],
        ways: &[Vec<Way>],
        earlier: &Earlier<'_>,
    ) -> Result<Judged> {
        let Judge { name, before, .. } = *self;
        let (written, measured) = (measuring.written(), measuring.measured());
        let mut judged = Judged::default();
        let all: Vec<String> = written.iter().chain(&measured).cloned().collect();
        let how = match &all[..] {
            [] => "nothing that measures it has come further".to_string(),
            _ => format!("measured further: {}", all.join(", ")),
        };
        let left: usize = Measuring::by_name(&measuring.new).values().map(Vec::len).sum();
        judged.says.push(format!("{name}: {measuring} is written, and {how}; {left} things are left"));
        let units: Vec<&Listed> = measuring.steps.iter().flat_map(|step| step.units(&before.units)).collect();
        // A mark that nobody has held against its sentence is no writing yet, and neither is what nothing uses: these come before all that measures, too.
        let (to_finish, finished) = (measuring.to_finish(), measuring.finished());
        let mut others: Vec<&Commit> = Vec::new();
        let is_first = |commit: &Commit| to_finish > 0 && commit.written >= TEXT_FROM;
        let waits = || {
            format!(
                "while {} units of {measuring} only have a mark that nobody has held against its sentence, or do nothing: these come first (`cargo xtask next {name} --marks`, `cargo xtask callers`)",
                grouped(to_finish)
            )
        };
        let names = self.lanes.names();
        for (commit, ways) in commits.iter().zip(ways) {
            let mut is_said = false;
            let is_compared = || finders(commit, &names).iter().any(|(_, by)| *by == Some(true));
            for way in ways {
                let wrong = match way {
                    Way::Repair if is_first(commit) && is_compared() => Some(format!(
                        "repairs what {name} has found itself by {A_COMPARISON} with a program, {}",
                        waits()
                    )),
                    Way::Repair => None,
                    Way::Unlocks(entry, what) if is_first(commit) => {
                        Some(format!("builds what {what} of {entry} needs, {}", waits()))
                    }
                    Way::SecondReading(_) | Way::Recounted(_) | Way::Undone(_) => {
                        self.is_not_so(way, &units, None, &mut BTreeSet::new())?
                    }
                    Way::Unlocks(entry, what) => measuring.is_not_so(entry, what, earlier)?,
                };
                is_said |= wrong.is_none();
                judged.findings.extend(wrong.map(|what| found(commit, format!("{what} (spec 006 FR16)"))));
            }
            // What brings a suite further is often several commits: its runner, its expectations, what it found.
            // And a theorem that a requirement asks for by its name measures nothing and is no less part of it (FR14).
            let is_apart = || is_by_itself(commit) || comes_before_its_lean(commit, commits);
            if !ways.is_empty() || is_said || is_apart() {
                continue;
            }
            if is_first(commit) {
                match only_tests(&commit.changed) {
                    true => judged
                        .findings
                        .push(found(commit, format!("{ONLY_TESTS}, {} (spec 006 FR14, DEC-28)", waits()))),
                    false => others.push(commit),
                }
            } else if written.is_empty() && measured.is_empty() {
                judged.findings.push(found(
                    commit,
                    format!(
                        "brings nothing further that measures {measuring}. Every unit of the subsystem is written, and it is through when these are done, before the next one:\n{}  \
                         `cargo xtask next {name}` shows them. What else can land has a line that says so: `Unlocks: <entry>: <suite>` for what a suite needs, \
                         `Repair: <what was asked> gave <what came>; <text>, <section> says <what>`, or `Second-reading: <text>` (spec 006 FR16)",
                        measuring.old.iter().map(Lacks::show).collect::<String>()
                    ),
                ));
            }
        }
        // Each unit that is held or used now carries one.
        if others.len() > finished {
            let count = match finished {
                0 => "holds no mark and finds no use".to_string(),
                _ => format!(
                    "is one of {} that say nothing else, and together they hold or use {}",
                    others.len(),
                    grouped(finished)
                ),
            };
            judged.findings.extend(
                others
                    .into_iter()
                    .map(|commit| found(commit, format!("{count}, {} (spec 006 FR14, DEC-28)", waits()))),
            );
        }
        Ok(judged)
    }

    /// How many units of the steps behind one this hand-off has written. What another lane's order has too can be that one's, and what a reader takes by itself with
    /// the first entry of a text is nobody's.
    fn of_later_steps(&self, at: usize, commits: &[&Commit]) -> Later {
        let Judge { lane, lanes, before, now, .. } = *self;
        let has =
            |steps: &[Step], unit: &Listed| steps.iter().any(|own| own.is_for(&unit.text, &unit.subsystem));
        let (own, behind) = lane.steps.split_at((at + 1).min(lane.steps.len()));
        let others: Vec<&Lane> =
            lanes.writing().map(|(_, other)| other).filter(|other| !std::ptr::eq(*other, lane)).collect();
        // It is the same for all units of one text and subsystem.
        let is_later = |units: &&[Listed]| {
            let one = &units[0];
            has(behind, one) && !has(own, one) && !others.iter().any(|other| has(&other.steps, one))
        };
        // What was marked and only waited for somebody to hold its Lean against the text was written before.
        let is_open = |state: &State| {
            !state.is_marked()
                && matches!(state, State::ToWrite(waits) if !(waits.len() == 1 && waits.contains(written::FIRST_ENTRY)))
        };
        let of_before = before.units.iter().filter(|unit| is_open(&unit.state));
        let open: BTreeSet<(&str, &str)> =
            of_before.map(|unit| (unit.text.as_str(), unit.unit.as_str())).collect();
        let changes = |is_it: &dyn Fn(&str) -> bool| {
            commits.iter().any(|commit| commit.changed.iter().any(|path| is_it(path)))
        };
        let has_new_code = changes(&|path| path.contains("crates/"));
        let mut later = Later::default();
        for unit in lanes::of_one_name(&now.units).filter(is_later).flatten() {
            // That a section does not count is said of every text at once, and writes nothing.
            let is_written = match &unit.state {
                State::Done | State::ReadOnce | State::NothingYet => true,
                State::LeftOut(why) => !coverage::is_apart(why),
                State::ToWrite(_) | State::Undecided(_) | State::Unused { .. } => false,
            };
            if is_written && open.contains(&(unit.text.as_str(), unit.unit.as_str())) {
                let own = format!("spec-data/{}/", unit.text);
                let is_along = has_new_code && !changes(&|path| path.contains(&own));
                let of = if is_along { &mut later.along } else { &mut later.written };
                *of.entry(unit.text.clone()).or_default() += 1;
            }
        }
        later
    }

    /// What a commit says and what the counts do not have. An earlier unlocking of the same is only looked for where the line has to carry the hand-off.
    fn is_not_so(
        &self,
        way: &Way,
        step: &[&Listed],
        earlier: Option<&Earlier<'_>>,
        unlocked: &mut BTreeSet<(String, String)>,
    ) -> Result<Option<String>> {
        Ok(match way {
            Way::Repair => None,
            Way::Undone(undone) => {
                let opened = Opened::between(&self.before.units, &self.now.units);
                let written = opened.written(undone);
                if undone.is_of_none() {
                    return Ok((written > 0).then(|| {
                        format!(
                            "says that no unit of {} goes with its Lean, and {} were written, by a mark or by a comment that cites them",
                            undone.text,
                            grouped(written)
                        )
                    }));
                }
                opened.of(undone).next().is_none().then(|| {
                    format!(
                        "says that units of {} are not written any more, and all of these that were written still are",
                        undone.text
                    )
                })
            }
            Way::Recounted(text) => {
                // `*` is every text that is counted in another way, and `coverage --check` holds the line to them.
                let is_there = step.iter().any(|unit| unit.text == *text || text == coverage::EVERY);
                (!is_there).then(|| {
                    format!(
                        "counts {text} in another way, which is not of the step that {} writes",
                        self.name
                    )
                })
            }
            Way::Unlocks(text, what) => {
                let waits =
                    |unit: &&&Listed| matches!(&unit.state, State::ToWrite(waits) if waits.contains(what));
                let own: Vec<&&Listed> =
                    step.iter().filter(|unit| unit.text == *text).filter(waits).collect();
                if own.is_empty() {
                    return Ok(Some(format!(
                        "says that it unlocks `{what}` of {text}, and nothing of the step that {} writes waits for that there",
                        self.name
                    )));
                }
                let Some(earlier) = earlier else { return Ok(None) };
                if !unlocked.insert((text.clone(), what.clone())) {
                    return Ok(Some(format!(
                        "unlocks `{what}` of {text}, as another commit of this hand-off does: one line is enough"
                    )));
                }
                let Some(Unlocked { commit, then }) = earlier(text, what)? else { return Ok(None) };
                let waited = |unit: &&Listed| {
                    unit.text == *text && matches!(&unit.state, State::ToWrite(waits) if waits.contains(what))
                };
                let units: BTreeSet<&str> =
                    then.units.iter().filter(waited).map(|unit| unit.unit.as_str()).collect();
                let is_written = |unit: &&Listed| {
                    unit.text == *text
                        && units.contains(unit.unit.as_str())
                        && !matches!(unit.state, State::ToWrite(_))
                };
                (!step.iter().any(is_written)).then(|| {
                    format!(
                        "unlocks `{what}` of {text} again: {commit} did, and none of the {} units that waited for it has been written since",
                        grouped(units.len())
                    )
                })
            }
            Way::SecondReading(text) => {
                let of = |all: &Listing| -> BTreeSet<String> {
                    let own = all.units.iter().filter(|unit| unit.text == *text && unit.state.is_unread());
                    own.map(|unit| unit.unit.clone()).collect()
                };
                let (old, new) = (of(self.before), of(self.now));
                // Units that this hand-off has written, too, and those of a section that did not count: nobody else could read them before it, and what is done now has been read.
                let own = self.before.units.iter().filter(|unit| unit.text == *text);
                let is_open = |state: &State| match state {
                    State::ToWrite(_) => true,
                    State::LeftOut(why) => coverage::is_apart(why),
                    _ => false,
                };
                let open: BTreeSet<&str> =
                    own.filter(|unit| is_open(&unit.state)).map(|unit| unit.unit.as_str()).collect();
                // A section can have come to count by itself, and what it has is still left out: that is no reading.
                let is_read = |state: &State| match state {
                    State::Done => true,
                    State::LeftOut(why) => !coverage::is_apart(why),
                    _ => false,
                };
                let mut done =
                    self.now.units.iter().filter(|unit| unit.text == *text && is_read(&unit.state));
                // The whole text can have come with the hand-off.
                let is_new = !self.before.units.iter().any(|unit| unit.text == *text);
                let has_read = old.difference(&new).next().is_some()
                    || done.any(|unit| is_new || open.contains(unit.unit.as_str()))
                    || has_read_mutations(text, self.before, self.now);
                (!has_read).then(|| {
                    format!(
                        "says that it reads units of {text} a second time, and all {} that wait for that still do",
                        grouped(old.len())
                    )
                })
            }
        })
    }
}

/// What has come further of what a step lacks, by the entry and what it is about: what is done, and what has come to more than it was. Of a suite and a comparison with one name either can have: then
/// fewer are left, or one of them is further in their order.
fn further(
    old: &BTreeMap<(&str, &str), Vec<Progress>>,
    new: &BTreeMap<(&str, &str), Vec<Progress>>,
) -> Vec<String> {
    let name = |(entry, name): &(&str, &str)| {
        if name.is_empty() { entry.to_string() } else { format!("{name} for {entry}") }
    };
    let is_further = |(of, was): &(&(&str, &str), &Vec<Progress>)| {
        let now = new.get(*of).map_or(&[][..], Vec::as_slice);
        now.len() < was.len() || was.iter().zip(now).any(|(was, now)| now > was)
    };
    old.iter().filter(is_further).map(|(of, _)| name(of)).collect()
}

fn found(commit: &Commit, what: String) -> Finding {
    Finding::new(&format!("commit {}", commit.hash), 0, what)
}

/// The newest commit before a base in which this lane unlocked the same. It is counted by its own program.
fn unlocked_before(repo: &Repo, base: &str, lane: &str, text: &str, what: &str) -> Result<Option<Unlocked>> {
    let log = ["log", "--fixed-strings", "--grep=Unlocks:", "--format=%h%x00%B%x01", base];
    let log = repo::output(repo.command("git").args(log))?;
    let is_it = |message: &str| {
        commits::labelled(message, "Lane:").iter().any(|own| own == lane)
            && Way::of(message).0.contains(&Way::Unlocks(text.into(), what.into()))
    };
    let entries = log.split('\u{1}').filter_map(|entry| entry.trim_start().split_once('\0'));
    let Some((commit, _)) = entries.into_iter().find(|(_, message)| is_it(message)) else { return Ok(None) };
    let then = coverage::listed_at(repo, commit)?;
    Ok(then.map(|then| Unlocked { commit: commit.to_string(), then }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::measures::Gate;
    use crate::measures::tests as measures;
    use crate::repo::Scratch;

    fn commit(hash: &str, message: &str, changed: &[&str]) -> Commit {
        Commit {
            is_from_outside: false,
            hash: hash.into(),
            message: message.into(),
            parents: 1,
            changed: changed.iter().map(ToString::to_string).collect(),
            added: Vec::new(),
            expected: 0,
            time: 0,
            written: 0,
            author: String::new(),
            committer: String::new(),
            proved: Vec::new(),
            lean: (0, 0),
            examples: vec![],
        }
    }

    /// `av1:1 a table, a formula`, `av1:2 done`, `av1:3 read once`, `av1:4 left out`.
    fn listing(units: &[&str]) -> Listing {
        let unit = |line: &&str| {
            let (place, state) = line.split_once(' ').unwrap();
            let (text, unit) = place.split_once(':').unwrap();
            let state = match state {
                "done" => State::Done,
                "read once" => State::ReadOnce,
                "left out" => State::LeftOut("spec 068 DEC-3".into()),
                "asks for nothing" => State::LeftOut("it explains, and asks for nothing".into()),
                waits => State::ToWrite(waits.split(", ").map(str::to_string).collect()),
            };
            Listed { text: text.into(), unit: unit.into(), subsystem: "Codecs".into(), state }
        };
        Listing { units: units.iter().map(unit).collect(), ..Listing::default() }
    }

    /// The same where every text but AV1 is of another subsystem.
    fn apart(units: &[&str]) -> Listing {
        let mut all = listing(units);
        let others = all.units.iter_mut().filter(|unit| unit.text != "av1");
        others.for_each(|unit| unit.subsystem = "Media and audio".into());
        all
    }

    const ORDER: &str = "[media]\nsteps = [\"av1\", [\"vp8\", \"opus\"]]\n[gpu]\nsteps = [\"wgsl\"]\n[tooling]\nfree = \"tools\"";
    const BEFORE: [&str; 6] = [
        "av1:1 a table, a formula",
        "av1:2 done",
        "av1:3 a formula",
        "av1:4 somebody to look at it",
        "av1:5 a second reader, a table",
        "vp8:1 a table",
    ];

    /// What is wrong with a hand-off of `media`, and what is said of it, with these units before it and after it.
    fn judged(
        before: &Listing,
        now: &Listing,
        messages: &[&str],
        earlier: Option<Unlocked>,
    ) -> (Vec<String>, Vec<String>) {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from(["av1", "vp8", "opus"].map(|text| (text, vec!["Codecs"])));
        let commits: Vec<Commit> =
            messages.iter().enumerate().map(|(i, message)| commit(&i.to_string(), message, &[])).collect();
        let judge = Judge {
            name: "media",
            lane: lanes.lane("media").unwrap(),
            lanes: &lanes,
            before,
            now,
            subsystems: &subsystems,
        };
        let judged = judge.judge(&commits.iter().collect::<Vec<_>>(), &|_, _| Ok(earlier.clone())).unwrap();
        (
            judged.findings.into_iter().map(|own| format!("{}: {}", own.path, own.message)).collect(),
            judged.says,
        )
    }

    fn refused(now: &[&str], messages: &[&str]) -> Vec<String> {
        judged(&listing(&BEFORE), &listing(now), messages, None).0
    }

    /// `BEFORE` with this in the place of a unit.
    fn with(line: &str) -> Vec<&str> {
        let place = line.split_once(' ').unwrap().0;
        BEFORE.iter().map(|own| if own.starts_with(&format!("{place} ")) { line } else { *own }).collect()
    }

    /// spec 006 FR14, DEC-26: a repair says who found it, in a form that a program reads: another lane, the coordinator, a suite of others, a report, or the lane itself, and then by what. One that the lane found with a program while units are left is repaired all the same, and said.
    #[test]
    fn repairs_say_who_found_them() {
        let names: BTreeSet<String> = ["media", "crypto"].map(String::from).into();
        let repair = |more: &str, written: u64| {
            let message =
                format!("Read it so\n\nLane: media\nRepair: a stream gave 3; av1, 7.2 says 4\n{more}");
            let own = Commit { written, ..commit("1", &message, &[]) };
            without_a_finder(&[own], &names).into_iter().map(|one| one.message).collect::<Vec<_>>()
        };
        for right in [
            "crypto, reading the text a second time",
            "coordinator, in the landing check",
            "a suite, libaom's own",
            "a report, of somebody who plays films",
            "this lane, by its text: a table says it in 7.2",
            "this lane, by a theorem: that what was written is read back",
            "this lane, by a theorem about frames: it was refused",
            "this lane, by an example: av1:7.2/3",
            "this lane, by a comparison with dav1d: 40 streams",
        ] {
            assert_eq!(repair(&format!("Found-by: {right}\n"), FOUND_FROM), [""; 0], "{right}");
        }
        for wrong in [
            "another lane",
            "media, reading it again",
            "the lane itself, by its text: 7.2",
            "this lane, by its text",
            "this lane, by looking: it was wrong",
            "nobody, in no way",
            "crypto, <how>",
        ] {
            let found = repair(&format!("Found-by: {wrong}\n"), FOUND_FROM);
            assert!(
                found.len() == 1 && found[0].contains(&format!("`Found-by: {wrong}` is not")),
                "{wrong}: {found:?}"
            );
        }
        assert!(repair("", FOUND_FROM)[0].contains("doesn't say who found it"));
        assert_eq!(repair("", FOUND_FROM - 1), [""; 0], "its author could not know");
        let other = Commit { written: FOUND_FROM, ..commit("1", "Write it\n\nLane: media", &[]) };
        assert!(without_a_finder(&[other], &names).is_empty(), "it repairs nothing");
        // While units are left, what the lane has found with a program waits (DEC-28).
        let found = |by: &str, written: u64| {
            let message = format!("Read it so\n\nRepair: a stream gave 3; av1, 7.2 says 4\nFound-by: {by}");
            let all = listing(&BEFORE);
            judged_all(&all, &all, &[Commit { written, ..commit("1", &message, &["lean/A.lean"]) }])
        };
        let by_a_program = found("this lane, by a comparison: dav1d", TEXT_FROM);
        assert!(
            by_a_program.len() == 1 && by_a_program[0].contains("looks for no mistake in that way"),
            "{by_a_program:?}"
        );
        for by in ["this lane, by its text: 7.2", "a suite, libaom's own", "net, with a stream of theirs"] {
            assert_eq!(found(by, TEXT_FROM), [""; 0], "{by}");
        }
        assert_eq!(found("this lane, by a comparison: dav1d", TEXT_FROM - 1), [""; 0]);
    }

    /// The same of commits with what they change and when somebody wrote them.
    fn judged_all(before: &Listing, now: &Listing, commits: &[Commit]) -> Vec<String> {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from(["av1", "vp8", "opus"].map(|text| (text, vec!["Codecs"])));
        let lane = lanes.lane("media").unwrap();
        let judge = Judge { name: "media", lane, lanes: &lanes, before, now, subsystems: &subsystems };
        let judged = judge.judge(&commits.iter().collect::<Vec<_>>(), &|_, _| Ok(None)).unwrap();
        judged.findings.into_iter().map(|own| own.message).collect()
    }

    /// spec 006 FR14, DEC-28: while a subsystem has a unit that nobody has written, or a mark that nobody has held against its sentence, a lane hands over nothing that only tests: neither a suite that has come further, nor cases, rows, links and records, nor what builds them, and no unit carries such a
    /// commit. What was written before that was decided lands.
    #[test]
    fn what_only_tests_waits_for_the_writing() {
        let measured = |passing: usize, open: usize| measures::gate_of(&[], &measures::suite(passing, open));
        let (two, one) = (measured(100, 2), measured(101, 1));
        let with = |units: &[&str], gate: &Gate| {
            let all = listing(units);
            Listing { measured: gate.all(&all.units), ..all }
        };
        let of = |message: &str, changed: &[&str], written: u64| Commit {
            written,
            ..commit("1", message, changed)
        };
        let suite =
            ["subprojects/codecs/tests/expectations/av1/latest.txt", "docs/open-points.md", "Cargo.lock"];
        let lean = ["subprojects/codecs/lean/Codecs/Vp8.lean"];
        let builds = "Build a runner\n\nUnlocks: av1: codecs/av1";
        // VP8 and Opus are to be written. A suite of AV1, which is written, has come further.
        let some = ["av1:1 done", "av1:2 read once", "vp8:1 a table", "opus:1 a table"];
        let next = ["av1:1 done", "av1:2 read once", "vp8:1 done", "opus:1 a table"];
        for (now, commit, what) in [
            (&some, of("Run it", &suite, TEXT_FROM), ["only tests", "2 units of vp8, opus"]),
            (&next, of("Run it", &suite, TEXT_FROM), ["only tests", "2 units of vp8, opus"]),
            (&some, of("Repair a run", &lean, TEXT_FROM), ["writes no unit", "2 are to be written"]),
            (
                &some,
                of(builds, &suite, TEXT_FROM),
                ["builds what codecs/av1 of av1 needs", "2 units of vp8, opus"],
            ),
        ] {
            let found = judged_all(&with(&some, &two), &with(now, &one), std::slice::from_ref(&commit));
            assert!(
                found.len() == 1 && what.iter().all(|what| found[0].contains(what)),
                "{what:?}: {found:?}"
            );
            let before = Commit { written: TEXT_FROM - 1, ..commit };
            assert_eq!(judged_all(&with(&some, &two), &with(now, &one), &[before]), [""; 0]);
        }
        assert_eq!(
            judged_all(&with(&some, &two), &with(&next, &two), &[of("Write VP8", &lean, TEXT_FROM)]),
            [""; 0]
        );
        // All of it is written, and two marks of it are held by nobody: that is what comes first, and each that is held carries one commit.
        let marked = format!("vp8:1 {}", coverage::UNHELD);
        let other = format!("opus:1 {}", coverage::UNHELD);
        let marks = ["av1:1 done", "av1:2 read once", marked.as_str(), other.as_str()];
        let held = ["av1:1 done", "av1:2 read once", "vp8:1 done", other.as_str()];
        let on =
            |now: &[&str], commits: &[Commit]| judged_all(&with(&marks, &two), &with(now, &one), commits);
        assert_eq!(on(&held, &[of("Hold a mark", &lean, TEXT_FROM)]), [""; 0]);
        let carried = on(&held, &[of("Hold a mark", &lean, TEXT_FROM), of("And more", &lean, TEXT_FROM)]);
        assert!(
            carried.len() == 2
                && carried[0].contains("is one of 2 that say nothing else, and together they hold or use 1"),
            "{carried:?}"
        );
        for (commit, what) in [
            (of("Run it", &suite, TEXT_FROM), "only tests"),
            (of("Repair a run", &lean, TEXT_FROM), "holds no mark and finds no use"),
            (of(builds, &suite, TEXT_FROM), "builds what codecs/av1 of av1 needs"),
            (
                of(
                    "R\n\nRepair: a stream gave 3; av1, 7.2 says 4\nFound-by: this lane, by a comparison: dav1d",
                    &lean,
                    TEXT_FROM,
                ),
                "found itself by a comparison",
            ),
        ] {
            let found = on(&marks, std::slice::from_ref(&commit));
            assert!(
                found.len() == 1
                    && found[0].contains(what)
                    && found[0].contains("2 units of av1, vp8, opus only have a mark"),
                "{what}: {found:?}"
            );
            assert_eq!(on(&marks, &[Commit { written: TEXT_FROM - 1, ..commit }]), [""; 0]);
        }
        // Nothing is left of it: now it is measured.
        let all = ["av1:1 done", "av1:2 read once", "vp8:1 done", "opus:1 done"];
        let measures = |commit: Commit| judged_all(&with(&all, &two), &with(&all, &one), &[commit]);
        assert_eq!(measures(of("Run it", &suite, TEXT_FROM)), [""; 0]);
        assert_eq!(measures(of(builds, &suite, TEXT_FROM)), [""; 0]);
    }

    /// spec 006 FR14, DEC-28: what only tests is known by its files, wherever the part of the project is.
    #[test]
    fn what_only_tests_is_known_by_its_files() {
        let is_one = |changed: &[&str]| only_tests(&commit("1", "Do it", changed).changed);
        for all in [
            &["tests/profiles/rfc9112/a.case", "docs/disagreements.md"][..],
            &["docs/disagreements.md"],
            &["xtask/ports.toml", "docs/open-points.md"],
            &["crates/webgpu-tests/src/suite.rs", "Cargo.lock", "specs/026-gpu/spec.md"],
            &["subprojects/fonts/crates/fonts-check/src/rows.rs"],
            &["tests/measured/av1/codecs/dav1d.toml"],
            &["subprojects/rust/tests/programs/macros.txt"],
        ] {
            assert!(is_one(all), "{all:?}");
        }
        for some in [
            &["specs/026-gpu/spec.md", "docs/open-points.md"][..],
            &["lean/Web/A.lean", "tests/profiles/rfc9112/a.case"],
            &["crates/notation/src/web.rs", "tests/forms/a.txt"],
            &["spec-data/html/2026-07/marks.txt", "docs/disagreements.md"],
            &[],
        ] {
            assert!(!is_one(some), "{some:?}");
        }
    }

    /// spec 006 FR14, FR17: what a theorem ties to what runs counts once `callers` knows it of this commit, and where that is known of another one only, somebody hears it. A commit without Lean ties nothing, and one with the same files is the same.
    #[test]
    fn a_hand_off_without_its_callers_says_so() {
        let scratch = Scratch::new("without-callers");
        let repo = &scratch.0;
        let known = scratch.commit(&[("lean/A.lean", Some("def a := 1"))], "One");
        let mut unused = Unused::default();
        unused.commit.clone_from(&known);
        let of =
            |changed: &str| of_another_commit(repo, &unused, &[commit("0", "Prove it", &[changed])]).unwrap();
        assert_eq!(of("lean/A.lean"), None);
        scratch.commit(&[], "The same files");
        assert_eq!(of("lean/A.lean"), None);
        scratch.commit(&[("lean/A.lean", Some("theorem b : 1 = 1 := rfl"))], "Prove it");
        assert!(of("lean/A.lean").unwrap().contains(&known));
        assert_eq!(of("README.md"), None);
    }

    /// spec 006 FR14: a commit that proves a theorem which a requirement asked for by name lands though it writes no unit, and carries no other commit.
    #[test]
    fn a_theorem_that_was_asked_for_lands_by_itself() {
        let lanes = Lanes::read(ORDER).unwrap();
        let (before, subsystems) = (listing(&BEFORE), BTreeMap::from([("av1", vec!["Codecs"])]));
        let of = |commits: &[Commit]| {
            let lane = lanes.lane("media").unwrap();
            let judge = Judge {
                name: "media",
                lane,
                lanes: &lanes,
                before: &before,
                now: &before,
                subsystems: &subsystems,
            };
            let judged = judge.judge(&commits.iter().collect::<Vec<_>>(), &|_, _| Ok(None)).unwrap();
            judged.findings.into_iter().map(|own| own.path).collect::<Vec<_>>()
        };
        let proves = Commit {
            proved: vec!["decodes".into()],
            ..commit("0", "Prove it", &["specs/068-codecs/spec.md"])
        };
        assert_eq!(of(std::slice::from_ref(&proves)), [""; 0]);
        assert_eq!(of(&[commit("0", "Prove more", &["specs/068-codecs/spec.md"])]), ["commit 0"]);
        assert_eq!(of(&[proves, commit("1", "Run more", &[])]), ["commit 1"]);
    }

    /// spec 006 FR14, FR16: so it does where every unit is written and something has yet to measure them; and what else brings nothing there waits, as before.
    #[test]
    fn a_theorem_that_was_asked_for_lands_beside_a_text_that_is_measured() {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from([("av1", vec!["Codecs"])]);
        let all = listing(&["av1:1 done", "vp8:1 done", "opus:1 done"]);
        let gate = measures::gate_of(&[], &measures::suite(100, 2));
        let all = Listing { measured: gate.all(&all.units), ..all };
        let lane = lanes.lane("media").unwrap();
        let judge =
            Judge { name: "media", lane, lanes: &lanes, before: &all, now: &all, subsystems: &subsystems };
        let of = |proved: Vec<String>| {
            let commit = Commit { proved, ..commit("0", "Prove it", &["specs/068-codecs/spec.md"]) };
            judge.judge(&[&commit], &|_, _| Ok(None)).unwrap().findings.len()
        };
        assert_eq!((of(vec!["decodes".into()]), of(Vec::new())), (0, 1));
    }

    /// spec 004 FR25, spec 006 FR14: a commit that only says which sections of texts do not count lands though it writes no unit, and one that does something else beside
    /// that does not.
    #[test]
    fn what_does_not_count_can_be_said_at_any_time() {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from([("av1", vec!["Codecs"])]);
        let of = |units: &[&str], changed: &[&str]| {
            let all = listing(units);
            let gate = measures::gate_of(&[], &measures::suite(100, 2));
            let all = Listing { measured: gate.all(&all.units), ..all };
            let lane = lanes.lane("media").unwrap();
            let judge = Judge {
                name: "media",
                lane,
                lanes: &lanes,
                before: &all,
                now: &all,
                subsystems: &subsystems,
            };
            judge.judge(&[&commit("1", "Say it", changed)], &|_, _| Ok(None)).unwrap().findings.len()
        };
        let scope = "subprojects/codecs/spec-data/scope.txt";
        for units in [&BEFORE[..], &["av1:1 done", "vp8:1 done", "opus:1 done"]] {
            assert_eq!(of(units, &[scope]), 0);
            assert_eq!(of(units, &[scope, "crates/a/src/b.rs"]), 1);
            assert_eq!(of(units, &["subprojects/codecs/spec-data/av1/1/marks.txt"]), 1);
        }
        // Examples, and how they went the first time, come before the Lean (DEC-27).
        let (text, rows) = ("subprojects/codecs/spec-data/av1/1", "subprojects/codecs/tests");
        for of_examples in [
            vec![format!("{text}/examples.txt")],
            vec![format!("{text}/first-runs.txt")],
            vec![format!("{rows}/programs/levels.txt"), format!("{rows}/first-runs/levels.txt")],
        ] {
            let all: Vec<&str> = of_examples.iter().map(String::as_str).collect();
            assert_eq!(of(&BEFORE, &all), 0, "{all:?}");
            assert_eq!(of(&BEFORE, &[&all[..], &["subprojects/codecs/lean/Codecs/Av1.lean"]].concat()), 1);
        }
        // Cases of what somebody does otherwise come before the Lean that they are about, too, and by themselves they are what a comparison has found.
        let judged = |all: &[(&str, &[&str], &str)]| {
            let units = listing(&BEFORE);
            let lane = lanes.lane("media").unwrap();
            let (lanes, before, now) = (&lanes, &units, &units);
            let judge = Judge { name: "media", lane, lanes, before, now, subsystems: &subsystems };
            let all: Vec<Commit> =
                all.iter().map(|(hash, changed, says)| commit(hash, says, changed)).collect();
            judge.judge(&all.iter().collect::<Vec<_>>(), &|_, _| Ok(None)).unwrap().findings.len()
        };
        let cases = ["tests/profiles/rfc6386/a.case", "docs/disagreements.md"];
        let lean = ["subprojects/codecs/lean/Codecs/Vp8.lean"];
        let repair = "Read it so\n\nRepair: a frame gave 1; RFC 6386, 9.3 says 2";
        assert_eq!(judged(&[("1", &cases, "Bring cases"), ("2", &lean, repair)]), 0);
        assert_eq!(judged(&[("1", &cases, "Bring cases")]), 1);
        assert_eq!(judged(&[("1", &lean, repair), ("2", &cases, "Bring cases")]), 1);
        assert_eq!(judged(&[("1", &cases[1..], "Say more"), ("2", &lean, repair)]), 1);
        // And so do calls of a library that Node has, with what a text gives for them (spec 021 FR25).
        let calls = ["crates/node-source/tests/openssl/pem.cc", "crates/node-source/tests/openssl/pem.text"];
        assert_eq!(
            judged(&[("1", &calls, "Write calls"), ("2", &calls[1..], "More"), ("3", &lean, repair)]),
            0
        );
        assert_eq!(judged(&[("1", &calls, "Write calls")]), 1);
        for first in
            ["subprojects/codecs/tests/programs/levels.txt", "subprojects/codecs/tests/sentences/levels.txt"]
        {
            assert_eq!(judged(&[("1", &[first], "Bring rows"), ("2", &lean, repair)]), 0, "{first}");
        }
        // Also when it is about texts of a later step: that nobody has to write a section is no unit of it.
        let before = listing(&["av1:1 a table", "vp8:1 a table", "vp8:2 a table"]);
        let out = "it only introduces, compares or registers";
        for (state, findings) in [(State::LeftOut(out.into()), 0), (State::ReadOnce, 1)] {
            let mut now = before.clone();
            now.units[1].state = state;
            let lane = lanes.lane("media").unwrap();
            let (name, before, now) = ("media", &before, &now);
            let judge = Judge { name, lane, lanes: &lanes, before, now, subsystems: &subsystems };
            let judged = judge.judge(&[&commit("1", "Say it", &[scope])], &|_, _| Ok(None)).unwrap();
            assert_eq!(judged.findings.len(), findings, "{:?}", judged.findings);
        }
    }

    /// spec 006 FR14, DEC-27: Lean that came from elsewhere than its text goes out at any time, and its units are open again. Such a commit says so and needs nothing else beside it, in the middle of a text as at its end, and whoever reads it can hold that to the counts. What was
    /// never written cannot be taken back.
    #[test]
    fn what_is_taken_back_lands_by_itself() {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from([("av1", vec!["Codecs"])]);
        let of = |before: &[&str], now: &[&str], line: &str| {
            let gate = measures::gate_of(&[], &measures::suite(100, 2));
            let with = |units: &[&str]| {
                let all = listing(units);
                Listing { measured: gate.all(&all.units), ..all }
            };
            let lane = lanes.lane("media").unwrap();
            let (name, before, now) = ("media", &with(before), &with(now));
            let judge = Judge { name, lane, lanes: &lanes, before, now, subsystems: &subsystems };
            let own = commit("1", &format!("Take it out\n\n{line}"), &[]);
            judge.judge(&[&own], &|_, _| Ok(None)).unwrap().findings.len()
        };
        let at_its_end = ["av1:1 done", "av1:2 read once", "vp8:1 done", "opus:1 done"];
        let opened = ["av1:1 a table", "av1:2 a table", "vp8:1 done", "opus:1 done"];
        let all = "Undone: av1:*: 2 units: its Lean came from what a program answers";
        for (before, now) in [(&BEFORE[..], &with("av1:2 a formula")[..]), (&at_its_end, &opened)] {
            assert_eq!(of(before, now, "Read-by: nobody yet"), 1);
            for line in [all, "Undone: av1:2: it came from what a program answers"] {
                assert_eq!(of(before, now, line), 0, "{line}");
                assert_eq!(of(before, before, line), 1, "{line}");
            }
            assert_eq!(of(before, now, "Undone: vp8:*: 1 unit: it came from elsewhere"), 1);
            assert_eq!(of(before, now, "Undone: av1:1"), 2);
        }
    }

    /// spec 006 FR14, DEC-27, spec 004 FR25: Lean of which no unit was ever said to be written takes none with it, and says so. Where some were written that is refused; and such a commit takes out, and does nothing else: what called it changes, and nothing new comes with it.
    #[test]
    fn what_no_unit_was_written_of_goes_out_too() {
        let line = |text: &str| format!("Take it out\n\nUndone: {text}:*: 0 units: a program made it");
        assert_eq!(refused(&BEFORE, &[&line("iamf")]), [""; 0]);
        assert_eq!(refused(&BEFORE, &[&line("av1")]).len(), 1);
        // Also where they are open now: the number is another one. (GLSL ES had no mark, and 961 units of it counted by comments that cite their sections.)
        let found = refused(&with("av1:2 a figure"), &[&line("av1")]);
        assert!(
            found.len() == 1
                && found[0].contains("says that no unit of av1 goes with its Lean, and 1 were written"),
            "{found:?}"
        );
        let of = |lean: (usize, usize)| {
            let own = commit("1", "Take it out\n\nUndone: iamf:*: 0 units: a program made it", &[]);
            without_a_form(&[Commit { lean, ..own }]).len()
        };
        assert_eq!([of((20, 6_097)), of((0, 40)), of((5, 40)), of((300, 2)), of((0, 0))], [0, 0, 1, 1, 1]);
    }

    /// spec 006 FR14, spec 002 FR14: how something is done is decided before it is done, and such a commit lands by itself, in the middle of a text as at its end: it changes specs, and what the decision leaves open, and names the decision. One that changes anything else, or names
    /// a requirement only, is work like any other.
    #[test]
    fn a_decision_lands_before_the_work() {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from([("av1", vec!["Codecs"])]);
        let of = |units: &[&str], line: &str, changed: &[&str]| {
            let all = listing(units);
            let gate = measures::gate_of(&[], &measures::suite(100, 2));
            let all = Listing { measured: gate.all(&all.units), ..all };
            let lane = lanes.lane("media").unwrap();
            let (name, before, now) = ("media", &all, &all);
            let judge = Judge { name, lane, lanes: &lanes, before, now, subsystems: &subsystems };
            let own = commit("1", &format!("Say how\n\nRequirements: {line}"), changed);
            judge.judge(&[&own], &|_, _| Ok(None)).unwrap().findings.len()
        };
        let (spec, open) = ("specs/021-node/spec.md", OPEN_POINTS);
        let decision = "spec 021 FR16: unsupported, spec 021 DEC-16";
        for units in [&BEFORE[..], &["av1:1 done", "vp8:1 done", "opus:1 done"]] {
            for changed in [&[spec][..], &[spec, open], &["subprojects/codecs/specs/068-video/spec.md"]] {
                assert_eq!(of(units, decision, changed), 0, "{changed:?}");
                assert_eq!(of(units, "spec 021 FR16: unsupported", changed), 1, "{changed:?}");
            }
            for changed in [&[spec, "lean/NodeHost/Process.lean"][..], &[open], &[]] {
                assert_eq!(of(units, decision, changed), 1, "{changed:?}");
            }
        }
    }

    /// spec 006 FR14: while a text has a unit that nobody has written, a hand-off of its lane writes some: one that is done now, waits for a second reader only or is
    /// left out with its reason; or one that waits for less; or a paragraph that somebody has looked at. Another text does not count.
    #[test]
    fn units_first_refuses_what_writes_none() {
        let found = refused(&BEFORE, &["Run 3,400 streams"]);
        assert_eq!(found.len(), 1);
        assert!(found[0].starts_with("commit 0: writes no unit: media writes av1, of which 4 are to be written. `cargo xtask next media`"), "{found:?}");
        // Each commit has to say what it is, and one unit carries one commit.
        assert_eq!(refused(&BEFORE, &["Run more", "And more"]).len(), 2);
        let found = refused(&with("av1:3 done"), &["Write", "Run more", "And more"]);
        assert!(
            found.len() == 3
                && found[0].contains("is one of 3 that say nothing else, and together they write 1 units"),
            "{found:?}"
        );
        for writes in [
            "av1:3 done",
            "av1:3 read once",
            "av1:5 read once",
            "av1:3 left out",
            "av1:1 a table",
            "av1:4 a formula",
        ] {
            assert_eq!(refused(&with(writes), &["Write"]), [""; 0], "{writes}");
        }
        for writes_none in
            ["av1:3 a table", "av1:1 a table, a formula, a figure", "av1:2 a table", "av1:6 done"]
        {
            assert_eq!(refused(&with(writes_none), &["Write"]).len(), 1, "{writes_none}");
        }
        // One of the next text is no unit of this step, and comes too early (FR16).
        assert_eq!(refused(&with("vp8:1 done"), &["Write"]).len(), 2);
        // A unit that its reader does not find any more is none that was written. Whoever counts a text of the step in another way says so, and that line is held
        // to the counts by `coverage --check`.
        assert_eq!(refused(&BEFORE[1..], &["Read it in another way"]).len(), 1);
        assert_eq!(
            refused(&BEFORE[1..], &["Read it so\n\nRecounted: av1: units 5 -> 4 (1 gone): a table"]),
            [""; 0]
        );
        assert_eq!(
            refused(&BEFORE[1..], &["Read it so\n\nRecounted: vp8: units 5 -> 4 (1 gone): a table"]).len(),
            1
        );
        // A reader that serves many texts counts them all in another way at once.
        assert_eq!(
            refused(&BEFORE[1..], &["Read them so\n\nRecounted: *: units 9 -> 8 (1 gone): a table"]),
            [""; 0]
        );
        let (_, says) = judged(&listing(&BEFORE), &listing(&with("av1:3 left out")), &["Leave it out"], None);
        assert_eq!(
            says,
            [
                "media: av1: 0 units written; 0 said to ask for nothing; 1 left out; 0 wait for less; 0 paragraphs looked at; 3 units are left"
            ]
        );
    }

    /// spec 006 FR14, DEC-26: a mark by itself writes nothing, however many there are, for nobody has held them against their sentences. Whoever does that writes them: each carries a commit, in the text where the lane is, and in one that was through before.
    #[test]
    fn marks_alone_write_nothing() {
        let marked = format!("av1:3 {}", coverage::UNHELD);
        let found = refused(&with(&marked), &["Mark what it does"]);
        assert!(found.len() == 1 && found[0].contains("writes no unit: media writes av1"), "{found:?}");
        let (before, held) = (listing(&with(&marked)), listing(&with("av1:3 read once")));
        let (found, says) = judged(&before, &held, &["Hold it against its sentence"], None);
        assert_eq!(found, [""; 0]);
        assert!(
            says[0].contains("1 units written;")
                && says[0].contains("1 of the written ones had a mark already"),
            "{says:?}"
        );
        // All of it is written but for what has only a mark.
        let text =
            |state: &str| listing(&["av1:1 done", &format!("av1:2 {state}"), "vp8:1 done", "opus:1 done"]);
        let found = judged(&text(coverage::UNHELD), &text("read once"), &["Hold it"], None).0;
        assert_eq!(found, [""; 0]);
        let found = judged(&text(coverage::UNHELD), &text(coverage::UNHELD), &["Run streams"], None).0;
        assert!(
            found.len() == 1 && found[0].contains("have Lean that nobody has held against them"),
            "{found:?}"
        );
    }

    /// spec 006 FR14: a text that no crate read, and whose units one reads now, has moved, whatever these are called.
    #[test]
    fn a_new_reader_counts() {
        let before = listing(&[
            "av1:one.md a reader of texts in Markdown",
            "av1:two.md a reader of texts in Markdown",
        ]);
        let now = listing(&["av1:1 a formula", "av1:2 a table", "av1:3 a table"]);
        assert_eq!(judged(&before, &now, &["Read AV1", "And cut its tables"], None).0, [""; 0]);
        // One that has only become shorter is not read by anybody.
        let shorter = listing(&["av1:one.md a reader of texts in Markdown"]);
        assert_eq!(judged(&before, &shorter, &["Take a new version"], None).0.len(), 1);
        // What the reader takes by itself, once something of the text is transcribed, carries nothing.
        let before = listing(&["av1:1 a table", "av1:2 the transcription of its text"]);
        let taken = listing(&["av1:1 a table", "av1:2 read once"]);
        assert_eq!(judged(&before, &taken, &["Transcribe a line"], None).0.len(), 1);
        // Nor does a text that is gone.
        assert_eq!(judged(&before, &listing(&["vp8:1 done"]), &["Take it out"], None).0.len(), 1);
    }

    /// spec 006 FR14: a lane whose text is written to its end measures it, and hands over what it likes; so does nobody who has another text open, and nothing is
    /// said of a text that is not here.
    #[test]
    fn a_written_text_is_measured() {
        let done = listing(&["av1:1 done", "av1:2 read once", "av1:3 left out", "vp8:1 done"]);
        let (found, says) = judged(&done, &done, &["Run every stream"], None);
        assert_eq!(
            (found.len(), says[0].starts_with("media had written and measured every text")),
            (0, true)
        );
        let next = listing(&["av1:1 done", "opus:1 a table"]);
        assert!(
            judged(&next, &next, &["Run every stream"], None).0[0]
                .contains("media writes vp8, opus, of which 1 are")
        );
        let gone = Listing { gone: BTreeSet::from(["av1".to_string()]), ..listing(&BEFORE) };
        let (found, says) = judged(&gone, &gone, &["Run"], None);
        assert_eq!(
            (found.len(), &says[..]),
            (0, &["without a judgment on media, which writes av1: av1 is not here".to_string()][..])
        );
    }

    /// spec 006 FR16: the next subsystem waits until this one is through. What is written of it is measured first: what is handed over brings a suite or a comparison
    /// further, or says what else it is. Units of a later step are refused whatever else comes with them, and what only others can do holds nobody back.
    #[test]
    fn units_first_holds_the_next_text() {
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from(["av1", "vp8", "opus"].map(|text| (text, vec!["Codecs"])));
        let written = apart(&["av1:1 done", "av1:2 read once", "vp8:1 a table", "opus:1 a table"]);
        let next = apart(&["av1:1 done", "av1:2 read once", "vp8:1 done", "opus:1 a table"]);
        let with = |all: &Listing, gate: &Gate| Listing { measured: gate.all(&all.units), ..all.clone() };
        let judged = |now: &Listing, gates: (&Gate, &Gate), messages: &[&str], unlocked: Option<&Gate>| {
            let commits: Vec<Commit> = messages
                .iter()
                .enumerate()
                .map(|(i, message)| commit(&i.to_string(), message, &[]))
                .collect();
            let (lane, subsystems) = (lanes.lane("media").unwrap(), &subsystems);
            let (before, now) = (with(&written, gates.0), with(now, gates.1));
            let judge = Judge { name: "media", lane, lanes: &lanes, before: &before, now: &now, subsystems };
            let then = unlocked.map(|gate| Unlocked { commit: "abc".into(), then: with(&written, gate) });
            let judged = judge.judge(&commits.iter().collect::<Vec<_>>(), &|_, _| Ok(then.clone())).unwrap();
            (judged.findings.into_iter().map(|own| own.message).collect::<Vec<_>>(), judged.says)
        };
        // Of 120 runs so many pass, and so many others are asked for and do not.
        let measured = |passing: usize, open: usize| measures::gate_of(&[], &measures::suite(passing, open));
        let nothing = measures::gate(&[]);
        let (two, one, more) = (measured(100, 2), measured(101, 1), measured(110, 9));
        let through = measures::through();
        let (found, says) = judged(&written, (&nothing, &nothing), &["Run nothing"], None);
        assert!(
            found[0].contains("measures av1") && found[0].contains("codecs/av1: it is to be built"),
            "{found:?}"
        );
        assert!(says[0].contains("nothing that measures it has come further; 3 things are left"), "{says:?}");
        // What brings a suite or a comparison further does, with all commits that belong to it. Whoever runs more brings more, also when more goes wrong then.
        for further in [(&nothing, &two), (&two, &one), (&one, &more), (&two, &through)] {
            assert_eq!(judged(&written, further, &["Run the suite", "And repair"], None).0, [""; 0]);
        }
        for back in [(&one, &two), (&more, &one), (&two, &two), (&two, &nothing)] {
            assert_eq!(judged(&written, back, &["Run the suite"], None).0.len(), 1);
        }
        // Units of a later step do not come with it, nor with a repair, of this text or of theirs.
        for (gates, message) in [
            ((&two, &one), "Repair one run"),
            ((&two, &two), "R\n\nRepair: a stream gave 3; av1, 7.2 says 4"),
        ] {
            let found = judged(&next, gates, &[message], None).0;
            assert!(found.len() == 1 && found[0].contains("units of a later step: 1 of vp8"), "{found:?}");
            assert_eq!(judged(&written, gates, &[message], None).0, [""; 0]);
        }
        // What was marked before and only waited for somebody to hold its Lean against the text isn't written ahead (DEC-26).
        let marked = format!("vp8:1 {}", coverage::UNHELD);
        let was = with(&apart(&["av1:1 done", "av1:2 read once", &marked, "opus:1 a table"]), &two);
        let (held, lane) = (with(&next, &one), lanes.lane("media").unwrap());
        let judge =
            Judge { name: "media", lane, lanes: &lanes, before: &was, now: &held, subsystems: &subsystems };
        let own = commit("h", "Hold the marks of VP8 to its text", &[]);
        assert_eq!(judge.judge(&[&own], &|_, _| Ok(None)).unwrap().findings, []);
        let of_theirs = "R\n\nRepair: a key gave 3; vp8, 9 says 4";
        assert_eq!(judged(&next, (&two, &two), &[of_theirs], None).0.len(), 1);
        // Another lane can have written those of a text that is in its order too.
        let shared = Lanes::read(&ORDER.replace("[\"wgsl\"]", "[\"wgsl\", \"vp8\"]")).unwrap();
        let (before, now) = (with(&written, &two), with(&next, &one));
        let lane = shared.lane("media").unwrap();
        let judge = Judge {
            name: "media",
            lane,
            lanes: &shared,
            before: &before,
            now: &now,
            subsystems: &subsystems,
        };
        let repaired = commit("1", "Repair one run", &[]);
        assert_eq!(judge.judge(&[&repaired], &|_, _| Ok(None)).unwrap().findings, []);
        // Of a suite and a comparison with one name either counts: here one of two that are not there is there, or goes, and the other one stays as it was, or goes back.
        let of = |all: &[Progress]| BTreeMap::from([(("png", "images/png"), all.to_vec())]);
        let (none, some, more) = ((1, 0, 0), (4, 7, 0), (4, 9, 0));
        for (was, now) in [
            (&[none, none][..], &[none, some][..]),
            (&[none, none], &[none]),
            (&[none, some], &[none, more]),
            (&[some], &[]),
            (&[none, more], &[some, some]),
        ] {
            assert_eq!(further(&of(was), &of(now)), ["images/png for png"]);
            assert_eq!(
                further(&of(now), &of(was)).len(),
                usize::from(now.len() == 2 && now[1] < was[was.len() - 1])
            );
        }
        // What builds it says so, once until it has come further.
        let builds = ["Build a runner\n\nUnlocks: av1: codecs/av1"];
        assert_eq!(judged(&written, (&two, &two), &builds, None).0, [""; 0]);
        assert_eq!(judged(&written, (&one, &one), &builds, Some(&two)).0, [""; 0]);
        let again = judged(&written, (&two, &two), &builds, Some(&two)).0;
        assert!(again.len() == 1 && again[0].contains("again: abc did"), "{again:?}");
        assert_eq!(judged(&written, (&two, &two), &["B\n\nUnlocks: av1: codecs/other"], None).0.len(), 1);
        // So does what builds the program that tries mutations, though they hold no lane.
        let tries = ["Change each step\n\nUnlocks: av1: mutations"];
        assert_eq!(judged(&written, (&two, &two), &tries, None).0, [""; 0]);
        assert_eq!(judged(&written, (&two, &two), &tries, Some(&two)).0.len(), 1);
        // A text that lacks only its second reader stops nobody: the lane writes the next one.
        assert_eq!(judged(&next, (&through, &through), &["Write VP8"], None).0, [""; 0]);
        // Whoever brings the last of what measures it can begin the next one with that.
        assert_eq!(judged(&next, (&two, &through), &["Run it to its end, and write VP8"], None).0, [""; 0]);
        let found = judged(&written, (&through, &through), &["Run more"], None).0;
        assert!(found[0].contains("media writes vp8, opus, of which 2 are to be written"), "{found:?}");
    }

    /// spec 006 FR16, spec 004 FR13: the mutations of a text hold no lane, and a lane that writes its next one brings those of the last one further all the same: a commit says so until they are, and then the record does. And whoever signs that nobody can tell some
    /// of them from the original has read for another lane.
    #[test]
    fn mutations_land_wherever_their_lane_is() {
        let units = listing(&["av1:1 done", "av1:2 read once", "vp8:1 a table", "opus:1 a table"]);
        let with = |open: usize| {
            let mut all = Listing { measured: measures::through().all(&units.units), ..units.clone() };
            let of = all.measured.get_mut("av1").unwrap().get_mut("Codecs").unwrap();
            of.mutations = (open > 0).then_some(Lack::NotNoticed { open, all: 10 });
            all
        };
        let found =
            |old: usize, new: usize, message: &str| judged(&with(old), &with(new), &[message], None).0;
        let (says, tests) = ("Change each step\n\nUnlocks: av1: mutations", "Test what the last block says");
        assert_eq!(found(4, 4, says), [""; 0]);
        assert_eq!(found(4, 1, tests), [""; 0]);
        assert_eq!(found(4, 0, tests), [""; 0]);
        assert_eq!(found(4, 4, tests).len(), 1);
        assert_eq!(found(0, 0, says).len(), 1);
        // One that the hand-off says nothing of isn't counted now, and has come no further by that.
        let mut others = with(4);
        others.measured.remove("av1");
        let found = judged(&with(4), &others, &[tests], None);
        assert_eq!(found.0.len(), 1);
        assert!(found.1.iter().all(|says| !says.contains("further")), "{:?}", found.1);
        assert!(!has_read_mutations("av1", &with(4), &others));
        // Nor is one whose text is open again, so that nobody measures it now.
        let mut open = with(4);
        open.units = listing(&["av1:1 a table", "av1:2 read once", "vp8:1 a table", "opus:1 a table"]).units;
        let found = judged(&with(4), &open, &[tests], None);
        assert!(found.0.len() == 1 && found.1.iter().all(|says| !says.contains("further")), "{found:?}");
        let mut brings = commit("1", says, &["tests/measured/vp8/mutations.toml", "docs/a.md"]);
        assert_eq!(entries_of(std::slice::from_ref(&brings)), ["av1", "vp8"].map(str::to_string).into());
        brings.changed = vec!["tests/measured/opus/codecs/libopus.toml".into()];
        assert_eq!(entries_of(&[brings]), ["av1", "opus"].map(str::to_string).into());
        for (old, new, is_read) in [(4, 3, true), (1, 0, true), (4, 4, false), (0, 0, false), (3, 4, false)] {
            let is_so = ["av1", "vp8"].map(|name| has_read_mutations(name, &with(old), &with(new)));
            assert_eq!(is_so, [is_read, false], "{old} {new}");
        }
    }

    /// spec 006 FR14, FR16: all texts of a subsystem are written before any of them has to be measured. A suite of one that is written holds nobody back, and what brings
    /// one further that was begun lands all the same.
    #[test]
    fn a_subsystem_is_measured_when_it_is_written() {
        let written = ["av1:1 done", "av1:2 read once", "vp8:1 a table", "opus:1 a table"];
        let next = ["av1:1 done", "av1:2 read once", "vp8:1 done", "opus:1 a table"];
        let measured = |passing: usize, open: usize| measures::gate_of(&[], &measures::suite(passing, open));
        let with = |units: &[&str], gate: &Gate| {
            let all = listing(units);
            Listing { measured: gate.all(&all.units), ..all }
        };
        let (two, one) = (measured(100, 2), measured(101, 1));
        let of = |now: &[&str], gates: (&Gate, &Gate), message: &str, unlocked: Option<&Gate>| {
            let then = unlocked.map(|gate| Unlocked { commit: "abc".into(), then: with(&written, gate) });
            judged(&with(&written, gates.0), &with(now, gates.1), &[message], then)
        };
        assert_eq!(of(&next, (&two, &two), "Write VP8", None).0, [""; 0]);
        let (found, says) = of(&written, (&two, &one), "Repair a run", None);
        assert_eq!(found, [""; 0]);
        assert!(says.iter().any(|line| line.contains("measured further: codecs/av1 for av1")), "{says:?}");
        let (found, _) = of(&written, (&two, &two), "Run it again", None);
        assert!(
            found.len() == 1 && found[0].contains("writes no unit: media writes vp8, opus, of which 2 are"),
            "{found:?}"
        );
        // What builds a suite of a written text says so, once until it has come further.
        let builds = "Build a runner\n\nUnlocks: av1: codecs/av1";
        assert_eq!(of(&written, (&two, &two), builds, None).0, [""; 0]);
        assert_eq!(of(&written, (&two, &two), builds, Some(&two)).0.len(), 1);
        // With the last unit of the subsystem they are all to be measured, and that holds back the next one alone.
        let all = ["av1:1 done", "av1:2 read once", "vp8:1 done", "opus:1 done"];
        let (found, says) = judged(&with(&all, &two), &with(&all, &two), &["Write something else"], None);
        assert!(found.len() == 1 && found[0].contains("measures av1, vp8, opus"), "{found:?}");
        assert!(says[0].starts_with("media: av1, vp8, opus is written"), "{says:?}");
        assert_eq!(judged(&with(&all, &two), &with(&all, &one), &["Repair a run"], None).0, [""; 0]);
        // A suite of a text of which something is still to be written carries nothing.
        let begun = ["av1:1 done", "av1:2 a table", "vp8:1 a table", "opus:1 a table"];
        let found = judged(&with(&begun, &two), &with(&begun, &one), &["Repair a run"], None).0;
        assert!(found.len() == 1 && found[0].contains("writes no unit: media writes av1"), "{found:?}");
    }

    /// spec 006 FR16: what another lane measures of a text holds that lane and not the one that writes it, and it carries what that lane hands over, wherever it is itself.
    #[test]
    fn what_another_lane_measures_holds_nobody_else() {
        let of_gpu = measures::by_lane("[av1.by-lane]\n\"codecs/av1\" = \"gpu\"\n");
        let measured = |passing: usize, open: usize| {
            measures::gate_of(
                &[(measures_file(), of_gpu.clone()), measures::compared()],
                &measures::suite(passing, open),
            )
        };
        let (two, one) = (measured(100, 2), measured(101, 1));
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems =
            BTreeMap::from([("av1", vec!["Codecs"]), ("vp8", vec!["Codecs"]), ("wgsl", vec!["Shaders"])]);
        let all = |lines: &[&str], gate: &Gate| {
            let mut all = listing(lines);
            all.units
                .iter_mut()
                .filter(|unit| unit.text == "wgsl")
                .for_each(|unit| unit.subsystem = "Shaders".into());
            Listing { measured: gate.all(&all.units), ..all }
        };
        let units = ["av1:1 done", "vp8:1 done", "opus:1 done", "wgsl:1 a table"];
        let of = |name: &str, gates: (&Gate, &Gate), message: &str| {
            let (before, now) = (all(&units, gates.0), all(&units, gates.1));
            let lane = lanes.lane(name).unwrap();
            let judge =
                Judge { name, lane, lanes: &lanes, before: &before, now: &now, subsystems: &subsystems };
            let judged = judge.judge(&[&commit("1", message, &[])], &|_, _| Ok(None)).unwrap();
            (judged.findings.into_iter().map(|own| own.message).collect::<Vec<_>>(), judged.says)
        };
        // media has only VP8 and Opus to measure, and is not asked for the suite.
        let (found, _) = of("media", (&two, &two), "Write nothing");
        assert!(found.len() == 1 && found[0].contains("that measures vp8, opus."), "{found:?}");
        assert!(!found[0].contains("codecs/av1"), "{found:?}");
        // gpu writes WGSL, and what brings the suite further lands all the same.
        let (found, says) = of("gpu", (&two, &one), "Repair a run");
        assert!(
            found.is_empty() && says.concat().contains("measured further: codecs/av1 for av1"),
            "{found:?}, {says:?}"
        );
        assert_eq!(of("gpu", (&two, &two), "Run it again").0.len(), 1);
        assert_eq!(of("gpu", (&two, &two), "Build a runner\n\nUnlocks: av1: codecs/av1").0, [""; 0]);
        // A text that is not counted now has come no further by that: on Jan 1 2027 a hand-off went through for the suites of thirteen texts that it did not touch, and the landing, which counts all, refused it.
        let (before, mut now) = (all(&units, &two), all(&units, &two));
        now.measured.remove("av1");
        let lane = lanes.lane("gpu").unwrap();
        let judge =
            Judge { name: "gpu", lane, lanes: &lanes, before: &before, now: &now, subsystems: &subsystems };
        let judged = judge.judge(&[&commit("1", "Run nothing", &[])], &|_, _| Ok(None)).unwrap();
        assert_eq!(judged.findings.len(), 1);
        assert!(!judged.says.concat().contains("further"), "{:?}", judged.says);
    }

    /// spec 006 FR16: nor is a later text begun while this one has units to be written, whatever a commit writes of this one or says that it is. What a changed reader
    /// takes along in texts of which nothing else is changed is said, and what the first entry of a text brings by itself is nobody's work.
    #[test]
    fn a_later_text_is_not_begun_early() {
        let before = listing(&["av1:1 a table", "av1:2 a table", "vp8:1 a table", "vp8:2 a table"]);
        let half = listing(&["av1:1 done", "av1:2 a table", "vp8:1 done", "vp8:2 asks for nothing"]);
        let none = listing(&["av1:1 a table", "av1:2 a table", "vp8:1 done", "vp8:2 a table"]);
        for (now, message, units) in [
            (&half, "Write a unit, and VP8", 2),
            (&none, "Write VP8\n\nUnlocks: av1: a table", 1),
            (&none, "Write VP8\n\nRepair: a key gave 3; vp8, 9 says 4", 1),
        ] {
            let (found, _) = judged(&before, now, &[message], None);
            let what = format!("units of a later step: {units} of vp8");
            assert!(found.len() == 1 && found[0].contains(&what), "{message}: {found:?}");
        }
        let lanes = Lanes::read(ORDER).unwrap();
        let subsystems = BTreeMap::from(["av1", "vp8", "opus"].map(|text| (text, vec!["Codecs"])));
        let with = |now: &Listing, changed: &[&str]| {
            let lane = lanes.lane("media").unwrap();
            let judge =
                Judge { name: "media", lane, lanes: &lanes, before: &before, now, subsystems: &subsystems };
            let judged = judge.judge(&[&commit("1", "Read tables", changed)], &|_, _| Ok(None)).unwrap();
            (judged.findings.len(), judged.says.concat())
        };
        let (found, says) = with(&half, &["crates/notation/src/web.rs", "spec-data/av1/1/marks.txt"]);
        assert!(found == 0 && says.contains("has read along, in later steps: 2 of vp8"), "{says}");
        assert_eq!(with(&half, &["crates/notation/src/web.rs", "spec-data/vp8/1/marks.txt"]).0, 1);
        assert_eq!(with(&half, &["spec-data/av1/1/marks.txt"]).0, 1);
        let first = listing(&["av1:1 a table", "vp8:1 the transcription of its text"]);
        let taken = listing(&["av1:1 done", "vp8:1 read once"]);
        assert_eq!(judged(&first, &taken, &["Write a unit"], None).0, [""; 0]);
    }

    /// spec 006 FR16: a lane does not take a suite out of what its text is asked for, nor put it off, nor have a record be about less Lean: that is for a commit which
    /// the coordinator has read.
    #[test]
    fn nobody_is_asked_for_less() {
        let asked = |line: &str| measures::gate(&[(measures_file(), line)]);
        let entry = "[av1]\nlean = [\"Codecs.Av1\"]\ncomparisons = \"none: a\"\n";
        let two =
            format!("{entry}suites = {{ \"codecs/av1\" = \"120 streams\", \"codecs/b\" = \"5 cases\" }}\n");
        let before = Listing { asked: asked(&two).asked(), ..Listing::default() };
        let found = |now: &str, message: &str, changed: &str| {
            let commits = [commit("1", message, &[changed])];
            let found = less_asked(&commits, &before, &asked(now).measures);
            found.into_iter().map(|own| own.message).collect::<Vec<_>>()
        };
        assert_eq!(found(&two, "A", measures_file()), [""; 0]);
        assert_eq!(found(&two.replace("[av1]", "[other]\ntexts = [\"av1\"]"), "A", measures_file()), [""; 0]);
        assert_eq!(found(&two.replace("Codecs.Av1", "Codecs"), "A", measures_file()), [""; 0]);
        let less = [
            two.replace(", \"codecs/b\" = \"5 cases\"", ""),
            two.replace("120 streams", "119 streams"),
            two.replace("Codecs.Av1", "Codecs.Av1.Decode"),
            format!("{two}after = {{ \"codecs/b\" = \"vp8\" }}\n"),
        ];
        for now in &less {
            assert_eq!(found(now, "A\n\nRead-by: check, all of it", measures_file()).len(), 1, "{now}");
            assert_eq!(found(now, "A\n\nRead-by: coordinator, all of it", measures_file()), [""; 0]);
            assert_eq!(found(now, "A\n\nRead-by: coordinator, all of it", "README.md").len(), 1);
            // It has to have read this file, and not another one of the commit.
            assert_eq!(found(now, "A\n\nRead-by: coordinator: xtask/", measures_file()), [""; 0]);
            let other = "A\n\nRead-by: check, with the coordinator's word; coordinator: docs/";
            assert_eq!(found(now, other, measures_file()).len(), 1);
        }
    }

    fn measures_file() -> &'static str {
        crate::measures::FILE
    }

    /// spec 006 FR14: a commit that writes no unit says what it is, and each of these lines is held to the counts: a repair has the wrong answer in it; what unlocks
    /// units names what some of the step wait for, and only does so again when one of them was written since; a second reading has read some.
    #[test]
    fn other_ways_are_held_to_the_counts() {
        let of = |lines: &str| refused(&BEFORE, &[&format!("Do it\n\n{lines}\n")]);
        assert_eq!(of("Repair: av1/5.2 with 0 gave 3; AV1, 5.2 says 4"), [""; 0]);
        for wrong in [
            "it was slow",
            "a gave b",
            "a gave b; AV1 says c",
            "<what> gave <b>; <AV1>, 5 says <c>",
            "a gave ; AV1, 5 says c",
        ] {
            let found = of(&format!("Repair: {wrong}"));
            assert!(found.len() == 2 && found[0].contains("is not `Repair:"), "{wrong}: {found:?}");
        }
        assert_eq!(of("Unlocks: av1: a formula"), [""; 0]);
        assert!(
            of("Unlocks: av1: a figure")[0]
                .contains("nothing of the step that media writes waits for that there")
        );
        assert_eq!(of("Unlocks: vp8: a table").len(), 1);
        assert_eq!(of("Unlocks: a formula").len(), 2);
        // A line is for its own commit, wherever that stands.
        for (first, second) in [
            ("Begin a reader", "Read it\n\nUnlocks: av1: a formula"),
            ("Read it\n\nUnlocks: av1: a formula", "Run streams"),
        ] {
            assert_eq!(refused(&BEFORE, &[first, second]).len(), 1);
        }
        assert!(
            refused(&BEFORE, &["A\n\nUnlocks: av1: a formula", "B\n\nUnlocks: av1: a formula"])[0]
                .contains("one line is enough")
        );
        // The same again: only when a unit that waited for it then is written now.
        let again = |units: &[&str]| {
            let earlier = Unlocked { commit: "1234".into(), then: listing(units) };
            judged(&listing(&BEFORE), &listing(&BEFORE), &["C\n\nUnlocks: av1: a formula"], Some(earlier)).0
        };
        assert!(
            again(&["av1:1 a formula", "av1:3 a formula"])[0]
                .contains("unlocks `a formula` of av1 again: 1234 did, and none of the 2 units")
        );
        assert_eq!(again(&["av1:1 a formula", "av1:2 a formula"]), [""; 0]);
        // Who writes units does not have to unlock anything.
        let writes = with("av1:1 a table");
        let earlier = Unlocked { commit: "1234".into(), then: listing(&["av1:1 a formula"]) };
        assert_eq!(
            judged(&listing(&BEFORE), &listing(&writes), &["C\n\nUnlocks: av1: a formula"], Some(earlier)).0,
            [""; 0]
        );
        let (old, new) = (
            listing(&[&BEFORE[..], &["wgsl:1 read once", "wgsl:2 read once"]].concat()),
            listing(&[&BEFORE[..], &["wgsl:1 done", "wgsl:2 read once"]].concat()),
        );
        let reads = ["Read gpu's units\n\nSecond-reading: wgsl"];
        assert_eq!(judged(&old, &new, &reads, None).0, [""; 0]);
        // One that was found wrong has been read as well.
        let wrong = listing(&[&BEFORE[..], &["wgsl:1 a table", "wgsl:2 read once"]].concat());
        assert_eq!(judged(&old, &wrong, &reads, None).0, [""; 0]);
        assert!(judged(&old, &old, &reads, None).0[0].contains("all 2 that wait for that still do"));
        // One that the same hand-off has written, and that was read there.
        let (open, read) = (
            listing(&[&BEFORE[..], &["wgsl:1 a table", "wgsl:2 a table"]].concat()),
            listing(&[&BEFORE[..], &["wgsl:1 done", "wgsl:2 read once"]].concat()),
        );
        assert_eq!(judged(&open, &read, &reads, None).0, [""; 0]);
        assert_eq!(judged(&open, &open, &reads, None).0.len(), 1);
        // One of a section that did not count before.
        let apart = listing(&[&BEFORE[..], &["wgsl:1 left out", "wgsl:2 left out"]].concat());
        assert_eq!(judged(&apart, &read, &reads, None).0, [""; 0]);
        assert_eq!(judged(&apart, &apart, &reads, None).0.len(), 1);
        // A text that was not there at all: who writes it writes units, and who reads it reads some.
        assert_eq!(judged(&listing(&BEFORE), &read, &reads, None).0, [""; 0]);
        let text = |units: &[&str]| listing(&[&["vp8:1 a table"], units].concat());
        for (units, wrong) in [(&["opus:1 read once"][..], 0), (&["opus:1 a table"], 1), (&[], 1)] {
            assert_eq!(judged(&text(&[]), &text(units), &["Write it"], None).0.len(), wrong, "{units:?}");
        }
    }

    /// spec 006 FR1: what the coordinator lands is held to the order as well. Units of a text whose lane is at another part are refused, whatever the commit says; those of
    /// the part where it is are not, nor a signature, a section that does not count, or a repair that writes no unit.
    #[test]
    fn whoever_lands_it_the_order_holds() {
        let lanes = Lanes::read("[tooling]\nfree = \"builds\"\n[media]\nsteps = [\"av1\", \"vp8\"]").unwrap();
        let before = apart(&["av1:1 a table", "vp8:1 a table", "vp8:2 a table"]);
        let work = |commits: &[Commit]| {
            let mut work = Work::default();
            for own in commits {
                work.add(
                    own,
                    &own.changed
                        .iter()
                        .filter_map(|path| written::text_of(path))
                        .map(str::to_string)
                        .collect(),
                );
            }
            work
        };
        let landed = |commits: &[Commit], work: &Work, before: &Listing, now: &Listing| -> Vec<String> {
            let found = ahead_of_its_lane(work, commits, &lanes, before, now);
            found.into_iter().map(|own| own.message).collect()
        };
        let of = |now: &[&str], changed: &[&str]| {
            let commits = [commit("1", "Land it", changed)];
            landed(&commits, &work(&commits), &before, &apart(now))
        };
        let marks = "subprojects/codecs/spec-data/vp8/1/marks.txt";
        let written = ["av1:1 a table", "vp8:1 done", "vp8:2 read once"];
        let found = of(&written, &[marks]);
        assert!(
            found.len() == 1
                && found[0].starts_with(
                    "writes 2 units of vp8, which media begins when its part is finished: Codecs"
                ),
            "{found:?}"
        );
        // The same by who has read it, of the part where the lane is, or without a unit.
        assert_eq!(of(&written, &["subprojects/codecs/spec-data/vp8/1/readings.txt"]), [""; 0]);
        assert_eq!(of(&["av1:1 done", "vp8:1 a table"], &["spec-data/av1/1/marks.txt"]), [""; 0]);
        assert_eq!(of(&["av1:1 a table", "vp8:1 a figure", "vp8:2 a table"], &[marks]), [""; 0]);
        // What is written by a comment in Lean changes no file of the text.
        let lean = [commit("1", "Land it", &["subprojects/codecs/lean/Codecs/Vp8/Decode.lean"])];
        let cited = Work([("vp8".to_string(), "1".to_string())].into());
        assert_eq!(landed(&lean, &cited, &before, &apart(&written)).len(), 1);
        assert_eq!(landed(&lean, &Work::default(), &before, &apart(&written)), [""; 0]);
        // Another lane that writes texts is held to it like everybody; the text's own lane is told by what it has to do first.
        let by = |lane: &str| {
            let commits = [commit("1", &format!("Write it\n\nLane: {lane}"), &[marks])];
            landed(&commits, &work(&commits), &before, &apart(&written)).len()
        };
        assert_eq!((by("tooling"), by("media")), (1, 0));
        // Once AV1 is written and measured, VP8 is the lane's part.
        let done = apart(&["av1:1 done", "vp8:1 a table", "vp8:2 a table"]);
        let commits = [commit("1", "Land it", &[marks])];
        let now = apart(&["av1:1 done", "vp8:1 done", "vp8:2 done"]);
        assert_eq!(landed(&commits, &work(&commits), &done, &now), [""; 0]);
    }

    /// spec 006 FR1: work on a text is a file of its own that is another one, or a place that a module of Lean cites and did not cite before. A test's citation is none, a module
    /// that only moved is none, and neither is what a program writes about every text.
    #[test]
    fn work_on_a_text_is_seen_in_lean_too() {
        let scratch = crate::repo::Scratch::new("work-on-a-text");
        let repo = &scratch.0;
        let lean = "subprojects/net/lean/Net/Http.lean";
        let old = "/-- The method (RFC 9110 §9.1). -/ def a := 1";
        let base = scratch.commit(&[(lean, Some(old)), ("spec-data/dom/1/marks.txt", Some("a"))], "One");
        let homes = Homes::at(&[("rfc9110", "subprojects/net/"), ("rfc9112", "subprojects/net/")]);
        let of = || -> Vec<String> {
            Work::with(repo, &commits::since(repo, &base).unwrap(), &homes).unwrap().0.into_keys().collect()
        };
        scratch.commit(&[(lean, Some("/-- The method (RFC 9110 §9.1). -/ def a := 2"))], "Two");
        scratch.commit(
            &[("spec-data/dom/1/missing.txt", Some("a")), ("spec-data/dom/1/readings.txt", Some("a"))],
            "Three",
        );
        let test = "subprojects/net/lean/Net/HttpTest.lean";
        scratch.commit(&[(test, Some("/-- RFC 9112 §2.1 -/ theorem a : 1 = 1 := rfl"))], "Four");
        assert_eq!(of(), [""; 0]);
        scratch.commit(
            &[(lean, Some("/-- The method (RFC 9110 §9.1), GET (RFC 9110 §9.3.1). -/ def a := 2"))],
            "Five",
        );
        assert_eq!(of(), ["rfc9110"]);
        // Another part cites it, and does nothing of it.
        let other = "subprojects/fonts/lean/Fonts/Woff.lean";
        scratch.commit(&[(other, Some("/-- As RFC 9112 §2.1 has it. -/ def a := 1"))], "Cited");
        assert_eq!(of(), ["rfc9110"]);
        scratch.commit(&[("spec-data/dom/1/marks.txt", Some("b"))], "Six");
        assert_eq!(of(), ["dom", "rfc9110"]);
    }

    /// spec 006 FR14: every commit names its lane, once, and one that the order has; a lane that writes texts does not change the order.
    #[test]
    fn every_commit_names_its_lane() {
        let lanes = Lanes::read(ORDER).unwrap();
        let commits = [
            commit("1", "A\n\nLane: media", &[]),
            commit("2", "B", &[]),
            commit("3", "C\n\nLane: gpu\nLane: media", &[]),
            commit("4", "D\n\nLane: nobody", &[]),
            commit("5", "E\n\nLane: gpu", &[lanes::FILE]),
            commit("6", "F\n\nLane: tooling", &[lanes::FILE, coverage::UNDECIDED]),
            commit("7", "G\n\nLane: gpu", &[coverage::UNDECIDED]),
        ];
        let (handed, findings) = by_lanes(&commits, &lanes);
        assert_eq!(handed.keys().collect::<Vec<_>>(), ["gpu", "media", "tooling"]);
        let wrong: Vec<&str> = findings.iter().map(|own| own.path.as_str()).collect();
        assert_eq!(wrong, ["commit 2", "commit 3", "commit 4", "commit 5", "commit 7"]);
    }

    /// spec 006 FR14, spec 002 FR15: a line without its form is found before a branch is handed over, and names its commit.
    #[test]
    fn lines_without_their_form_are_found_early() {
        let commits = [
            commit("1", "A\n\nRepair: a stream gave 3; av1, 7.2 says 4\nUnlocks: av1: a formula", &[]),
            commit("2", "B\n\nRepair: a stream was 3, and is 4", &[]),
            commit("3", "C\n\nSecond-reading: svg2, 202 units by machine", &[]),
            commit(
                "4",
                "D\n\nUndone: av1:7.2: it was guessed\nUndone: av1:7.*: 1,204 units: they were guessed",
                &[],
            ),
            commit("5", "E\n\nUndone: av1: all of it was guessed", &[]),
        ];
        let wrong: Vec<String> = without_a_form(&commits).into_iter().map(|own| own.path).collect();
        assert_eq!(wrong, ["commit 2", "commit 3", "commit 5"]);
    }
}
