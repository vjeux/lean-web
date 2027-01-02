//! `cargo xtask examples`: the examples of texts, written before their Lean (spec 006 FR17). `spec-data/<text>/<version>/examples.txt` has them, `conformance::examples` says its form, and the suite
//! `<sub-project>/examples` runs them all in every landing that reaches it. This command asks the program that a sub-project names for the answers, and shows what a text has.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::examples::{self, Examples, FILE, Of, TEXT};
use conformance::{Log, Status, grouped};
use versions::{DEFAULT_SET, Versions};

use crate::cli::{Args, Verdict};
use crate::commits::Commit;
use crate::coverage::{Listed, State, Texts};
use crate::layout::{self, Crate};
use crate::programs;
use crate::repo::{self, Repo};
use crate::tree::{self, Finding, Tree};

/// What an engine or a program does otherwise than its text (spec 004 FR26).
const DISAGREEMENTS: &str = "docs/disagreements.md";

/// `cargo xtask examples [--ask] <text>`.
pub fn examples(repo: &Repo, args: &Args) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let [name] = &args.positional[..] else { bail!("which text?") };
    let versions = Versions::load(&repo.root)?;
    let version = versions.set(DEFAULT_SET)?.version(name)?.to_string();
    let texts = Texts::of(repo)?;
    let part = texts.parts().remove(name).with_context(|| format!("no text is called `{name}`"))?;
    let path = format!("{part}spec-data/{name}/{version}/{FILE}");
    let file = repo.path(&path);
    ensure!(
        file.is_file(),
        "{path} is not there: write a sentence by its name in `cargo xtask coverage --sentences {name}`, and under it, 2 spaces behind, an input on either side of the place where the answer \
         changes, each as the program of that part reads it"
    );
    if args.flag("ask") {
        ask(repo, &tree, &versions, &part, std::slice::from_ref(&file))?;
    }
    let text = std::fs::read_to_string(&file).with_context(|| format!("reading {path}"))?;
    let read = Examples::read(&text).with_context(|| path.clone())?;
    let mut wrong: Vec<Finding> = read.wrong().into_iter().map(|why| Finding::new(&path, 0, why)).collect();
    // Each stands at a sentence that is there, and those that say what must be and have neither examples nor a line are told.
    let units = texts.units(repo, &|text, _| text == name)?;
    let named = |unit: &Listed| unit.unit.replace(' ', "_");
    let names: BTreeSet<String> = units.iter().map(named).collect();
    let gone = read.sentences.iter().filter(|(_, sentence, _)| !names.contains(sentence));
    wrong.extend(
        gone.map(|(_, sentence, _)| Finding::new(&path, 0, format!("{name} has no sentence `{sentence}`"))),
    );
    // What a program does otherwise than the text is a disagreement like any other, with its row there.
    let page = tree.files.get(DISAGREEMENTS).map_or("", String::as_str);
    let is_told = |case: &str| page.lines().any(|line| line.contains(&format!("`{case}`")));
    for (example, who) in read.others(&examples::is_same) {
        let case = format!("{name}/{example}");
        if !is_told(&case) {
            let why = format!(
                "{who} says something else than the text at `{case}`: that has its row in {DISAGREEMENTS}, with this name"
            );
            wrong.push(Finding::new(&path, 0, why));
        }
    }
    let verdict = tree::report("examples", &mut wrong);
    let of = |is_one: &dyn Fn(&Of) -> bool| read.sentences.iter().filter(|(.., of)| is_one(of)).count();
    let by_text =
        read.all().filter(|(_, example)| example.right().is_some_and(|(who, _)| who == TEXT)).count();
    let has: BTreeSet<&str> = read.sentences.iter().map(|(_, sentence, _)| sentence.as_str()).collect();
    let is_open =
        |unit: &&Listed| !matches!(unit.state, State::LeftOut(_)) && !has.contains(named(unit).as_str());
    println!(
        "{name}: {} sentences have {} examples, {} of them with the text's own answer; {} can have none; {} other units have neither",
        grouped(of(&|of| matches!(of, Of::Examples(_)))),
        grouped(read.all().count()),
        grouped(by_text),
        grouped(of(&|of| matches!(of, Of::None(_)))),
        grouped(units.iter().filter(is_open).count()),
    );
    Ok(verdict)
}

/// Have the program of a part asked, which writes what it says into these files.
fn ask(repo: &Repo, tree: &Tree, versions: &Versions, part: &str, files: &[PathBuf]) -> Result<()> {
    let of_part = |own: &Crate| layout::folder(own.sub_project) == part && own.metadata.examples.is_some();
    let all: Vec<Crate> = layout::crates(tree)?.into_iter().filter(of_part).collect();
    let [Crate { name, metadata, .. }] = &all[..] else {
        bail!("{} crates of {part} say whom to ask for examples, `[package.metadata.examples]`", all.len())
    };
    let inputs = metadata.examples.as_ref().map(|own| &own.inputs[..]).unwrap_or_default();
    let input = inputs.first().with_context(|| format!("{name} names no input whose program is asked"))?;
    let mut command = repo::cargo(repo);
    command.args(programs::run_of(name)).args(["examples", "ask"]);
    command.arg(versions.set(DEFAULT_SET)?.directory(input)?).args(files);
    let status = command.status().context("running cargo")?;
    ensure!(status.success(), "{name} could not ask ({status})");
    Ok(())
}

/// From Jan 2 2027, 11:00 UTC, examples come in a commit of their own, their first run is written down, and one that is another one later says why.
pub const ORDER_FROM: u64 = 1_798_887_600;

/// The file beside the examples of a text that says how each went when the program of its part was asked for it the first time; and where those of a part's own programs are.
const FIRST: &str = "first-runs.txt";
const FIRST_OF_ROWS: &str = "tests/first-runs/";

/// Where a part has programs of its own, a row for each: `<name> | … | <the program>`, as the first line says.
const ROWS: &str = "tests/programs/";

/// So many rows can come with the Lean that they are about, and be asked before a commit has them: whoever repairs a wrong answer has just seen it.
const FEW: usize = 10;

/// The head of a file of first runs.
const HEAD: &str = "# How the program of this part answered each example the first time that it was asked (spec 006 FR17, DEC-27). `cargo xtask conformance` writes this, and nobody else. The number in front of a run is\n\
                    # one of its examples as they were then: a commit before it has them, so that everybody sees what was changed after somebody had seen the answers.\n";

/// The kind of a file with examples.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Those of a text, in its `spec-data/`.
    OfText,
    Rows,
}

fn kind(path: &str) -> Option<Kind> {
    let is_of_a_text = layout::inside(path, "spec-data/").is_some() && path.ends_with(&format!("/{FILE}"));
    let is_rows =
        || layout::inside(path, ROWS).is_some_and(|inside| inside.ends_with(".txt") && !inside.contains('/'));
    if is_of_a_text { Some(Kind::OfText) } else { is_rows().then_some(Kind::Rows) }
}

/// What lines and runs call a file: the text, or the name of a file with rows.
fn called(path: &str) -> &str {
    let parts: Vec<&str> = path.split('/').collect();
    match kind(path) {
        Some(Kind::OfText) => parts.iter().rev().nth(2).copied().unwrap_or_default(),
        _ => parts.last().copied().unwrap_or_default().trim_end_matches(".txt"),
    }
}

/// Where the first runs of a file are.
fn first_runs_of(path: &str) -> String {
    match kind(path) {
        Some(Kind::Rows) => path.replace(ROWS, FIRST_OF_ROWS),
        _ => path.replace(&format!("/{FILE}"), &format!("/{FIRST}")),
    }
}

/// An example: what is asked, its name as a run has it, and who says what.
#[derive(Clone, Debug, PartialEq, Eq)]
struct One {
    asks: String,
    name: String,
    says: BTreeMap<String, String>,
}

/// What a file has; nothing for one that has no examples.
fn of_file(path: &str, text: &str) -> Vec<One> {
    match kind(path) {
        Some(Kind::OfText) => {
            // What nobody can read, `examples` refuses.
            let read = Examples::read(text).unwrap_or_default();
            // A program of another version can say something else.
            let who = |who: &String| match read.asked.get(who) {
                Some(version) => format!("{who} {version}"),
                None => who.clone(),
            };
            let of = |(name, example): (String, &examples::Example)| One {
                asks: example.input.to_string(),
                name: name.replace(' ', "_"),
                says: example.answers.iter().map(|(own, says)| (who(own), says.to_string())).collect(),
            };
            read.all().map(of).collect()
        }
        Some(Kind::Rows) => {
            // A program can have the sign between two cells, too, and the first line says how many there are.
            let cells = text.lines().next().map_or(0, |head| head.split(" | ").count());
            let rows = text.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty());
            let of = |line: &str| {
                let own: Vec<&str> = line.splitn(cells, " | ").map(str::trim).collect();
                let [name, says @ .., asks] = &own[..] else { return None };
                let says = [(String::new(), says.join(" | "))].into();
                Some(One { asks: asks.to_string(), name: name.to_string(), says })
            };
            rows.filter_map(of).collect()
        }
        None => Vec::new(),
    }
}

/// What is asked and said in some examples, as one number.
fn number_of(all: &[&One]) -> String {
    let of = |one: &&One| -> Vec<String> {
        let says = one.says.iter().flat_map(|(who, says)| [who.clone(), says.clone()]);
        [one.name.clone(), one.asks.clone()].into_iter().chain(says).collect()
    };
    format!("{:016x}", asked::number_of(all.iter().flat_map(of)))
}

/// What is between two versions of a file with examples.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Change {
    path: String,
    /// The names of those that are asked and were not.
    added: Vec<String>,
    /// The names of those that are gone, and of those of which somebody says something else.
    others: Vec<String>,
}

/// What a commit does to the files that it changes, each with its text before and behind it. What only has another name or stands in another file is the same.
pub fn changes(files: &[(&str, String, String)]) -> Vec<Change> {
    let all: Vec<One> = files.iter().flat_map(|(path, _, now)| of_file(path, now)).collect();
    let mut by: BTreeMap<&str, Vec<&One>> = BTreeMap::new();
    all.iter().for_each(|one| by.entry(&one.asks).or_default().push(one));
    let is_kept = |old: &One| {
        let same = by.get(old.asks.as_str()).map(Vec::as_slice).unwrap_or_default();
        let Some(now) = same.iter().find(|one| one.name == old.name).or(same.first()) else { return false };
        // Another version of a program stands for itself.
        let of = |who: &str| who.split(' ').next().map(str::to_string);
        let is_same = |(who, says): (&String, &String)| match now.says.get(who) {
            Some(own) => own == says,
            None => who != TEXT && now.says.keys().any(|own| of(own) == of(who)),
        };
        old.says.iter().all(is_same) && now.says.contains_key(TEXT) == old.says.contains_key(TEXT)
    };
    let of = |(path, before, now): &(&str, String, String)| {
        let (before, now) = (of_file(path, before), of_file(path, now));
        let was: BTreeSet<&str> = before.iter().map(|one| one.asks.as_str()).collect();
        let added = now.iter().filter(|one| !was.contains(one.asks.as_str()));
        Change {
            path: path.to_string(),
            added: added.map(|one| one.name.clone()).collect(),
            others: before.iter().filter(|old| !is_kept(old)).map(|one| one.name.clone()).collect(),
        }
    };
    files.iter().filter(|(path, ..)| kind(path).is_some()).map(of).collect()
}

/// What a line `Example:` is about: one sentence or row, or all whose names begin so, with how many they are.
struct About {
    of: String,
    name: String,
    count: Option<usize>,
}

/// The form of such a line.
const FORM: &str = "`Example: <text>:<sentence>: <why>`, or of many `Example: <text>:<how the names begin>*: <how many> examples: <why>`";

impl About {
    fn read(line: &str) -> Option<About> {
        let (place, why) = line.split_once(": ").filter(|(_, why)| !why.trim().is_empty())?;
        let (of, name) =
            place.trim().split_once(':').filter(|(of, name)| !of.is_empty() && !name.is_empty())?;
        let (name, count) = match name.strip_suffix('*') {
            Some(start) => (start, Some(why.split_once(" example")?.0.trim().replace(',', "").parse().ok()?)),
            None => (name, None),
        };
        Some(About { of: of.to_string(), name: name.to_string(), count })
    }

    fn is_about(&self, of: &str, name: &str) -> bool {
        let rest = name.strip_prefix(self.name.as_str());
        self.of == of
            && rest.is_some_and(|rest| self.count.is_some() || rest.is_empty() || rest.starts_with('/'))
    }
}

/// Some names, for whoever reads that something is wrong.
fn some(names: &[&str]) -> String {
    let more = if names.len() > 5 { ", …" } else { "" };
    format!("{}: {}{more}", grouped(names.len()), names[..names.len().min(5)].join(", "))
}

/// What is wrong with how a commit brings examples: `lines` are those that it has behind `Example:`, and `has_lean` says whether it changes Lean that somebody writes by hand.
pub fn wrong_order(changes: &[Change], lines: &[String], has_lean: bool) -> Vec<String> {
    let mut wrong = Vec::new();
    for Change { path, added, .. } in changes {
        let may_have = if kind(path) == Some(Kind::Rows) { FEW } else { 0 };
        if has_lean && added.len() > may_have {
            wrong.push(format!(
                "brings {} examples of `{}` and changes Lean: they come in a commit of their own, before the program is asked for them, for whoever has seen what it says writes that down and not what the \
                 text says (spec 006 FR17, DEC-27)",
                grouped(added.len()),
                called(path)
            ));
        }
    }
    let mut said = Vec::new();
    for line in lines {
        match About::read(line) {
            Some(about) => said.push(about),
            None => wrong.push(format!("`Example: {line}` is not {FORM} (spec 006 DEC-27)")),
        }
    }
    for Change { path, others, .. } in changes {
        let of = called(path);
        for About { name, count, .. } in said.iter().filter(|about| about.of == of) {
            let is_it = |other: &&String| other.starts_with(name.as_str());
            let there = others.iter().filter(is_it).count();
            if count.is_some_and(|count| count != there) {
                wrong.push(format!(
                    "says of {} examples that they are others now, and of `{of}:{name}*` these are {} (spec 006 DEC-27)",
                    grouped(count.unwrap_or_default()),
                    grouped(there)
                ));
            }
        }
        let is_said = |name: &&String| said.iter().any(|about| about.is_about(of, name));
        let left: Vec<&str> = others.iter().filter(|name| !is_said(name)).map(String::as_str).collect();
        if !left.is_empty() {
            wrong.push(format!(
                "takes examples out of `{of}` or changes what they say, {}. It says why: {FORM} (spec 006 FR17, DEC-27)",
                some(&left)
            ));
        }
    }
    wrong
}

/// A run of the program of a part that somebody asked for examples for the first time: their number as they were then, and their names.
#[derive(Debug, PartialEq, Eq)]
struct Run<'a> {
    number: &'a str,
    names: Vec<&'a str>,
}

/// What a file of first runs has.
fn first_runs(text: &str) -> Vec<Run<'_>> {
    let mut runs: Vec<Run> = Vec::new();
    for line in text.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        match (line.strip_prefix("  "), runs.last_mut()) {
            (None, _) => runs.push(Run { number: line.split(':').next().unwrap_or(line), names: vec![] }),
            (Some(names), Some(run)) => {
                let mut words = names.split(' ');
                let first = words.next();
                // `<name> fail: <why>`, or the names of several that passed.
                let is_wrong = words
                    .next()
                    .is_some_and(|word| ENDS.iter().any(|end| word == format!("{}:", end.name())));
                run.names.extend(if is_wrong {
                    first.into_iter().collect()
                } else {
                    names.split(' ').collect::<Vec<_>>()
                });
            }
            (Some(_), None) => {}
        }
    }
    runs
}

/// How a run can end that does not pass.
const ENDS: [Status; 4] = [Status::Fail, Status::Crash, Status::Timeout, Status::Skip];

/// What is wrong with the first runs that a commit writes down: some commit before it has to have their examples as they were asked. `before` are the texts of the file with the examples in those, and `known` and `now` the
/// file of first runs before and behind this one.
fn wrong_runs(path: &str, known: &str, now: &str, before: &[String]) -> Option<String> {
    let known: BTreeSet<&str> = first_runs(known).iter().map(|run| run.number).collect();
    let texts: Vec<Vec<One>> = before.iter().map(|text| of_file(path, text)).collect();
    let is_there = |run: &Run| {
        texts.iter().any(|all| {
            let own: Vec<&One> = all.iter().filter(|one| run.names.contains(&one.name.as_str())).collect();
            number_of(&own) == run.number
        })
    };
    let runs = first_runs(now);
    let left: Vec<&str> = runs
        .iter()
        .filter(|run| !known.contains(run.number) && !is_there(run))
        .flat_map(|run| run.names.iter().copied())
        .collect();
    (!left.is_empty()).then(|| {
        format!(
            "says how examples of `{}` went the first time, and no commit before it has them as they were asked then, {}. They come in a commit of their own (spec 006 FR17, DEC-27)",
            called(path),
            some(&left)
        )
    })
}

fn at(repo: &Repo, revision: &str, path: &str) -> String {
    repo::output(repo.command("git").args(["show", &format!("{revision}:{path}")])).unwrap_or_default()
}

/// What a commit does to the files of examples that it changes.
pub fn of_commit(repo: &Repo, hash: &str, changed: &[String]) -> Vec<Change> {
    let files: Vec<(&str, String, String)> = changed
        .iter()
        .filter(|path| kind(path).is_some())
        .map(|path| (path.as_str(), at(repo, &format!("{hash}^"), path), at(repo, hash, path)))
        .collect();
    changes(&files)
}

/// What is wrong with the first runs of the examples that these commits bring, the oldest first, each with its commit: those that are written down were in a commit before, and in the end each example has one.
pub fn wrong_first_runs(repo: &Repo, base: &str, commits: &[Commit]) -> Vec<(String, String)> {
    let mut wrong = Vec::new();
    for (i, commit) in commits.iter().enumerate().filter(|(_, commit)| commit.time >= ORDER_FROM) {
        for own in &commit.changed {
            let path = match own.strip_suffix(FIRST) {
                Some(folder) => format!("{folder}{FILE}"),
                None => own.replace(FIRST_OF_ROWS, ROWS),
            };
            if path == *own || kind(&path).is_none() {
                continue;
            }
            let earlier = commits[..i].iter().rev().map(|one| one.hash.as_str()).chain([base]);
            let before: Vec<String> = earlier.map(|revision| at(repo, revision, &path)).collect();
            let (known, now) = (at(repo, &format!("{}^", commit.hash), own), at(repo, &commit.hash, own));
            wrong.extend(wrong_runs(&path, &known, &now, &before).map(|what| (commit.hash.clone(), what)));
        }
    }
    let Some(last) = commits.last() else { return wrong };
    let mut added: BTreeMap<&str, (BTreeSet<&str>, &str)> = BTreeMap::new();
    for commit in commits.iter().filter(|commit| commit.time >= ORDER_FROM) {
        for Change { path, added: names, .. } in &commit.examples {
            let (all, by) = added.entry(path).or_default();
            all.extend(names.iter().map(String::as_str));
            *by = &commit.hash;
        }
    }
    for (path, (names, hash)) in added {
        let (now, runs) = (at(repo, &last.hash, path), at(repo, &last.hash, &first_runs_of(path)));
        let there: BTreeSet<String> = of_file(path, &now).into_iter().map(|one| one.name).collect();
        let runs = first_runs(&runs);
        let has: BTreeSet<&str> = runs.iter().flat_map(|run| run.names.iter().copied()).collect();
        let left: Vec<&str> =
            names.into_iter().filter(|name| there.contains(*name) && !has.contains(name)).collect();
        let may_have = if kind(path) == Some(Kind::Rows) { FEW } else { 0 };
        if left.len() > may_have {
            let what = format!(
                "brings examples of `{}` and nobody has written down how the program answered them the first time, {}. `cargo xtask conformance` does that in {} (spec 006 FR17, DEC-27)",
                called(path),
                some(&left),
                first_runs_of(path)
            );
            wrong.push((hash.to_string(), what));
        }
    }
    wrong
}

/// A file with examples that a suite is about to ask for, with those that the newest main has not.
pub struct ToBeAsked {
    path: String,
    new: Vec<One>,
}

/// The files with the examples of a suite, as they are here. Nobody may ask the program for what no commit has: whoever has seen the answer writes that down.
pub fn to_be_asked(repo: &Repo, folder: &str, suite: &str) -> Result<Vec<ToBeAsked>> {
    let pattern = match suite.rsplit('/').next() {
        Some("examples") => format!("{folder}spec-data/*/*/{FILE}"),
        Some("programs") => format!("{folder}{ROWS}*.txt"),
        _ => return Ok(Vec::new()),
    };
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let listed = git(&["ls-files", "--cached", "--others", "--exclude-standard", "--", &pattern])?;
    let base = repo.merge_base()?;
    let mut found = Vec::new();
    for path in listed.lines().collect::<BTreeSet<_>>() {
        let Some(kind) = kind(path) else { continue };
        // One that was taken out is listed until a commit says so.
        let Ok(text) = std::fs::read_to_string(repo.path(path)) else { continue };
        let of = |revision: &str| changes(&[(path, at(repo, revision, path), text.clone())]).remove(0);
        let here = of("HEAD");
        let only_here: Vec<&str> = here.added.iter().chain(&here.others).map(String::as_str).collect();
        let may_have = if kind == Kind::Rows { FEW } else { 0 };
        ensure!(
            only_here.len() <= may_have,
            "no commit has these examples of `{}` as they are here, {}. They are committed by themselves, and then the program is asked for them (spec 006 FR17, DEC-27)",
            called(path),
            some(&only_here)
        );
        let new: BTreeSet<String> = of(&base).added.into_iter().collect();
        let is_new = |one: &One| new.contains(&one.name) && !here.added.contains(&one.name);
        let new = of_file(path, &text).into_iter().filter(is_new).collect();
        found.push(ToBeAsked { path: path.to_string(), new });
    }
    Ok(found)
}

/// Write down how those went of which no file says so yet, by the log of the run. What is written down stays as it is, whatever comes later.
pub fn write_first_runs(repo: &Repo, files: &[ToBeAsked], log: &Log) -> Result<()> {
    for ToBeAsked { path, new } in files {
        let own = first_runs_of(path);
        let known = std::fs::read_to_string(repo.path(&own)).unwrap_or_default();
        if let Some(text) = with_first_runs(&known, called(path), new, log) {
            let file = repo.path(&own);
            std::fs::create_dir_all(file.parent().context("a file is in a directory")?)?;
            std::fs::write(&file, text).with_context(|| format!("writing {own}"))?;
            println!("{own} says how the new examples went the first time");
        }
    }
    Ok(())
}

/// The same file with the run of those that it doesn't have; none when nobody asked for one of these. Of those that passed it has the names alone, for these are many.
fn with_first_runs(known: &str, of: &str, new: &[One], log: &Log) -> Option<String> {
    let runs = first_runs(known);
    let has: BTreeSet<&str> = runs.iter().flat_map(|run| run.names.iter().copied()).collect();
    let ends: BTreeMap<&str, (Status, &str)> =
        log.runs.iter().map(|run| (run.test.as_str(), (run.status, run.why.as_str()))).collect();
    let of = |one: &One| ends.get(format!("{of}/{}", one.name).as_str()).copied();
    let ran: Vec<(&One, (Status, &str))> = new
        .iter()
        .filter(|one| !has.contains(one.name.as_str()))
        .filter_map(|one| Some((one, of(one)?)))
        .collect();
    if ran.is_empty() {
        return None;
    }
    let (passed, others): (Vec<_>, Vec<_>) = ran.iter().partition(|(_, (status, _))| *status == Status::Pass);
    let all: Vec<&One> = ran.iter().map(|(one, _)| *one).collect();
    let mut out = if known.is_empty() { HEAD.to_string() } else { known.to_string() };
    let _ =
        writeln!(out, "\n{}: {} of {} passed", number_of(&all), grouped(passed.len()), grouped(ran.len()));
    let mut line = String::new();
    for (one, _) in passed {
        if line.len() + one.name.len() > 180 {
            let _ = writeln!(out, " {line}");
            line.clear();
        }
        line.push(' ');
        line.push_str(&one.name);
    }
    if !line.is_empty() {
        let _ = writeln!(out, " {line}");
    }
    for (one, (status, why)) in others {
        let why = why.split_whitespace().collect::<Vec<_>>().join(" ");
        let _ = writeln!(out, "  {} {}: {why}", one.name, status.name());
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use conformance::Mode;
    use conformance::{Logged, Ran};

    use super::*;
    use crate::commits;
    use crate::repo::Scratch;

    const PATH: &str = "subprojects/rust/spec-data/rust-reference/1/examples.txt";
    const ROWS_OF: &str = "subprojects/rust/tests/programs/macros.txt";

    fn examples(answers: &[(&str, &str)]) -> String {
        let of = |(ask, says): &(&str, &str)| {
            format!("macro.{ask}/1\n  {{\"check\":\"{ask}\"}}\n    text {{\"says\":\"{says}\"}}\n")
        };
        answers.iter().map(of).collect()
    }

    fn log(runs: &[(&str, Status)]) -> Log {
        let of = |(test, status): &(&str, Status)| Logged {
            test: test.to_string(),
            mode: Mode::Only,
            status: *status,
            why: if *status == Status::Pass { String::new() } else { "it says\nno".into() },
            steps: None,
            seconds: 0.0,
            megabytes: None,
        };
        let ran = Ran { slices: vec![], origin: String::new(), steps: 1, left: 0 };
        Log { ran, runs: runs.iter().map(of).collect() }
    }

    fn change(path: &str, before: &str, now: &str) -> Change {
        changes(&[(path, before.to_string(), now.to_string())]).remove(0)
    }

    /// spec 006 FR17, DEC-27: an example that is gone, or of which somebody says something else, is one whose commit says why. One that only has another name, or stands in another file, or has the answer of one more program, is the same.
    #[test]
    fn an_example_that_is_another_one_says_why() {
        let before = examples(&[("a", "ok"), ("b", "ok"), ("c", "no")]);
        let now = examples(&[("a", "ok"), ("b", "no"), ("d", "ok")]);
        let changed = change(PATH, &before, &now);
        assert_eq!(
            (&changed.added[..], &changed.others[..]),
            (&["macro.d/1/1".to_string()][..], &["macro.b/1/1".to_string(), "macro.c/1/1".into()][..])
        );
        let wrong = |lines: &[&str]| {
            let lines: Vec<String> = lines.iter().map(ToString::to_string).collect();
            wrong_order(std::slice::from_ref(&changed), &lines, false)
        };
        let found = wrong(&[]);
        assert!(
            found.len() == 1 && found[0].contains("or changes what they say, 2: macro.b/1/1, macro.c/1/1"),
            "{found:?}"
        );
        for right in [
            &[
                "rust-reference:macro.b/1: `rustc` is right",
                "rust-reference:macro.c/1/1: it asks for two things",
            ][..],
            &["rust-reference:macro.*: 2 examples: they were written with the answers in view"],
        ] {
            assert_eq!(wrong(right), [""; 0], "{right:?}");
        }
        for (line, count) in [
            ("rust-reference:macro.b/1", 2),
            ("rust-reference:macro.b: it was wrong", 1),
            ("rust-reference:macro.*: 41 examples: they were", 1),
            ("fls:macro.*: 2 examples: they were", 1),
        ] {
            assert_eq!(wrong(&[line]).len(), count, "{line}");
        }
        // Its sentence has another number, and one more program was asked, or another version of it.
        let renamed = before.replace("macro.a/1", "macro.a/2");
        assert_eq!(change(PATH, &before, &renamed).others, [""; 0]);
        let asked = |version: &str, says: &str| {
            let with =
                before.replacen("\"ok\"}\n", &format!("\"ok\"}}\n    rustc {{\"says\":\"{says}\"}}\n"), 1);
            format!("asked rustc {version}\n{with}")
        };
        assert_eq!(change(PATH, &before, &asked("1.101.0", "ok")).others, [""; 0]);
        assert_eq!(change(PATH, &asked("1.101.0", "ok"), &asked("1.102.0", "no")).others, [""; 0]);
        assert_eq!(change(PATH, &asked("1.101.0", "ok"), &asked("1.101.0", "no")).others.len(), 1);
        // A row stands in another file now. `|` can stand in a program, too.
        let head = "# <name> | <edition> | <what rustc says> | <the program>\n";
        let row = |name: &str, says: &str| format!("{name} | 2024 | {says} | fn f() {{ 1 | 2 }}\n");
        let (rows, other) = (ROWS_OF, "subprojects/rust/tests/programs/names.txt");
        let moved = [
            (rows, format!("{head}{}", row("a", "ok")), head.to_string()),
            (other, head.into(), format!("{head}{}", row("a", "ok"))),
        ];
        assert!(changes(&moved).iter().all(|change| change.others.is_empty()));
        assert_eq!(
            change(rows, &format!("{head}{}", row("a", "ok")), &format!("{head}{}", row("a", "error")))
                .others,
            ["a"]
        );
        assert_eq!(changes(&[("subprojects/rust/spec-data/a/1/marks.txt", String::new(), "a".into())]), []);
    }

    /// spec 006 FR17, DEC-27: examples come before the Lean, in a commit of their own. A row or two stand beside the repair that they are about.
    #[test]
    fn examples_come_before_the_lean() {
        let all = change(PATH, "", &examples(&[("a", "ok")]));
        assert_eq!(wrong_order(std::slice::from_ref(&all), &[], false), [""; 0]);
        assert!(
            wrong_order(&[all], &[], true)[0]
                .contains("brings 1 examples of `rust-reference` and changes Lean")
        );
        let rows = |count: usize| {
            let rows: String = (0..count).map(|i| format!("r{i} | 2024 | fn f{i}() {{}}\n")).collect();
            wrong_order(
                &[change(ROWS_OF, "", &format!("# <name> | <edition> | <the program>\n{rows}"))],
                &[],
                true,
            )
            .len()
        };
        assert_eq!([rows(FEW), rows(FEW + 1)], [0, 1]);
    }

    /// spec 006 FR17, DEC-27: the program of a part isn't asked for examples that no commit has, and its first answers are written down with the number of what was asked, so that whoever lands them sees what somebody has changed afterwards. On Jan 2 2027, 41 of 308 examples for Rust had been changed with its
    /// answers in view, and the number that was told was the one after that.
    #[test]
    fn the_first_run_is_written_down() {
        let scratch = Scratch::new("first-runs");
        let repo = &scratch.0;
        scratch.commit(&[("a.txt", Some("a")), (".gitignore", Some("target/"))], "Begin");
        scratch.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        let write = |path: &str, text: &str| {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let asked = || to_be_asked(repo, "subprojects/rust/", "rust/examples");
        let first = examples(&[("a", "ok"), ("b", "ok"), ("c", "no")]);
        write(PATH, &first);
        let why = asked().err().map(|why| why.to_string()).unwrap_or_default();
        assert!(
            why.contains("no commit has these examples of `rust-reference` as they are here, 3: macro.a/1/1"),
            "{why}"
        );
        scratch.commit(&[(PATH, Some(&first))], "Bring examples");
        let ran = [("a", Status::Pass), ("b", Status::Fail), ("c", Status::Pass)];
        let ran: Vec<(String, Status)> =
            ran.iter().map(|(name, end)| (format!("rust-reference/macro.{name}/1/1"), *end)).collect();
        let ran: Vec<(&str, Status)> = ran.iter().map(|(name, end)| (name.as_str(), *end)).collect();
        write_first_runs(repo, &asked().unwrap(), &log(&ran)).unwrap();
        let own = "subprojects/rust/spec-data/rust-reference/1/first-runs.txt";
        let text = std::fs::read_to_string(repo.path(own)).unwrap();
        assert!(
            text.contains(": 2 of 3 passed\n  macro.a/1/1 macro.c/1/1\n  macro.b/1/1 fail: it says no\n"),
            "{text}"
        );
        assert_eq!(first_runs(&text)[0].names, ["macro.a/1/1", "macro.c/1/1", "macro.b/1/1"]);
        // A second run says nothing more, whatever comes now.
        write_first_runs(repo, &asked().unwrap(), &log(&[("rust-reference/macro.b/1/1", Status::Pass)]))
            .unwrap();
        assert_eq!(std::fs::read_to_string(repo.path(own)).unwrap(), text);
        let wrong = || {
            let all = commits::since(repo, "origin/main").unwrap();
            let all: Vec<Commit> = all.into_iter().map(|one| Commit { time: ORDER_FROM, ..one }).collect();
            wrong_first_runs(repo, "origin/main", &all)
        };
        // Until it is in a commit, nobody else sees it.
        assert!(
            wrong().len() == 1
                && wrong()[0]
                    .1
                    .contains("nobody has written down how the program answered them the first time, 3"),
            "{:?}",
            wrong()
        );
        scratch.commit(&[(own, Some(&text))], "Write the first run down");
        assert_eq!(wrong(), []);
        // An example with another answer was not what was asked then.
        let tip = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        scratch.git(&["reset", "--quiet", "--hard", "origin/main"]);
        let later = examples(&[("a", "ok"), ("b", "no"), ("c", "no")]);
        scratch.commit(&[(PATH, Some(&later)), (own, Some(&text))], "Bring all at once");
        assert!(
            wrong().len() == 1
                && wrong()[0].1.contains("no commit before it has them as they were asked then, 3"),
            "{:?}",
            wrong()
        );
        // What is on main already was asked long ago.
        scratch.git(&["reset", "--quiet", "--hard", &tip]);
        scratch.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        assert_eq!((wrong(), asked().unwrap()[0].new.len()), (vec![], 0));
    }
}
