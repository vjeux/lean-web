//! The rules on commits (spec 002 FR7, FR11, FR15, FR17; spec 004 FR5): each names what it serves, a fix says
//! what else was looked at and brings a test, an added expectation is explained, somebody else has read it, and what is
//! handed over says how far each requirement is.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail};
use conformance::Expectations;

use crate::citations::{self, Item};
use crate::diff::{self, Added};
use crate::repo::{self, Repo};
use crate::specs::{self, Entry, Spec};
use crate::tree::{Finding, Tree};
use crate::{examples, gates, generate, layout, same};

/// One commit of a branch.
#[derive(Clone, Debug, Default)]
pub struct Commit {
    pub hash: String,
    pub message: String,
    pub parents: usize,
    /// The files it changes.
    pub changed: Vec<String>,
    pub added: Vec<Added>,
    /// How many more runs its expectations files list than those of the commit before it.
    pub expected: usize,
    /// When it was made, in seconds since 1970.
    pub time: u64,
    /// When somebody has written what it has: whoever takes it to another base makes it anew, and this stays.
    pub written: u64,
    /// Whether somebody else has written it than who has made this commit of it: a contributor's change, which a lane brings here.
    pub is_from_outside: bool,
    /// Who has written it and who has made the commit, each as `Name <address>`.
    pub author: String,
    pub committer: String,
    /// The theorems that a row of a spec asked for with `TODO` before it and names as proved now, by the names that the `TODO` had.
    pub proved: Vec<String>,
    /// How many lines of Lean it adds, and how many it takes out.
    pub lean: (usize, usize),
    /// What it does to the files of examples.
    pub examples: Vec<examples::Change>,
}

/// Whether a file is Lean of a library that somebody writes, and no program.
pub fn is_lean_by_hand(path: &str) -> bool {
    path.ends_with(".lean") && layout::inside(path, "lean/").is_some() && !path.contains("/Gen/")
}

/// The commits a branch adds to `base`, oldest first.
pub fn since(repo: &Repo, base: &str) -> Result<Vec<Commit>> {
    let range = format!("{base}..HEAD");
    let log = repo::output(repo.command("git").args([
        "log",
        "--reverse",
        "--format=%h%x00%p%x00%ct%x00%at%x00%ae%x00%ce%x00%an <%ae>%x00%cn <%ce>%x00%B%x01",
        &range,
    ]))?;
    let mut commits = Vec::new();
    for entry in log.split('\u{1}').map(str::trim_start).filter(|e| !e.is_empty()) {
        let mut parts = entry.splitn(9, '\0');
        let mut next = || parts.next().context("reading the commit log");
        let (hash, parents) = (next()?.to_string(), next()?);
        let time = next()?.parse().context("reading a commit's time")?;
        let written = next()?.parse().context("reading when a commit was written")?;
        let is_from_outside = next()? != next()?;
        let (author, committer) = (next()?.to_string(), next()?.to_string());
        let message = next()?.trim().to_string();
        let show = ["show", "--format=", "--name-only", "--no-renames", "-z", &hash];
        let changed = repo::output(repo.command("git").args(show))?;
        let changed: Vec<String> =
            changed.split('\0').filter(|path| !path.is_empty()).map(str::to_string).collect();
        let added = diff::added(repo, &["show", "--format=", &hash])?;
        let expected = expected(repo, &hash, &added)?;
        let parents = parents.split_whitespace().count();
        let proved = proved(repo, &hash, &changed)?;
        let lean = lines_of_lean(repo, &hash)?;
        let examples = examples::of_commit(repo, &hash, &changed);
        commits.push(Commit {
            hash,
            message,
            parents,
            changed,
            added,
            expected,
            time,
            written,
            is_from_outside,
            author,
            committer,
            proved,
            lean,
            examples,
        });
    }
    Ok(commits)
}

/// How many lines of Lean a commit adds, and how many it takes out.
fn lines_of_lean(repo: &Repo, hash: &str) -> Result<(usize, usize)> {
    let show = ["show", "--format=", "--numstat", "--no-renames", hash, "--", "*.lean"];
    let mut all = (0, 0);
    for line in repo::output(repo.command("git").args(show))?.lines() {
        let mut cells = line.split('\t').map(|cell| cell.parse::<usize>().unwrap_or_default());
        all.0 += cells.next().unwrap_or_default();
        all.1 += cells.next().unwrap_or_default();
    }
    Ok(all)
}

/// Who may have written and made a commit (spec 002 FR9): the one name that the project's history has. A contributor's change keeps its author when one of the project brings it, which the coordinator does.
const WHO: &str = "Christopher Chedeau <vjeuxx@gmail.com>";

/// How the address of a contributor ends, which hides where they work.
const OF_A_CONTRIBUTOR: &str = "@users.noreply.github.com>";

/// What is wrong with who has written or made the commits since `base`, each with its commit.
pub fn of_people_since(repo: &Repo, base: &str) -> Result<Vec<String>> {
    let range = format!("{base}..HEAD");
    let format = "--format=%h%x00%an <%ae>%x00%cn <%ce>%x00%(trailers:key=Lane,valueonly,separator=%x2C)";
    let log = repo::output(repo.command("git").args(["log", format, &range]))?;
    let mut found = Vec::new();
    for line in log.lines().filter(|line| !line.is_empty()) {
        let [hash, author, committer, lanes] = line.splitn(4, '\0').collect::<Vec<_>>()[..] else {
            bail!("reading the commit log")
        };
        let message = lanes.split(',').map(|lane| format!("Lane: {}\n", lane.trim())).collect();
        let commit =
            Commit { author: author.into(), committer: committer.into(), message, ..Commit::default() };
        found.extend(of_people(&commit).map(|why| format!("commit {hash} {why}")));
    }
    Ok(found)
}

/// What is wrong with who has written or made a commit. What is there is not said, for it may be what no file and no message may have.
fn of_people(commit: &Commit) -> Option<String> {
    let is_contributor = commit.author.ends_with(OF_A_CONTRIBUTOR)
        && labelled(&commit.message, "Lane:").iter().any(|lane| lane == "coordinator");
    match (commit.author == WHO || is_contributor, commit.committer == WHO) {
        (true, true) => None,
        (false, _) => Some(format!(
            "has an author who is not `{WHO}`: write it again with `git commit --amend --reset-author` and `git config user.email vjeuxx@gmail.com` (spec 002 FR9); a contributor's change keeps its author in a commit with `Lane: coordinator`"
        )),
        (true, false) => Some(format!(
            "was made by somebody who is not `{WHO}`: write it again with `git commit --amend --no-edit` after `git config user.name` and `user.email` (spec 002 FR9)"
        )),
    }
}

/// How many runs a commit adds to the expectations. The lines say it only together: when one test of a
/// directory passes, many lines replace one and nothing is added.
fn expected(repo: &Repo, commit: &str, added: &[Added]) -> Result<usize> {
    let files: BTreeSet<&str> =
        added.iter().map(|line| line.path.as_str()).filter(|path| is_expectations(path)).collect();
    let at = |revision: &str, path: &str| -> Result<Expectations> {
        // A new file, and one of an older format, had nothing.
        let text = repo::output(repo.command("git").args(["show", &format!("{revision}:{path}")]));
        Ok(text.ok().and_then(|text| Expectations::read(&text).ok()).unwrap_or_default())
    };
    files.into_iter().map(|path| Ok(at(commit, path)?.added(&at(&format!("{commit}^"), path)?))).sum()
}

/// The theorems that a commit takes out of what is to be done: before it a row of a verification plan had `TODO <name>`, and behind it the same requirement names a theorem that ends so. That
/// each of these is there and proved is what `spec-check` and the build say.
fn proved(repo: &Repo, commit: &str, changed: &[String]) -> Result<Vec<String>> {
    let is_a_spec =
        |path: &&String| layout::inside(path, "specs/").is_some_and(|inside| inside.ends_with("/spec.md"));
    let mut proved = Vec::new();
    for path in changed.iter().filter(is_a_spec) {
        let at = |revision: &str| {
            let text = repo::output(repo.command("git").args(["show", &format!("{revision}:{path}")]));
            // A new spec asked for nothing before.
            Tree { files: BTreeMap::from([(path.clone(), text.unwrap_or_default())]), binary: Vec::new() }
        };
        proved.extend(proved_between(&at(&format!("{commit}^")), &at(commit)));
    }
    Ok(proved)
}

fn proved_between(before: &Tree, now: &Tree) -> Vec<String> {
    let rows = |tree: &Tree| -> BTreeMap<(u16, u16), Vec<Entry>> {
        let specs = specs::read(tree).0;
        let rows = specs.values().flat_map(|spec| spec.rows.iter().map(|row| (spec.number, row)));
        let mut found: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (spec, row) in rows {
            let all = row.entries.iter().chain(&row.explained).cloned();
            found.entry((spec, row.requirement)).or_default().extend(all);
        }
        found
    };
    let (before, now) = (rows(before), rows(now));
    let mut proved = Vec::new();
    for (at, entries) in &before {
        let has = now.get(at).map(Vec::as_slice).unwrap_or_default();
        for entry in entries {
            let Entry::Todo(what) = entry else { continue };
            let name = what.strip_prefix("theorem ").unwrap_or(what).trim();
            let is_it = |own: &Entry| matches!(own, Entry::Theorem(theorem) if theorem == name || theorem.ends_with(&format!(".{name}")));
            if !name.is_empty() && has.iter().any(is_it) && !has.contains(entry) {
                proved.push(name.to_string());
            }
        }
    }
    proved
}

/// Whether the branch starts at the newest main branch this checkout knows.
pub fn is_rebased(repo: &Repo) -> Result<bool> {
    repo::run(repo.command("git").args(["merge-base", "--is-ancestor", "origin/main", "HEAD"]))
}

pub fn check(commits: &[Commit], specs: &BTreeMap<u16, Spec>) -> Vec<Finding> {
    let mut findings = Vec::new();
    for commit in commits {
        let mut find =
            |message: String| findings.push(Finding::new(&format!("commit {}", commit.hash), 0, message));
        if commit.parents > 1 {
            find("is a merge: rebase the branch on main instead (spec 002 FR15)".to_string());
            continue;
        }
        if let Some(why) = of_people(commit) {
            find(why);
        }
        let cited = citations::citations(&commit.message);
        for citation in &cited {
            let spec = specs.get(&citation.spec);
            if !spec.is_some_and(|s| citation.item.is_none_or(|item| s.has(item))) {
                let item = citation.item.map_or(String::new(), |item| format!(" {item}"));
                find(format!("cites spec {:03}{item}, which does not exist", citation.spec));
            }
        }
        if !cited.iter().any(|c| c.item.is_some()) {
            find("names no requirement it serves: `spec NNN FR<n>` (spec 002 FR15)".to_string());
        }
        if is_fix(&commit.message) {
            if !has_line(&commit.message, "Sweep:") {
                find("is a fix without a `Sweep:` line: what else was looked at, and what was fixed (spec 002 FR7)".to_string());
            }
            if !commit.added.iter().any(adds_a_test) {
                find("is a fix that adds no test citing a requirement (spec 002 FR7)".to_string());
            }
        }
        let of_examples: Vec<examples::Change> =
            commit.examples.iter().filter(|change| change.counts(commit.written)).cloned().collect();
        if commit.written >= examples::ORDER_FROM {
            let has_lean = commit.changed.iter().any(|path| is_lean_by_hand(path));
            let lines = labelled(&commit.message, "Example:");
            examples::wrong_order(&of_examples, &lines, has_lean).into_iter().for_each(&mut find);
        }
        if commit.expected > 0 && !explains_expectations(&commit.message) {
            find(format!(
                "adds {} runs to the expectations without an `Expectations:` line that says why and names a requirement or DIFFERENCES.md (spec 004 FR5)",
                commit.expected
            ));
        }
    }
    findings
}

/// Commits made from Dec 29 2026, 00:00 UTC, say who has read them and how far the requirements are. Those of the day
/// before did not know.
const READ_FROM: u64 = 1_798_502_400;

/// From Dec 31 2026, 10:00 UTC, a line about a reader has a form that is held to what its commit changes. One from before says it in words, to people.
const READERS_FROM: u64 = 1_798_711_200;

/// When the newest commit here was made.
pub fn newest(repo: &Repo) -> Result<u64> {
    let time = repo::output(repo.command("git").args(["show", "--no-patch", "--format=%ct", "HEAD"]))?;
    time.trim().parse().with_context(|| format!("`{}` is no time", time.trim()))
}

/// From Dec 29 2026, 06:00 UTC, a name in a verification plan is whole and fits one test or theorem only, a theorem there cites
/// its requirement (spec 005 FR14), and no hand-off says that a requirement is complete whose row still has a `TODO`.
pub const WHOLE_FROM: u64 = 1_798_524_000;

/// The files that have who has read which marks (`units::marks`).
const READINGS: &str = "readings.txt";

/// Whether a commit has signatures and nothing else: somebody says there of units that another one wrote that they are right, or of mutations that nobody can tell them from the original (`same.rs`), which the record of these counts. It is a reading itself, so that
/// nobody has to read it again, and it builds no requirement (spec 006 FR14, `Second-reading:`).
pub fn is_a_reading(commit: &Commit) -> bool {
    let of_mutations = |path: &str| {
        let own = path.strip_prefix("tests/measured/").and_then(|own| own.split_once('/'));
        own.filter(|(_, file)| [same::FILE, "mutations.toml"].contains(file))
            .map(|(entry, _)| entry.to_string())
    };
    let is_signed = |entry: &str| commit.changed.contains(&same::file(entry));
    let is_one = |path: &String| {
        path.rsplit('/').next() == Some(READINGS) && path.contains("spec-data/")
            || of_mutations(path).is_some_and(|entry| is_signed(&entry))
    };
    !commit.changed.is_empty()
        && commit.changed.iter().all(is_one)
        && has_line(&commit.message, "Second-reading:")
}

/// Whether a commit has nothing but what generators write (spec 003 FR8). Nobody has to read it, for a landing holds these files to their generators, and somebody has read those.
fn is_generated(commit: &Commit) -> bool {
    !commit.changed.is_empty() && commit.changed.iter().all(|path| generate::is_generated(path))
}

/// What a commit says of its reader when there is none yet, or none of all of it: it lands, and somebody reads it on `main` (spec 002 FR11, spec 006 DEC-23).
const NOBODY_YET: &str = "nobody yet";

/// Whether a line about a reader says that somebody still has to read it. What else is in it is a remark, in brackets.
fn is_nobody_yet(text: &str) -> bool {
    without_remarks(text).trim() == NOBODY_YET
}

/// Whether a commit says itself that somebody still has to read it.
pub fn waits_for_a_reader(message: &str) -> bool {
    labelled(message, "Read-by:").iter().any(|text| is_nobody_yet(text))
}

/// What lands says who else has read it, or that nobody has yet, and what ran on exactly this commit and what did not (spec 002
/// FR11): each commit has `Read-by: <lane>`, which is held to what it changes, or `Read-by: nobody yet`, and the last one `Ran:` and `Not-run:` too. One that only signs what others wrote is itself the
/// reading, and one that a program has written needs none.
pub fn check_read(commits: &[Commit], lanes: &BTreeSet<String>) -> Vec<Finding> {
    let mut findings = Vec::new();
    for (i, commit) in commits.iter().enumerate().filter(|(_, commit)| commit.time >= READ_FROM) {
        let labels: &[&str] =
            if i + 1 == commits.len() { &["Read-by:", "Ran:", "Not-run:"] } else { &["Read-by:"] };
        let needs_no_reader = is_a_reading(commit) || is_generated(commit);
        let labels: Vec<&&str> =
            labels.iter().filter(|label| !needs_no_reader || **label != "Read-by:").collect();
        let says = |label: &str| {
            has_line(&commit.message, label) || label == "Read-by:" && waits_for_a_reader(&commit.message)
        };
        for label in labels.into_iter().filter(|label| !says(label)) {
            let message = match labelled(&commit.message, label).first() {
                Some(text) => format!("says `{label} {text}`, which says nothing yet (spec 002 FR11)"),
                None => format!("has no `{label}` line, and cannot land without it (spec 002 FR11)"),
            };
            findings.push(Finding::new(&format!("commit {}", commit.hash), 0, message));
        }
        if commit.time >= READERS_FROM && !needs_no_reader && says("Read-by:") {
            let wrong = unread(commit, lanes).into_iter();
            findings.extend(wrong.map(|what| Finding::new(&format!("commit {}", commit.hash), 0, what)));
        }
    }
    findings
}

/// Who has read a commit or some of its files.
#[derive(Debug, PartialEq, Eq)]
struct Reader {
    lane: String,
    /// Those that they have read, as `xtask/landing.toml` names files, or a directory with `/` behind it; none for all of it.
    paths: Vec<String>,
}

impl Reader {
    /// One of a line: `crypto`, `crypto, all of it` or `crypto: subprojects/net/lean/**, docs/`.
    fn of(text: &str, lanes: &BTreeSet<String>) -> std::result::Result<Reader, String> {
        let text = text.trim();
        let end = text.find(|c: char| !(c.is_ascii_lowercase() || c == '-')).unwrap_or(text.len());
        let (lane, rest) = text.split_at(end);
        if !lanes.contains(lane) {
            let word = text.split_whitespace().next().unwrap_or_default();
            return Err(format!("`{}` is no lane of xtask/lanes.toml", word.trim_end_matches([',', ':'])));
        }
        let paths = match rest.split_at(rest.len().min(1)) {
            ("", _) => Vec::new(),
            (",", rest) if rest.trim_start().starts_with("all of it") => Vec::new(),
            (":", rest) if !rest.trim().is_empty() => {
                let own =
                    rest.split(|c: char| c == ',' || c.is_whitespace()).map(|path| path.trim_matches('`'));
                own.filter(|path| !path.is_empty()).map(str::to_string).collect()
            }
            _ => return Err(format!("nobody but a person can say what {lane} has read of it")),
        };
        Ok(Reader { lane: lane.to_string(), paths })
    }

    fn has_read(&self, path: &str) -> bool {
        self.paths.is_empty() || self.paths.iter().any(|own| is_below(own, path))
    }
}

/// Whether a path is one that a pattern means: `docs/**`, or a directory `docs/` for all in it.
fn is_below(pattern: &str, path: &str) -> bool {
    if pattern.ends_with('/') { path.starts_with(pattern) } else { gates::matches(pattern, path) }
}

/// What stands in brackets, which is for people.
fn without_remarks(text: &str) -> String {
    let mut depth = 0_usize;
    let mut left = String::new();
    for c in text.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            _ if depth == 0 => left.push(c),
            _ => {}
        }
    }
    left
}

/// Whether a line about a reader says that something was not read.
pub fn is_a_part(text: &str) -> bool {
    // The name of a file can have any of these in it, and says nothing.
    let is_a_path = |word: &&str| word.contains('/') || word.trim_end_matches([',', ';', '.']).contains('.');
    let words = text
        .split_whitespace()
        .filter(|word| !is_a_path(word))
        .map(|word| word.trim_matches(|c: char| !c.is_alphanumeric()).to_lowercase());
    let words = format!(" {} ", words.collect::<Vec<_>>().join(" "));
    let says = |what: &&str| words.contains(&format!(" {what} "));
    ["but for", "all but", "except", "excepting", "a part of", "nobody", "not read"].iter().any(says)
}

/// What is wrong with what a commit says of its readers: a line that no program can hold to it, and the files that no other lane has read. A lane that has written something is no reader of it; but what
/// somebody from outside has written, who is in no lane, is read by the lane that brings it here. Signatures are readings themselves, and what a generator writes is held to it. A commit that says itself that
/// somebody still has to read it can leave files open, and its other lines are held to what it changes all the same.
pub fn unread(commit: &Commit, lanes: &BTreeSet<String>) -> Vec<String> {
    const FORMS: &str = "`Read-by: <lane>` says that this lane has read all of it, `Read-by: <lane>: <path>, <directory>/, …` that it has read these, and `Read-by: nobody yet` that somebody still has to, on `main`; a remark stands in brackets (spec 002 FR11)";
    const SHOWN: usize = 4;
    let mut wrong = Vec::new();
    let mut readers = Vec::new();
    let says_something = |line: &&String| !is_placeholder(line) && !is_nobody_yet(line);
    for line in labelled(&commit.message, "Read-by:").iter().filter(says_something) {
        if is_a_part(line) {
            wrong.push(format!("says `Read-by: {line}`: somebody has to read the rest. {FORMS}"));
            continue;
        }
        let without = without_remarks(line);
        for own in without.split(';').filter(|own| !own.trim().is_empty()) {
            match Reader::of(own, lanes) {
                Ok(reader) => readers.push(reader),
                Err(why) => wrong.push(format!("says `Read-by: {line}`: {why}. {FORMS}")),
            }
        }
    }
    if !wrong.is_empty() {
        return wrong;
    }
    for path in readers.iter().flat_map(|reader| &reader.paths) {
        if !commit.changed.iter().any(|own| is_below(path, own)) {
            wrong.push(format!(
                "says that somebody has read `{path}`, and changes no such file (spec 002 FR11)"
            ));
        }
    }
    if waits_for_a_reader(&commit.message) {
        return wrong;
    }
    let own = labelled(&commit.message, "Lane:");
    let is_another = |reader: &&Reader| commit.is_from_outside || !own.contains(&reader.lane);
    let others: Vec<&Reader> = readers.iter().filter(is_another).collect();
    if others.is_empty() {
        let lane = own.join(", ");
        wrong.push(format!(
            "says that only {lane} has read it, whose own it is: another lane has to (spec 002 FR11)"
        ));
        return wrong;
    }
    let needs_one = |path: &&String| !generate::is_generated(path) && !is_a_signature(path);
    let left: Vec<&str> = commit
        .changed
        .iter()
        .filter(needs_one)
        .filter(|path| !others.iter().any(|reader| reader.has_read(path)))
        .map(String::as_str)
        .collect();
    if !left.is_empty() {
        let shown = left.iter().take(SHOWN).copied().collect::<Vec<_>>().join(", ");
        let more = if left.len() > SHOWN { ", …" } else { "" };
        wrong.push(format!(
            "changes {} files that no other lane has read: {shown}{more}. {FORMS}",
            left.len()
        ));
    }
    wrong
}

/// Whether a commit says that this lane has read what it changes of a file: some changes are for the coordinator to see, whoever else has read them.
pub fn is_read_by(commit: &Commit, lane: &str, path: &str) -> bool {
    let lanes = [lane.to_string()].into();
    labelled(&commit.message, "Read-by:").iter().filter(|line| !is_a_part(line)).any(|line| {
        let without = without_remarks(line);
        without.split(';').filter_map(|own| Reader::of(own, &lanes).ok()).any(|reader| reader.has_read(path))
    })
}

/// Whether a file has who has read what.
fn is_a_signature(path: &str) -> bool {
    path.rsplit('/').next() == Some(READINGS) && (path.contains("spec-data/") || path.contains("/src/"))
}

/// Who has read a commit, by its message; nobody when its line says so, or nothing yet.
pub fn read_by(message: &str) -> Vec<String> {
    let is_nobody = |text: &String| text.split_whitespace().next().is_some_and(|word| word == "nobody");
    let lines = labelled(message, "Read-by:").into_iter();
    lines.filter(|text| !is_placeholder(text) && !is_nobody(text)).collect()
}

/// What a message says in its lines with this label. Such a line goes on in the indented ones below it.
pub fn labelled(message: &str, label: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let mut is_open = false;
    for line in message.lines() {
        match (line.strip_prefix(label), found.last_mut()) {
            (Some(rest), _) => {
                found.push(rest.trim().to_string());
                is_open = true;
            }
            (None, Some(last)) if is_open && line.starts_with([' ', '\t']) => {
                last.push(' ');
                last.push_str(line.trim());
            }
            _ => is_open = false,
        }
    }
    found
}

/// What is handed over says how far each requirement is that a subject of its commits names (spec 002 FR17): the last commit
/// of a hand-off has the line `Requirements: spec 062 FR5: complete`, or `partial, <what is missing>`, or `unsupported,
/// <the section>`. A landing can have several hand-offs, so the lines that count for a commit are its own, or those of the
/// next one that has any. A commit that changes only specs and pages builds nothing, and asks for none. Commits from before the
/// rule was checked do not have to, and what they say has no form. What is complete has nothing in its row that is still to be
/// built.
pub fn check_requirements(commits: &[Commit], specs: &BTreeMap<u16, Spec>) -> Vec<Finding> {
    let requirements = |text: &str| -> BTreeSet<(u16, u16)> {
        let of = |citation: &citations::Citation| match citation.item {
            Some(Item::Requirement(number)) => Some((citation.spec, number)),
            _ => None,
        };
        citations::citations(text).iter().filter_map(of).collect()
    };
    let mut findings = Vec::new();
    let mut said = BTreeSet::new();
    for commit in commits.iter().rev() {
        let mut find =
            |message: String| findings.push(Finding::new(&format!("commit {}", commit.hash), 0, message));
        let lines = labelled(&commit.message, "Requirements:");
        if !lines.is_empty() {
            said.clear();
        }
        for line in &lines {
            let (named, status) = line.split_once(':').unwrap_or((line, ""));
            let (word, what) = status.split_once(',').unwrap_or((status, ""));
            let is_said = match word.trim() {
                "complete" => what.trim().is_empty(),
                "partial" | "unsupported" => !what.trim().is_empty(),
                _ => false,
            };
            if !is_said && commit.time >= READ_FROM {
                find(format!(
                    "says `{line}`: a requirement is `complete`, `partial, <what is missing>` or `unsupported, \
                     <section>` (spec 002 FR17)"
                ));
            }
            let named = requirements(named);
            for (spec, number) in
                named.iter().filter(|_| word.trim() == "complete" && commit.time >= WHOLE_FROM)
            {
                if let Some(what) = specs.get(spec).and_then(|spec| to_be_built(spec, *number)) {
                    find(format!(
                        "says that spec {spec:03} FR{number} is complete, and its row still has `{what}`: it is \
                         partial, or the row is out of date (spec 002 FR17)"
                    ));
                }
            }
            said.extend(named);
        }
        let is_of_pages = commit.changed.iter().all(|path| path.ends_with(".md"));
        if commit.time < READ_FROM || is_of_pages || is_a_reading(commit) {
            continue;
        }
        let named = requirements(commit.message.lines().next().unwrap_or_default());
        for (spec, number) in named.difference(&said) {
            find(format!(
                "names spec {spec:03} FR{number}, and its hand-off does not say how far that is: its last commit has \
                 the line `Requirements: spec {spec:03} FR{number}: …` (spec 002 FR17)"
            ));
        }
    }
    findings
}

/// The first thing that the verification plan says is still to be built for a requirement.
fn to_be_built(spec: &Spec, requirement: u16) -> Option<String> {
    let rows = spec.rows.iter().filter(|row| row.requirement == requirement);
    rows.flat_map(|row| row.entries.iter().chain(&row.explained)).find_map(|entry| match entry {
        Entry::Todo(what) => Some(format!("TODO {what}").trim_end().to_string()),
        _ => None,
    })
}

/// A commit is a fix when its subject says so, or when it has the lines a fix has.
fn is_fix(message: &str) -> bool {
    let subject = message.lines().next().unwrap_or_default().to_lowercase();
    let mut words = subject.split(|c: char| !c.is_alphanumeric());
    words.any(|word| matches!(word, "fix" | "fixes" | "fixed" | "bug" | "bugs"))
        || has_line(message, "Sweep:")
        || has_line(message, "Soundness-Fix:")
}

/// A line that starts with `label` and says something.
fn has_line(message: &str, label: &str) -> bool {
    labelled(message, label).iter().any(|text| !is_placeholder(text))
}

/// Whether a line says nothing yet: it is empty, or has what a template puts where something is to be filled in.
fn is_placeholder(text: &str) -> bool {
    let is_mark = |word: &str| {
        let name = word.strip_prefix('@').and_then(|rest| rest.split_once('@')).map(|(name, _)| name);
        name.is_some_and(|name| {
            !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
    };
    let whole = text.trim().trim_end_matches(['.', ':', '!', '?', '…', '-']).trim();
    let is_open = |word: &&str| whole.eq_ignore_ascii_case(word);
    whole.is_empty()
        || ["todo", "tbd", "fixme", "xxx", "x", "nobody", "nobody yet", "none yet", "not yet"]
            .iter()
            .any(is_open)
        || whole.starts_with('<') && whole.ends_with('>')
        || text.split_whitespace().any(is_mark)
}

/// A line that starts the comment of a test, in Rust or in Lean.
fn adds_a_test(added: &Added) -> bool {
    let text = added.text.trim_start();
    let comment = match added.path.rsplit('.').next() {
        Some("rs") => text.strip_prefix("///"),
        Some("lean") => text.strip_prefix("/--"),
        _ => None,
    };
    comment.is_some_and(|c| c.trim_start().starts_with("spec ") && !citations::citations(c).is_empty())
}

fn is_expectations(path: &str) -> bool {
    layout::inside(path, "tests/expectations/").is_some() && path.ends_with(".txt")
}

fn explains_expectations(message: &str) -> bool {
    // The reason can go on over the lines below its first.
    let reason = message.split("Expectations:").nth(1).unwrap_or_default();
    let reason = reason.split("\n\n").next().unwrap_or_default().replace('\n', " ");
    reason.contains("DIFFERENCES.md") || citations::citations(&reason).iter().any(|c| c.item.is_some())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPEC: &str = "**ID**: `901-demo` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · \
        **Owner**: demo · **Builds on**: none\n## Requirements\n- **FR1 — One.** It MUST hold.\n";

    /// spec 006 FR14: a theorem is proved when the row that said `TODO` names it, by its whole name or the end of it: not one that is there beside the `TODO`, one that nobody asked for, or one that
    /// another requirement names.
    #[test]
    fn a_theorem_that_was_to_do_is_proved_now() {
        let with = |rows: &[(u16, &str)]| {
            let requirements: String =
                rows.iter().map(|(n, _)| format!("- **FR{n} — One.** It MUST hold.\n")).collect();
            let rows: String = rows.iter().map(|(n, cell)| format!("| FR{n} | {cell} | proof |\n")).collect();
            let text = format!(
                "**ID**: `901-demo` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: demo · **Builds on**: none\n## Requirements\n{requirements}\
                 ## Verification plan\n| Requirement | Verification | Level |\n|---|---|---|\n{rows}"
            );
            Tree { files: BTreeMap::from([("specs/901-demo/spec.md".to_string(), text)]), binary: Vec::new() }
        };
        let of = |before: &[(u16, &str)], now: &[(u16, &str)]| proved_between(&with(before), &with(now));
        let asked = [(1, "`a_test`; `TODO b_holds`; `TODO theorem A.c`")];
        assert_eq!(of(&asked, &[(1, "`a_test`; `theorem A.b_holds`; `TODO theorem A.c`")]), ["b_holds"]);
        assert_eq!(of(&asked, &[(1, "`theorem A.c`; `theorem b_holds`")]), ["b_holds", "A.c"]);
        for nothing in [
            &asked[..],
            &[(1, "`a_test`; `TODO theorem A.c`")],
            &[(1, "`theorem A.b_holds`; `TODO b_holds`; `TODO theorem A.c`")],
            &[(1, "`theorem A.other_b_holds`; `TODO theorem A.c`")],
            &[(1, "`b_holds`; `TODO theorem A.c`")],
            &[(1, "`TODO theorem A.c`"), (2, "`theorem A.b_holds`")],
        ] {
            assert_eq!(of(&asked, nothing), [""; 0], "{nothing:?}");
        }
        assert_eq!(of(&[], &[(1, "`theorem A.b_holds`")]), [""; 0]);
    }

    /// What is wrong with one commit that adds one line to each of `files`; `§` stands for `spec`.
    fn findings(message: &str, files: &[(&str, &str)]) -> Vec<String> {
        findings_with(message, files, 0)
    }

    /// The same, when it adds this many runs to the expectations.
    fn findings_with(message: &str, files: &[(&str, &str)], expected: usize) -> Vec<String> {
        let (specs, _) = specs::read(&Tree::of(&[("specs/901-demo/spec.md", SPEC)]));
        let line = |(path, text): &(&str, &str)| Added {
            path: path.to_string(),
            line: 1,
            text: text.replace('§', "spec"),
        };
        let commit = Commit {
            hash: "abc".into(),
            message: message.replace('§', "spec"),
            parents: 1,
            changed: files.iter().map(|(path, _)| path.to_string()).collect(),
            added: files.iter().map(line).collect(),
            expected,
            time: 0,
            written: 0,
            is_from_outside: false,
            author: WHO.to_string(),
            committer: WHO.to_string(),
            proved: Vec::new(),
            lean: (0, 0),
            examples: vec![],
        };
        check(&[commit], &specs).into_iter().map(|f| f.message).collect()
    }

    /// spec 002 FR9: a commit is written and made by the project's one name, or it keeps a contributor's address that hides where they work when the coordinator brings their change. A refusal does
    /// not say the address that it refuses.
    #[test]
    fn only_the_projects_name_writes_commits() {
        let of = |author: &str, committer: &str, lane: &str| {
            let message = format!("A\n\nLane: {lane}\nRead-by: nobody yet\nRan: all\nNot-run: nothing");
            let commit = Commit { author: author.into(), committer: committer.into(), ..commit(&message, 0) };
            of_people(&commit)
        };
        let outside = "Someone <1+someone@users.noreply.github.com>";
        assert_eq!(of(WHO, WHO, "pdf"), None);
        assert_eq!(of(outside, WHO, "coordinator"), None);
        for (author, committer, lane) in [
            ("Someone <someone@work.example>", WHO, "pdf"),
            ("Christopher Chedeau <someone@work.example>", WHO, "pdf"),
            ("Someone <vjeuxx@gmail.com>", WHO, "pdf"),
            (outside, WHO, "pdf"),
            (WHO, "Someone <someone@work.example>", "coordinator"),
            (outside, outside, "coordinator"),
        ] {
            let why = of(author, committer, lane).unwrap_or_else(|| panic!("{author} {committer} {lane}"));
            assert!(!why.contains("someone") && !why.contains("Someone"), "{why}");
        }
    }

    fn commit(message: &str, time: u64) -> Commit {
        let (hash, message) = ("abc".into(), message.into());
        let (changed, added, is_from_outside) = (vec![], vec![], false);
        Commit {
            hash,
            message,
            parents: 1,
            changed,
            added,
            expected: 0,
            time,
            written: time,
            is_from_outside,
            author: WHO.to_string(),
            committer: WHO.to_string(),
            proved: Vec::new(),
            lean: (0, 0),
            examples: vec![],
        }
    }

    fn lanes() -> BTreeSet<String> {
        ["parser", "crypto", "net", "coordinator"].map(str::to_string).into()
    }

    /// spec 002 FR11: whoever is said to have read a commit is another lane than the one that wrote it, and has read each file that it changes. What was not read is told, whether a line leaves it out or
    /// says so in words.
    #[test]
    fn a_reader_is_held_to_what_a_commit_changes() {
        let files =
            ["subprojects/net/lean/Net/Tls/A.lean", "subprojects/net/crates/net/src/main.rs", "docs/a.md"];
        let of = |lines: &str, changed: &[&str], is_from_outside: bool| -> Vec<String> {
            let changed = changed.iter().map(ToString::to_string).collect();
            let message = format!("A\n\nLane: net\n{lines}\nRan: all\nNot-run: nothing");
            let own = Commit { changed, is_from_outside, ..commit(&message, READERS_FROM) };
            check_read(&[own], &lanes()).into_iter().map(|finding| finding.message).collect()
        };
        let none: Vec<String> = Vec::new();
        for lines in [
            "Read-by: crypto",
            "Read-by: crypto, all of it before it was built",
            "Read-by: crypto (every line; it built nothing)",
            "Read-by: crypto: subprojects/net/, `docs/a.md`",
            "Read-by: crypto: subprojects/net/lean/** (beside the RFCs); parser: subprojects/net/crates/**,\n  docs/*.md",
            "Read-by: crypto: subprojects/net/\nRead-by: net\nRead-by: parser: docs/",
        ] {
            assert_eq!(of(lines, &files, false), none, "{lines}");
        }
        // The name of a file says nothing of what was left out.
        let named = ["spec-data/wasm-js-api/1/bulk-exceptions.notation", "docs/except.md"];
        assert_eq!(
            of(
                "Read-by: crypto: spec-data/wasm-js-api/1/bulk-exceptions.notation, `docs/except.md`",
                &named,
                false
            ),
            none
        );
        for (lines, expected) in [
            ("Read-by: nobody yet; crypto is asked", "somebody has to read the rest"),
            ("Read-by: crypto, all but the tests", "somebody has to read the rest"),
            ("Read-by: crypto: docs/a.md; except the tests", "somebody has to read the rest"),
            ("Read-by: somebody", "`somebody` is no lane"),
            ("Read-by: crypto and parser", "nobody but a person can say what crypto has read"),
            ("Read-by: crypto, the changed Lean", "nobody but a person can say what crypto has read"),
            ("Read-by: crypto:", "nobody but a person can say what crypto has read"),
            (
                "Read-by: crypto: subprojects/net/, docs/a.md, docs/b.md",
                "`docs/b.md`, and changes no such file",
            ),
            ("Read-by: net, all of it", "only net has read it, whose own it is"),
            (
                "Read-by: crypto: subprojects/net/lean/",
                "changes 2 files that no other lane has read: subprojects/net/crates",
            ),
            (
                "Read-by: crypto: subprojects/net/; net: docs/",
                "changes 1 files that no other lane has read: docs/a.md",
            ),
        ] {
            assert_refused(&of(lines, &files, false), expected);
        }
        // What somebody from outside has written is read by the lane that brings it.
        assert_eq!(of("Read-by: net, all of it", &files, true), none);
        // Signatures say themselves who has read something, and what is generated is held to its generator.
        let with =
            [files[0], "subprojects/net/spec-data/a/1/readings.txt", "subprojects/net/lean/Net/Gen/A.lean"];
        assert_eq!(of("Read-by: crypto: subprojects/net/lean/Net/Tls/", &with, false), none);
        // Commits from before say it in words.
        let old = commit(
            "A\n\nLane: net\nRead-by: crypto, the changed Lean\nRan: all\nNot-run: nothing",
            READERS_FROM - 1,
        );
        assert!(check_read(&[old], &lanes()).is_empty());
    }

    /// spec 002 FR11, spec 006 FR10: what works lands before anybody else has read it, when it says so itself; one that says nothing of its readers does not. What some have read of it is held to what it
    /// changes as in any other, and nothing else can be left open that way.
    #[test]
    fn what_nobody_has_read_says_so() {
        let of = |lines: &str| -> Vec<String> {
            let changed = ["docs/a.md", "docs/b.md"].map(str::to_string).into();
            let message = format!("A\n\nLane: net\n{lines}\nRan: all\nNot-run: nothing");
            let own = Commit { changed, ..commit(&message, READERS_FROM) };
            check_read(&[own], &lanes()).into_iter().map(|finding| finding.message).collect()
        };
        for lines in [
            "Read-by: nobody yet",
            "Read-by: nobody yet (crypto has it beside the RFCs)",
            "Read-by: crypto: docs/a.md\nRead-by: nobody yet",
        ] {
            assert_eq!(of(lines), [""; 0], "{lines}");
            assert!(waits_for_a_reader(&format!("A\n\n{lines}")), "{lines}");
        }
        assert!(!waits_for_a_reader("A\n\nRead-by: crypto (nobody yet of the tests)"));
        assert_refused(
            &of("Read-by: crypto: docs/a.md"),
            "changes 1 files that no other lane has read: docs/b.md",
        );
        assert_refused(
            &of("Read-by: crypto: docs/c.md\nRead-by: nobody yet"),
            "`docs/c.md`, and changes no such file",
        );
        assert_refused(&of("Requirements: spec 002 FR11: complete"), "has no `Read-by:` line");
        assert_refused(&of("Read-by: nobody"), "says `Read-by: nobody`, which says nothing yet");
        let open = "B\n\nRead-by: nobody yet\nRan: nobody yet\nNot-run: nothing";
        assert_refused(
            &check_read(&[commit(open, READERS_FROM)], &lanes())
                .into_iter()
                .map(|finding| finding.message)
                .collect::<Vec<_>>(),
            "says `Ran: nobody yet`, which says nothing yet",
        );
    }

    /// spec 002 FR11, FR17, spec 006 FR14: a commit that only signs units of another lane is a reading: nobody has to have read it, and it says nothing of a
    /// requirement. With anything else in it, or without saying whose units these are, it is one like any other.
    #[test]
    fn a_commit_of_signatures_is_a_reading() {
        let of = |message: &str, changed: &[&str]| {
            let changed = changed.iter().map(ToString::to_string).collect();
            let commit = Commit { changed, ..commit(message, READ_FROM) };
            let findings = [
                check_read(std::slice::from_ref(&commit), &lanes()),
                check_requirements(std::slice::from_ref(&commit), &BTreeMap::new()),
            ];
            findings.concat().into_iter().map(|finding| finding.message).collect::<Vec<_>>()
        };
        let signs = "Read WGSL (spec 004 FR25)\n\nSecond-reading: wgsl\nRan: nothing\nNot-run: the check";
        let (readings, marks) = (
            "subprojects/shaders/spec-data/wgsl/1/readings.txt",
            "subprojects/shaders/spec-data/wgsl/1/marks.txt",
        );
        assert_eq!(of(signs, &[readings]), [""; 0]);
        assert_eq!(of(signs, &[readings, marks]).len(), 2);
        // Those of mutations (spec 004 FR13), with the record that counts them.
        let [same, record] = ["same", "mutations"].map(|name| format!("tests/measured/wgsl/{name}.toml"));
        assert_eq!(of(signs, &[&same, &record]), [""; 0]);
        assert_eq!(of(signs, &[&record]).len(), 2);
        assert_eq!(of(signs, &[&same, "tests/measured/wgsl/shaders/node.toml"]).len(), 2);
        assert_eq!(of(signs, &["subprojects/codecs/crates/codecs-notation/src/readings.txt"]).len(), 2);
        assert_eq!(of(&signs.replace("Second-reading: wgsl\n", ""), &[readings]).len(), 2);
        assert_eq!(of("Read WGSL\n\nSecond-reading: wgsl", &[readings]).len(), 2);
    }

    /// spec 002 FR11, spec 006 FR11: what lands says who has read each commit, and of the last one what ran on it and
    /// what did not. Commits from before the rule was checked do not have to.
    #[test]
    fn what_lands_was_read() {
        let found = |messages: &[&str], time| -> Vec<String> {
            let commits: Vec<Commit> = messages.iter().map(|message| commit(message, time)).collect();
            check_read(&commits, &lanes()).into_iter().map(|finding| finding.message).collect()
        };
        let (read, tip) = ("A\n\nRead-by: parser", "B\n\nRead-by: parser\nRan: all of it\nNot-run: nothing");
        assert_eq!(found(&[read, tip], READ_FROM), Vec::<String>::new());
        assert_eq!(found(&["A", "B"], READ_FROM - 1), Vec::<String>::new());
        assert_refused(&found(&["A", tip], READ_FROM), "has no `Read-by:` line");
        assert_eq!(found(&[read, read], READ_FROM).len(), 2);
        assert_refused(
            &found(&["A\n\nRead-by:", tip], READ_FROM),
            "says `Read-by: `, which says nothing yet",
        );
    }

    /// spec 002 FR11: a line that says nothing yet is refused, whatever its label: what a template has where something is to be filled
    /// in, whole or in the middle of what is there, and a line without anything.
    #[test]
    fn lines_that_say_nothing_are_refused() {
        let found = |message: &str| -> Vec<String> {
            check_read(&[commit(message, READ_FROM)], &lanes())
                .into_iter()
                .map(|finding| finding.message)
                .collect()
        };
        let line = |label: &str, text: &str| -> String {
            let lines = [("Read-by:", "parser"), ("Ran:", "all of it"), ("Not-run:", "nothing")];
            let lines = lines.map(|(own, says)| format!("{own} {}", if own == label { text } else { says }));
            format!("B\n\n{}", lines.join("\n"))
        };
        for label in ["Read-by:", "Ran:", "Not-run:"] {
            assert_eq!(found(&line(label, "something")), Vec::<String>::new());
            for text in [
                "",
                "@RAN@",
                "TODO",
                "todo.",
                "…",
                "...",
                "<what ran>",
                "TBD",
                "-",
                "all steps in @TIME@ seconds",
            ] {
                let expected = format!("says `{label} {text}`, which says nothing yet");
                assert_refused(&found(&line(label, text)), &expected);
            }
        }
        for text in [
            "the suites, whose rows have a TODO",
            "nothing of <canvas>",
            "fetch browser-specs@latest",
            "a < b > c",
        ] {
            assert_eq!(found(&line("Ran:", text)), Vec::<String>::new(), "{text}");
        }
        // It goes on in the indented lines below it.
        assert_eq!(found(&line("Ran:", "\n  every step of the landing check")), Vec::<String>::new());
        assert!(!has_line("Sweep: @SWEEP@", "Sweep:") && has_line("Sweep: nothing else has it", "Sweep:"));
    }

    /// spec 002 FR17: what is handed over says for each requirement that its commits name whether it is complete, and what
    /// is missing where it is not. A landing takes several hand-offs at once.
    #[test]
    fn hand_offs_list_requirement_status() {
        let found_in = |messages: &[(&str, &str)], time| -> Vec<String> {
            let commits = messages.iter().map(|(message, path)| Commit {
                changed: vec!["specs/901-demo/spec.md".to_string(), path.to_string()],
                ..commit(&message.replace('§', "spec"), time)
            });
            let found = check_requirements(&commits.collect::<Vec<_>>(), &BTreeMap::new());
            found.into_iter().map(|finding| finding.message.replace("spec 90", "§ 90")).collect()
        };
        let found = |messages: &[&str], time| {
            found_in(&messages.iter().map(|message| (*message, "lean/A.lean")).collect::<Vec<_>>(), time)
        };
        let none: Vec<String> = Vec::new();
        let first = "Add x (§ 901 FR1, FR2)";
        let tip = "Add y (§ 902 FR3)\n\nRequirements: § 901 FR1–FR2: complete\n\
            Requirements: § 902 FR3: partial, the modes with a counter: CTR, GCM";
        assert_eq!(found(&[first, tip], READ_FROM), none);
        assert_eq!(found(&[first, "Add y (§ 902 FR3)"], READ_FROM - 1), none);
        assert_eq!(found(&[first, "Add y (§ 902 FR3)"], READ_FROM).len(), 3);
        assert_refused(
            &found(&["Add x (§ 901 FR1)"], READ_FROM),
            "names § 901 FR1, and its hand-off does not say",
        );
        // The lines of a hand-off say nothing about one before or after it.
        let next = "Add z (§ 903 FR1)\n\nRequirements: § 903 FR1: complete";
        assert_eq!(found(&[first, tip, next], READ_FROM), none);
        assert_eq!(found(&[first, tip, next, "Go on with y (§ 902 FR3)"], READ_FROM).len(), 1);
        assert_eq!(found(&["Add z (§ 903 FR1)", first, tip, next], READ_FROM).len(), 1);
        // Each says something of its own.
        for (status, is_good) in [
            ("complete", true),
            ("unsupported, §21.4.1.19", true),
            ("partial,\n  the modes with a counter", true),
            ("partial", false),
            ("partial,\nRead-by: parser", false),
            ("unsupported,", false),
            ("complete, but for x", false),
            ("done", false),
            ("", false),
        ] {
            let message = format!("Add x (§ 901 FR1)\n\nRequirements: § 901 FR1: {status}");
            assert_eq!(found(&[&message], READ_FROM).is_empty(), is_good, "{status}");
        }
        // What only describes builds nothing.
        assert_eq!(found_in(&[(first, "docs/a.md")], READ_FROM), none);
        assert_eq!(found_in(&[(first, "docs/a.md"), ("Add y (§ 902 FR3)", "a.rs")], READ_FROM).len(), 1);
    }

    /// spec 002 FR17: what a commit from before the rule says of its requirements has no form, and is refused for none.
    #[test]
    fn what_was_said_before_the_rule_has_no_form() {
        for status in ["complete for lean/Host", "complete, for one input", "partial", "done"] {
            let message =
                format!("Add x (§ 901 FR1)\n\nRequirements: § 901 FR1: {status}").replace('§', "spec");
            let of = |time| {
                let commit = Commit { changed: vec!["lean/A.lean".to_string()], ..commit(&message, time) };
                check_requirements(&[commit], &BTreeMap::new()).len()
            };
            assert_eq!((of(READ_FROM - 1), of(READ_FROM)), (0, 1), "{status}");
        }
    }

    /// spec 002 FR17: a hand-off does not say that a requirement is complete while its row names something that is still to be
    /// built, in an entry or in an explanation.
    #[test]
    fn what_is_complete_has_nothing_to_be_built() {
        let of = |row: &str, status: &str, time: u64| {
            let plan = "## Verification plan\n| Req | Verification | Level |\n|---|---|---|";
            let spec = format!("{SPEC}{plan}\n| FR1 | {row} | unit |\n");
            let (specs, _) = specs::read(&Tree::of(&[("specs/901-demo/spec.md", &spec)]));
            let message =
                format!("Add x (§ 901 FR1)\n\nRequirements: § 901 FR1: {status}").replace('§', "spec");
            let commit = Commit { changed: vec!["lean/A.lean".to_string()], ..commit(&message, time) };
            let found = check_requirements(&[commit], &specs);
            found.into_iter().map(|finding| finding.message).collect::<Vec<_>>()
        };
        let none: Vec<String> = Vec::new();
        assert_eq!(of("`xtask deps`", "complete", WHOLE_FROM), none);
        assert_refused(
            &of("`xtask deps`; `TODO xtask x`", "complete", WHOLE_FROM),
            "still has `TODO xtask x`",
        );
        assert_refused(
            &of("`xtask deps` (`TODO suite a/b`)", "complete", WHOLE_FROM),
            "still has `TODO suite a/b`",
        );
        assert_refused(&of("`TODO`", "complete", WHOLE_FROM), "still has `TODO`");
        assert_eq!(of("`xtask deps`; `TODO xtask x`", "partial, x", WHOLE_FROM), none);
        assert_eq!(of("`xtask deps`; `TODO xtask x`", "complete", WHOLE_FROM - 1), none);
    }

    fn assert_refused(found: &[String], message: &str) {
        assert!(found.len() == 1 && found[0].contains(message), "no `{message}` in {found:?}");
    }

    /// spec 002 FR15: a commit names a requirement that exists, and is not a merge.
    #[test]
    fn commits_name_what_they_serve() {
        assert_eq!(findings("Add x (§ 901 FR1)", &[]), Vec::<String>::new());
        assert_eq!(findings("Add x\n\nIt serves § 901 FR1.", &[]), Vec::<String>::new());
        assert_refused(&findings("Add x", &[]), "names no requirement");
        assert_refused(&findings("Plan § 901", &[]), "names no requirement");
        assert_refused(&findings("Add x (§ 901 FR1, FR2)", &[]), "FR2, which does not exist");
        let merge = Commit { parents: 2, ..commit("Merge", 0) };
        assert!(check(&[merge], &BTreeMap::new())[0].message.contains("is a merge"));
    }

    /// spec 002 FR7: a fix has a `Sweep:` line and adds a test that cites a requirement.
    #[test]
    fn fixes_need_a_sweep_and_a_test() {
        let swept = "Fix x (§ 901 FR1)\n\nSweep: read the other two readers; neither had it.";
        let rust = ("xtask/src/a.rs", "    /// § 901 FR1: x holds.");
        let lean = ("lean/A.lean", "/-- § 901 FR1: x holds. -/");
        assert_eq!(findings(swept, &[rust]), Vec::<String>::new());
        assert_eq!(findings(swept, &[lean]), Vec::<String>::new());
        assert_refused(&findings("Fix x (§ 901 FR1)", &[rust]), "without a `Sweep:` line");
        assert_refused(&findings("Fix x (§ 901 FR1)\n\nSweep:", &[rust]), "without a `Sweep:` line");
        assert_refused(&findings(swept, &[]), "adds no test");
        assert_refused(&findings(swept, &[("docs/a.md", "/// § 901 FR1: x holds.")]), "adds no test");
        assert_refused(&findings("Read x again (§ 901 FR1)\n\nSweep: none.", &[]), "adds no test");
        assert_eq!(findings("Add fixtures (§ 901 FR1)", &[]), Vec::<String>::new());
    }

    /// spec 004 FR5: a commit that adds an expectation says why and what explains it.
    #[test]
    fn added_expectations_are_explained() {
        let found = |message: &str, runs| findings_with(message, &[], runs);
        assert_eq!(found("Run asi (§ 901 FR1)", 0), Vec::<String>::new());
        assert_refused(&found("Run asi (§ 901 FR1)", 3), "adds 3 runs");
        assert_refused(&found("Run asi (§ 901 FR1)\n\nExpectations: not yet.", 3), "adds 3 runs");
        for why in ["no classes yet\n(§ 901 FR1).", "see DIFFERENCES.md."] {
            assert_eq!(
                found(&format!("Run asi (§ 901 FR1)\n\nExpectations: {why}"), 3),
                Vec::<String>::new()
            );
        }
    }
}
