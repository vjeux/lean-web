//! `cargo xtask words`: no words of a text that may not be here are in the repository (spec 003 FR14, DEC-9). Most texts' sentences may be
//! quoted, with their notice; those of some may not, and these are cited by their numbers only. What only such a text has, in runs of a few
//! words, is looked for in every file of the repository and in the messages of the branch. `crates/words` compares; here is which text is
//! which, by `xtask/words.toml`.
//!
//! What generators write is committed and looked at like the rest: of such a text it has numbers, names and places. A name that is made of a heading, with `_` between its words, is one word
//! here, so whoever writes a generator has to see to that.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};
use versions::{DEFAULT_SET, Version, Versions};

use crate::cli::{Args, Verdict};
use crate::programs::Programs;
use crate::repo::Repo;
use crate::test_knowledge::judged_by_the_cycle;
use crate::tree::{self, Finding, Tree};
use crate::{commits, coverage, fetch, gates, layout, processes};
use processors::in_parallel;

/// Whose words may be here, and what may be said all the same.
const LIST: &str = "xtask/words.toml";

/// The pins: titles of texts, and licenses in their own words.
const PINS: &str = "external.toml";

/// Where what only those texts have is kept, for it takes ten seconds to find.
const KEPT: &str = "target/words";

/// The crate that compares, and the inputs by which it reads PDFs.
pub const PACKAGE: &str = "words";
const NAMES: [&str; 3] = ["adobe-core14-metrics", "adobe-glyph-list", "encoding"];

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct List {
    /// By the license of a version in `external.toml`: `yes: …`, or `no: …`.
    licenses: BTreeMap<String, String>,
    /// The same for the texts of one input, whatever its license says, and for a directory of one, `<input>/<directory>`, whatever the rest is under.
    texts: BTreeMap<String, String>,
    /// What anybody would write though such a text has it too, each with why.
    turns: BTreeMap<String, String>,
    /// Files of data whose words may be here, `<input>/<file>`, which give names to values in the fields of their lines, with why: a list of these names
    /// is the file's, though a text that may not be here lists them too.
    #[serde(default)]
    values: BTreeMap<String, String>,
}

impl List {
    fn read(text: &str) -> Result<List> {
        let list: List = toml::from_str(text).with_context(|| format!("reading {LIST}"))?;
        for (name, says) in list.licenses.iter().chain(&list.texts) {
            may_be_here(says).with_context(|| format!("{LIST}: `{name}`"))?;
        }
        for (turn, why) in list.turns.iter().chain(&list.values) {
            ensure!(!why.trim().is_empty(), "{LIST}: `{turn}` has no reason");
        }
        Ok(list)
    }

    /// Whether the words of a version of an input may be here. One that nobody has decided on may not, and an Internet-Draft is decided by
    /// itself, for the notices of drafts differ while their license reads the same.
    fn may_be_here(&self, input: &str, license: &str, is_draft: bool) -> Result<bool> {
        match (self.texts.get(input), self.licenses.get(license)) {
            (Some(says), _) => may_be_here(says),
            (None, Some(says)) if !is_draft => may_be_here(says),
            _ => Ok(false),
        }
    }

    /// The directories of an input that have a line of their own, `<input>/<directory>`, each with what it says.
    fn parts_of(&self, input: &str) -> impl Iterator<Item = (&str, &str)> {
        let start = format!("{input}/");
        self.texts.iter().filter_map(move |(name, says)| Some((name.strip_prefix(&start)?, says.as_str())))
    }

    /// The innermost directory with a line of its own that a file of an input stands in, and whether the words there may be here.
    fn part_of(&self, input: &str, path: &str) -> Result<Option<(&str, bool)>> {
        let parts = self.parts_of(input).filter(|(directory, _)| is_below(path, directory));
        let part = parts.max_by_key(|(directory, _)| directory.len());
        part.map(|(directory, says)| Ok((directory, may_be_here(says)?))).transpose()
    }

    /// Whether all words of an input may be here, those too that stand in a directory with a line of its own.
    fn may_all_be_here(&self, input: &str, license: &str, is_draft: bool) -> Result<bool> {
        let parts = self.parts_of(input).map(|(_, says)| may_be_here(says)).collect::<Result<Vec<_>>>()?;
        Ok(self.may_be_here(input, license, is_draft)? && !parts.contains(&false))
    }
}

/// Whether a file of an input stands in this directory of it, or in one of that.
fn is_below(path: &str, directory: &str) -> bool {
    path.strip_prefix(directory).is_some_and(|rest| rest.starts_with('/'))
}

/// The committed list.
fn list(repo: &Repo) -> Result<List> {
    List::read(&fs::read_to_string(repo.path(LIST)).with_context(|| format!("reading {LIST}"))?)
}

/// Whether all words of an input may be here, in the version that the project goes by.
pub fn may_be_quoted(repo: &Repo, versions: &Versions, input: &str) -> Result<bool> {
    let version = versions.set(DEFAULT_SET)?.version(input)?;
    let pin =
        versions.inputs().find(|(name, _)| *name == input).and_then(|(_, own)| own.versions.get(version));
    let pin = pin.with_context(|| format!("{PINS} has no {input} {version}"))?;
    list(repo)?.may_all_be_here(input, &pin.license, is_draft(pin))
}

/// Whether a version is an Internet-Draft, by its address.
fn is_draft(pin: &Version) -> bool {
    pin.addresses().any(|address| address.contains("/draft-"))
}

/// `yes: the W3C's` or `no: the ITU's Recommendations`.
fn may_be_here(says: &str) -> Result<bool> {
    let (answer, why) = says.split_once(": ").unwrap_or((says, ""));
    ensure!(
        matches!(answer, "yes" | "no") && !why.trim().is_empty(),
        "`{says}` is neither `yes: …` nor `no: …`"
    );
    Ok(answer == "yes")
}

/// What `words keep` is asked.
#[derive(Debug, Default, Serialize)]
struct Texts {
    texts: BTreeMap<String, Vec<PathBuf>>,
    others: Vec<PathBuf>,
    names: BTreeMap<String, PathBuf>,
}

/// What `words find` is asked.
#[derive(Debug, Default, Serialize)]
struct Files {
    files: Vec<(String, String)>,
    names: Vec<String>,
    turns: Vec<String>,
    values: Vec<String>,
}

/// A line of what `words find` says.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Found {
    path: String,
    line: usize,
    text: String,
    words: String,
    turn: Option<usize>,
}

pub fn words(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))?;
    let (verdict, without) = check(repo, &base, args.flag("here"), args.flag("landing"))?;
    if let Some(without) = without {
        println!("{without}");
    }
    Ok(verdict)
}

/// The files that git has, and the messages of the commits since this one. With what it went without: a server need not keep every text, and a machine with the texts of one lane (`is_of_what_is_here`) goes without the others.
/// It judges the files that the change touches then: every other one was judged where the change starts, with every text, and here one that is missing can be where its words come from.
fn check(
    repo: &Repo,
    base: &str,
    is_of_what_is_here: bool,
    lands: bool,
) -> Result<(Verdict, Option<String>)> {
    check_with(repo, &built(repo)?, base, is_of_what_is_here, lands)
}

fn check_with(
    repo: &Repo,
    program: &Path,
    base: &str,
    is_of_what_is_here: bool,
    lands: bool,
) -> Result<(Verdict, Option<String>)> {
    let list = list(repo)?;
    let versions = Versions::load(&repo.root)?;
    let mut findings = unused(&list, &versions);
    let Read { texts, says, without, needed, nowhere } = texts(repo, &versions, &list)?;
    // Without one whose words may not be here, nobody would find them. Without one of the others, what is quoted from it can look like another's.
    ensure!(
        needed.is_empty() || is_of_what_is_here,
        "not here, and it takes every text: `cargo xtask fetch {}`, or `--here` for what these say that are here",
        needed.iter().cloned().collect::<Vec<_>>().join(" ")
    );
    let changed: Option<BTreeSet<String>> = match needed.is_empty() {
        true => None,
        false => Some(gates::changed(repo, base)?.into_iter().collect()),
    };
    findings.extend(nowhere);
    let kept = keep(repo, program, &texts, &says)?;
    let tree = Tree::load(repo)?;
    findings.extend(rules(&tree, &versions, &list)?);
    let known: BTreeSet<&str> = versions.inputs().map(|(name, _)| name).collect();
    let is_judged = |path: &String| changed.as_ref().is_none_or(|changed| changed.contains(path));
    let files = tree.files.iter().filter(|(path, _)| is_asked(path, &known) && is_judged(path));
    let mut files: Vec<(String, String)> = files.map(|(path, text)| (path.clone(), text.clone())).collect();
    let of_the_files = files.len();
    let commits = commits::since(repo, base)?.into_iter();
    files.extend(commits.map(|commit| (format!("commit {}", commit.hash), commit.message)));
    let messages = files.len() - of_the_files;
    let titles: BTreeSet<String> = versions.inputs().map(|(_, input)| input.title.clone()).collect();
    let turns: Vec<String> = list.turns.keys().cloned().collect();
    let (values, wrong) = values(&versions, &list, &needed)?;
    findings.extend(wrong);
    let asked = Files { files, names: titles.into_iter().collect(), turns: turns.clone(), values };
    let mut find = Command::new(program);
    let said = processes::answer(find.arg("find").arg(&kept), &serde_json::to_string(&asked)?);
    let mut said_turns = BTreeSet::new();
    for line in said.context("looking for words")?.lines() {
        let found: Found = serde_json::from_str(line).with_context(|| format!("`{line}`"))?;
        match found.turn {
            Some(turn) => drop(said_turns.insert(turn)),
            None => findings.push(Finding::new(&found.path, found.line, message(&found))),
        }
    }
    // The text that has a turn can be one of those that are not here, and the file that says it one that nobody looks at now.
    let is_whole = without.is_empty() && changed.is_none();
    let unneeded = turns.iter().enumerate().filter(|(i, _)| is_whole && !said_turns.contains(i));
    let unneeded = unneeded.map(|(_, turn)| {
        Finding::new(LIST, 0, format!("`[turns]`: nothing says `{turn}`, or no such text has it"))
    });
    findings.extend(judged_by_the_cycle(unneeded.into_iter(), lands));
    findings.extend(of_quotations(repo, program, &versions, &tree, base, lands)?);
    // A file in another encoding would be passed over, and nobody would know.
    for path in
        tree.binary.iter().filter(|path| path.ends_with(".md") || path.ends_with(".txt") || is_source(path))
    {
        findings.push(Finding::new(
            path,
            0,
            "is not UTF-8, so nobody can say whose words are in it (spec 003 FR14)",
        ));
    }
    let verdict = tree::report("words", &mut findings);
    let count = texts.texts.len();
    println!(
        "words: {of_the_files} files and {messages} messages against {count} texts whose words may not be here"
    );
    let what = match needed.is_empty() {
        true => "without the words of these, which are not here",
        false => {
            "without the words of these, which are not here, and only in what the change touches, so that a landing can still find some"
        }
    };
    let without = without.into_iter().chain(needed).collect::<Vec<_>>().join(", ");
    Ok((verdict, (!without.is_empty()).then(|| format!("{what}: {without}"))))
}

/// The names of values in the files of `[values]`: every field of a line but the first, which is the property or the code points, without what follows `#`. In a file of records
/// with a field on each line, as `Subtag: Latn`, they are what the fields have; of two with dots between them, as `qaa..qtz`, each is one.
/// A file that is not of a text whose words may be here, or that is not there, is refused.
/// `gone` are the inputs that nobody has here: their names are not known then.
fn values(versions: &Versions, list: &List, gone: &BTreeSet<String>) -> Result<(Vec<String>, Vec<Finding>)> {
    let (mut names, mut wrong) = (BTreeSet::new(), Vec::new());
    let set = versions.set(DEFAULT_SET)?;
    for file in list.values.keys() {
        let Some((input, path)) = file.split_once('/') else {
            wrong.push(Finding::new(LIST, 0, format!("`[values]`: `{file}` is no `<input>/<file>`")));
            continue;
        };
        let version = set.version(input)?;
        let pin =
            versions.inputs().find(|(name, _)| *name == input).and_then(|(_, own)| own.versions.get(version));
        let Some(pin) = pin else {
            wrong.push(Finding::new(LIST, 0, format!("`[values]`: {PINS} has no {input} {version}")));
            continue;
        };
        if !list.may_be_here(input, &pin.license, is_draft(pin))? {
            wrong.push(Finding::new(LIST, 0, format!("`[values]`: the words of {input} may not be here")));
            continue;
        }
        let Some(directory) = versions.if_there(input, version)? else {
            if !gone.contains(input) {
                wrong.push(Finding::new(LIST, 0, format!("`[values]`: {input} {version} is not here")));
            }
            continue;
        };
        let text = fs::read_to_string(directory.join(path)).with_context(|| format!("reading {file}"))?;
        for line in text.lines() {
            let data = line.split_once('#').map_or(line, |(data, _)| data);
            let fields: Vec<&str> = match data.split_once(": ") {
                Some((name, said)) if !name.contains([';', ' ']) => said.split("..").collect(),
                _ => data.split(';').skip(1).collect(),
            };
            names.extend(
                fields.into_iter().map(str::trim).filter(|name| !name.is_empty()).map(str::to_string),
            );
        }
    }
    Ok((names.into_iter().collect(), wrong))
}

/// Files of rules (`crates/units`) of texts whose words may be here. Where a text has one, its sentences are named by their places and not
/// quoted, so that whoever has not the text could not say what a comment is held to.
fn rules(tree: &Tree, versions: &Versions, list: &List) -> Result<Vec<Finding>> {
    let mut found = Vec::new();
    for path in tree.files.keys() {
        let (_, inside) = layout::part(path);
        let ["spec-data", input, version, "rules.txt"] = inside.split('/').collect::<Vec<_>>()[..] else {
            continue;
        };
        let pin =
            versions.inputs().find(|(name, _)| *name == input).and_then(|(_, own)| own.versions.get(version));
        let Some(pin) = pin else {
            found.push(Finding::new(path, 0, format!("{PINS} has no {input} {version}")));
            continue;
        };
        if list.may_all_be_here(input, &pin.license, is_draft(pin))? {
            let message = "is of a text whose words may be here: its sentences are quoted (spec 004 FR25)";
            found.push(Finding::new(path, 0, message));
        }
    }
    Ok(found)
}

fn message(found: &Found) -> String {
    format!(
        "has words of {}, which may not be here (spec 003 FR14): “{}”. Cite its section and say it in other words, or quote a text that may \
         be quoted. What anybody would write gets a line in `[turns]` of {LIST}",
        found.text, found.words
    )
}

/// Whether a file is one that people write: Lean, Rust, a program of `tests/`, or a list.
fn is_source(path: &str) -> bool {
    path.rsplit_once('.').is_some_and(|(_, end)| {
        ["lean", "rs", "toml", "js", "mjs", "ts", "html", "json", "case"].contains(&end)
    })
}

/// The files that are looked at. The pins have titles of texts and say their licenses, the list has what it lets pass, and a notice,
/// `spec-data/<input>/<version>/LICENSE.md`, says a text's terms word for word, which is what it is for.
fn is_asked(path: &str, inputs: &BTreeSet<&str>) -> bool {
    let (_, inside) = layout::part(path);
    let parts: Vec<&str> = inside.split('/').collect();
    let is_a_notice = matches!(parts[..], ["spec-data", input, _, "LICENSE.md"] if inputs.contains(input));
    path != PINS && path != LIST && !is_a_notice
}

/// Lines of the list that are about nothing: a license that no version has, and a text that is no input.
fn unused(list: &List, versions: &Versions) -> Vec<Finding> {
    let pins = versions.inputs().flat_map(|(_, input)| input.versions.values());
    let licenses: BTreeSet<&str> = pins.map(|pin| pin.license.as_str()).collect();
    let inputs: BTreeSet<&str> = versions.inputs().map(|(name, _)| name).collect();
    let of_licenses = list.licenses.keys().filter(|license| !licenses.contains(license.as_str()));
    let of_licenses = of_licenses.map(|license| format!("no version in {PINS} has the license `{license}`"));
    let of_texts = list.texts.keys().filter(|name| !inputs.contains(name.split('/').next().unwrap_or(name)));
    let of_texts = of_texts.map(|name| format!("{PINS} has no input `{name}`"));
    of_licenses.chain(of_texts).map(|message| Finding::new(LIST, 0, message)).collect()
}

/// The inputs whose words are looked at: every text, whether its words may be here or not. Of a suite, a program or its source nothing is
/// quoted, so nobody has to decide on its license.
pub fn inputs(repo: &Repo, versions: &Versions) -> Result<BTreeSet<String>> {
    let (list, no_text) = (list(repo)?, coverage::no_text_of_inputs(repo)?);
    let (mut found, mut wrong) = (BTreeSet::new(), BTreeSet::new());
    for (name, input) in versions.inputs() {
        for pin in input.versions.values() {
            if list.licenses.contains_key(&pin.license) || list.texts.contains_key(name) {
                found.insert(name.to_string());
            } else if !no_text.is_whole(name) {
                wrong.insert(format!("`{}`, of {name}", pin.license));
            }
        }
    }
    let wrong = wrong.into_iter().collect::<Vec<_>>().join("; ");
    ensure!(
        wrong.is_empty(),
        "{LIST} does not say whether the words of these licenses may be here (spec 003 FR14): {wrong}"
    );
    Ok(found)
}

/// The texts that are here.
#[derive(Default)]
struct Read {
    texts: Texts,
    /// Which these are, and whether their words may be here. With others, or another answer for one, there is something else to look for.
    says: String,
    /// The texts that are not here and may be gone, as their server does not keep them: nobody has looked for the words of these.
    without: BTreeSet<String>,
    /// The others that are not here, which everybody can fetch.
    needed: BTreeSet<String>,
    /// Lines of the list about a directory in which nothing is that is looked at.
    nowhere: Vec<Finding>,
}

fn texts(repo: &Repo, versions: &Versions, list: &List) -> Result<Read> {
    let no_text = coverage::no_text_of_inputs(repo)?;
    let read_ones = inputs(repo, versions)?;
    let mut read = Read::default();
    let mut there = BTreeSet::new();
    for (name, input) in versions.inputs().filter(|(name, _)| read_ones.contains(*name)) {
        for (version, pin) in &input.versions {
            let may = list.may_be_here(name, &pin.license, is_draft(pin))?;
            let Some(directory) = versions.if_there(name, version)? else {
                let may_be_gone = input.kept_for.is_some() || pin.by_hand.is_some();
                let missing = if may_be_gone { &mut read.without } else { &mut read.needed };
                missing.insert(name.to_string());
                continue;
            };
            read.says += &format!("{name} {version} {} {may}\n", pin.hash);
            for (part, says) in list.parts_of(name) {
                read.says += &format!("{name}/{part} {}\n", may_be_here(says)?);
            }
            // One of which nothing can be read is an error, and not one that has no words.
            if !may {
                read.texts.texts.entry(format!("{name} {version}")).or_default();
            }
            for path in coverage::files(&directory)? {
                let (text, may) = match list.part_of(name, &path)? {
                    Some((part, may)) => {
                        there.insert(format!("{name}/{part}"));
                        (format!("{name}/{part} {version}"), may)
                    }
                    None => (format!("{name} {version}"), may),
                };
                match may {
                    // Tests and pictures beside a text are no part of it, and what they say is no sentence of it. Of a pin with a line for a directory
                    // they count: what stands there and in its licensed part too may be here.
                    true if no_text.has(name, &path) && list.parts_of(name).next().is_none() => {}
                    true => read.texts.others.push(directory.join(path)),
                    false => read.texts.texts.entry(text).or_default().push(directory.join(path)),
                }
            }
        }
    }
    let known: BTreeSet<&str> = versions.inputs().map(|(name, _)| name).collect();
    let nowhere = list.texts.keys().filter(|name| {
        let input = name.split_once('/').map(|(input, _)| input).filter(|input| known.contains(input));
        let is_gone = |input: &str| read.without.contains(input) || read.needed.contains(input);
        input.is_some_and(|input| !there.contains(*name) && !is_gone(input))
    });
    let nowhere =
        nowhere.map(|name| format!("`{name}`: nothing that is looked at stands in such a directory"));
    read.nowhere = nowhere.map(|message| Finding::new(LIST, 0, message)).collect();
    let has_pdf =
        |files: &Vec<PathBuf>| files.iter().any(|path| path.extension().is_some_and(|end| end == "pdf"));
    if read.texts.texts.values().any(has_pdf) || has_pdf(&read.texts.others) {
        let set = versions.set(DEFAULT_SET)?;
        for name in NAMES {
            read.texts.names.insert(name.to_string(), set.directory(name)?);
        }
    }
    Ok(read)
}

/// Quotations that nobody has found in a text yet, by their files: from here they only get fewer.
const NOWHERE: &str = "xtask/quotations.toml";

/// Where the runs of words that each text has are kept, each text by itself, for nearly all stay the same from one commit to the next.
const RUNS: &str = "target/quotations";

/// What `words nowhere` is asked.
#[derive(Debug, Default, Serialize)]
struct Asked {
    quotations: Vec<Quotation>,
    sources: BTreeMap<String, Source>,
    names: BTreeMap<String, PathBuf>,
}

/// Something in quotation marks, and where it stands.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Quotation {
    path: String,
    line: usize,
    text: String,
}

/// A quotation that no text has, and the first words of it in a row that none has; nothing where each text has only some of them.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct NoText {
    quotation: Quotation,
    without: String,
}

/// The files of a text, and the name by which what it has is kept.
#[derive(Debug, Serialize)]
struct Source {
    key: String,
    files: Vec<PathBuf>,
}

/// What files of ours have in quotation marks: in the comments of Lean that somebody writes, and in the heads of entries in the notations.
fn quotations(tree: &Tree) -> Vec<Quotation> {
    let is_lean = |path: &str| path.ends_with(".lean") && !path.contains("/Gen/");
    let files: Vec<(&String, &String)> = tree
        .files
        .iter()
        .filter(|(path, _)| {
            is_lean(path) || path.ends_with(".notation") && layout::inside(path, "spec-data/").is_some()
        })
        .collect();
    let of_each = in_parallel(&files, |(path, text)| {
        let of = |line: usize, comment: &str| -> Vec<Quotation> {
            let all = units::sentences::quoted_in(comment, None).into_iter();
            all.map(|(text, _)| Quotation { path: path.to_string(), line, text }).collect()
        };
        let comments =
            || units::lean::split(text).comments.into_iter().flat_map(|own| of(own.line, &own.text));
        // What is indented there are the steps, and a line with `#` is ours.
        let is_head = |line: &str| !line.starts_with([' ', '#']);
        let heads =
            || text.lines().zip(1..).filter(|(line, _)| is_head(line)).flat_map(|(line, n)| of(n, line));
        if is_lean(path) { comments().collect::<Vec<_>>() } else { heads().collect() }
    });
    let mut all: Vec<Quotation> = of_each.into_iter().flatten().collect();
    all.sort();
    all.dedup();
    all
}

/// Quotations by their files, as the list has them.
type Listed = BTreeMap<String, Vec<String>>;

/// The list of a tree, empty where there is none.
fn listed(tree: &Tree) -> Result<Listed> {
    tree.files
        .get(NOWHERE)
        .map_or(Ok(Listed::new()), |text| toml::from_str(text).with_context(|| format!("reading {NOWHERE}")))
}

/// What the list has more than at the base: nothing may come into it, but in a commit that changes what `crates/words` sees, for that finds what was there before.
fn longer_lists(repo: &Repo, base: &str, tree: &Tree) -> Result<Vec<Finding>> {
    let at =
        |path: &str| crate::repo::output(repo.command("git").args(["show", &format!("{base}:{path}")])).ok();
    // It came with this check: before that nobody had one.
    let Some(before) = at(NOWHERE) else { return Ok(Vec::new()) };
    let changes = |commit: &commits::Commit, is_one: &dyn Fn(&str) -> bool| {
        commit.changed.iter().any(|path| is_one(path))
    };
    let sees_more = |commit: &commits::Commit| {
        changes(commit, &|path| path == NOWHERE)
            && changes(commit, &|path| path.starts_with("crates/words/src/"))
    };
    if commits::since(repo, base)?.iter().any(sees_more) {
        return Ok(Vec::new());
    }
    let before: Listed = toml::from_str(&before).with_context(|| format!("reading {NOWHERE} at {base}"))?;
    let known: Vec<&String> = before.values().flatten().collect();
    let mut findings = Vec::new();
    for (path, all) in listed(tree)? {
        // One whose file has another name now is the same.
        let new = all.iter().filter(|text| !known.contains(text));
        findings.extend(new.map(|text| {
            Finding::new(NOWHERE, 0, format!("{path}: “{text}” wasn't there at {base}, and nobody writes one in: the quotation is repaired, or loses its marks (spec 003 FR14, spec 006 DEC-26)"))
        }));
    }
    Ok(findings)
}

/// Those quotations that no text of any input has, for which nobody needs a license: the sources of programs are read, too.
fn in_no_text(
    repo: &Repo,
    program: &Path,
    versions: &Versions,
    quotations: Vec<Quotation>,
) -> Result<(Vec<NoText>, BTreeSet<String>)> {
    let own = fetch::sha256(&fs::read(program).with_context(|| format!("reading {}", program.display()))?);
    let (mut sources, mut without) = (BTreeMap::new(), BTreeSet::new());
    for (name, input) in versions.inputs().filter(|(name, _)| !is_large(name)) {
        for (version, pin) in &input.versions {
            let Some(directory) = versions.if_there(name, version)? else {
                without.insert(name.to_string());
                continue;
            };
            let key =
                fetch::sha256(format!("{own}\n{name} {version} {}", pin.hash).as_bytes())[..32].to_string();
            let files = coverage::files(&directory)?.into_iter().map(|path| directory.join(path)).collect();
            sources.insert(format!("{name} {version}"), Source { key, files });
        }
    }
    // Comments quote the project's own specs, too, which change with every commit; and a sentence as it is read where a text has a mistake, which its file of corrections says.
    let tree = Tree::load(repo)?;
    let named = ["/spec.md", "/corrections.txt"].map(|name| tree.under("", name));
    let specs: Vec<PathBuf> = named.into_iter().flatten().map(|(path, _)| repo.path(path)).collect();
    let says: Vec<String> = specs.iter().map(|path| Ok(fs::read_to_string(path)?)).collect::<Result<_>>()?;
    let key = fetch::sha256(format!("{own}\n{}", says.join("\n")).as_bytes())[..32].to_string();
    sources.insert("specs".to_string(), Source { key, files: specs });
    if quotations.is_empty() {
        return Ok((Vec::new(), without));
    }
    let place = repo.path(RUNS);
    // What is kept of other versions, and for another program, goes.
    let keys: BTreeSet<&str> = sources.values().map(|source| source.key.as_str()).collect();
    for entry in fs::read_dir(&place).into_iter().flatten().flatten() {
        if !keys.contains(entry.file_name().to_string_lossy().trim_end_matches(".found")) {
            let _ = fs::remove_file(entry.path());
        }
    }
    let is_pdf = |path: &PathBuf| path.extension().is_some_and(|end| end == "pdf");
    let mut names = BTreeMap::new();
    if sources.values().flat_map(|source| &source.files).any(is_pdf) {
        let set = versions.set(DEFAULT_SET)?;
        for name in NAMES {
            names.insert(name.to_string(), set.directory(name)?);
        }
    }
    let asked = Asked { quotations, sources, names };
    let mut ask = Command::new(program);
    let said = processes::answer(ask.arg("nowhere").arg(&place), &serde_json::to_string(&asked)?);
    let read = |line: &str| serde_json::from_str(line).with_context(|| format!("`{line}`"));
    let found = said.context("looking for quotations")?.lines().map(read).collect::<Result<_>>()?;
    Ok((found, without))
}

/// What nobody quotes, and has hundreds of megabytes: browsers and engines as they are built, compilers, and the data of all locales.
fn is_large(input: &str) -> bool {
    ["chromium", "firefox", "webkit", "spidermonkey", "javascriptcore", "lean", "zig", "go", "cldr"]
        .contains(&input)
}

/// What is wrong with the quotations of all files. Where a text is missing that anybody can fetch, one of it would look like somebody's own words: then those of the files that a change touches are only shown, and the landing, which has
/// every text, judges.
fn of_quotations(
    repo: &Repo,
    program: &Path,
    versions: &Versions,
    tree: &Tree,
    base: &str,
    lands: bool,
) -> Result<Vec<Finding>> {
    let all = quotations(tree);
    let of_all = all.len();
    let (found, gone) = in_no_text(repo, program, versions, all)?;
    println!("words: {} of {of_all} quotations are in no text", found.len());
    let Held { new: all, gone: unneeded } = not_listed(&found, &listed(tree)?);
    // A program that nobody has fetched yet is quoted nowhere.
    let texts = inputs(repo, versions)?;
    let is_needed = |name: &&str| texts.contains(*name) && !versions.may_be_gone(name);
    let needed: Vec<&str> = gone.iter().map(String::as_str).filter(is_needed).collect();
    let mut findings = Vec::new();
    if needed.is_empty() {
        findings.extend(all.into_iter().map(|(_, finding)| finding));
        // Two lanes can have repaired what they have in the list, each in a hand-off of its own, and whoever lands them is not to blame for a line that is left.
        findings.extend(judged_by_the_cycle(unneeded.into_iter(), lands));
    } else {
        let changed: BTreeSet<String> = gates::changed(repo, base)?.into_iter().collect();
        let own: Vec<Finding> =
            all.into_iter().filter(|(path, _)| changed.contains(path)).map(|(_, finding)| finding).collect();
        if !own.is_empty() {
            println!("words: no text that is here has these, and one of these could: {}", needed.join(", "));
            own.iter().for_each(|finding| println!("  {finding}"));
        }
    }
    findings.extend(longer_lists(repo, base, tree)?);
    Ok(findings)
}

/// What the list and the quotations of no text don't have in common.
struct Held {
    /// Those that the list doesn't have, each with its file.
    new: Vec<(String, Finding)>,
    /// The lines that nothing needs: a text has it now, or it stands in its file no more.
    gone: Vec<Finding>,
}

fn not_listed(nowhere: &[NoText], listed: &Listed) -> Held {
    let mut left = listed.clone();
    let mut new = Vec::new();
    for NoText { quotation: Quotation { path, line, text }, without } in nowhere {
        let own = left.entry(path.clone()).or_default();
        match own.iter().position(|one| one == text) {
            Some(at) => drop(own.remove(at)),
            None => {
                let no = match without.as_str() {
                    "" => "each text has only some of its words".to_string(),
                    without => format!("none has “{without}”"),
                };
                let what = format!(
                    "“{text}” stands in no pinned text, word for word: {no}. What is in quotation marks is a text's: `…` is for what is left out, and `[…]` for another word; what somebody says in words of his own has no marks (spec 003 FR14, \
                     spec 006 DEC-26)"
                );
                new.push((path.clone(), Finding::new(path, *line, what)));
            }
        }
    }
    let gone = left.into_iter().flat_map(|(path, all)| all.into_iter().map(move |text| (path.clone(), text)));
    let gone = gone.map(|(path, text)| {
        Finding::new(NOWHERE, 0, format!("{path} has “{text}” no more, or a text has it now: the line goes"))
    });
    Held { new, gone: gone.collect() }
}

/// The file with what only those texts have, written if it is not there. It is another one for other texts, for other files of these, and for another
/// program.
fn keep(repo: &Repo, program: &Path, texts: &Texts, says: &str) -> Result<PathBuf> {
    let own = fs::read(program).with_context(|| format!("reading {}", program.display()))?;
    let asked = serde_json::to_string(texts)?;
    let name = fetch::sha256(format!("{}\n{says}{asked}", fetch::sha256(&own)).as_bytes());
    let place = repo.path(KEPT);
    let kept = place.join(&name[..32]);
    if kept.is_file() {
        return Ok(kept);
    }
    // What was kept for others is not needed again: they are here no longer.
    let _ = fs::remove_dir_all(&place);
    fs::create_dir_all(&place).with_context(|| format!("creating {}", place.display()))?;
    let mut keep = Command::new(program);
    let said = processes::answer(keep.arg("keep").arg(&kept), &asked);
    print!("{}", said.context("reading the texts whose words may not be here")?);
    Ok(kept)
}

/// Where the plain text of PDFs is kept.
const PLAIN: &str = "target/plain";

/// A file for each of these with what that PDF says, for whoever looks for a string in it: in the PDF itself it is compressed.
pub fn plain(repo: &Repo, all: &[&Path]) -> Result<Vec<Result<PathBuf>>> {
    if all.is_empty() {
        return Ok(Vec::new());
    }
    let program = built(repo)?;
    let hash = |path: &Path| -> Result<String> {
        let bytes = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        Ok(fetch::sha256(&bytes))
    };
    let place = repo.path(PLAIN);
    fs::create_dir_all(&place).with_context(|| format!("creating {}", place.display()))?;
    let of_program = hash(&program)?;
    let versions = Versions::load(&repo.root)?;
    let of = |pdf: &&Path| -> Result<PathBuf> {
        let name = fetch::sha256(format!("{of_program}\n{}", hash(pdf)?).as_bytes());
        let kept = place.join(&name[..32]);
        if !kept.is_file() {
            let set = versions.set(DEFAULT_SET)?;
            let names = NAMES.map(|name| Ok((name, set.directory(name)?)));
            let names: BTreeMap<&str, PathBuf> = names.into_iter().collect::<Result<_>>()?;
            let mut text = Command::new(&program);
            processes::answer(text.arg("text").arg(pdf).arg(&kept), &serde_json::to_string(&names)?)
                .with_context(|| format!("reading {}", pdf.display()))?;
        }
        Ok(kept)
    };
    Ok(in_parallel(all, of))
}

/// The program that compares, built now.
fn built(repo: &Repo) -> Result<PathBuf> {
    Ok(Programs::build_these(repo, &[PACKAGE.to_string()].into())?.path(PACKAGE))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// A text that nobody may quote, and one that anybody may. They are made up here.
    const LAMPS: &str = "Every lamp of the harbour is lit before the third bell rings, and its keeper writes the hour into the green book. A \
                         keeper who sleeps pays seven shells.";
    const BOATS: &str = "A keeper who sleeps pays seven shells. No boat leaves while the tide turns.";

    const LICENSES: &str =
        "[licenses]\n\"free\" = \"yes: it says so\"\n\"all rights\" = \"no: nobody asked\"\n";

    /// A repository with these files, which pins the two texts and has them, and the commit that all of them came with.
    fn with_texts(name: &str, files: &[(&str, &str)]) -> (Scratch, String) {
        let scratch = Scratch::new(name);
        let pin = |name: &str, title: &str, license: &str| {
            let hash = "0".repeat(64);
            format!(
                "[{name}]\ntitle = \"{title}\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n\
                 files = {{ \"a.txt\" = \"https://example.com/{name}\" }}\nhash = \"sha256:{hash}\"\nlicense = \"{license}\"\n"
            )
        };
        let external = pin("lamps", "Lamps of the harbour", "all rights") + &pin("boats", "Boats", "free");
        for (path, text) in [
            ("external/lamps/1/a.txt", LAMPS),
            ("external/boats/1/a.txt", BOATS),
            (".gitignore", "external/\ntarget/\n"),
            (PINS, &external),
            ("versions.toml", "[latest]\nlamps = \"1\"\nboats = \"1\"\n"),
            ("xtask/coverage.toml", "[texts]\n[no-text]\n[left-out]\n[not-pinned]\n[runs]\n"),
            (LIST, &format!("{LICENSES}[texts]\n[turns]\n")),
        ]
        .into_iter()
        .chain(files.iter().copied())
        {
            let path = scratch.0.path(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        for name in ["lamps", "boats"] {
            let directory = scratch.0.path(format!("external/{name}/1"));
            fs::write(versions::stamp_path(&directory), format!("sha256:{}\n", "0".repeat(64))).unwrap();
        }
        let commit = scratch.commit(&[], "Pin the two texts");
        (scratch, commit)
    }

    /// Whether everything passes, and what it went without.
    fn passes(scratch: &Scratch, base: &str) -> Result<(bool, Option<String>)> {
        passes_with(scratch, base, false)
    }

    fn passes_with(
        scratch: &Scratch,
        base: &str,
        is_of_what_is_here: bool,
    ) -> Result<(bool, Option<String>)> {
        lands_with(scratch, base, is_of_what_is_here, false)
    }

    fn lands_with(
        scratch: &Scratch,
        base: &str,
        is_of_what_is_here: bool,
        lands: bool,
    ) -> Result<(bool, Option<String>)> {
        let program = built(&Repo::find()?)?;
        let (verdict, without) = check_with(&scratch.0, &program, base, is_of_what_is_here, lands)?;
        Ok((verdict == Verdict::Pass, without))
    }

    /// spec 003 FR14: words of a text that may not be here are refused in every file and in the message of a commit, and those of one that may be
    /// quoted are not. Where they may stand is in the pins, in the list and in a notice.
    #[test]
    fn words_are_of_texts_that_may_be_here() {
        let quoted = "its keeper writes the hour into the green book";
        let of = |files: &[(&str, &str)]| {
            let (scratch, base) = with_texts("words", files);
            passes(&scratch, &base).unwrap()
        };
        assert_eq!(
            of(&[("a.md", "“A keeper who sleeps pays seven shells.”"), ("b.md", "Lamps §1")]),
            (true, None)
        );
        for path in ["a.md", "lean/Ecma/A.lean", "spec-data/lamps/1/a.txt", "tests/a.js"] {
            assert_eq!(of(&[(path, quoted)]), (false, None), "{path}");
        }
        assert_eq!(of(&[("spec-data/lamps/1/LICENSE.md", quoted)]), (true, None));
        assert_eq!(of(&[("subprojects/net/spec-data/lamps/1/LICENSE.md", quoted)]), (true, None));
        for path in [
            "docs/spec-data/lamps/1/LICENSE.md",
            "spec-data/lamps/LICENSE.md",
            "spec-data/goats/1/LICENSE.md",
        ] {
            assert_eq!(of(&[(path, quoted)]), (false, None), "{path}");
        }

        // A text that is quoted has no file of rules.
        assert_eq!(of(&[("spec-data/lamps/1/rules.txt", "# 1")]), (true, None));
        assert_eq!(of(&[("spec-data/boats/1/rules.txt", "# 1")]), (false, None));
        assert_eq!(of(&[("subprojects/net/spec-data/lamps/2/rules.txt", "# 1")]), (false, None));

        let (scratch, base) = with_texts("words-message", &[]);
        scratch.commit(&[("a.md", Some("nothing"))], &format!("Say something\n\nThere, {quoted}."));
        assert!(!passes(&scratch, &base).unwrap().0);
        let after = scratch.commit(&[("a.md", Some("more"))], "Say more");
        assert!(passes(&scratch, &after).unwrap().0);
        // What is in another encoding is no text to be looked at.
        fs::write(scratch.0.path("b.md"), b"Gr\xF6\xDFe").unwrap();
        assert!(!passes(&scratch, &after).unwrap().0);
    }

    /// spec 003 FR14: a text on which nobody has decided counts as one whose words may not be here, an Internet-Draft too, whatever others with
    /// its license are; a line that is about nothing is refused; and what anybody would write passes by its line, with a reason.
    #[test]
    fn the_list_says_whose_words_may_be_here() {
        let list = |rest: &str| List::read(&format!("{LICENSES}{rest}"));
        let own = list("[texts]\na = \"yes: read\"\nb = \"no: read\"\n[turns]\n").unwrap();
        for (input, license, is_draft, may) in [
            ("c", "free", false, true),
            ("c", "all rights", false, false),
            ("c", "another", false, false),
            ("c", "free", true, false),
            ("a", "free", true, true),
            ("a", "all rights", false, true),
            ("b", "free", false, false),
        ] {
            assert_eq!(
                own.may_be_here(input, license, is_draft).unwrap(),
                may,
                "{input} {license} {is_draft}"
            );
        }
        assert!(list("[texts]\na = \"maybe: who knows\"\n[turns]\n").is_err());
        assert!(list("[texts]\na = \"yes\"\n[turns]\n").is_err());
        assert!(list("[texts]\n[turns]\n\"a b c\" = \" \"\n").is_err());

        let quoted = ("a.md", "The keeper writes the hour into the green book");
        let of = |list: &str| {
            let (scratch, base) = with_texts("words-list", &[quoted, (LIST, list)]);
            passes(&scratch, &base).map(|(passes, _)| passes)
        };
        let turns = |turn: &str| format!("{LICENSES}[texts]\n[turns]\n\"{turn}\" = \"anybody\"\n");
        assert!(of(&turns("keeper writes the hour into the green book")).unwrap());
        assert!(!of(&turns("writes the hour into the green book")).unwrap());
        assert!(
            !of(&format!(
                "{}\"seven shells\" = \"nobody\"\n",
                turns("keeper writes the hour into the green book")
            ))
            .unwrap()
        );
        assert!(of(&format!("{LICENSES}[texts]\nlamps = \"yes: asked\"\n[turns]\n")).unwrap());
        assert!(
            !of(&format!("{LICENSES}[texts]\nlamps = \"yes: asked\"\ngoats = \"no: a\"\n[turns]\n")).unwrap()
        );
        assert!(
            !of(&format!("{LICENSES}\"none\" = \"yes: a\"\n[texts]\nlamps = \"yes: asked\"\n[turns]\n"))
                .unwrap()
        );
        assert!(of("[licenses]\n\"free\" = \"yes: a\"\n[texts]\n[turns]\n").is_err());
    }

    /// spec 003 FR14: where the parts of an input are under different licenses, the line of a directory says whose words stand in it, whatever the
    /// rest is under, and the innermost one counts. One about a directory that is not there is refused.
    #[test]
    fn a_directory_can_have_a_line_of_its_own() {
        const NOTES: &str = "The old harbour had nine lamps and a wooden crane before the great storm came.";
        const CRANE: &str = "A new crane of iron was brought by the river when spring had melted the ice.";
        const BOAT: &str = "“No boat leaves while the tide turns.”";
        const LAMP: &str = "its keeper writes the hour into the green book";
        let of = |texts: &str, quoted: &str, others: &[(&str, &str)]| {
            let list = format!("{LICENSES}[texts]\n{texts}\n[turns]\n");
            let mut files = vec![(LIST, list.as_str()), ("a.md", quoted)];
            for input in ["boats", "lamps"] {
                for (path, text) in [("notes/b.txt", NOTES), ("notes/new/c.txt", CRANE)] {
                    files.push((format!("external/{input}/1/{path}").leak(), text));
                }
            }
            files.extend(others);
            let (scratch, base) = with_texts("words-parts", &files);
            passes(&scratch, &base).unwrap().0
        };
        // Both inputs have the notes: they may be here if one of them says so.
        let boats = "\"boats/notes\" = \"no: nobody says whose they are\"";
        for (texts, quoted, may) in [
            ("", NOTES, true),
            ("", LAMP, false),
            (boats, BOAT, true),
            (boats, NOTES, false),
            (boats, CRANE, false),
            (&format!("{boats}\n\"boats/notes/new\" = \"yes: it is the harbour's\""), NOTES, false),
            (&format!("{boats}\n\"boats/notes/new\" = \"yes: it is the harbour's\""), CRANE, true),
            (&format!("{boats}\n\"lamps/notes\" = \"yes: it is the harbour's\""), NOTES, true),
            (&format!("{boats}\n\"lamps/notes\" = \"yes: it is the harbour's\""), LAMP, false),
        ] {
            assert_eq!(of(texts, quoted, &[]), may, "{texts}: {quoted}");
        }
        // What is only a beginning of the name is no directory, and neither is one of an input that is not there.
        for name in ["boats/note", "boats/notes/b.txt", "boats/", "goats/notes"] {
            assert!(!of(&format!("\"{name}\" = \"yes: a\""), "nothing", &[]), "{name}");
        }
        // A text of which some words may not be here has a file of rules.
        let rules = [("spec-data/boats/1/rules.txt", "# 1")];
        assert!(of(boats, "nothing", &rules));
        assert!(!of("", "nothing", &rules));
    }

    /// spec 003 FR14: what is kept is made again when other files of the same texts count, though the texts and the program are the same.
    #[test]
    fn what_is_kept_is_of_these_files() {
        const NOTES: &str = "The old harbour had nine lamps and a wooden crane before the great storm came.";
        let files =
            [("external/boats/1/notes.txt", NOTES), ("external/lamps/1/notes.txt", NOTES), ("a.md", NOTES)];
        let (scratch, base) = with_texts("words-kept", &files);
        assert!(passes(&scratch, &base).unwrap().0);
        let table = "[texts]\n[no-text]\n\"boats/notes.txt\" = \"somebody's notes\"\n[left-out]\n[not-pinned]\n[runs]\n";
        fs::write(scratch.0.path("xtask/coverage.toml"), table).unwrap();
        assert!(!passes(&scratch, &base).unwrap().0);
    }

    /// spec 003 FR14: the names of values in a file of `[values]` pass as a list of them, but not as a sentence; and the file has to be of a text whose words
    /// may be here, and there.
    #[test]
    fn names_of_values_are_of_their_file() {
        let names = "boats; Harbour_Keeper; Green_Book\nboats; Third_Bell; Seven_Shells # its comment\nboats; Wet_Hand; Nine_Goats\n\
                     boats; Tide_Turns; Rope_Of_Bells; Old_Lamp\n";
        let listed = "| Harbour_Keeper | Green_Book | Third_Bell | Seven_Shells | Wet_Hand | Nine_Goats | Tide_Turns | Rope_Of_Bells | Old_Lamp";
        let lamps = format!("{LAMPS} {}", listed.replace('|', ""));
        let checked = |values: &str, file: &str| {
            let (scratch, _) = with_texts("words-values", &[]);
            fs::write(scratch.0.path("external/lamps/1/a.txt"), &lamps).unwrap();
            fs::write(scratch.0.path("external/boats/1/names.txt"), names).unwrap();
            fs::write(scratch.0.path(LIST), format!("{LICENSES}[texts]\n[values]\n{values}[turns]\n"))
                .unwrap();
            let base = scratch.commit(&[("Gen/Values.lean", Some(file))], "Write the values");
            passes(&scratch, &base).map(|(passes, _)| passes)
        };
        let of = |values: &str, file: &str| checked(values, file).unwrap();
        assert!(!of("", listed));
        assert!(of("\"boats/names.txt\" = \"the names of the values\"\n", listed));
        // A name that the file has not is none of its values, and then the list is found.
        let fewer = names.replace("Old_Lamp", "Older_Lamp");
        let of_fewer = |values: &str| {
            let (scratch, _) = with_texts("words-values-fewer", &[]);
            fs::write(scratch.0.path("external/lamps/1/a.txt"), &lamps).unwrap();
            fs::write(scratch.0.path("external/boats/1/names.txt"), &fewer).unwrap();
            fs::write(scratch.0.path(LIST), format!("{LICENSES}[texts]\n[values]\n{values}[turns]\n"))
                .unwrap();
            let base = scratch.commit(&[("Gen/Values.lean", Some(listed))], "Write the values");
            passes(&scratch, &base).unwrap().0
        };
        assert!(!of_fewer("\"boats/names.txt\" = \"the names of the values\"\n"));
        // The same names in records with a field on each line.
        let records: String = names
            .lines()
            .flat_map(|line| line.split('#').next().unwrap().split(';').skip(1))
            .map(|name| format!("%%\nType: boat\nName: {}\n", name.trim()))
            .collect();
        let (scratch, _) = with_texts("words-values-records", &[]);
        fs::write(scratch.0.path("external/lamps/1/a.txt"), &lamps).unwrap();
        fs::write(scratch.0.path("external/boats/1/names.txt"), records).unwrap();
        let values = "\"boats/names.txt\" = \"the names of the values\"\n";
        fs::write(scratch.0.path(LIST), format!("{LICENSES}[texts]\n[values]\n{values}[turns]\n")).unwrap();
        let base = scratch.commit(&[("Gen/Values.lean", Some(listed))], "Write the values");
        assert!(passes(&scratch, &base).unwrap().0);
        for wrong in ["\"lamps/a.txt\" = \"a text that may not be here\"\n", "\"boats\" = \"no file\"\n"] {
            assert!(!of(wrong, listed), "{wrong}");
        }
        let gone = checked("\"boats/gone.txt\" = \"not there\"\n", listed).unwrap_err();
        assert!(format!("{gone:#}").contains("reading boats/gone.txt"), "{gone:#}");
    }

    /// spec 003 FR14: without all texts nobody can say whose words are whose. One that its server does not keep may be missing, and whoever looked
    /// says so. `fetch` brings the others, those too that no other command reads.
    #[test]
    fn a_missing_text_is_said() {
        for name in ["lamps", "boats"] {
            let (scratch, base) = with_texts("words-missing", &[("a.md", "nothing")]);
            fs::remove_dir_all(scratch.0.path(format!("external/{name}"))).unwrap();
            let why = passes(&scratch, &base).unwrap_err().to_string();
            assert!(why.contains(&format!("`cargo xtask fetch {name}`")), "{why}");
            let external = fs::read_to_string(scratch.0.path(PINS)).unwrap();
            let at = external.find(&format!("[{name}]\n")).unwrap() + format!("[{name}]\n").len();
            let external = format!("{}kept-for = \"a week\"\n{}", &external[..at], &external[at..]);
            fs::write(scratch.0.path(PINS), external).unwrap();
            let (passes, without) = passes(&scratch, &base).unwrap();
            assert!(passes && without.unwrap().ends_with(&format!("not here: {name}")));
        }
        let repo = Repo::find().unwrap();
        let all = inputs(&repo, &Versions::load(&repo.root).unwrap()).unwrap();
        assert!(["ecma262", "h264", "gif89a", "rfc1951"].iter().all(|name| all.contains(*name)));
        assert!(!all.contains("chromium"));
    }

    /// spec 003 FR14, FR6: whoever has the texts of one lane is told of the words of these in what a change touches, and what the others say is named as what nobody has looked for. What was there where the change starts is no finding, for the text that
    /// may be quoted there can be one of those that are missing.
    #[test]
    fn with_few_texts_the_change_is_judged() {
        let quoted = "its keeper writes the hour into the green book";
        let (scratch, base) = with_texts("words-here", &[("old.md", quoted)]);
        let repo = &scratch.0;
        // With every text, the old file is refused, whatever a change touches.
        assert!(!passes_with(&scratch, &base, true).unwrap().0);
        fs::remove_dir_all(repo.path("external/boats")).unwrap();
        let (is_good, without) = passes_with(&scratch, &base, true).unwrap();
        assert!(is_good && without.as_ref().unwrap().ends_with(": boats"), "{without:?}");
        assert!(without.unwrap().contains("a landing can still find some"));
        scratch.commit(&[("new.md", Some("nothing"))], "Write one");
        assert!(passes_with(&scratch, &base, true).unwrap().0);
        scratch.commit(&[("new.md", Some(quoted))], "Write another");
        assert!(!passes_with(&scratch, &base, true).unwrap().0);
        assert!(passes(&scratch, &base).is_err());
        // And in a message.
        let after = scratch.commit(&[("new.md", Some("nothing"))], "Take it out");
        scratch.commit(&[], &format!("Say something\n\nThere, {quoted}."));
        assert!(!passes_with(&scratch, &after, true).unwrap().0);
    }

    /// spec 003 FR14, spec 006 DEC-26: what a comment or the head of a notation has in quotation marks is in some pinned text, word for word, or in the list of those that were there when somebody began to look, which only gets shorter.
    #[test]
    fn quotations_of_no_text_are_refused() {
        let lean = "lean/Lamp.lean";
        let of = |comment: &str, list: Option<&str>| {
            let code = format!("/-- {comment} -/\ndef lamp := 1\n");
            let mut files = vec![(lean, code.as_str())];
            files.extend(list.map(|list| (NOWHERE, list)));
            let (scratch, base) = with_texts("words-quoted", &files);
            (passes(&scratch, &base).unwrap().0, scratch, base)
        };
        let (right, wrong) =
            ("\"No boat leaves while the tide turns\"", "\"No boat leaves before the moon rises\"");
        let listed = "\"lean/Lamp.lean\" = [\n    \"No boat leaves before the moon rises\",\n]\n";
        for (comment, list, passes) in [
            (right, None, true),
            (wrong, None, false),
            (wrong, Some(listed), true),
            // A line that nothing needs goes.
            (right, Some(listed), false),
            ("No boat leaves before the moon rises", None, true),
        ] {
            assert_eq!(of(comment, list).0, passes, "{comment} {list:?}");
        }
        // In a landing that line is only said: two lanes can have repaired what they had there, each in a hand-off of its own. One that is new is refused there, too.
        let lands = |comment: &str, list: Option<&str>| {
            let (_, scratch, base) = of(comment, list);
            lands_with(&scratch, &base, false, true).unwrap().0
        };
        assert!(lands(right, Some(listed)) && !lands(wrong, None));
        // Nobody writes one in: the list is what it was where the change starts, or shorter.
        let (_, scratch, base) = of(wrong, Some(listed));
        let more = format!("{listed}\"lean/Other.lean\" = [\n    \"a lamp that somebody has made up\",\n]\n");
        scratch.commit(
            &[
                ("lean/Other.lean", Some("/-- \"a lamp that somebody has made up\" -/")),
                (NOWHERE, Some(&more)),
            ],
            "Quote",
        );
        assert!(!passes(&scratch, &base).unwrap().0);
        // But in the commit that lets the check see more.
        scratch.git(&["reset", "--quiet", "--soft", &base]);
        scratch.commit(&[("crates/words/src/quoted.rs", Some("// more"))], "See more");
        assert!(passes(&scratch, &base).unwrap().0);
        // The same in a file with another name isn't new.
        scratch.git(&["reset", "--quiet", "--hard", &base]);
        let code = fs::read_to_string(scratch.0.path(lean)).unwrap();
        scratch.commit(
            &[
                (lean, None),
                ("lean/Light.lean", Some(&code)),
                (NOWHERE, Some(&listed.replace("Lamp", "Light"))),
            ],
            "Call it another name",
        );
        assert!(passes(&scratch, &base).unwrap().0);
    }

    /// spec 003 FR14: every pinned text has a license that the committed list knows, and an Internet-Draft has a line of its own.
    #[test]
    fn the_committed_list_knows_every_text() {
        let repo = Repo::find().unwrap();
        let list = list(&repo).unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        assert_eq!(unused(&list, &versions), []);
        let texts = inputs(&repo, &versions).unwrap();
        for (name, input) in versions.inputs().filter(|(name, _)| texts.contains(*name)) {
            let is_draft = input.versions.values().any(is_draft);
            assert!(!is_draft || list.texts.contains_key(name), "{name} is an Internet-Draft");
        }
        for (name, may) in [
            ("ecma262", true),
            ("ecma262-draft", true),
            ("ecma402", false),
            ("uax31", false),
            ("unicode", true),
            ("tc39-temporal", false),
            ("tc39-defer-import-eval", true),
            ("tc39-regexp-buffer-boundaries", true),
            // Its repository names no license.
            ("tc39-import-text", false),
            // Its repository is under the MIT license, and its text says something else.
            ("tc39-intl-era-monthcode", false),
        ] {
            let input = versions.inputs().find(|(own, _)| *own == name).unwrap().1;
            let license = &input.versions.values().next().unwrap().license;
            assert_eq!(list.may_be_here(name, license, false).unwrap(), may, "{name}");
        }
        // The document of a proposal is under the W3C's license, and its description under none that the repository names.
        for (path, says) in [
            ("proposals/threads/Overview.md", Some(("proposals", false))),
            ("document/core/exec/relaxed.rst", None),
        ] {
            assert_eq!(list.part_of("wasm-threads", path).unwrap(), says, "{path}");
        }
        assert!(!may_be_quoted(&repo, &versions, "wasm-threads").unwrap());
        assert!(may_be_quoted(&repo, &versions, "wasm").unwrap());
    }
}
