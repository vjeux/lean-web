//! `cargo xtask examples`: the examples of texts, written before their Lean (spec 006 FR17). `spec-data/<text>/<version>/examples.txt` has them, `conformance::examples` says its form, and the suite
//! `<sub-project>/examples` runs them all in every landing that reaches it. This command asks the program that a sub-project names for the answers, and shows what a text has.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::examples::{self, Examples, FILE, Of, TEXT};
use conformance::{GIVEN, Log, Status, grouped};
use versions::{DEFAULT_SET, Versions};

use crate::cli::{Args, Verdict};
use crate::commits::{Commit, is_read_by};
use crate::coverage::{Listed, State, Texts};
use crate::layout::{self, Crate};
use crate::repo::{self, Repo};
use crate::tree::{self, Finding, Tree};
use crate::{clock, programs};

/// What an engine or a program does otherwise than its text (spec 004 FR26).
pub const DISAGREEMENTS: &str = "docs/disagreements.md";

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

/// Have the programs of a part asked, one after the other, which write what they say into these files.
fn ask(repo: &Repo, tree: &Tree, versions: &Versions, part: &str, files: &[PathBuf]) -> Result<()> {
    let of_part = |own: &Crate| layout::folder(own.sub_project) == part && own.metadata.examples.is_some();
    let all: Vec<Crate> = layout::all_crates(tree)?.into_iter().filter(of_part).collect();
    let [Crate { name, metadata, .. }] = &all[..] else {
        let part = if part.is_empty() { "the main project" } else { part };
        bail!("{} crates of {part} say whom to ask for examples, `[package.metadata.examples]`", all.len())
    };
    let inputs = metadata.examples.as_ref().map(|own| &own.inputs[..]).unwrap_or_default();
    ensure!(!inputs.is_empty(), "{name} names no input whose program is asked");
    for input in inputs {
        let mut command = repo::cargo(repo);
        command.args(programs::run_of(name)).args(["examples", "ask"]);
        command.arg(versions.set(DEFAULT_SET)?.directory(input)?).args(files);
        let status = command.status().context("running cargo")?;
        ensure!(status.success(), "{name} could not ask {input} ({status})");
    }
    Ok(())
}

/// What somebody has written since Jan 2 2027, 11:00 UTC, by the date of its author: examples come in a commit of their own, their first run is written down, and one that is another one later says why.
pub const ORDER_FROM: u64 = 1_798_887_600;

/// Since Jan 2 2027, 06:42 UTC, main has a program that writes first runs down. What a commit had before that had been asked for, perhaps often, and nobody can say any more how it went first.
const RECORDED_FROM: u64 = 1_798_872_120;

/// The file beside the examples of a text that says how each went when the program of its part was asked for it the first time; and where those of a part's own programs are.
const FIRST: &str = "first-runs.txt";
const FIRST_OF_ROWS: &str = "tests/first-runs/";

/// Where a part has programs of its own, a row for each: `<name> | … | <the program>`, as the first line says.
const ROWS: &str = "tests/programs/";

/// So many rows can come with the Lean that they are about, and be asked before a commit has them: whoever repairs a wrong answer has just seen it.
const FEW: usize = 10;

/// What an implementation does otherwise than its text, or than the others: a small input with what each says (spec 004 FR20), a file for each, `<text>/<name>.case` or a program of ECMA-262. They have no first runs: most come out of a comparison, which has asked our program for the input before, and a number
/// would say that nobody had. What they have to say first is what the text asks for, which nobody takes from our program.
const CASES: &str = "tests/profiles/";

/// What the programs of ECMA-262 are called, which stand in no folder of their own.
const PROGRAMS: &str = "ecma262";

/// Calls of a library that Node has, in C++ (spec 021 FR25): the pinned release answers them, and our Lean is held to that, but for the lines that a text gives, which stand in `<name>.text` beside them. They have no first runs, for a test
/// that Lean tries while it builds holds them, and no program that could write them down: the commit with the Lean says how these went.
const CALLS: &str = "crates/node-source/tests/openssl/";

/// Who says what the text asks for: a case of a text, and a program of ECMA-262.
const OF_THE_TEXT: [&str; 2] = ["standard", "test262"];

/// What a comment in front of a program says that is a part of what is asked. The others say what it is about.
const ASKED: [&str; 4] = ["// mode: ", "// parse", "// also", "// beside"];

/// From Jan 2 2027, 15:00 UTC, by the date of their author, cases come before the Lean that they are about, too.
const CASES_FROM: u64 = 1_798_902_000;

/// The head of a file of first runs.
const HEAD: &str = "# How the program of this part answered each example the first time that it was asked (spec 006 FR17, DEC-27). `cargo xtask conformance` writes this, and nobody else. The number in front of a run is\n\
                    # one of its examples as they were then: a commit before it has them, so that everybody sees what was changed after somebody had seen the answers. Of `not recorded` ones nobody has written it down:\n\
                    # whoever knows how these went writes that behind it, with the commit or the file where it stands.\n";

/// The kind of a file with examples.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Those of a text, in its `spec-data/`.
    OfText,
    Rows,
    /// One that is a file, with what each implementation says; or all of a text, as the folder that they are in.
    Case,
    /// The calls of a file, with what a text gives for some of them.
    Calls,
}

impl Kind {
    /// So many can come with the Lean that they are about.
    fn may_have(self) -> usize {
        if self == Kind::OfText { 0 } else { FEW }
    }

    /// Whether a program writes down how they went the first time.
    fn has_first_runs(self) -> bool {
        matches!(self, Kind::OfText | Kind::Rows)
    }
}

fn kind(path: &str) -> Option<Kind> {
    let is_of_a_text = layout::inside(path, "spec-data/").is_some() && path.ends_with(&format!("/{FILE}"));
    let is_rows =
        || layout::inside(path, ROWS).is_some_and(|inside| inside.ends_with(".txt") && !inside.contains('/'));
    let is_case = |inside: &str| {
        inside.is_empty()
            || inside.ends_with(['/'])
            || inside.ends_with(".js")
            || inside.ends_with(&format!(".{GIVEN}"))
    };
    if is_of_a_text {
        return Some(Kind::OfText);
    }
    if let Some(inside) = path.strip_prefix(CALLS) {
        let is_one = [".cc", ".h", ".text"].iter().any(|end| inside.ends_with(end));
        return is_one.then_some(Kind::Calls);
    }
    let is_case = || path.strip_prefix(CASES).is_some_and(is_case);
    is_rows().then_some(Kind::Rows).or_else(|| is_case().then_some(Kind::Case))
}

/// The text that a case is about, by the folder that it is in.
fn text_of_case(path: &str) -> &str {
    path.strip_prefix(CASES).and_then(|inside| inside.rsplit_once('/')).map_or(PROGRAMS, |(text, _)| text)
}

/// Whether a file is a case of `tests/profiles/`, or has calls of a library that Node has.
pub fn is_case(path: &str) -> bool {
    matches!(kind(path), Some(Kind::Case | Kind::Calls))
}

/// Whether a file has calls of a library that Node has, which are the examples of what nobody but its manual describes.
pub fn is_of_calls(path: &str) -> bool {
    kind(path) == Some(Kind::Calls)
}

/// Whether a file has the examples of a text's sentences, or how they went the first time: `spec-data/<text>/<version>/examples.txt`.
pub fn is_of_a_text(path: &str) -> bool {
    kind(path) == Some(Kind::OfText) || is_first_runs_of_a_text(path)
}

fn is_first_runs_of_a_text(path: &str) -> bool {
    layout::inside(path, "spec-data/").is_some_and(|inside| inside.ends_with(&format!("/{FIRST}")))
}

/// Whether a file has examples of what a text asks for, or says how they went the first time. A case is none of these: it says what somebody does otherwise, and has its row in `docs/disagreements.md`.
pub fn is_of_examples(path: &str) -> bool {
    !is_case(path) && kind(path).is_some()
        || layout::inside(path, FIRST_OF_ROWS).is_some()
        || is_first_runs_of_a_text(path)
}

/// What lines and runs call a file: the text, or the name of a file with rows.
fn called(path: &str) -> &str {
    let parts: Vec<&str> = path.split('/').collect();
    match kind(path) {
        Some(Kind::OfText) => parts.iter().rev().nth(2).copied().unwrap_or_default(),
        Some(Kind::Case) => text_of_case(path),
        Some(Kind::Calls) => parts.last().and_then(|name| name.split('.').next()).unwrap_or_default(),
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
        Some(Kind::Case) => of_case(path, text).into_iter().collect(),
        Some(Kind::Calls) => of_calls(path, text),
        None => Vec::new(),
    }
}

/// What a file with calls in C++ asks for: each statement, and each thing in a list between braces, `{"a", "b"}`, by the function that it is in and its place there; and of a file with what a text gives, each line, by the number that it has
/// among all that is printed. One that is there several times counts as often.
fn of_calls(path: &str, text: &str) -> Vec<One> {
    let mut times: BTreeMap<String, usize> = BTreeMap::new();
    let mut one = |asks: &str, name: String| {
        let asks = asks.split_whitespace().collect::<Vec<_>>().join(" ");
        let time = times.entry(asks.clone()).or_default();
        *time += 1;
        One { asks: format!("{asks} ({time})"), name, says: BTreeMap::new() }
    };
    if path.ends_with(".text") {
        let lines = text.lines().filter(|line| !line.starts_with('#'));
        return lines
            .filter_map(|line| line.split_once(" | "))
            .map(|(number, says)| one(says, number.trim().to_string()))
            .collect();
    }
    let chars: Vec<char> = text.chars().collect();
    let mut found = Vec::new();
    // What is open, the name of the function or the table, and the piece that is read. Two functions can have one name.
    let (mut open, mut of, mut piece) = (Vec::new(), String::new(), String::new());
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut end = |piece: &mut String, of: &str| {
        let own = std::mem::take(piece);
        if own.contains(char::is_alphanumeric) {
            let of = if of.is_empty() { "top" } else { of };
            let count = counts.entry(of.to_string()).or_default();
            *count += 1;
            found.push(one(&own, format!("{of}/{count}")));
        }
    };
    let mut i = 0;
    while i < chars.len() {
        let start = i;
        let goes_on = |what: &[char]| chars[start..].starts_with(what);
        let is_first = || chars[..start].iter().rev().take_while(|c| **c != '\n').all(|c| c.is_whitespace());
        if goes_on(&['/', '/']) || chars[i] == '#' && is_first() {
            i += chars[i..].iter().take_while(|c| **c != '\n').count();
        } else if goes_on(&['/', '*']) {
            i += 2;
            while i < chars.len() && !chars[i..].starts_with(&['*', '/']) {
                i += 1;
            }
            i += 2;
        } else if matches!(chars[i], '"' | '\'') {
            i += 1;
            while i < chars.len() && chars[i] != chars[start] {
                i += if chars[i] == '\\' { 2 } else { 1 };
            }
            i += 1;
            piece.extend(&chars[start..i.min(chars.len())]);
        } else {
            i += 1;
            match chars[start] {
                c @ ('(' | '[' | '{') => {
                    // A namespace is no function, and everything else that opens there is called by the word in front of its arguments.
                    let is_outside = open.iter().all(|other| *other == 'n');
                    let is_a_namespace = is_outside && piece.trim_start().starts_with("namespace");
                    if c == '{' && is_outside && !is_a_namespace {
                        let front = piece.split(['(', '[', '=']).next().unwrap_or_default();
                        let name = front.split_whitespace().last().unwrap_or_default();
                        of = name.trim_start_matches(['*', '&']).to_string();
                    }
                    open.push(if is_a_namespace { 'n' } else { c });
                    match c {
                        _ if is_a_namespace => piece.clear(),
                        '{' => end(&mut piece, &of),
                        _ => piece.push(c),
                    }
                }
                c @ (')' | ']' | '}') => {
                    open.pop();
                    if c == '}' {
                        end(&mut piece, &of)
                    } else {
                        piece.push(c)
                    }
                    if open.iter().all(|other| *other == 'n') && c == '}' {
                        of.clear();
                    }
                }
                // `for (a; b; c)` is one.
                ';' if !matches!(open.last(), Some('(' | '[')) => end(&mut piece, &of),
                ',' if open.last() == Some(&'{') => end(&mut piece, &of),
                c => piece.push(c),
            }
        }
    }
    end(&mut piece, &of);
    found
}

/// The case that a file is: what is asked, and what the text asks for. Everybody else says what a program does, which a comparison holds to that program.
fn of_case(path: &str, text: &str) -> Option<One> {
    let name = path.rsplit('/').next()?.rsplit_once('.')?.0.to_string();
    let (asks, blocks) = if path.ends_with(".js") {
        let text = Some(text.trim_end()).filter(|text| !text.is_empty())?;
        let (program, blocks) =
            text.strip_suffix("*/").and_then(|text| text.rsplit_once("\n/* ")).unwrap_or((text, ""));
        let mut is_top = true;
        let is_asked = |line: &&str| {
            is_top &= line.starts_with("//");
            !is_top || ASKED.iter().any(|start| line.starts_with(start))
        };
        (program.lines().filter(is_asked).collect::<Vec<_>>().join("\n"), blocks)
    } else {
        let (_, rest) = text.split_once("\n\n")?;
        let (input, blocks) = rest.split_once("\n\n")?;
        (input.to_string(), blocks)
    };
    // A line that names who says what stands behind it: `standard, chromium:`. A program can print such a line, too, so there it is one of those that are asked, or `all:`.
    let is_name = |name: &str| match path.ends_with(".js") {
        true => ["all", "v8", "spidermonkey", "javascriptcore", "test262"].contains(&name),
        false => {
            !name.is_empty()
                && name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        }
    };
    let mut says: BTreeMap<String, String> = BTreeMap::new();
    let mut whose: Option<&str> = None;
    for line in blocks.lines() {
        match line.strip_suffix(':').map(|names| names.split(", ").collect::<Vec<_>>()) {
            Some(names) if names.iter().all(|name| is_name(name)) => {
                let is_all = names == ["all"];
                whose = OF_THE_TEXT.into_iter().find(|who| is_all || names.contains(who));
                if whose.is_some() {
                    says.entry(TEXT.to_string()).or_default();
                }
            }
            _ if whose.is_some() => {
                let own = says.entry(TEXT.to_string()).or_default();
                own.push_str(line);
                own.push('\n');
            }
            _ => {}
        }
    }
    Some(One { asks, name, says })
}

/// What is asked and said in some examples, as one number.
fn number_of(all: &[&One]) -> String {
    let of = |one: &&One| -> Vec<String> {
        let says = one.says.iter().flat_map(|(who, says)| [who.clone(), says.clone()]);
        [one.name.clone(), one.asks.clone()].into_iter().chain(says).collect()
    };
    format!("{:016x}", asked::number_of(all.iter().flat_map(of)))
}

/// What is between two versions of a file with examples, or of all cases of a text.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Change {
    path: String,
    /// The names of those that are asked and were not.
    added: Vec<String>,
    /// The names of those that are gone, and of those of which somebody says something else.
    others: Vec<String>,
}

impl Change {
    /// Whether the order counts for a commit that somebody wrote then.
    pub fn counts(&self, written: u64) -> bool {
        written >= if is_case(&self.path) { CASES_FROM } else { ORDER_FROM }
    }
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
    let mut found: Vec<Change> = Vec::new();
    for change in files.iter().filter(|(path, ..)| kind(path).is_some()).map(of) {
        // Each case is a file, and the cases of a text count together; and so do calls and what a text gives for them.
        let path = match (kind(&change.path), called(&change.path)) {
            (Some(Kind::Case), PROGRAMS) => CASES.to_string(),
            (Some(Kind::Case), text) => format!("{CASES}{text}/"),
            (Some(Kind::Calls), name) => format!("{CALLS}{name}.cc"),
            _ => {
                found.push(change);
                continue;
            }
        };
        match found.iter_mut().find(|known| known.path == path) {
            Some(known) => {
                known.added.extend(change.added);
                known.others.extend(change.others);
            }
            None => found.push(Change { path, ..change }),
        }
    }
    found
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

/// Those that are new and those that are others, each once: one that asks for something else is both.
fn names_of<'a>(added: &'a [String], others: &'a [String]) -> Vec<&'a str> {
    added.iter().chain(others).map(String::as_str).collect::<BTreeSet<_>>().into_iter().collect()
}

/// What is wrong with how a commit brings examples: `lines` are those that it has behind `Example:`, and `has_lean` says whether it changes Lean that somebody writes by hand.
pub fn wrong_order(changes: &[Change], lines: &[String], has_lean: bool) -> Vec<String> {
    let mut wrong = Vec::new();
    for Change { path, added, .. } in changes {
        if has_lean && added.len() > kind(path).map_or(0, Kind::may_have) {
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

/// How a paragraph of a file of first runs begins that is about examples which somebody had asked before anything was written down.
const NOT_RECORDED: &str = "not recorded";

/// What the file says of some examples: their number as they were when the program was asked for them the first time, or that nobody has written down how that went; and their names.
#[derive(Debug, PartialEq, Eq)]
struct Run<'a> {
    /// The number, or `not recorded`.
    of: &'a str,
    /// What stands behind it: how many passed, or what is known of that and where it stands.
    says: &'a str,
    names: Vec<&'a str>,
}

/// What a file of first runs has.
fn first_runs(text: &str) -> Vec<Run<'_>> {
    let mut runs: Vec<Run> = Vec::new();
    for line in text.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        match (line.strip_prefix("  "), runs.last_mut()) {
            (None, _) => {
                let (of, says) = line.split_once(':').unwrap_or((line, ""));
                runs.push(Run { of, says: says.trim(), names: vec![] });
            }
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

/// Which commit of a branch was the first that had an example, and when somebody wrote that one.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Brought {
    commit: String,
    written: u64,
}

/// The first commit since `base` that had each example, by what is asked.
fn brought(repo: &Repo, base: &str) -> Result<BTreeMap<String, Brought>> {
    let (range, of_texts, of_rows) = (
        format!("{base}..HEAD"),
        format!(":(glob)**/spec-data/*/*/{FILE}"),
        format!(":(glob)**/{ROWS}*.txt"),
    );
    let log = [
        "log",
        "--reverse",
        "--no-renames",
        "--name-only",
        "--format=%x00%h %at",
        &range,
        "--",
        &of_texts,
        &of_rows,
    ];
    let log = repo::output(repo.command("git").args(log))?;
    let mut found = BTreeMap::new();
    for entry in log.split('\0').filter(|entry| !entry.trim().is_empty()) {
        let mut lines = entry.lines();
        let (commit, written) =
            lines.next().and_then(|head| head.split_once(' ')).context("a commit with its time")?;
        let written = written.parse().context("when a commit was written")?;
        for path in lines.filter(|path| kind(path).is_some()) {
            for one in of_file(path, &at(repo, commit, path)) {
                found.entry(one.asks).or_insert_with(|| Brought { commit: commit.to_string(), written });
            }
        }
    }
    Ok(found)
}

/// Why nobody knows how an example went when the program was asked for it the first time; none where the program has just been asked for the first time.
fn why_not_recorded(
    asks: &str,
    name: &str,
    brought: &BTreeMap<String, Brought>,
    last: Option<&Log>,
) -> Option<String> {
    match brought.get(asks) {
        Some(own) if own.written < RECORDED_FROM => {
            return Some(format!(
                "{} had them on {}, before first runs were written down",
                own.commit,
                clock::minute_of(own.written)
            ));
        }
        _ => {}
    }
    let last = last.filter(|last| last.runs.iter().any(|run| run.test == name))?;
    Some(format!("they were asked before, at {}, and no file said how that went", last.ran.origin))
}

/// What is wrong with the first runs that a commit writes down, of one file of examples.
struct Written<'a> {
    path: &'a str,
    /// The file of first runs before this commit and behind it.
    known: &'a str,
    now: &'a str,
    /// The examples as this commit has them, and as those before it had them, the newest first, and at last the base.
    here: Vec<One>,
    before: Vec<Vec<One>>,
    /// Whether the coordinator has read it.
    is_read: bool,
}

impl Written<'_> {
    fn wrong(&self, brought: &BTreeMap<String, Brought>) -> Vec<String> {
        let Written { path, known, now, here, before, is_read } = self;
        let known = first_runs(known);
        let of = called(path);
        let (mut without, mut early, mut late, mut wrong) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        // On main somebody has asked for them, or nobody had to write it down.
        let of_the_base: BTreeSet<&str> =
            before.last().into_iter().flatten().map(|one| one.asks.as_str()).collect();
        let written = |one: &One| match of_the_base.contains(one.asks.as_str()) {
            true => 0,
            false => brought.get(&one.asks).map_or(0, |own| own.written),
        };
        let named = |all: &[&One], is_it: &dyn Fn(u64) -> bool| -> Vec<String> {
            all.iter().filter(|one| is_it(written(one))).map(|one| one.name.clone()).collect()
        };
        for run in first_runs(now) {
            let of_these = |all: &'_ [One]| -> Vec<usize> {
                (0..all.len()).filter(|i| run.names.contains(&all[*i].name.as_str())).collect()
            };
            if run.of == NOT_RECORDED {
                let is_known =
                    |name: &str| known.iter().any(|old| old.of == NOT_RECORDED && old.names.contains(&name));
                let own = of_these(here).into_iter().map(|i| &here[i]);
                let own: Vec<&One> = own.filter(|one| !is_known(&one.name)).collect();
                late.extend(named(&own, &|written| written >= ORDER_FROM));
                if run.says.is_empty() {
                    wrong.push(format!("{}: `{NOT_RECORDED}` says nothing behind it", first_runs_of(path)));
                }
                continue;
            }
            if known.iter().any(|old| old.of == run.of) {
                continue;
            }
            let asked =
                before.iter().map(|all| of_these(all).into_iter().map(|i| &all[i]).collect::<Vec<&One>>());
            match asked.into_iter().find(|own| number_of(own) == run.of) {
                None => without.extend(run.names.iter().map(ToString::to_string)),
                Some(own) => early.extend(named(&own, &|written| written < RECORDED_FROM)),
            }
        }
        let some = |names: &[String]| some(&names.iter().map(String::as_str).collect::<Vec<_>>());
        if !without.is_empty() {
            wrong.push(format!(
                "says how examples of `{of}` went the first time, and no commit before it has them as they were asked then, {}. They come in a commit of their own (spec 006 FR17, DEC-27)",
                some(&without)
            ));
        }
        if !early.is_empty() {
            wrong.push(format!(
                "says how examples of `{of}` went the first time, and a commit had them before anything wrote that down, {}. Their paragraph begins with `{NOT_RECORDED}: <what is known of it, and where that \
                 stands>` (spec 006 FR17, DEC-27)",
                some(&early)
            ));
        }
        if !late.is_empty() && !is_read {
            wrong.push(format!(
                "says `{NOT_RECORDED}` of examples of `{of}` that came when first runs were written down, {}. The coordinator reads why, `Read-by: coordinator` (spec 006 FR17, DEC-27)",
                some(&late)
            ));
        }
        wrong
    }
}

/// Who may let an example through whose first run nobody has written down.
const COORDINATOR: &str = "coordinator";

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

/// What is wrong with the first runs of the examples that these commits bring, the oldest first, each with its commit: those that are written down were in a commit before, which wasn't there before anything wrote first runs down, and in the
/// end each example has one.
pub fn wrong_first_runs(repo: &Repo, base: &str, commits: &[Commit]) -> Result<Vec<(String, String)>> {
    let mut wrong = Vec::new();
    // Whose examples each of these files is about.
    let about = |own: &str| -> Option<String> {
        let path = match own.strip_suffix(FIRST) {
            Some(folder) => format!("{folder}{FILE}"),
            None => own.replace(FIRST_OF_ROWS, ROWS),
        };
        (path != own && kind(&path).is_some()).then_some(path)
    };
    let writes = commits.iter().flat_map(|commit| &commit.changed).any(|own| about(own).is_some());
    let brought = if writes { brought(repo, base)? } else { BTreeMap::new() };
    for (i, commit) in commits.iter().enumerate() {
        for (own, path) in commit.changed.iter().filter_map(|own| Some((own, about(own)?))) {
            let earlier = commits[..i].iter().rev().map(|one| one.hash.as_str()).chain([base]);
            let before = earlier.map(|revision| of_file(&path, &at(repo, revision, &path))).collect();
            let (known, now) = (at(repo, &format!("{}^", commit.hash), own), at(repo, &commit.hash, own));
            let is_read = is_read_by(commit, COORDINATOR, own);
            let here = of_file(&path, &at(repo, &commit.hash, &path));
            let written = Written { path: &path, known: &known, now: &now, here, before, is_read };
            wrong.extend(written.wrong(&brought).into_iter().map(|what| (commit.hash.clone(), what)));
        }
    }
    let Some(last) = commits.last() else { return Ok(wrong) };
    let mut added: BTreeMap<&str, (BTreeSet<&str>, &str)> = BTreeMap::new();
    for commit in commits.iter().filter(|commit| commit.written >= ORDER_FROM) {
        for Change { path, added: names, .. } in &commit.examples {
            // Nobody writes down how a case went first.
            if !kind(path).is_some_and(Kind::has_first_runs) {
                continue;
            }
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
        if left.len() > kind(path).map_or(0, Kind::may_have) {
            let what = format!(
                "brings examples of `{}` and nobody has written down how the program answered them the first time, {}. `cargo xtask conformance` does that in {} (spec 006 FR17, DEC-27)",
                called(path),
                some(&left),
                first_runs_of(path)
            );
            wrong.push((hash.to_string(), what));
        }
    }
    Ok(wrong)
}

/// What the cases of `tests/profiles/` in these places have to have before our program is asked for them: a commit, but for a few, so that everybody sees what somebody has changed after the answer was there. `places` are paths from the root, folders with a `/` behind them or files, and those of other folders say nothing.
pub fn cases_are_in_a_commit(repo: &Repo, places: &[String]) -> Result<()> {
    let places: Vec<&String> = places.iter().filter(|place| place.starts_with(CASES)).collect();
    if places.is_empty() {
        return Ok(());
    }
    let list = |args: &[&str]| -> Result<String> {
        repo::output(repo.command("git").args(args).arg("--").args(&places))
    };
    // What is as the last commit has it is asked of nobody.
    let listed = list(&["diff", "--name-only", "--no-renames", "HEAD"])?
        + &list(&["ls-files", "--others", "--exclude-standard"])?;
    let files: Vec<(&str, String, String)> = listed
        .lines()
        .filter(|path| kind(path) == Some(Kind::Case))
        .map(|path| {
            (path, at(repo, "HEAD", path), std::fs::read_to_string(repo.path(path)).unwrap_or_default())
        })
        .collect();
    for Change { path, added, others } in changes(&files) {
        let only_here = names_of(&added, &others);
        ensure!(
            only_here.len() <= FEW,
            "no commit has these cases of `{}` as they are here, {}. They are committed by themselves, each with what the text asks for, and then our program is asked for them (spec 006 FR17, DEC-27)",
            called(&path),
            some(&only_here)
        );
    }
    Ok(())
}

/// A file with examples that a suite is about to ask for.
pub struct ToBeAsked {
    path: String,
    /// Those that the newest main has not, each with why nobody knows how it went the first time, if nobody does.
    new: Vec<(One, Option<String>)>,
}

/// The files with the examples of a suite, as they are here: all of a sub-project's texts, or those of the `texts` that one of the main project names. Nobody may ask the program for what no commit has:
/// whoever has seen the answer writes that down. `log` is where the last run stands, for what has been asked here before, by a program from before first runs were written down, wasn't asked the first time now.
pub fn to_be_asked(
    repo: &Repo,
    folder: &str,
    suite: &str,
    texts: &[String],
    log: &Path,
) -> Result<Vec<ToBeAsked>> {
    let patterns = match suite.rsplit('/').next() {
        Some("examples") => vec![format!("{folder}spec-data/*/*/{FILE}")],
        Some("programs") => vec![format!("{folder}{ROWS}*.txt")],
        // Texts that a suite names are the main project's, which belong to many.
        _ => texts.iter().map(|text| format!("spec-data/{text}/*/{FILE}")).collect(),
    };
    if patterns.is_empty() {
        return Ok(Vec::new());
    }
    let mut list = repo.command("git");
    list.args(["ls-files", "--cached", "--others", "--exclude-standard", "--"]).args(&patterns);
    let listed = repo::output(&mut list)?;
    let base = repo.merge_base()?;
    let brought = brought(repo, &base)?;
    let last = std::fs::read_to_string(log).ok().and_then(|text| Log::read(&text).ok());
    let mut found = Vec::new();
    for path in listed.lines().collect::<BTreeSet<_>>() {
        let Some(kind) = kind(path) else { continue };
        let may_have = kind.may_have();
        // One that was taken out is listed until a commit says so.
        let Ok(text) = std::fs::read_to_string(repo.path(path)) else { continue };
        let of = |revision: &str| changes(&[(path, at(repo, revision, path), text.clone())]).remove(0);
        let here = of("HEAD");
        let only_here = names_of(&here.added, &here.others);
        ensure!(
            only_here.len() <= may_have,
            "no commit has these examples of `{}` as they are here, {}. They are committed by themselves, and then the program is asked for them (spec 006 FR17, DEC-27)",
            called(path),
            some(&only_here)
        );
        let new: BTreeSet<String> = of(&base).added.into_iter().collect();
        let is_new = |one: &One| new.contains(&one.name) && !here.added.contains(&one.name);
        let with_why = |one: One| {
            let name = format!("{}/{}", called(path), one.name);
            let why = why_not_recorded(&one.asks, &name, &brought, last.as_ref());
            (one, why)
        };
        let new = of_file(path, &text).into_iter().filter(is_new).map(with_why).collect();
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
            println!(
                "{own} says how the new examples went the first time, or that nobody has written that down"
            );
        }
    }
    Ok(())
}

/// Names in lines that are not too long.
fn lines_of<'a>(names: impl Iterator<Item = &'a str>) -> String {
    let (mut out, mut line) = (String::new(), String::new());
    for name in names {
        if line.len() + name.len() > 180 {
            let _ = writeln!(out, " {line}");
            line.clear();
        }
        line.push(' ');
        line.push_str(name);
    }
    if !line.is_empty() {
        let _ = writeln!(out, " {line}");
    }
    out
}

/// The same file with what there is to say of those that it doesn't have; none when nobody asked for one of these. Of those that passed it has the names alone, for these are many.
fn with_first_runs(known: &str, of: &str, new: &[(One, Option<String>)], log: &Log) -> Option<String> {
    let runs = first_runs(known);
    let has: BTreeSet<&str> = runs.iter().flat_map(|run| run.names.iter().copied()).collect();
    let ends: BTreeMap<&str, (Status, &str)> =
        log.runs.iter().map(|run| (run.test.as_str(), (run.status, run.why.as_str()))).collect();
    let of = |one: &One| ends.get(format!("{of}/{}", one.name).as_str()).copied();
    let ran = new.iter().filter(|(one, _)| !has.contains(one.name.as_str()));
    let mut ran: Vec<(&One, &Option<String>, (Status, &str))> =
        ran.filter_map(|(one, why)| Some((one, why, of(one)?))).collect();
    if ran.is_empty() {
        return None;
    }
    let mut out = if known.is_empty() { HEAD.to_string() } else { known.to_string() };
    let mut before: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (one, why, _) in &ran {
        if let Some(why) = why {
            before.entry(why).or_default().push(&one.name);
        }
    }
    for (why, names) in before {
        let _ = write!(out, "\n{NOT_RECORDED}: {why}\n{}", lines_of(names.into_iter()));
    }
    ran.retain(|(_, why, _)| why.is_none());
    if ran.is_empty() {
        return Some(out);
    }
    let all: Vec<&One> = ran.iter().map(|(one, ..)| *one).collect();
    let has_passed = |status: Status| status == Status::Pass;
    let passed: Vec<&str> =
        ran.iter().filter(|(.., (end, _))| has_passed(*end)).map(|(one, ..)| one.name.as_str()).collect();
    let _ =
        writeln!(out, "\n{}: {} of {} passed", number_of(&all), grouped(passed.len()), grouped(ran.len()));
    out.push_str(&lines_of(passed.into_iter()));
    for (one, _, (status, why)) in ran.iter().filter(|(.., (end, _))| !has_passed(*end)) {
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
            parts: Vec::new(),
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

    /// spec 006 FR17, DEC-27, spec 004 FR20: a case of `tests/profiles/` comes before the Lean that it is about, too, those of a text counted together, and a commit that changes what it says of the text, or what it asks, says why. What an engine says is the engine's, and its comments are no part of it.
    #[test]
    fn a_case_says_what_the_text_asks_for() {
        let case = |ask: &str, text: &str, engine: &str| {
            format!(
                "# not yet: {engine}\n# Why (RFC 9112 §6).\n\nget {ask}\n\nstandard, chromium:\n{text}\nnode:\n{engine}\n"
            )
        };
        let program = |mode: &str, ask: &str, text: &str| {
            format!(
                "// Why.\n{mode}// not yet: v8\n// More.\nlog({ask});\n// of the program\n/* v8:\n1\nstandard:\nspidermonkey, test262:\n{text}\n*/\n"
            )
        };
        let (one, other) = ("tests/profiles/rfc9112/a.case", "tests/profiles/rfc9112/b.case");
        let js = "tests/profiles/a-label.js";
        let changed = |path: &'static str, before: &str, now: &str| {
            let change = changes(&[(path, before.to_string(), now.to_string())]).remove(0);
            (change.added, change.others)
        };
        let (none, a): (Vec<String>, Vec<String>) = (vec![], vec!["a".into()]);
        let was = case("1", "ok", "no");
        assert_eq!(changed(one, "", &was), (a.clone(), none.clone()));
        assert_eq!(
            changed(one, &was, &case("1", "ok", "perhaps").replace("Why", "Because")),
            (none.clone(), none.clone())
        );
        assert_eq!(changed(one, &was, &case("1", "no", "no")), (none.clone(), a.clone()));
        assert_eq!(changed(one, &was, &case("2", "ok", "no")), (a.clone(), a.clone()));
        assert_eq!(changed(one, &was, ""), (none.clone(), a.clone()));
        // One of which nobody says what the text asks for, and then somebody does.
        let without = was.replace("standard, ", "");
        assert_eq!(changed(one, &without, &was), (none.clone(), a.clone()));
        // A program: its mode is a part of what is asked, and what it prints can look like a name.
        let was = program("", "1", "2");
        let label = vec!["a-label".to_string()];
        assert_eq!(changed(js, "", &was), (label.clone(), none.clone()));
        assert_eq!(
            changed(
                js,
                &was,
                &was.replace("Why", "Because").replace("v8:\n1", "v8:\n3").replace("More", "Less")
            ),
            (none.clone(), none.clone())
        );
        assert_eq!(changed(js, &was, &program("", "1", "3")), (none.clone(), label.clone()));
        assert_eq!(
            changed(js, &was, &was.replace("of the program", "of it")),
            (label.clone(), label.clone())
        );
        assert_eq!(
            changed(js, &was, &program("// mode: strict\n", "1", "2")),
            (label.clone(), label.clone())
        );
        assert_eq!(of_case(js, &was).unwrap().says[TEXT], "2\n");
        assert_eq!(of_case(js, "log(1);\n/* all:\n1\n2\n*/\n").unwrap().says[TEXT], "1\n2\n");
        // All of a text count together, and `Example:` names one of them.
        let both = |lean: bool, lines: &[&str]| {
            let files = [
                (one, case("1", "ok", "no"), case("1", "no", "no")),
                (other, case("3", "ok", "no"), case("3", "no", "no")),
            ];
            let lines: Vec<String> = lines.iter().map(ToString::to_string).collect();
            wrong_order(&changes(&files), &lines, lean)
        };
        let found = both(true, &[]);
        assert!(
            found.len() == 1
                && found[0].contains("takes examples out of `rfc9112` or changes what they say, 2: a, b"),
            "{found:?}"
        );
        assert_eq!(both(true, &["rfc9112:*: 2 examples: the section says otherwise"]), [""; 0]);
        assert_eq!(both(true, &["rfc9112:a: the section says otherwise", "rfc9112:b: and here"]), [""; 0]);
        let many = |count: usize| {
            let paths: Vec<String> =
                (0..count).map(|i| format!("tests/profiles/rfc9112/c{i}.case")).collect();
            let files: Vec<(&str, String, String)> = paths
                .iter()
                .enumerate()
                .map(|(i, path)| (path.as_str(), String::new(), case(&format!("x{i}"), "ok", "no")))
                .collect();
            wrong_order(&changes(&files), &[], true).len()
        };
        assert_eq!([many(FEW), many(FEW + 1)], [0, 1]);
        // The order is asked of cases from a later hour on than of the examples of a text.
        let counts = |path: &str, written: u64| change(path, "", "").counts(written);
        assert!(!counts(one, CASES_FROM - 1) && counts(one, CASES_FROM) && counts(PATH, ORDER_FROM));
        // A commit of cases alone says what it is for: they have their rows, and are no examples of a text.
        assert!(!is_of_examples(one) && is_of_examples(PATH));
    }

    /// spec 006 FR17, DEC-27, spec 021 FR25: each group of calls that a lane has written is taken apart whole: nothing of the real files is left over, and no two things of one file are called the same.
    #[test]
    fn the_calls_that_are_here_are_taken_apart() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut count = 0;
        for entry in std::fs::read_dir(root.join(CALLS)).unwrap() {
            let name = entry.unwrap().file_name().into_string().unwrap();
            let path = format!("{CALLS}{name}");
            let text = std::fs::read_to_string(root.join(&path)).unwrap();
            let all = of_file(&path, &text);
            let names: BTreeSet<&str> = all.iter().map(|one| one.name.as_str()).collect();
            assert_eq!(names.len(), all.len(), "{path}");
            // What stands outside of a function in them is a declaration or a table, and the last function of a file is the one that calls the others.
            let is_whole = !name.ends_with(".cc")
                || name == "names.cc"
                || all.last().is_some_and(|one| one.name.starts_with("calls/"));
            assert!(is_whole && !all.is_empty(), "{path}: {:?}", all.last());
            count += all.len();
        }
        assert!(count > 3_000, "{count}");
    }

    /// spec 006 FR17, DEC-27, spec 021 FR25: calls of a library in C++ are examples, too: more than ten new ones come before the Lean, and a commit that changes one, or what a text gives for it, says why. What is a comment, another include or a line that is only laid out in another way is no change.
    #[test]
    fn calls_come_before_their_lean() {
        let file = "// Blocks of PEM.\n#include \"said.h\"\n\nnamespace {\n\nchar text[30];\n\nint Nothing(char*, int) { return 0; }\n\n\
            // 2: a block begins with a line, \"and ends\" with one; {\nvoid Ends() {\n  Each({\"a, {b};\", \"b\\\"//\", \"a\"}); // one\n  for (int i = 0; i < 2; i++) {\n    N(i);\n    N(i);\n  }\n}\n\n}  // namespace\n\nvoid calls() {\n  Ends();\n}\n";
        let path = format!("{CALLS}pem.cc");
        let of = |text: &str| -> Vec<(String, String)> {
            of_file(&path, text).into_iter().map(|one| (one.name, one.asks)).collect()
        };
        let wanted = [
            ("top/1", "char text[30] (1)"),
            ("Nothing/1", "int Nothing(char*, int) (1)"),
            ("Nothing/2", "return 0 (1)"),
            ("Ends/1", "void Ends() (1)"),
            ("Ends/2", "Each( (1)"),
            ("Ends/3", "\"a, {b};\" (1)"),
            ("Ends/4", "\"b\\\"//\" (1)"),
            ("Ends/5", "\"a\" (1)"),
            ("Ends/6", "for (int i = 0; i < 2; i++) (1)"),
            ("Ends/7", "N(i) (1)"),
            ("Ends/8", "N(i) (2)"),
            ("calls/1", "void calls() (1)"),
            ("calls/2", "Ends() (1)"),
        ];
        // The namespace, and a loop's own pieces, are no calls of their own.
        let own: Vec<(String, String)> =
            wanted.iter().map(|(name, asks)| (name.to_string(), asks.to_string())).collect();
        assert_eq!(of(file), own);
        let change = |path: &str, before: &str, now: &str| {
            changes(&[(path, before.to_string(), now.to_string())]).remove(0)
        };
        let changed = |now: String| {
            let change = change(&path, file, &now);
            (change.added, change.others)
        };
        let none = || (vec![], vec![]);
        assert_eq!(
            changed(file.replace("// one", "// two").replace("N(i);\n    N(i);", "N(i); N(i);")),
            none()
        );
        assert_eq!(changed(file.replace("\"a\"}", "\"a\", \"c\"}")), (vec!["Ends/6".to_string()], vec![]));
        assert_eq!(
            changed(file.replace("return 0", "return 1")),
            (vec!["Nothing/2".to_string()], vec!["Nothing/2".to_string()])
        );
        assert_eq!(
            changed(file.replace("    N(i);\n    N(i);", "    N(i);")),
            (vec![], vec!["Ends/8".to_string()])
        );
        // What a text gives for a line of it is one, too, and both files count together.
        let text = format!("{CALLS}pem.text");
        let given = "# 2: so\n16 | 1 A\n43 | 1 A\n";
        let all = changes(&[
            (&path, file.into(), file.replace("\"a\"}", "\"a\", \"c\"}")),
            (&text, given.into(), given.replace("43 | 1 A", "43 | 0")),
        ]);
        assert_eq!(all.iter().map(|one| one.path.as_str()).collect::<Vec<_>>(), [path.as_str()]);
        assert_eq!(
            (&all[0].added, &all[0].others),
            (&vec!["Ends/6".to_string(), "43".to_string()], &vec!["43".to_string()])
        );
        assert!(
            wrong_order(&all, &[], false)[0]
                .contains("takes examples out of `pem` or changes what they say, 1: 43")
        );
        assert_eq!(wrong_order(&all, &["pem:43: the sentence says otherwise".to_string()], true), [""; 0]);
        let many = |count: usize| {
            let more: String = (0..count).map(|i| format!(", \"x{i}\"")).collect();
            wrong_order(&[change(&path, file, &file.replace("\"a\"}", &format!("\"a\"{more}}}")))], &[], true)
        };
        assert_eq!(many(FEW), [""; 0]);
        assert!(many(FEW + 1)[0].contains("brings 11 examples of `pem` and changes Lean"));
        let counts = |path: &str, written: u64| change(path, "", "").counts(written);
        assert!(!counts(&path, CASES_FROM - 1) && counts(&path, CASES_FROM));
        // They come before the Lean, and by themselves they are no examples of a text.
        assert!(
            is_case(&path)
                && is_case(&text)
                && !is_of_examples(&path)
                && !is_case("crates/node-source/tests/forms/numbers.cc")
        );
    }

    /// spec 006 FR17, DEC-27, spec 004 FR20: our program isn't asked for cases that no commit has as they are, but for a few: whoever has seen its answer writes that down. What stands elsewhere, and what is not a case, stops nothing.
    #[test]
    fn cases_are_in_a_commit_before_they_are_asked() {
        let scratch = Scratch::new("cases-first");
        let repo = &scratch.0;
        scratch.commit(&[("a.txt", Some("a"))], "Begin");
        let write = |path: &str, text: &str| {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let case = |ask: usize, text: &str| format!("# Why (§6).\n\nget {ask}\n\nstandard:\n{text}\n");
        let path = |i: usize| format!("tests/profiles/rfc9112/c{i}.case");
        let asked = |places: &[&str]| {
            let places: Vec<String> = places.iter().map(ToString::to_string).collect();
            cases_are_in_a_commit(repo, &places).err().map(|why| why.to_string())
        };
        let own = ["tests/profiles/rfc9112/"];
        for i in 0..FEW {
            write(&path(i), &case(i, "ok"));
        }
        assert_eq!(asked(&own), None);
        write(&path(FEW), &case(FEW, "ok"));
        let why = asked(&own).unwrap_or_default();
        assert!(why.contains("no commit has these cases of `rfc9112` as they are here, 11: c0, c1"), "{why}");
        assert_eq!(asked(&["tests/profiles/rfc9113/", "spec-data/"]), None);
        assert!(asked(&["tests/profiles/"]).is_some());
        scratch.git(&["add", "--all"]);
        scratch.git(&["commit", "--quiet", "--message", "Bring cases"]);
        assert_eq!(asked(&own), None);
        // Another answer of the text is another case; another one of an engine is not, and neither are words about it.
        for i in 0..=FEW {
            write(&path(i), &(case(i, "ok").replace("Why", "Because") + "node:\nno\n"));
        }
        assert_eq!(asked(&own), None);
        for i in 0..=FEW {
            write(&path(i), &case(i, "no"));
        }
        assert!(asked(&own).is_some());
        // One that asks for something else is one, and not two.
        scratch.git(&["reset", "--quiet", "--hard"]);
        for i in 0..FEW {
            write(&path(i), &case(100 + i, "ok"));
        }
        assert_eq!(asked(&own), None);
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
        let asked =
            || to_be_asked(repo, "subprojects/rust/", "rust/examples", &[], &repo.path("target/log.jsonl"));
        let write_at = |written: u64| {
            scratch.git(&[
                "commit",
                "--quiet",
                "--amend",
                "--no-edit",
                "--date",
                &format!("{written} +0000"),
            ]);
        };
        let first = examples(&[("a", "ok"), ("b", "ok"), ("c", "no")]);
        write(PATH, &first);
        let why = asked().err().map(|why| why.to_string()).unwrap_or_default();
        assert!(
            why.contains("no commit has these examples of `rust-reference` as they are here, 3: macro.a/1/1"),
            "{why}"
        );
        scratch.commit(&[(PATH, Some(&first))], "Bring examples");
        write_at(ORDER_FROM);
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
        let wrong =
            || wrong_first_runs(repo, "origin/main", &commits::since(repo, "origin/main").unwrap()).unwrap();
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
        write_at(ORDER_FROM);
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

    /// spec 006 FR17, DEC-27, spec 002 FR13: of an example that a commit had before first runs were written down, or that the program of this checkout was asked for before, nobody says how it went first. The first version of this took each
    /// example that main didn't have for one that nobody had asked, and wrote "312 of 316 passed" for Rust's macros, of which 246 of 308 had passed first, hours before (Jan 2 2027).
    #[test]
    fn what_was_asked_before_has_no_first_run() {
        let scratch = Scratch::new("first-runs-before");
        let repo = &scratch.0;
        let (own, log_file) =
            ("subprojects/rust/spec-data/rust-reference/1/first-runs.txt", "target/log.jsonl");
        scratch.commit(&[("a.txt", Some("a")), (".gitignore", Some("target/"))], "Begin");
        scratch.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        let commit = |files: &[(&str, Option<&str>)], message: &str, written: u64| {
            scratch.commit(files, message);
            scratch.git(&[
                "commit",
                "--quiet",
                "--amend",
                "--no-edit",
                "--date",
                &format!("{written} +0000"),
            ]);
            scratch.git(&["log", "-1", "--format=%h"]).trim().to_string()
        };
        let name = |name: &str| format!("rust-reference/macro.{name}/1/1");
        let (a, b, c) = (name("a"), name("b"), name("c"));
        let all = log(&[(&a, Status::Pass), (&b, Status::Pass), (&c, Status::Fail)]);
        let asked = |ran: &Log| {
            let files =
                to_be_asked(repo, "subprojects/rust/", "rust/examples", &[], &repo.path(log_file)).unwrap();
            write_first_runs(repo, &files, ran).unwrap();
            std::fs::read_to_string(repo.path(own)).unwrap()
        };
        let wrong = || {
            let found = wrong_first_runs(repo, "origin/main", &commits::since(repo, "origin/main").unwrap());
            found.unwrap().into_iter().map(|(_, what)| what).collect::<Vec<_>>()
        };
        // Two came an hour before, and a third one now, which the program has been asked for in this checkout.
        let early = commit(
            &[(PATH, Some(&examples(&[("a", "ok"), ("b", "ok")])))],
            "Bring examples",
            RECORDED_FROM - 3600,
        );
        let three = examples(&[("a", "ok"), ("b", "no"), ("c", "ok")]);
        commit(&[(PATH, Some(&three))], "Bring another one", ORDER_FROM);
        let written = asked(&all);
        let head = format!(
            "\nnot recorded: {early} had them on 2027-01-02 05:42 UTC, before first runs were written down\n  macro.a/1/1 macro.b/1/1\n"
        );
        assert!(written.contains(&head), "{written}");
        assert!(written.contains(": 0 of 1 passed\n  macro.c/1/1 fail: it says no\n"), "{written}");
        // Whoever knows how these went says so, and where that stands.
        let told = written.replace(
            "05:42 UTC, before first runs were written down",
            "05:42 UTC: 1 of 2 passed, says its message",
        );
        commit(&[(own, Some(&told))], "Write the first run down", ORDER_FROM);
        assert_eq!(wrong(), [""; 0]);
        // A number for them is refused, whoever wrote it.
        let files = of_file(PATH, &three);
        let false_one = format!(
            "{HEAD}\n{}: 2 of 2 passed\n  macro.a/1/1 macro.b/1/1\n",
            number_of(&[&files[0], &files[1]])
        );
        commit(&[(own, Some(&false_one))], "Write another one down", ORDER_FROM);
        let found = wrong();
        assert!(
            found[0].contains("a commit had them before anything wrote that down, 2: macro.a/1/1"),
            "{found:?}"
        );
        // What came later and was asked before in this checkout has none either, and that the coordinator reads.
        scratch.git(&["reset", "--quiet", "--hard", "origin/main"]);
        commit(&[(PATH, Some(&three))], "Bring examples", ORDER_FROM);
        let lines = all.runs.iter().map(|run| serde_json::to_string(run).unwrap() + "\n").collect::<String>();
        let ran = serde_json::to_string(&Ran { origin: "commit abc".into(), ..all.ran.clone() }).unwrap();
        std::fs::create_dir_all(repo.path("target")).unwrap();
        std::fs::write(repo.path(log_file), format!("{ran}\n{lines}")).unwrap();
        let written = asked(&all);
        assert!(written.contains("\nnot recorded: they were asked before, at commit abc, and no file said how that went\n  macro.a/1/1 macro.b/1/1 macro.c/1/1\n"), "{written}");
        commit(&[(own, Some(&written))], "Write it down", ORDER_FROM);
        assert!(wrong().len() == 1 && wrong()[0].contains("The coordinator reads why"), "{:?}", wrong());
        scratch.git(&["commit", "--quiet", "--amend", "--message", "Write it down\n\nRead-by: coordinator"]);
        assert_eq!(wrong(), [""; 0]);
    }
}
