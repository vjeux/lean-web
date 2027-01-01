//! `cargo xtask readmes`: the examples of the READMEs work (spec 003 FR19). Every block that is marked `lean` is a file of its own: it compiles
//! without a warning, with the libraries as they are here, and what a command prints stands right below it:
//!
//! ```lean
//! import Compression.Zlib
//!
//! #eval (Compression.Zlib.decode (.mk #[0x78])).input
//! -- 1
//! ```
//!
//! An empty line ends that, so that a comment about what comes next stands below one. `--update` writes what the commands print.
//!
//! An example that needs a file reads it by a plain name, as somebody would who tries it, and `xtask/readmes.toml` says which one that is.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use serde::Deserialize;
use versions::{DEFAULT_SET, Versions};

use crate::cli::{Args, Verdict};
use crate::reach::Differences;
use crate::repo::Repo;
use crate::stock::Toolchain;
use crate::tree::{self, Finding, Tree};
use crate::{deps, generate, lake, layout, lean, modules, processes};

/// The section that every system has whose Lean is here.
const SECTION: &str = "## Use it from Lean";

/// The README of the whole project.
const ROOT: &str = "README.md";

/// Which files examples read, and which libraries another README is about.
const LIST: &str = "xtask/readmes.toml";

/// Where the examples are compiled.
const PLACE: &str = "target/readmes";

/// What no example has, for people copy from it: what a proof may not rest on, what keeps one from the kernel, and what makes compiled code
/// another one than what is said (spec 005 FR2, FR5, FR6).
const REFUSED: [&str; 13] = [
    "admit",
    "axiom",
    "bv_decide",
    "extern",
    "implemented_by",
    "native",
    "native_decide",
    "ofReduceBool",
    "partial",
    "skipKernelTC",
    "sorry",
    "trustCompiler",
    "unsafe",
];

/// The most time for an example, and the memory that it is counted with, in MiB.
const TIME: Duration = Duration::from_secs(120);
const MEMORY: u64 = 2_048;

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct List {
    /// Files that examples read, by their names there: `<input>/<path>` for one of an input, or a path from the root.
    #[serde(default)]
    files: BTreeMap<String, String>,
    /// Libraries that are a part of a system and not what one begins with, each with the library whose README says how that is used, or with
    /// why it is for nobody to use.
    #[serde(default)]
    within: BTreeMap<String, String>,
}

/// A block that is marked `lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Example {
    readme: String,
    /// The line of the README that the mark is in, from 1: the first line of the example is the one after it.
    line: usize,
    text: String,
}

/// A command of an example, by its lines from 0.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Asked {
    first: usize,
    last: usize,
    /// The lines right below it that begin with `--`.
    says: Range<usize>,
    /// It is there to print something: `#eval`, `#check`. Below another one, such lines can be a comment about the next.
    is_question: bool,
}

/// What Lean says of a file, a line of JSON for each message.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Message {
    data: String,
    pos: Position,
    severity: String,
    #[serde(default)]
    is_silent: bool,
}

#[derive(Debug, Deserialize)]
struct Position {
    /// From 1.
    line: usize,
}

pub fn readmes(repo: &Repo, args: &Args) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let all = with_examples(&tree);
    let named: Vec<String> = args.positional.iter().map(|name| path_of(name)).collect::<Result<_>>()?;
    for (path, name) in named.iter().zip(&args.positional) {
        ensure!(tree.files.contains_key(path), "no {path}, for `{name}`");
        if !all.contains(path) {
            // `files` refuses that where there is Lean.
            println!("{path}: no examples");
        }
    }
    let chosen: BTreeSet<String> =
        if named.is_empty() { all } else { named.into_iter().filter(|path| all.contains(path)).collect() };
    if chosen.is_empty() {
        return Ok(Verdict::Pass);
    }
    generate::write_silently(repo)?;
    hold(repo, &tree, &chosen, args.flag("update"))
}

/// The README of a system, by its name: a library, a sub-project, or the whole project; or by its path.
fn path_of(name: &str) -> Result<String> {
    if name.ends_with(&format!("/{ROOT}")) {
        return Ok(name.to_string());
    }
    if name == ROOT || name == "lean-web" {
        return Ok(ROOT.to_string());
    }
    if layout::is_sub_project(name) {
        return Ok(format!("{}{ROOT}", layout::folder(name)));
    }
    let own = layout::SUB_PROJECTS.iter().find(|(_, libraries)| libraries.contains(&name));
    if let Some((sub_project, _)) = own {
        return Ok(format!("{}{ROOT}", layout::folder(sub_project)));
    }
    ensure!(deps::is_library(name), "no library and no sub-project is called `{name}`");
    Ok(format!("lean/{name}/{ROOT}"))
}

/// The libraries whose Lean is here, each with its README: its own, or that of its sub-project.
fn libraries(tree: &Tree) -> BTreeMap<String, String> {
    let mut found = BTreeMap::new();
    for (path, _) in tree.under("", ".lean") {
        let (folder, inside) = layout::part(path);
        let Some(library) = inside.strip_prefix("lean/").and_then(|inside| inside.split('/').next()) else {
            continue;
        };
        let own =
            if folder.is_empty() { format!("lean/{library}/{ROOT}") } else { format!("{folder}{ROOT}") };
        found.insert(library.to_string(), own);
    }
    found
}

fn list(tree: &Tree) -> Result<List> {
    let text = tree.files.get(LIST).with_context(|| format!("no {LIST}"))?;
    toml::from_str(text).with_context(|| format!("reading {LIST}"))
}

/// The READMEs that can have examples: that of the whole project, of a library, and of a sub-project.
fn all(tree: &Tree) -> impl Iterator<Item = (&str, &str)> {
    tree.under("", ".md").filter(|(path, _)| {
        let parts: Vec<&str> = path.split('/').collect();
        matches!(parts[..], [ROOT] | ["lean" | "subprojects", _, ROOT])
    })
}

/// Those that have some.
fn with_examples(tree: &Tree) -> BTreeSet<String> {
    let has = |(path, text): &(&str, &str)| !examples(path, text).is_empty();
    all(tree).filter(has).map(|(path, _)| path.to_string()).collect()
}

/// The lines, from 1, that begin a block in another way than an example does and look like one, or one that nothing ends: nobody would
/// compile it, and nothing would say so.
fn like_examples(text: &str) -> Vec<usize> {
    let is_like = |line: &str| {
        let line = line.trim_start();
        let Some(mark) = line.strip_prefix("```") else { return line.starts_with("~~~") };
        let mark = mark.split_whitespace().next().unwrap_or_default();
        mark.starts_with('`') || mark != "lean" && mark.to_lowercase().starts_with("lean")
    };
    let lines = || text.lines().enumerate();
    let mut found: Vec<usize> = lines().filter(|(_, line)| is_like(line)).map(|(i, _)| i + 1).collect();
    let marks: Vec<usize> =
        lines().filter(|(_, line)| line.trim_start().starts_with("```")).map(|(i, _)| i + 1).collect();
    if marks.len() % 2 == 1 {
        found.extend(marks.last());
    }
    found
}

/// What can be seen without Lean: every library whose Lean is here has a README with the section and an example in it, and a line in that of
/// the whole project, or it is a part of a system that has; and the list has nothing that nobody needs.
pub fn check(tree: &Tree) -> Result<Vec<Finding>> {
    // The other rules of `files` are tried on trees of a few files.
    if !tree.files.contains_key(LIST) {
        return Ok(Vec::new());
    }
    let list = list(tree)?;
    let mut findings = Vec::new();
    let mut find = |path: &str, message: String| findings.push(Finding::new(path, 0, message));
    let has_section =
        |path: &str| tree.files.get(path).is_some_and(|text| !in_section(path, text).is_empty());
    let named =
        tree.files.get(ROOT).map(|text| section(text).collect::<Vec<_>>().join("\n")).unwrap_or_default();
    let libraries = libraries(tree);
    for (library, readme) in libraries.iter().filter(|(library, _)| !list.within.contains_key(*library)) {
        if !has_section(readme) {
            find(
                readme,
                format!(
                    "has no section `{SECTION}` with an example, though the Lean of `{library}` is here (spec 003 FR19)"
                ),
            );
        }
        if !named.contains(&format!("]({readme})")) {
            find(ROOT, format!("has no line for `{readme}` in its section `{SECTION}` (spec 003 FR19)"));
        }
    }
    for (library, of) in &list.within {
        if !libraries.contains_key(library) {
            find(LIST, format!("`{library}` is no library whose Lean is here"));
        }
        // `Ecma`, or a reason, which has more words than one.
        let is_reason = of.split_whitespace().count() > 1;
        if !is_reason && !libraries.get(of).is_some_and(|readme| has_section(readme)) {
            find(
                LIST,
                format!("`{library}` is a part of `{of}`, which is no library with the section `{SECTION}`"),
            );
        }
    }
    let mut read = BTreeSet::new();
    for (path, text) in all(tree) {
        for line in like_examples(text) {
            let message = "begins a block that nobody compiles, though it looks like an example: one begins with three backticks and `lean`, and \
                           ends with three (spec 003 FR19)";
            findings.push(Finding::new(path, line, message));
        }
        for example in examples(path, text) {
            let code = lean::split(&example.text).code;
            for (i, line) in code.lines().enumerate() {
                let words = line.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '\'');
                for word in words.filter(|word| REFUSED.contains(word)) {
                    let message = format!(
                        "`{word}` has no place in an example, which people copy from (spec 003 FR19)"
                    );
                    findings.push(Finding::new(path, example.line + 1 + i, message));
                }
            }
            read.extend(files_of(&example, list.files.keys()).into_iter().map(|name| (name, path)));
        }
    }
    for name in list.files.keys().filter(|name| !read.iter().any(|(read, _)| read == *name)) {
        findings.push(Finding::new(LIST, 0, format!("no example reads `{name}`")));
    }
    // By its `used-by` a landing knows that an example reads an input, and `fetch` that it is needed.
    let inputs = external(tree)?;
    for (name, path) in read {
        let input = list.files[&name].split('/').next().unwrap_or_default();
        let Some(used_by) = inputs.get(input) else { continue };
        if !used_by.iter().any(|line| readme_of(line).as_deref() == Some(path)) {
            let message = format!(
                "`used-by` of {input} does not say `readmes <system>` for {path}, which has an example that reads `{name}`"
            );
            findings.push(Finding::new("external.toml", 0, message));
        }
    }
    Ok(findings)
}

/// The commands that read each input.
fn external(tree: &Tree) -> Result<BTreeMap<String, Vec<String>>> {
    let text = tree.files.get("external.toml").map(String::as_str).unwrap_or_default();
    let all: toml::Table = text.parse().context("reading external.toml")?;
    let of = |input: &toml::Value| -> Vec<String> {
        let lines = input.get("used-by").and_then(toml::Value::as_array).into_iter().flatten();
        lines.filter_map(toml::Value::as_str).map(str::to_string).collect()
    };
    Ok(all.iter().map(|(name, input)| (name.clone(), of(input))).collect())
}

/// The README whose examples a command runs: `readmes fonts`.
fn readme_of(command: &str) -> Option<String> {
    path_of(command.strip_prefix("readmes ")?).ok()
}

/// The READMEs whose examples a change can make others of: it changes them, or something that they import or read, or what holds them.
/// Nothing for `reaches` means that everything can be another one.
pub fn of_plan(tree: &Tree, changed: &Differences, reaches: &dyn Fn(&str) -> bool) -> BTreeSet<String> {
    let is_all = changed.files.iter().any(|path| path == LIST) || changed.tools.contains("readmes");
    let by_inputs: BTreeSet<String> =
        changed.commands.iter().filter_map(|command| readme_of(command)).collect();
    let is_other = |path: &String| {
        is_all
            || changed.files.contains(path)
            || by_inputs.contains(path)
            || examples(path, &tree.files[path])
                .iter()
                .any(|example| imports(example).any(|module| reaches(&module)))
    };
    with_examples(tree).into_iter().filter(is_other).collect()
}

/// Those of these modules, which can be made here, that the examples of these files import.
pub fn imported(modules: &BTreeSet<String>, tree: &Tree, readmes: &BTreeSet<String>) -> BTreeSet<String> {
    let examples = readmes.iter().flat_map(|path| examples(path, &tree.files[path]));
    let imported = examples.flat_map(|example| imports(&example).collect::<Vec<_>>());
    imported.filter(|module| modules.contains(module)).collect()
}

/// The libraries that the examples of this file import.
pub fn libraries_of(tree: &Tree, path: &str) -> BTreeSet<String> {
    let text = tree.files.get(path).map_or("", String::as_str);
    let modules = examples(path, text).into_iter().flat_map(|example| imports(&example).collect::<Vec<_>>());
    modules.filter_map(|module| Some(module.split('.').next()?.to_string())).collect()
}

fn imports(example: &Example) -> impl Iterator<Item = String> + use<> {
    lean::header(&example.text).imports.into_iter().map(|import| import.module)
}

/// The modules of our libraries that an example imports and that are not among these.
fn gone(example: &Example, known: &BTreeSet<String>) -> Vec<Finding> {
    let imports = lean::header(&example.text).imports.into_iter();
    let is_ours = |module: &str| module.split('.').next().is_some_and(deps::is_library);
    let gone = imports.filter(|import| is_ours(&import.module) && !known.contains(&import.module));
    gone.map(|import| {
        let message = format!("imports `{}`, which is no module here (spec 003 FR19)", import.module);
        Finding::new(&example.readme, example.line + import.line, message)
    })
    .collect()
}

/// Which of these files an example names in a string.
fn files_of<'a>(example: &Example, files: impl Iterator<Item = &'a String>) -> Vec<String> {
    let strings: BTreeSet<String> =
        lean::split(&example.text).literals.into_iter().map(|one| one.text).collect();
    files.filter(|name| strings.contains(*name)).cloned().collect()
}

/// The blocks of a README that are marked `lean`.
fn examples(readme: &str, text: &str) -> Vec<Example> {
    let mut found = Vec::new();
    let mut open: Option<(usize, bool, Vec<&str>)> = None;
    for (i, line) in text.lines().enumerate() {
        match (&mut open, line.trim_start().strip_prefix("```")) {
            (None, Some(mark)) => {
                let is_lean = mark.split_whitespace().next() == Some("lean");
                open = Some((i + 1, is_lean, Vec::new()));
            }
            (Some((line, is_lean, lines)), Some(_)) => {
                if *is_lean {
                    let text = lines.iter().map(|line| format!("{line}\n")).collect();
                    found.push(Example { readme: readme.to_string(), line: *line, text });
                }
                open = None;
            }
            (Some((_, _, lines)), None) => lines.push(line),
            (None, None) => {}
        }
    }
    found
}

/// The lines of the section that every system has, each with its number from 1.
fn lines_of_section(text: &str) -> impl Iterator<Item = (usize, &str)> {
    let (mut is_code, mut is_there) = (false, false);
    text.lines().enumerate().filter_map(move |(i, line)| {
        let is_mark = line.trim_start().starts_with("```");
        is_code ^= is_mark;
        if !is_code && !is_mark && (line.starts_with("# ") || line.starts_with("## ")) {
            is_there = line.trim_end() == SECTION;
        }
        is_there.then_some((i + 1, line))
    })
}

fn section(text: &str) -> impl Iterator<Item = &str> {
    lines_of_section(text).map(|(_, line)| line)
}

/// The examples in that section.
fn in_section(readme: &str, text: &str) -> Vec<Example> {
    let lines: BTreeSet<usize> = lines_of_section(text).map(|(line, _)| line).collect();
    examples(readme, text).into_iter().filter(|example| lines.contains(&example.line)).collect()
}

/// The commands of an example: each begins where a line does, and goes to the next one.
fn commands(text: &str) -> Vec<Asked> {
    let split = lean::split(text);
    let written: Vec<&str> = text.lines().collect();
    let mut found: Vec<Asked> = Vec::new();
    let mut at = 0;
    for (i, line) in split.code.lines().enumerate() {
        let is_inside =
            split.literals.iter().any(|literal| literal.place.start < at && at < literal.place.end);
        at += line.len() + 1;
        if line.trim().is_empty() {
            continue;
        }
        match found.last_mut() {
            Some(command) if is_inside || line.starts_with(char::is_whitespace) => command.last = i,
            _ => found.push(Asked { first: i, last: i, says: 0..0, is_question: line.starts_with('#') }),
        }
    }
    for command in &mut found {
        let from = command.last + 1;
        let count = written[from..].iter().take_while(|line| line.starts_with("--")).count();
        command.says = from..from + count;
    }
    found
}

/// What the lines below a command say that it prints.
fn said(lines: &[&str]) -> Vec<String> {
    let text = |line: &&str| {
        line.strip_prefix("-- ").or(line.strip_prefix("--")).unwrap_or(line).trim_end().to_string()
    };
    lines.iter().map(text).collect()
}

/// An example with what its commands print, and what is wrong with it.
struct Held {
    /// With what the commands print in the place of what stood there. One that does not work stays as it is: what it prints now is not what it
    /// says.
    text: String,
    /// Where something else is printed than what stands there.
    others: Vec<Finding>,
    /// What Lean refuses or warns about.
    wrong: Vec<Finding>,
    /// How many commands print something.
    answers: usize,
}

fn compare(example: &Example, messages: &[Message]) -> Held {
    let written: Vec<&str> = example.text.lines().collect();
    let commands = commands(&example.text);
    let at = |line: usize, message: String| Finding::new(&example.readme, example.line + 1 + line, message);
    let (mut others, mut wrong) = (Vec::new(), Vec::new());
    let mut printed: Vec<Vec<String>> = vec![Vec::new(); commands.len()];
    for message in messages.iter().filter(|message| !message.is_silent) {
        let line = message.pos.line.saturating_sub(1);
        let data = message.data.trim();
        if message.severity != "information" {
            wrong.push(at(line, format!("this example does not work here: {}: {data}", message.severity)));
            continue;
        }
        match commands.iter().rposition(|command| command.first <= line) {
            Some(i) => {
                let lines = message.data.trim_end().lines();
                printed[i].extend(lines.map(|line| line.trim_end().to_string()));
            }
            None => wrong.push(at(line, format!("Lean says this about no command: {data}"))),
        }
    }
    let answers = printed.iter().filter(|lines| !lines.is_empty()).count();
    let mut text = String::new();
    let mut from = 0;
    for (command, printed) in commands.iter().zip(&printed) {
        let said = said(&written[command.says.clone()]);
        // Below a command that prints nothing and is not there for that, a comment is about what comes next.
        if printed == &said || printed.is_empty() && !command.is_question {
            continue;
        }
        let show = |lines: &[String]| lines.iter().map(|line| format!("\n    {line}")).collect::<String>();
        let message = match (printed.is_empty(), said.is_empty()) {
            (true, _) => format!("prints nothing, and the lines right below it say this:{}", show(&said)),
            (_, true) => format!("prints this, and no line right below it says so:{}", show(printed)),
            _ => format!(
                "prints this:{}\n  and the lines right below it say this:{}",
                show(printed),
                show(&said)
            ),
        };
        others.push(at(command.first, message));
        text.extend(written[from..command.says.start].iter().map(|line| format!("{line}\n")));
        text.extend(printed.iter().map(|line| format!("{}\n", format!("-- {line}").trim_end())));
        from = command.says.end;
    }
    text.extend(written[from..].iter().map(|line| format!("{line}\n")));
    if !wrong.is_empty() {
        text = example.text.clone();
    }
    Held { text, others, wrong, answers }
}

/// Compile the examples of these READMEs, and compare what they print, or write it.
pub fn hold(repo: &Repo, tree: &Tree, readmes: &BTreeSet<String>, update: bool) -> Result<Verdict> {
    let all: Vec<Example> = readmes.iter().flat_map(|path| examples(path, &tree.files[path])).collect();
    let lacking = generate::lacking(repo)?;
    let is_lacking = |example: &Example| {
        imports(example)
            .any(|module| lacking.libraries.contains(module.split('.').next().unwrap_or_default()))
    };
    let (left, all): (Vec<Example>, Vec<Example>) = all.into_iter().partition(is_lacking);
    if let (Some(why), Some(first)) = (lacking.says(), left.first()) {
        println!("{} examples are left out, the first at {}:{}: {why}", left.len(), first.readme, first.line);
    }
    let known: BTreeSet<String> = modules::load(repo)?.into_iter().map(|module| module.name).collect();
    // Lean would find what was built of it before.
    let mut gone: Vec<Finding> = all.iter().flat_map(|example| gone(example, &known)).collect();
    if !gone.is_empty() {
        return Ok(tree::report("readmes", &mut gone));
    }
    let needed: BTreeSet<String> =
        all.iter().flat_map(imports).filter(|module| known.contains(module)).collect();
    if lake::build_modules(repo, &needed)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let files = places_of_files(repo, &list(tree)?.files, &all)?;
    let lean = Toolchain::pinned(repo)?;
    let place = repo.path(PLACE);
    if place.is_dir() {
        std::fs::remove_dir_all(&place).with_context(|| format!("removing {}", place.display()))?;
    }
    let held = at_once(&all, |i, example| {
        let messages = run(repo, &lean, &place.join(i.to_string()), example, &files)
            .with_context(|| format!("{}:{}", example.readme, example.line))?;
        Ok(compare(example, &messages))
    })?;
    let mut findings = Vec::new();
    for path in readmes {
        let own = all.iter().zip(&held).filter(|(example, _)| example.readme == *path);
        let own: Vec<(&Example, &Held)> = own.collect();
        let answers: usize = own.iter().map(|(_, held)| held.answers).sum();
        println!("{path}: {} examples, whose commands print {answers} answers", own.len());
        findings.extend(own.iter().flat_map(|(_, held)| held.wrong.clone()));
        if !update {
            findings.extend(own.iter().flat_map(|(_, held)| held.others.clone()));
        } else if own.iter().any(|(example, held)| held.text != example.text) {
            let text = with(&tree.files[path], &own);
            std::fs::write(repo.path(path), text).with_context(|| format!("writing {path}"))?;
            println!("{path}: written");
        }
    }
    let verdict = tree::report("readmes", &mut findings);
    if held.iter().any(|held| !held.others.is_empty()) && !update {
        println!("`cargo xtask readmes --update` writes what the commands print");
    }
    Ok(verdict)
}

/// A README with these examples in the places of its own.
fn with(readme: &str, examples: &[(&Example, &Held)]) -> String {
    let lines: Vec<&str> = readme.lines().collect();
    let mut out = String::new();
    let mut from = 0;
    for (example, held) in examples {
        out.extend(lines[from..example.line].iter().map(|line| format!("{line}\n")));
        out += &held.text;
        from = example.line + example.text.lines().count();
    }
    out.extend(lines[from..].iter().map(|line| format!("{line}\n")));
    out
}

/// Where the files are that these examples read.
fn places_of_files(
    repo: &Repo,
    files: &BTreeMap<String, String>,
    examples: &[Example],
) -> Result<BTreeMap<String, PathBuf>> {
    let needed: BTreeSet<String> =
        examples.iter().flat_map(|example| files_of(example, files.keys())).collect();
    if needed.is_empty() {
        return Ok(BTreeMap::new());
    }
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(DEFAULT_SET)?;
    let place = |name: String| {
        let path = &files[&name];
        let (input, inside) = path.split_once('/').unwrap_or((path, ""));
        let is_input = versions.inputs().any(|(own, _)| own == input);
        let place = if is_input { set.directory(input)?.join(inside) } else { repo.path(path) };
        ensure!(place.is_file(), "{LIST}: `{name}` is `{path}`, which is not there");
        Ok((name, place))
    };
    needed.into_iter().map(place).collect()
}

/// What Lean says of an example, in a directory of its own with the files that it reads.
fn run(
    repo: &Repo,
    lean: &Toolchain,
    place: &Path,
    example: &Example,
    files: &BTreeMap<String, PathBuf>,
) -> Result<Vec<Message>> {
    std::fs::create_dir_all(place).with_context(|| format!("creating {}", place.display()))?;
    std::fs::write(place.join("Example.lean"), &example.text).context("writing the example")?;
    for name in files_of(example, files.keys()) {
        ensure!(!name.contains('/'), "{LIST}: `{name}` is no plain name");
        std::os::unix::fs::symlink(&files[&name], place.join(&name))
            .with_context(|| format!("a link for {name}"))?;
    }
    let mut command = lean.on(repo, &lean.program("lean"), &repo.path(lake::BUILD).join(lake::MODULES));
    // It writes that when it has read all of the example, and not when a command has ended it before.
    let whole = place.join("Example.olean");
    command.current_dir(place).args(["--json", "-o"]).arg(&whole).arg("Example.lean");
    let ended = processes::within(&mut command, &place.join("said.txt"), TIME)?;
    let mut messages = Vec::new();
    for line in ended.said.lines().filter(|line| !line.trim().is_empty()) {
        let Ok(message) = serde_json::from_str::<Message>(line) else {
            bail!("Lean says something else than messages: {line}");
        };
        messages.push(message);
    }
    let has_error = messages.iter().any(|message| message.severity == "error");
    if let (Err(why), false) = (ended.how, has_error) {
        bail!("Lean {why}, and no message says why");
    }
    ensure!(has_error || whole.is_file(), "Lean has not read all of it: a command has ended it before");
    Ok(messages)
}

/// Do this for each example, as many at once as there is memory for, and give the results in their order.
fn at_once<T: Send>(
    examples: &[Example],
    work: impl Fn(usize, &Example) -> Result<T> + Sync,
) -> Result<Vec<T>> {
    let next = AtomicUsize::new(0);
    let threads = usize::try_from(processes::jobs(MEMORY))?.min(examples.len().max(1));
    let mut done: Vec<(usize, Result<T>)> = std::thread::scope(|scope| {
        let own = || {
            let mut own = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(example) = examples.get(i) else { return own };
                own.push((i, work(i, example)));
            }
        };
        let threads: Vec<_> = (0..threads).map(|_| scope.spawn(own)).collect();
        threads.into_iter().flat_map(|thread| thread.join().expect("no thread panicked")).collect()
    });
    done.sort_by_key(|(i, _)| *i);
    done.into_iter().map(|(_, result)| result).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const README: &str = "# Words\n\n```lean\nout of the section\n```\n\n## Use it from Lean\n\nA word.\n\n```lean\nimport Demo.Words\n\n\
        #eval count \"a b\"\n-- 2\n\n-- About what comes next.\ndef two := 2\n```\n\n```\nno Lean\n```\n\n  ```lean skip\n  #eval 1\n  ```\n\n\
        ## Another\n\n```lean\n#eval 3\n```\n";

    const NOTHING: [&str; 0] = [];

    fn tree(files: &[(&str, &str)]) -> Tree {
        Tree::of(files)
    }

    fn message(line: usize, severity: &str, data: &str) -> Message {
        Message {
            data: data.to_string(),
            pos: Position { line },
            severity: severity.to_string(),
            is_silent: false,
        }
    }

    /// spec 003 FR19: every block that is marked `lean` is an example, and those of the section are found.
    #[test]
    fn examples_of_a_readme_are_found() {
        let all = examples("a/README.md", README);
        let lines: Vec<usize> = all.iter().map(|example| example.line).collect();
        assert_eq!(lines, [3, 11, 25, 31]);
        assert_eq!(all[1].text.lines().next(), Some("import Demo.Words"));
        assert_eq!(imports(&all[1]).collect::<Vec<_>>(), ["Demo.Words"]);
        let own: Vec<usize> = in_section("a/README.md", README).iter().map(|example| example.line).collect();
        assert_eq!(own, [11, 25]);
        for none in [
            "",
            "## Use it from Lean\n\nNothing.\n",
            "```\n## Use it from Lean\n```\n```lean\n#eval 1\n```\n",
        ] {
            assert!(in_section("a", none).is_empty(), "{none}");
        }
    }

    /// spec 003 FR19: a command goes to where the next one begins, and what it prints is said right below it.
    #[test]
    fn commands_have_the_lines_below_them() {
        let text = "/-- About it.\n#eval 0 -/\ndef a :=\n  1\n\n  + 1\n#eval a\n-- 2\n--\n-- three\n\n-- not about it\n#check a -- beside it\n\
                    def s := \"one\n#eval 2\n\"\n#eval \"-- 3\"\n";
        let found = commands(text);
        let of = |command: &Asked| (command.first, command.last, command.says.clone(), command.is_question);
        assert_eq!(
            found.iter().map(of).collect::<Vec<_>>(),
            [
                (2, 5, 6..6, false),
                (6, 6, 7..10, true),
                (12, 12, 13..13, true),
                (13, 15, 16..16, false),
                (16, 16, 17..17, true)
            ]
        );
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(said(&lines[7..10]), ["2", "", "three"]);
    }

    /// spec 003 FR19: what a command prints and no line says is refused, and so is what a line says and nothing prints, and each error and
    /// warning. With `--update` the lines say what is printed, and nothing else changes.
    #[test]
    fn what_is_printed_is_what_stands_there() {
        let example = |text: &str| Example { readme: "a/README.md".into(), line: 10, text: text.into() };
        let own = example(
            "import A\n\n#eval 1 + 1\n-- 2\n\n-- About f.\ndef f := 1\n-- And this is about g.\ndef g := 2\n",
        );
        let held = compare(&own, &[message(3, "information", "2\n")]);
        assert_eq!(
            (held.others.len(), held.wrong.len(), held.text.as_str(), held.answers),
            (0, 0, own.text.as_str(), 1)
        );

        let other = compare(&own, &[message(3, "information", "3 \n\n4\n")]);
        assert_eq!((other.others.len(), other.others[0].line), (1, 13));
        assert!(
            other.others[0].message.contains("prints this:\n    3\n    \n    4"),
            "{}",
            other.others[0].message
        );
        assert_eq!(other.text, own.text.replace("-- 2\n", "-- 3\n--\n-- 4\n"));
        assert_eq!(compare(&example(&other.text), &[message(3, "information", "3 \n\n4\n")]).others, []);

        let nothing = compare(&own, &[]);
        assert!(nothing.others[0].message.starts_with("prints nothing"), "{}", nothing.others[0].message);
        assert_eq!(nothing.text, own.text.replace("-- 2\n", ""));

        let bare = example("#eval 1\n#eval 2\n-- 2\n");
        let held = compare(&bare, &[message(1, "information", "1"), message(2, "information", "2")]);
        assert_eq!((held.others.len(), held.text.as_str()), (1, "#eval 1\n-- 1\n#eval 2\n-- 2\n"));

        for severity in ["error", "warning"] {
            let held = compare(&own, &[message(3, "information", "2"), message(7, severity, "no")]);
            assert_eq!((held.wrong.len(), held.wrong[0].line), (1, 17));
            assert!(held.wrong[0].message.ends_with(&format!("{severity}: no")));
            // One that does not work prints less than it says, and what it says is not lost for that.
            let held = compare(&own, &[message(1, severity, "no")]);
            assert_eq!((held.others.len(), held.text.as_str()), (1, own.text.as_str()));
        }
        let silent = Message { is_silent: true, ..message(7, "information", "by the way") };
        assert_eq!(compare(&own, &[message(3, "information", "2"), silent]).wrong, []);
    }

    /// spec 003 FR19: only the lines below the commands change in a README.
    #[test]
    fn a_readme_is_written_with_what_is_printed() {
        let all = examples("a/README.md", README);
        let messages =
            [vec![], vec![message(3, "information", "3")], vec![message(1, "information", "1")], vec![]];
        let held: Vec<Held> =
            all.iter().zip(&messages).map(|(example, messages)| compare(example, messages)).collect();
        let own: Vec<(&Example, &Held)> = all.iter().zip(&held).collect();
        let expected = README.replace("-- 2\n", "-- 3\n");
        assert_eq!(with(README, &own[..2]), expected);
    }

    /// spec 003 FR19: a system whose Lean is here has the section, with an example, and a line in the README of the whole project; a library that
    /// is a part of another one's system is in the list; and the list has no line that nobody needs.
    #[test]
    fn systems_have_a_readme() {
        let root =
            "## Use it from Lean\n\n| [A](lean/Demo/README.md) |\n| [B](subprojects/net/README.md) |\n";
        let list =
            |within: &str, files: &str| format!("[files]\n{files}[within]\n\"Host\" = \"Demo\"\n{within}");
        let found = |root: &str, readme: &str, list: &str| -> Vec<String> {
            let tree = tree(&[
                ("lean/Demo/Words.lean", ""),
                ("lean/Demo/README.md", readme),
                ("lean/Host/A.lean", ""),
                ("lean/React/README.md", "# To come"),
                ("subprojects/net/lean/Net/A.lean", ""),
                ("subprojects/net/README.md", README),
                ("README.md", root),
                (LIST, list),
            ]);
            check(&tree)
                .unwrap()
                .into_iter()
                .map(|finding| format!("{}: {}", finding.path, finding.message))
                .collect()
        };
        assert_eq!(found(root, README, &list("", "")), NOTHING);
        let missing = found(root, "# Words\n", &list("", ""));
        assert!(
            missing[0].starts_with("lean/Demo/README.md: has no section") && missing.len() == 2,
            "{missing:?}"
        );
        for root in [
            "",
            "[A](lean/Demo/README.md) [B](subprojects/net/README.md)\n\n## Use it from Lean\n\nNothing.\n",
        ] {
            let missing = found(root, README, &list("", ""));
            assert!(
                missing.len() == 2
                    && missing[0].starts_with("README.md: has no line for `lean/Demo/README.md`"),
                "{missing:?}"
            );
        }
        for (within, files) in [
            ("\"React\" = \"Demo\"\n", ""),
            ("\"Net\" = \"Nobody\"\n", ""),
            ("\"Net\" = \"Host\"\n", ""),
            ("\"Net\" = \" \"\n", ""),
            ("\"Net\" = \"Demo \"\n", ""),
            ("", "\"a.ttf\" = \"tests/a.ttf\"\n"),
        ] {
            let found = found(root, README, &list(within, files));
            assert!(found.len() == 1 && found[0].starts_with(LIST), "{within}{files}: {found:?}");
        }
        assert_eq!(found(root, README, &list("\"Net\" = \"what programs of ours share\"\n", "")), NOTHING);
        // Those that are committed.
        let repo = Repo::find().unwrap();
        assert_eq!(check(&Tree::load(&repo).unwrap()).unwrap(), []);
    }

    /// spec 003 FR19, spec 005 FR2: an example has nothing that a proof may not rest on, whatever Lean says of it, and a block that looks like an
    /// example is one. What it reads of an input is in the input's `used-by`.
    #[test]
    fn examples_have_nothing_that_is_refused() {
        let found = |text: &str, external: &str| -> Vec<String> {
            let tree = tree(&[
                ("subprojects/fonts/README.md", text),
                ("external.toml", external),
                (LIST, "[files]\n\"a.ttf\" = \"fonts/a.ttf\"\n[within]\n"),
            ]);
            let found = check(&tree).unwrap().into_iter();
            found.map(|finding| format!("{}:{}", finding.path, finding.line)).collect()
        };
        let external = "[fonts]\nused-by = [\"gen\", \"readmes fonts\"]\n";
        let reads = "```lean\n#eval f \"a.ttf\"\n```\n";
        assert_eq!(found(reads, external), NOTHING);
        for other in ["gen", "readmes net", "conformance fonts/a"] {
            let external = format!("[fonts]\nused-by = [\"{other}\"]\n");
            assert_eq!(found(reads, &external), ["external.toml:0"], "{other}");
        }
        for (code, is_refused) in [
            ("axiom a : 1 = 2", true),
            ("set_option warn.sorry false in theorem a : 1 = 2 := by simp", true),
            ("theorem a : 1 = 2 := sorry", true),
            ("theorem a : 1 = 1 := by decide +native", true),
            ("theorem a : 1 = 1 := by native_decide", true),
            ("set_option debug.skipKernelTC true in", true),
            ("theorem a (b : BitVec 8) : b = b := by bv_decide", true),
            ("theorem a : 1 = 1 := Lean.ofReduceBool _ _ rfl", true),
            ("@[implemented_by b] def a := 1", true),
            ("private partial def a : Nat := a", true),
            ("-- no axiom, and nothing `partial`", false),
            ("def partial' := \"sorry\"", false),
        ] {
            let lines = found(&format!("{reads}\n```lean\n\n{code}\n```\n"), external);
            assert_eq!(lines, vec!["subprojects/fonts/README.md:7"; usize::from(is_refused)], "{code}");
        }
        for (block, is_refused) in [
            ("```lean4\n```", true),
            ("```Lean\n```", true),
            ("```Lean4 x\n```", true),
            ("````lean\n````", true),
            ("~~~\n~~~", true),
            ("```leanTex\n```", true),
            ("```lean\n#eval 1", true),
            ("```", true),
            ("```text\n```", false),
            ("```\n```", false),
            ("  ``` lean\n  ```", false),
        ] {
            let lines: BTreeSet<String> =
                found(&format!("{reads}\n{block}\n"), external).into_iter().collect();
            let is_first = lines.first().is_some_and(|line| line == "subprojects/fonts/README.md:5");
            assert_eq!((is_first, lines.is_empty()), (is_refused, !is_refused), "{block}: {lines:?}");
        }
    }

    /// spec 003 FR19: an example that ends Lean before the end of its file is refused, and one that imports a module of ours that is gone, whose
    /// old build Lean would take.
    #[test]
    fn an_example_is_read_to_its_end() {
        let repo = Repo::find().unwrap();
        let lean = Toolchain::pinned(&repo).unwrap();
        let example = |text: &str| Example { readme: "a/README.md".into(), line: 10, text: text.into() };
        let place = std::env::temp_dir().join(format!("lean-web-readmes-{}", std::process::id()));
        let said = |i: usize, text: &str| {
            run(&repo, &lean, &place.join(i.to_string()), &example(text), &BTreeMap::new())
        };
        let whole = said(0, "#eval 1 + 1\ntheorem a : 1 = 1 := rfl\n").unwrap();
        assert_eq!((whole.len(), whole[0].data.as_str()), (1, "2"));
        assert_eq!(said(1, "theorem a : 1 = 2 := rfl\n").unwrap()[0].severity, "error");
        for ended in ["IO.Process.exit 0", "IO.Process.exit 1"] {
            let text = format!("#eval 1\n#eval ({ended} : IO Unit)\ntheorem a : 1 = 2 := rfl\n");
            assert!(said(2 + usize::from(ended.ends_with('1')), &text).is_err(), "{ended}");
        }
        std::fs::remove_dir_all(&place).unwrap();

        let known = BTreeSet::from(["Compression.Zlib".to_string()]);
        let of = |text: &str| -> Vec<usize> {
            gone(&example(text), &known).into_iter().map(|finding| finding.line).collect()
        };
        assert_eq!(of("import Compression.Zlib\nimport Lean\nimport Compression.Old\n"), [13]);
    }

    /// spec 003 FR19, spec 004 FR10: a landing compiles the examples of the READMEs that it changes, and of those that import what it changes.
    #[test]
    fn a_landing_has_the_examples_that_it_reaches() {
        let tree = tree(&[
            ("lean/Demo/README.md", README),
            ("subprojects/net/README.md", "```lean\nimport Net.A\n```\n"),
            ("docs/README.md", README),
            ("lean/Demo/notes.md", README),
            ("README.md", "```\nno Lean\n```\n"),
        ]);
        let of = |files: &[&str], tools: &[&str], module: &str| -> Vec<String> {
            let changed = Differences {
                commands: files
                    .iter()
                    .filter(|path| path.contains(' '))
                    .map(|line| line.to_string())
                    .collect(),
                files: files.iter().map(|path| path.to_string()).collect(),
                tools: tools.iter().map(|tool| tool.to_string()).collect(),
                ..Differences::default()
            };
            of_plan(&tree, &changed, &|other| other == module).into_iter().collect()
        };
        assert_eq!(of(&["docs/README.md", "lean/Demo/notes.md"], &[], ""), NOTHING);
        assert_eq!(of(&[], &[], "Demo.Words"), ["lean/Demo/README.md"]);
        assert_eq!(of(&[], &[], "Net.A"), ["subprojects/net/README.md"]);
        assert_eq!(of(&["lean/Demo/README.md"], &[], ""), ["lean/Demo/README.md"]);
        assert_eq!(of(&["readmes net", "conformance net/a"], &[], ""), ["subprojects/net/README.md"]);
        assert_eq!(of(&[LIST], &[], "").len(), 2);
        assert_eq!(of(&[], &["readmes"], "").len(), 2);
    }

    /// spec 003 FR19: an example reads a file by a plain name, and gets the one that the list says.
    #[test]
    fn examples_name_their_files() {
        let files: BTreeMap<String, String> = [("a.ttf", "font-corpus/a.ttf"), ("b.gz", "tests/b.gz")]
            .map(|(a, b)| (a.into(), b.into()))
            .into();
        let example = |text: &str| Example { readme: "a".into(), line: 1, text: text.into() };
        assert_eq!(
            files_of(&example("#eval IO.FS.readBinFile \"a.ttf\" -- \"b.gz\""), files.keys()),
            ["a.ttf"]
        );
        assert_eq!(path_of("Compression").unwrap(), "subprojects/compression/README.md");
        assert_eq!(path_of("compression").unwrap(), "subprojects/compression/README.md");
        assert_eq!(path_of("EcmaParse").unwrap(), "lean/EcmaParse/README.md");
        assert_eq!(path_of("lean-web").unwrap(), "README.md");
        assert!(path_of("Nothing").is_err());
    }
}
