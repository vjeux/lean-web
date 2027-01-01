//! `cargo xtask spec-check`: the rules of specs/README.md (spec 003 FR6, spec 006 FR3, FR7).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result};
use versions::Versions;

use crate::citations::{self, Citation, Item};
use crate::cli::{Args, Command, Request, Verdict};
use crate::commits::{self, WHOLE_FROM};
use crate::diff;
use crate::layout;
use crate::lean;
use crate::repo::{self, Repo};
use crate::specs::{self, Entry, Requirement, Spec};
use crate::tree::{self, Finding, Tree};
use crate::{own_comparisons, own_suites, texts};

/// Why something that a table names does not hold a requirement.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Why {
    Wrong(String),
    /// By a rule that holds from `WHOLE_FROM`.
    Soon(String),
}

/// Requirements of one spec, by how far their verification is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    pub requirements: usize,
    /// With at least one entry that resolves.
    pub resolved: usize,
}

pub fn spec_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    if args.flag("citations") {
        let tree = Tree::load(repo)?;
        for line in shown_citations(&tree, &specs::read(&tree).0) {
            println!("{line}");
        }
    }
    let inputs = if args.flag("inputs") { texts::check(repo)? } else { Verdict::Pass };
    if args.flag("whole-names") {
        let tree = Tree::load(repo)?;
        for (path, text) in with_whole_names(&tree) {
            std::fs::write(repo.path(&path), text).with_context(|| format!("writing {path}"))?;
            println!("{path}: names are whole now");
        }
    }
    for of_one in args.values("lines") {
        let path = cut_into_lines(repo, of_one)?;
        println!("{path}: {of_one} has a line for each of its tests");
    }
    let specs = check_repo(repo, args.flag("coverage"))?;
    Ok(Verdict::pass_if(inputs == Verdict::Pass && specs == Verdict::Pass))
}

/// Cut the row of a requirement, `004 FR10`, in the verification plan of its spec into a line for each entry.
fn cut_into_lines(repo: &Repo, of_one: &str) -> Result<String> {
    let wrong = || format!("`{of_one}` is no requirement: write it as `004 FR10`");
    let (number, requirement) = of_one.split_once(" FR").with_context(wrong)?;
    let (number, requirement): (u16, u16) =
        (number.parse().with_context(wrong)?, requirement.parse().with_context(wrong)?);
    let tree = Tree::load(repo)?;
    let (specs, _) = specs::read(&tree);
    let spec = specs.get(&number).with_context(|| format!("no spec {number:03}"))?;
    let text = specs::with_a_line_for_each(&tree.files[&spec.path], &[requirement].into());
    std::fs::write(repo.path(&spec.path), text).with_context(|| format!("writing {}", spec.path))?;
    Ok(spec.path.clone())
}

/// The specs in whose verification plans a name is only the end of the one that it means, with the whole names. One that fits
/// several stays, for only its author knows which is meant.
fn with_whole_names(tree: &Tree) -> Vec<(String, String)> {
    let tests = tests(tree);
    let (specs, _) = specs::read(tree);
    let mut changed = Vec::new();
    for spec in specs.values() {
        let mut lines: Vec<String> = tree.files[&spec.path].split('\n').map(str::to_string).collect();
        for row in &spec.rows {
            for named in row.entries.iter().chain(&row.explained) {
                let (Entry::Test(name) | Entry::Theorem(name)) = named else { continue };
                let is_theorem = matches!(named, Entry::Theorem(_));
                if let [test] = &meant(&tests, name, is_theorem)[..] {
                    let word = if is_theorem { "theorem " } else { "" };
                    let line = &mut lines[row.line - 1];
                    *line = line.replace(&format!("`{word}{name}`"), &format!("`{word}{}`", test.name));
                }
            }
        }
        let text = lines.join("\n");
        if text != tree.files[&spec.path] {
            changed.push((spec.path.clone(), text));
        }
    }
    changed
}

/// The tests, or only the theorems, that a name can mean: the one with this whole name, or all that end with it.
fn meant<'a>(tests: &'a [Test], name: &str, only_theorems: bool) -> Vec<&'a Test> {
    let named: Vec<&Test> =
        tests.iter().filter(|test| test.is_called(name) && (test.is_theorem || !only_theorems)).collect();
    let whole: Vec<&Test> = named.iter().copied().filter(|test| test.name == name).collect();
    if whole.is_empty() { named } else { whole }
}

/// Every citation, with what the cited requirement, decision or question is called, for whoever reads whether it still
/// means that.
fn shown_citations(tree: &Tree, specs: &BTreeMap<u16, Spec>) -> Vec<String> {
    let mut shown = Vec::new();
    for (path, text) in &tree.files {
        for Citation { spec: number, item, line } in citations::citations(text) {
            let spec = specs.get(&number);
            let (item, title) = match item {
                Some(item) => (format!(" {item}"), spec.and_then(|spec| spec.titles.get(&item)).cloned()),
                None => (String::new(), spec.map(|spec| spec.id.clone())),
            };
            let title = title.unwrap_or("which does not exist".to_string());
            shown.push(format!("{path}:{line}: spec {number:03}{item} ({title})"));
        }
    }
    shown
}

/// The line of a commit's message that says that the citations of something still mean it, although it has another title now.
const HOLDS: &str = "Citations-hold:";

/// A requirement, a decision or a question that has another title than at `base`: each citation of it in another file is
/// changed too, or a commit of the branch says that they still hold (spec 003 FR18). After a renumbering the number that is
/// cited is still there, and means something else.
pub fn check_renamed(repo: &Repo, base: &str, tree: &Tree, messages: &str) -> Result<Vec<Finding>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let mut before = Tree::default();
    let files = git(&["ls-tree", "-r", "-z", "--name-only", base])?;
    for path in files.split('\0').filter(|path| path.ends_with("/spec.md")) {
        before.files.insert(path.to_string(), git(&["show", &format!("{base}:{path}")])?);
    }
    let (now, _) = specs::read(tree);
    let old: BTreeSet<&str> = files.split('\0').collect();
    let mut changed: BTreeSet<(String, usize)> =
        diff::added(repo, &["diff", base])?.into_iter().map(|line| (line.path, line.line)).collect();
    // What git does not know yet is not in the difference.
    for (path, text) in tree.files.iter().filter(|(path, _)| !old.contains(path.as_str())) {
        changed.extend((1..=text.lines().count()).map(|line| (path.clone(), line)));
    }
    Ok(left_behind(tree, &specs::read(&before).0, &now, &changed, messages))
}

fn left_behind(
    tree: &Tree,
    before: &BTreeMap<u16, Spec>,
    now: &BTreeMap<u16, Spec>,
    changed: &BTreeSet<(String, usize)>,
    messages: &str,
) -> Vec<Finding> {
    let title = |specs: &BTreeMap<u16, Spec>, number: u16, item: Item| -> Option<String> {
        specs.get(&number)?.titles.get(&item).cloned()
    };
    let hold: BTreeSet<(u16, Option<Item>)> = commits::labelled(messages, HOLDS)
        .iter()
        .flat_map(|line| citations::citations(line))
        .map(|citation| (citation.spec, citation.item))
        .collect();
    let mut findings = Vec::new();
    for (path, text) in &tree.files {
        for Citation { spec: number, item, line } in citations::citations(text) {
            let Some(item) = item.filter(|item| !hold.contains(&(number, Some(*item)))) else { continue };
            let is_own = now.get(&number).is_some_and(|spec| spec.path == *path);
            if is_own || changed.contains(&(path.clone(), line)) {
                continue;
            }
            if let (Some(old), Some(new)) = (title(before, number, item), title(now, number, item))
                && old != new
            {
                let message = format!(
                    "cites spec {number:03} {item}, which was `{old}` and is `{new}`: change it, or say in a commit \
                     that every citation still means it: `{HOLDS} spec {number:03} {item}` (spec 003 FR18)"
                );
                findings.push(Finding::new(path, line, message));
            }
        }
    }
    findings
}

/// Check the working tree; `coverage` prints how each requirement stands.
pub fn check_repo(repo: &Repo, coverage: bool) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let checked = check(&tree, crate::COMMANDS);
    let (mut findings, told) = refused_at(commits::newest(repo)?, checked.findings, checked.soon);
    told.iter().for_each(|line| println!("{line}"));
    match Versions::load(&repo.root)?.set(versions::DEFAULT_SET)?.if_there("test262")? {
        Some(suite) => findings.extend(missing_slices(&specs::read(&tree).0, &suite.join("test"))),
        None => println!(
            "the slices of test262 that the verification plans name were not looked up: it is not fetched"
        ),
    }
    let verdict = tree::report("spec-check", &mut findings);
    if coverage {
        for line in &checked.lines {
            println!("{line}");
        }
    }
    let total = checked.coverage.values().fold(Coverage::default(), |a, c| Coverage {
        requirements: a.requirements + c.requirements,
        resolved: a.resolved + c.resolved,
    });
    println!(
        "spec-check: {} specs ({} Active), {} requirements, {} with a verification that resolves, {} names in \
         verification plans and {} citations looked up",
        checked.coverage.len(),
        checked.active,
        total.requirements,
        total.resolved,
        checked.names,
        checked.citations,
    );
    Ok(verdict)
}

/// What is refused in a commit of this time, and what is only told: what the rules of `WHOLE_FROM` find before they hold.
fn refused_at(time: u64, findings: Vec<Finding>, soon: Vec<Finding>) -> (Vec<Finding>, Vec<String>) {
    if time >= WHOLE_FROM || soon.is_empty() {
        return ([findings, soon].concat(), Vec::new());
    }
    let mut told: Vec<String> = soon.iter().map(|finding| format!("not refused yet: {finding}")).collect();
    told.push(format!(
        "spec-check: {} found that are refused in commits from Dec 29 2026, 06:00 UTC (spec 005 FR14)",
        soon.len()
    ));
    (findings, told)
}

/// What `check` found.
pub struct Checked {
    pub findings: Vec<Finding>,
    /// What is refused from `WHOLE_FROM`.
    pub soon: Vec<Finding>,
    pub coverage: BTreeMap<u16, Coverage>,
    pub active: usize,
    /// What the verification plans name without `TODO`.
    pub names: usize,
    pub citations: usize,
    /// One line per requirement, for `--coverage`.
    pub lines: Vec<String>,
}

pub fn check(tree: &Tree, commands: &[Command]) -> Checked {
    let (specs, mut findings) = specs::read(tree);
    check_index(tree, &specs, &mut findings);
    check_owners(tree, &specs, &mut findings);
    let citations = check_citations(tree, &specs, &mut findings);
    let tests = tests(tree);
    check_plans(&tests, &specs, &mut findings);
    for command in commands {
        for req in command.serves {
            if !specs.get(&req.0).is_some_and(|s| s.has(Item::Requirement(req.1))) {
                findings.push(Finding::new(
                    "xtask/src/main.rs",
                    0,
                    format!("`{}` serves {req}, which does not exist", command.name),
                ));
            }
        }
    }
    let resolver = Resolver { tree, tests: &tests, commands };
    let mut soon = Vec::new();
    let mut coverage = BTreeMap::new();
    let mut lines = Vec::new();
    for spec in specs.values() {
        let mut count = Coverage::default();
        for requirement in &spec.requirements {
            count.requirements += 1;
            let standing = check_requirement(spec, requirement, &resolver, &mut findings, &mut soon);
            count.resolved += usize::from(standing.is_ok());
            let shown = standing.err().unwrap_or_else(|| "resolves".to_string());
            lines.push(format!("  spec {:03} FR{:<3} {shown}", spec.number, requirement.number));
        }
        lines.push(format!("{}: {} of {} resolve", spec.id, count.resolved, count.requirements));
        coverage.insert(spec.number, count);
    }
    let active = specs.values().filter(|s| s.is_active()).count();
    let named =
        specs.values().flat_map(|spec| &spec.rows).flat_map(|row| row.entries.iter().chain(&row.explained));
    let names = named.filter(|entry| !matches!(entry, Entry::Todo(_) | Entry::Review)).count();
    Checked { findings, soon, coverage, active, names, citations, lines }
}

/// Whether a requirement has a verification that resolves; if not, why. In an Active spec that is
/// a finding. An entry that names something missing is one in every spec, unless it says `TODO`, and
/// so is an explanation that does.
fn check_requirement(
    spec: &Spec,
    requirement: &Requirement,
    resolver: &Resolver,
    findings: &mut Vec<Finding>,
    soon: &mut Vec<Finding>,
) -> Result<(), String> {
    let number = requirement.number;
    let first = spec.rows_of(number).next().ok_or("no row")?;
    let mut missing = Vec::new();
    let mut resolves = false;
    for row in spec.rows_of(number) {
        let mut find = |message| findings.push(Finding::new(&spec.path, row.line, message));
        let mut tell =
            |why: &str| soon.push(Finding::new(&spec.path, row.line, format!("FR{number}: {why}")));
        for entry in &row.entries {
            match resolver.resolve(spec.number, requirement, entry) {
                Ok(counts) => resolves |= counts,
                Err(Why::Soon(why)) => {
                    tell(&why);
                    missing.push(why);
                }
                Err(Why::Wrong(why)) => {
                    if spec.is_active() {
                        find(format!("FR{number} of an Active spec: {why}"));
                    } else if !matches!(entry, Entry::Todo(_)) {
                        find(format!("FR{number}: {why}; what is still to come says `TODO`"));
                    }
                    if let Entry::Todo(what) = entry
                        && let Some(test) = resolver.done(what, (spec.number, Item::Requirement(number)))
                    {
                        find(format!("FR{number}: `TODO {what}` is there, as `{}`", test.name));
                    }
                    missing.push(why);
                }
            }
        }
        for named in row.explained.iter().filter(|named| !matches!(named, Entry::Todo(_))) {
            match resolver.resolve(spec.number, requirement, named) {
                Ok(_) => {}
                Err(Why::Soon(why)) => tell(&why),
                Err(Why::Wrong(why)) => find(format!("FR{number}: {why}; what is still to come says `TODO`")),
            }
        }
    }
    if spec.is_active() && !resolves {
        let message = format!("FR{number} of an Active spec has no verification that resolves");
        findings.push(Finding::new(&spec.path, first.line, message));
    }
    if resolves { Ok(()) } else { Err(missing.join("; ")) }
}

/// What the verification plans run of test262 and its directory `tests` does not have. The expectations only say which
/// directories run whole, so for them everything below one is run, `language/expressions/{yield,await}` too.
fn missing_slices(specs: &BTreeMap<u16, Spec>, tests: &Path) -> Vec<Finding> {
    let slices = |named: &Entry| -> Vec<String> {
        match named {
            Entry::Suite(name) => name.strip_prefix("test262/").map(str::to_string).into_iter().collect(),
            Entry::Xtask(line) => {
                let argv: Vec<String> = line.split_whitespace().map(str::to_string).collect();
                match crate::cli::parse(crate::COMMANDS, &argv) {
                    Ok(Request::Run(command, args)) if command.name == "conformance" => {
                        match &args.positional[..] {
                            [suite, slices @ ..] if suite == "test262" => slices.to_vec(),
                            _ => Vec::new(),
                        }
                    }
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    };
    let mut findings = Vec::new();
    for spec in specs.values() {
        for row in &spec.rows {
            let named = row.entries.iter().chain(&row.explained).flat_map(slices);
            for slice in named.filter(|slice| !tests.join(slice).exists()) {
                let message = format!("FR{}: test262 has no `{slice}`", row.requirement);
                findings.push(Finding::new(&spec.path, row.line, message));
            }
        }
    }
    findings
}

/// specs/README.md lists every spec, those of the sub-projects too.
fn check_index(tree: &Tree, specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) {
    let index = "specs/README.md";
    let Some(text) = tree.files.get(index) else { return findings.push(Finding::new(index, 0, "missing")) };
    for spec in specs.values() {
        let link = spec.path.strip_prefix("specs/").map_or(format!("../{}", spec.path), str::to_string);
        if !text.contains(&format!("({link})")) {
            findings.push(Finding::new(index, 0, format!("does not list {}", spec.id)));
        }
    }
}

/// The owner of a spec is a lane of the milestones spec's `## Lanes`.
fn check_owners(tree: &Tree, specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) {
    let Some(text) = specs.get(&6).and_then(|s| tree.files.get(&s.path)) else { return };
    let lanes: BTreeSet<&str> = text
        .lines()
        .skip_while(|l| *l != "## Lanes")
        .skip(1)
        .take_while(|l| !l.starts_with("## "))
        .filter_map(|l| l.strip_prefix("- **")?.split_once("**:").map(|(name, _)| name))
        .collect();
    for spec in specs.values() {
        for owner in &spec.owners {
            if !lanes.contains(owner.as_str()) {
                findings.push(Finding::new(
                    &spec.path,
                    1,
                    format!("owner `{owner}` is not a lane of spec 006"),
                ));
            }
        }
    }
}

/// Everything cited anywhere in the repository exists. The number of citations checked.
fn check_citations(tree: &Tree, specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) -> usize {
    let mut count = 0;
    for (path, text) in &tree.files {
        for citation in citations::citations(text) {
            count += 1;
            let number = citation.spec;
            let message = match (specs.get(&number), citation.item) {
                (None, _) => format!("cites spec {number:03}, which does not exist"),
                (Some(spec), Some(item)) if !spec.has(item) => {
                    format!("cites spec {number:03} {item}, which does not exist")
                }
                _ => continue,
            };
            findings.push(Finding::new(path, citation.line, message));
        }
    }
    count
}

/// A lane writes its plan before its first code (spec 006 FR3): a spec that a test protects has a
/// plan.md. The coordinator's specs are rules that every lane's tests protect, and are exempt.
fn check_plans(tests: &[Test], specs: &BTreeMap<u16, Spec>, findings: &mut Vec<Finding>) {
    let mut told = BTreeSet::new();
    for test in tests {
        for (number, _) in &test.protects {
            let Some(spec) = specs.get(number) else { continue };
            if !spec.has_plan && spec.owners != ["coordinator"] && told.insert(*number) {
                let message = format!(
                    "`{}` protects spec {number:03}, which has no plan.md yet: its lane writes specs/{}/plan.md before its first code (spec 006 FR3)",
                    test.name, spec.id
                );
                findings.push(Finding::new(&test.path, 0, message));
            }
        }
    }
}

/// A Rust test, a Lean theorem, or a Lean definition that a `#guard` or a `run_meta` runs.
#[derive(Clone, Debug)]
struct Test {
    path: String,
    /// Full in Lean.
    name: String,
    is_theorem: bool,
    /// What its comment says it protects: the citations it starts with.
    protects: Vec<(u16, Item)>,
}

impl Test {
    /// Whether it is called `name`, or ends with it after a dot.
    fn is_called(&self, name: &str) -> bool {
        self.name.strip_suffix(name).is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
    }
}

struct Resolver<'a> {
    tree: &'a Tree,
    tests: &'a [Test],
    commands: &'a [Command],
}

impl Resolver<'_> {
    /// Whether a verification entry holds its requirement; an error, saying why, if it names
    /// something that does not exist. A review beside other entries is allowed on any requirement,
    /// and counts only for one marked *(review)*.
    fn resolve(&self, spec: u16, requirement: &Requirement, entry: &Entry) -> Result<bool, Why> {
        match entry {
            Entry::Todo(what) => Err(Why::Wrong(format!("TODO {what}").trim_end().to_string())),
            Entry::Review => Ok(requirement.review),
            Entry::Test(name) => self.named(name, false, (spec, Item::Requirement(requirement.number))),
            Entry::Theorem(name) => self.named(name, true, (spec, Item::Requirement(requirement.number))),
            Entry::Xtask(line) => self.command(line).map_err(Why::Wrong),
            Entry::Suite(name) => self.suite(name).map_err(Why::Wrong),
        }
    }

    /// A test or a theorem that a table names: it is there, by its whole name, there is no other one of that name, and its
    /// comment starts with the requirement.
    fn named(&self, name: &str, only_theorems: bool, wanted: (u16, Item)) -> Result<bool, Why> {
        let meant = meant(self.tests, name, only_theorems);
        let cites = |test: &&Test| test.protects.contains(&wanted);
        let uncited =
            || format!("the comment of `{name}` does not start with spec {:03} {}", wanted.0, wanted.1);
        match &meant[..] {
            [] if only_theorems => Err(Why::Wrong(format!("no theorem {name}"))),
            [] => Err(Why::Wrong(format!("no test `{name}`"))),
            all if !all.iter().any(cites) => {
                Err(if only_theorems { Why::Soon(uncited()) } else { Why::Wrong(uncited()) })
            }
            [test] if test.name != name => Err(Why::Soon(format!(
                "`{name}` is only the end of `{}`, and `cargo xtask spec-check --whole-names` writes it whole",
                test.name
            ))),
            [_] => Ok(true),
            several => {
                let named: Vec<String> =
                    several.iter().map(|test| format!("`{}` of {}", test.name, test.path)).collect();
                Err(Why::Soon(format!("`{name}` fits {}: the whole name says which", named.join(" and "))))
            }
        }
    }

    /// The test or the theorem that this is, if it is there by now and says that it protects the requirement. Another one
    /// can have the same name.
    fn done(&self, what: &str, wanted: (u16, Item)) -> Option<&Test> {
        let name = what.strip_prefix("theorem ").unwrap_or(what);
        self.tests.iter().find(|test| test.is_called(name) && test.protects.contains(&wanted))
    }

    /// A slice of a suite, `test262/language/asi`, that the suite's expectations say is run; or a suite by its name alone,
    /// `test262` or `crypto/cavp`, which runs what they say.
    fn suite(&self, name: &str) -> Result<bool, String> {
        let not_run = || format!("suite {name} does not run yet");
        let (sub_project, rest) = layout::uncalled(name);
        let (part, (suite, slice)) = (layout::folder(sub_project), first_part(rest));
        let path = format!("{part}tests/expectations/{suite}/{}.txt", versions::DEFAULT_SET);
        let text = self.tree.files.get(&path).ok_or_else(not_run)?;
        let expected = conformance::Expectations::read(text).map_err(|why| format!("{path}: {why:#}"))?;
        let runs = slice.map_or(!expected.slices.is_empty(), |slice| expected.runs(slice));
        if runs { Ok(true) } else { Err(not_run()) }
    }

    fn command(&self, line: &str) -> Result<bool, String> {
        let argv: Vec<String> = line.split_whitespace().map(str::to_string).collect();
        let wrong = |why: String| format!("`xtask {line}`: {why}");
        let request = crate::cli::parse(self.commands, &argv).map_err(wrong)?;
        // What crates have is said by them.
        if let Request::Run(command, args) = request
            && let Some(name) = args.positional.first()
            && match command.name {
                "conformance" => own_suites::is_name(name),
                "differential" => own_comparisons::is_name(name),
                _ => false,
            }
        {
            let there: Vec<String> = match command.name {
                "differential" => {
                    own_comparisons::all(self.tree).map(|all| all.into_iter().map(|own| own.name).collect())
                }
                _ => own_suites::all(self.tree).map(|all| all.into_iter().map(|own| own.name).collect()),
            }
            .map_err(|why| wrong(format!("{why:#}")))?;
            if !there.contains(name) {
                return Err(wrong(format!("no crate has `{name}`")));
            }
        }
        Ok(true)
    }
}

/// What is before the first `/`, and what is after it, if there is one.
fn first_part(name: &str) -> (&str, Option<&str>) {
    name.split_once('/').map_or((name, None), |(first, rest)| (first, Some(rest)))
}

/// Every test in Rust, by its file and its name.
pub fn tests_of_rust(tree: &Tree) -> Vec<(String, String)> {
    of_rust(tree).into_iter().map(|test| (test.path, test.name)).collect()
}

/// Every test of the repository.
fn tests(tree: &Tree) -> Vec<Test> {
    let mut tests = of_rust(tree);
    for (path, text) in tree.under("", ".lean") {
        let is_test = |d: &lean::Declaration| d.kind != lean::Kind::Definition { run_by: None };
        for declaration in lean::declarations(text).into_iter().filter(is_test) {
            tests.push(Test {
                path: path.to_string(),
                name: declaration.name,
                is_theorem: declaration.kind == lean::Kind::Theorem,
                protects: protects(&declaration.comment),
            });
        }
    }
    tests
}

fn of_rust(tree: &Tree) -> Vec<Test> {
    let mut tests = Vec::new();
    for (path, text) in tree.under("", ".rs") {
        let mut comment = String::new();
        let mut is_test = false;
        for line in text.lines().map(str::trim) {
            if let Some(doc) = line.strip_prefix("///") {
                comment.push_str(doc);
                comment.push('\n');
            } else if line == "#[test]" {
                is_test = true;
            } else if !line.starts_with("#[") {
                if is_test && let Some((name, _)) = line.strip_prefix("fn ").and_then(|l| l.split_once('(')) {
                    let (path, name) = (path.to_string(), name.to_string());
                    tests.push(Test { path, name, is_theorem: false, protects: protects(&comment) });
                }
                comment.clear();
                is_test = false;
            }
        }
    }
    tests
}

/// What a test's comment says it protects: `spec 003 FR6, FR7: …`, at its start.
fn protects(comment: &str) -> Vec<(u16, Item)> {
    let text = comment.trim_start_matches(['/', '-', '!']).trim_start();
    match text.split_once(':') {
        Some((head, _)) if head.starts_with("spec") => {
            citations::citations(head).iter().filter_map(|c| Some((c.spec, c.item?))).collect()
        }
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{Arg, Req};
    use crate::repo::Scratch;

    const COMMANDS: &[Command] = &[Command {
        name: "demo",
        summary: "A command for these tests.",
        serves: &[Req(901, 1)],
        args: &[Arg::Flag { name: "check", help: "check" }],
        run: |_, _| Ok(Verdict::Pass),
    }];

    const SPEC: &str = "**ID**: `901-demo` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: demo · **Builds on**: none

# Demo

## Intent

To test the check.

## Requirements

- **FR1 — One.** It MUST hold.
- **FR2 — Two.** *(review)* It MUST read well,
  and more.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO one_holds` (with `x`) | unit |
| FR2 | `review: the wording` | review |

## Decision log

### DEC-1 — Demo

Because.
";

    const INDEX: &str = "- [901 demo](901-demo/spec.md)";

    /// The findings on a tree of the demo spec and more files. In the files and in the findings,
    /// `§` stands for `spec`, so that this file cites nothing itself.
    fn findings(spec: &str, more: &[(&str, &str)]) -> Vec<String> {
        let spec = spec.replace('§', "spec");
        let mut tree = Tree::of(&[("specs/901-demo/spec.md", &spec), ("specs/README.md", INDEX)]);
        for (path, text) in more {
            tree.files.insert(path.to_string(), text.replace('§', "spec"));
        }
        let checked = check(&tree, COMMANDS);
        let mut findings = [checked.findings, checked.soon].concat();
        findings.sort();
        findings.iter().map(|f| f.to_string().replace("spec 90", "§ 90")).collect()
    }

    /// spec 003 FR18: a citation is shown with the title of what it cites.
    #[test]
    fn citations_are_shown_with_titles() {
        let page = "See § 901 FR1.\n§ 901 DEC-1, § 901 and § 901 FR9.".replace('§', "spec");
        let tree = Tree::of(&[("specs/901-demo/spec.md", SPEC), ("a.md", &page)]);
        let shown = shown_citations(&tree, &specs::read(&tree).0);
        let shown: Vec<String> = shown.iter().map(|line| line.replace("spec 90", "§ 90")).collect();
        let expected = [
            "a.md:1: § 901 FR1 (One)",
            "a.md:2: § 901 DEC-1 (Demo)",
            "a.md:2: § 901 (901-demo)",
            "a.md:2: § 901 FR9 (which does not exist)",
        ];
        assert_eq!(shown, expected);
    }

    /// spec 003 FR18: who gives a requirement another title changes what cites it, or says that it still holds.
    #[test]
    fn renamed_requirements_are_cited_anew() {
        let own = "specs/901-demo/spec.md";
        let page = "See § 901 FR1.\nAnd § 901 FR1, FR2.".replace('§', "spec");
        let trees = [SPEC, &SPEC.replace("FR1 — One.", "FR1 — Zero.")].map(|spec| {
            Tree::of(&[(own, &format!("{spec}See § 901 FR1.\n").replace('§', "spec")), ("a.md", &page)])
        });
        let [before, now] = [&trees[0], &trees[1]].map(|tree| specs::read(tree).0);
        let left = |changed: &[usize], messages: &str| -> Vec<String> {
            let changed = changed.iter().map(|line| ("a.md".to_string(), *line)).collect();
            let found = left_behind(&trees[1], &before, &now, &changed, &messages.replace('§', "spec"));
            found.iter().map(|finding| finding.to_string().replace("spec 90", "§ 90")).collect()
        };
        assert_eq!(left(&[1, 2], ""), Vec::<String>::new());
        let found = left(&[1], "");
        let start = "a.md:2: cites § 901 FR1, which was `One` and is `Zero`";
        assert!(found.len() == 1 && found[0].starts_with(start), "{found:?}");
        assert_eq!(left(&[], "").len(), 2);
        assert_eq!(left(&[], "Name it (§ 901 FR1)\n\nCitations-hold: § 901 FR2").len(), 2);
        assert_eq!(left(&[], "Name it\n\nCitations-hold: § 901 FR1–FR2"), Vec::<String>::new());
    }

    /// spec 003 FR18: the titles of the base are found by the numbers of the specs, and what is new or not committed yet
    /// counts as changed.
    #[test]
    fn titles_are_compared_with_the_base() {
        let scratch = Scratch::new("renamed");
        let write = |path: &str, text: &str| {
            let path = scratch.0.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        let spec = |title: &str| SPEC.replace("FR1 — One.", &format!("FR1 — {title}."));
        let page = "See § 901 FR1.\n".replace('§', "spec");
        write("specs/901-demo/spec.md", &spec("One"));
        write("a.md", &page);
        scratch.commit(&[], "Start");
        // Its directory has another name now.
        std::fs::remove_dir_all(scratch.0.path("specs/901-demo")).unwrap();
        write("specs/901-other/spec.md", &spec("Zero"));
        write("b.md", &page);
        let found = || {
            let tree = Tree::load(&scratch.0).unwrap();
            let found = check_renamed(&scratch.0, "HEAD", &tree, "").unwrap();
            found.into_iter().map(|finding| (finding.path, finding.line)).collect::<Vec<_>>()
        };
        assert_eq!(found(), [("a.md".to_string(), 1)]);
        write("a.md", &format!("Read it. {page}"));
        assert_eq!(found(), []);
    }

    /// One change to the demo spec, and what the check must say about it.
    fn refused(from: &str, to: &str, message: &str) {
        assert!(SPEC.contains(from), "the demo spec has no `{from}`");
        let found = findings(&SPEC.replacen(from, to, 1), &[]);
        assert!(found.iter().any(|f| f.contains(message)), "`{from}` → `{to}`: no `{message}` in {found:#?}");
    }

    /// spec 003 FR6: a well-formed spec passes.
    #[test]
    fn a_good_spec_passes() {
        assert_eq!(findings(SPEC, &[]), Vec::<String>::new());
    }

    /// spec 003 FR6: each rule of specs/README.md on one spec refuses a spec that breaks it.
    #[test]
    fn malformed_specs_are_refused() {
        for (from, to, message) in [
            ("`901-demo`", "`902-demo`", "the ID is `901-demo`"),
            ("2026-12-28", "Dec 28 2026", "is not a date"),
            ("**Status**: Draft", "**Status**: Done", "a spec is Draft or Active"),
            (" · **Owner**: demo", "", "the first line of a spec is"),
            ("**Builds on**: none", "**Builds on**: nothing", "`Builds on` names specs"),
            ("**Builds on**: none", "**Builds on**: § 903", "cites § 903, which does not exist"),
            ("## Intent", "## Purpose", "no section `Intent`"),
            ("## Decision log", "## Decision log\n\n## Terms", "section `Requirements` is out of order"),
            ("**FR2 — Two.**", "**FR1 — Two.**", "FR1 is numbered twice"),
            ("**FR2 — Two.**", "**FR2: Two.**", "a requirement is"),
            ("It MUST hold", "It holds", "FR1 promises nothing"),
            ("| FR1 |", "| FR3 |", "FR1 has no row"),
            ("| FR1 |", "| FR3 |", "a row for FR3, which is not a requirement"),
            ("| unit |", "| tests |", "level `tests`"),
            ("`TODO one_holds`", "`one holds`", "`one holds` is no verification entry"),
            ("`TODO one_holds`", "`review: one`", "FR1 is checked by review alone"),
            ("`TODO one_holds` (with `x`)", "later", "FR1 has no verification entry"),
            ("### DEC-1 — Demo", "### Demo", "a decision is"),
            ("Because.", "Because.\n\n### DEC-1 — Again\n\nTwice.", "DEC-1 is numbered twice"),
        ] {
            refused(from, to, message);
        }
    }

    /// spec 003 FR6: a requirement can have a line for each of its tests, behind each other, and every one of them is held to what it names.
    #[test]
    fn a_requirement_can_have_a_line_for_each_test() {
        let with = |lines: &str| SPEC.replace("| FR1 | `TODO one_holds` (with `x`) | unit |", lines);
        let good = with("| FR1 | `TODO one_holds` | unit |\n| FR1 | `TODO two_holds` | proof |");
        assert_eq!(findings(&good, &[]), Vec::<String>::new());
        for (lines, message) in [
            (
                "| FR1 | `TODO one_holds` | unit |\n| FR2 | `review` | review |\n| FR1 | `TODO two_holds` | unit |",
                "FR1 has two rows that are not behind each other",
            ),
            ("| FR1 | `TODO one_holds` | unit |\n| FR1 | later | unit |", "FR1 has no verification entry"),
            (
                "| FR1 | `TODO one_holds` | unit |\n| FR1 | `TODO two`, `TODO three` | unit |",
                "this one has 2",
            ),
            (
                "| FR1 | `TODO two` | unit |\n| FR1 | `TODO one_holds` | unit |",
                "not in the order of their names",
            ),
            (
                "| FR1 | `TODO one_holds` | unit |\n| FR1 | `two_holds` | unit |",
                "what is still to come says `TODO`",
            ),
            (
                "| FR1 | `review` | review |\n| FR1 | `review: it` | review |",
                "FR1 is checked by review alone",
            ),
        ] {
            let found = findings(&with(lines), &[]);
            assert!(found.iter().any(|f| f.contains(message)), "{lines}: {found:#?}");
        }
    }

    /// spec 003 FR6: directories, the index and citations are checked across the repository.
    #[test]
    fn repository_rules_are_checked() {
        for (path, text, message) in [
            ("specs/902-Other/spec.md", "", "a spec's directory is `NNN-slug`"),
            ("specs/902-other/notes.md", "", "holds spec.md and an optional plan.md"),
            ("specs/902-other/notes.md", "", "no spec.md"),
            ("specs/901-other/spec.md", SPEC, "number 901 is already used by 901-demo"),
            ("docs/a.md", "see § 901 FR3", "docs/a.md:1: cites § 901 FR3, which does not exist"),
            ("docs/a.md", "see\n§ 901 DEC-2", "docs/a.md:2: cites § 901 DEC-2, which does not exist"),
            (
                "lean/A.lean",
                "/-- § 901 FR1: x -/\ntheorem x : True := trivial",
                "`x` protects § 901, which has no plan.md",
            ),
        ] {
            let found = findings(SPEC, &[(path, text)]);
            assert!(found.iter().any(|f| f.contains(message)), "{path}: no `{message}` in {found:#?}");
        }
        let test = ("lean/A.lean", "/-- § 901 FR1: x -/\ntheorem x : True := trivial");
        assert_eq!(findings(SPEC, &[test, ("specs/901-demo/plan.md", "# Plan")]), Vec::<String>::new());
        // A mention explains; only a test's own citation says that the spec is being built.
        let mention = ("lean/A.lean", "/-- A number (§ 901 FR1). -/\ntheorem x : True := trivial");
        assert_eq!(findings(SPEC, &[mention]), Vec::<String>::new());
    }

    /// spec 006 FR7: an Active spec needs a verification that resolves for every requirement, and
    /// `spec-check` holds it there.
    #[test]
    fn active_specs_need_resolving_entries() {
        let active = SPEC.replace("Draft", "Active");
        let with = |entry: &str| active.replace("`TODO one_holds`", entry);
        let plan = ("specs/901-demo/plan.md", "# Plan");
        let rust = ("xtask/src/a.rs", "/// § 901 FR1: it holds.\n#[test]\nfn one_holds() {}\n");
        let lean = (
            "lean/A.lean",
            "namespace A\n/-- § 901 FR1: it holds. -/\ntheorem one_holds : True := trivial\n",
        );
        let slices = ("tests/expectations/test262/latest.txt", "run language/asi\n");
        let guard =
            ("lean/A.lean", "/-- § 901 FR1: it holds. -/\ndef one_holds : Bool := true\n#guard one_holds\n");
        for (entry, files) in [
            ("`one_holds`", &[rust, plan][..]),
            ("`A.one_holds`", &[lean, plan]),
            ("`one_holds`", &[guard, plan]),
            ("`theorem A.one_holds`", &[lean, plan]),
            ("`xtask demo --check`", &[]),
            ("`suite test262/language/asi`", &[slices]),
            ("`suite test262/language/asi/a.js`", &[slices]),
            ("`xtask demo --check`; `review: and by reading`", &[]),
        ] {
            assert_eq!(findings(&with(entry), files), Vec::<String>::new(), "for {entry}");
        }
        let uncited = ("xtask/src/a.rs", "#[test]\nfn one_holds() {}\n");
        for (entry, files, message) in [
            ("`TODO one_holds`", &[rust, plan][..], "TODO one_holds"),
            ("`one_holds`", &[], "no test `one_holds`"),
            ("`one_holds`", &[uncited], "the comment of `one_holds` does not start with § 901 FR1"),
            ("`theorem B.one_holds`", &[lean, plan], "no theorem B.one_holds"),
            ("`xtask demo --chek`", &[], "unknown option --chek"),
            ("`xtask other`", &[], "unknown command `other`"),
            ("`suite test262/language/asi`", &[], "suite test262/language/asi does not run yet"),
            ("`suite test262/language`", &[slices], "suite test262/language does not run yet"),
            ("`suite wpt/dom`", &[slices], "suite wpt/dom does not run yet"),
        ] {
            let found = findings(&with(entry), files);
            assert!(found.iter().any(|f| f.contains(message)), "{entry}: no `{message}` in {found:#?}");
        }
    }

    /// spec 005 FR14, spec 003 FR6, spec 002 FR17: a name that is not there is a claim that is not true, in a Draft too, and
    /// also in an explanation; what is still to come says `TODO`.
    #[test]
    fn a_draft_names_only_what_is_there() {
        let with =
            |entry: &str, files: &[(&str, &str)]| findings(&SPEC.replace("`TODO one_holds`", entry), files);
        let plan = ("specs/901-demo/plan.md", "# Plan");
        let lean = "/-- § 901 FR1: it holds. -/\ndef one_holds : MetaM Unit := throwError \"no\"\nrun_meta one_holds\n";
        let slices = ("tests/expectations/test262/latest.txt", "run language/asi\n");
        for (entry, files) in [
            ("`TODO one_holds`", &[][..]),
            ("`one_holds`", &[("lean/A.lean", lean), plan]),
            ("`suite test262` (`asi`)", &[slices]),
            // What explains something that is to be built is to be built too.
            ("`TODO one_holds` in `xtask other` (`theorem B.two`)", &[]),
        ] {
            assert_eq!(with(entry, files), Vec::<String>::new(), "for {entry}");
        }
        for (entry, message) in [
            ("`one_holds`", "FR1: no test `one_holds`; what is still to come says `TODO`"),
            ("`theorem A.one_holds`", "FR1: no theorem A.one_holds; what is still to come says `TODO`"),
            ("`suite wpt/dom`", "FR1: suite wpt/dom does not run yet; what is still to come says `TODO`"),
            ("`suite test262`", "FR1: suite test262 does not run yet; what is still to come says `TODO`"),
            (
                "`xtask demo`; for all `theorem B.two`",
                "FR1: no theorem B.two; what is still to come says `TODO`",
            ),
            ("`xtask demo` (by `theorem B.two`)", "FR1: no theorem B.two; what is still to come says `TODO`"),
            (
                "`xtask demo` for `suite wpt/dom`",
                "FR1: suite wpt/dom does not run yet; what is still to come says `TODO`",
            ),
        ] {
            let found = with(entry, &[]);
            assert!(found.iter().any(|f| f.ends_with(message)), "{entry}: no `{message}` in {found:#?}");
        }
    }

    /// spec 005 FR14: a table names a test or a theorem by its whole name, and one that fits several is refused; the names that
    /// fit only one are written whole.
    #[test]
    fn a_name_is_whole() {
        let one = "namespace A\n/-- § 901 FR1: it holds. -/\ntheorem one_holds : True := trivial\nend A\n";
        let two =
            "namespace B.A\n/-- § 901 FR1: it holds. -/\ntheorem one_holds : True := trivial\nend B.A\n";
        let rust = "/// § 901 FR1: it holds.\n#[test]\nfn one_holds() {}\n";
        let plan = ("specs/901-demo/plan.md", "# Plan");
        let with = |entry: &str, files: &[(&str, &str)]| {
            findings(&SPEC.replace("`TODO one_holds`", entry), &[files, &[plan]].concat())
        };
        for (entry, files, message) in [
            ("`theorem A.one_holds`", &[("lean/A.lean", one)][..], ""),
            ("`one_holds`", &[("a.rs", rust)], ""),
            (
                "`theorem one_holds`",
                &[("lean/A.lean", one)],
                "`one_holds` is only the end of `A.one_holds`, and",
            ),
            ("`one_holds`", &[("lean/A.lean", one)], "`one_holds` is only the end of `A.one_holds`, and"),
            // The whole name of one is the end of another.
            ("`theorem A.one_holds`", &[("lean/A.lean", one), ("lean/B.lean", two)], ""),
            (
                "`theorem one_holds`",
                &[("lean/A.lean", one), ("lean/B.lean", two)],
                "`one_holds` fits `A.one_holds` of lean/A.lean and `B.A.one_holds` of lean/B.lean: the whole name says which",
            ),
            (
                "`one_holds`",
                &[("a.rs", rust), ("b.rs", rust)],
                "fits `one_holds` of a.rs and `one_holds` of b.rs",
            ),
        ] {
            let found = with(entry, files);
            let is_right = if message.is_empty() {
                found.is_empty()
            } else {
                found.len() == 1 && found[0].contains(message)
            };
            assert!(is_right, "{entry}: {found:#?}");
        }
        let spec = SPEC.replace(
            "`TODO one_holds`",
            "`one_holds` (`theorem one_holds`), `xtask one_holds`; `A.one_holds`",
        );
        let tree = |more: &[(&str, &str)]| {
            let mut tree = Tree::of(&[("specs/901-demo/spec.md", &spec), ("lean/A.lean", one)]);
            tree.files.extend(more.iter().map(|(path, text)| (path.to_string(), text.to_string())));
            with_whole_names(&tree)
        };
        let whole = "`A.one_holds` (`theorem A.one_holds`), `xtask one_holds`; `A.one_holds`";
        assert_eq!(
            tree(&[]),
            [("specs/901-demo/spec.md".to_string(), SPEC.replace("`TODO one_holds`", whole))]
        );
        assert_eq!(tree(&[("lean/B.lean", two)]), []);
    }

    /// spec 005 FR14: the rules on whole names and on theorems hold from a time that all lanes know. Before it a commit is told
    /// what it has, and a name that is not there is refused at any time.
    #[test]
    fn new_rules_hold_from_their_time() {
        let of = |entry: &str| {
            let lean =
                "/-- § 901 FR2: it holds. -/\ntheorem one_holds : True := trivial\n".replace('§', "spec");
            let spec = SPEC.replace("`TODO one_holds`", entry);
            let checked =
                check(&Tree::of(&[("specs/901-demo/spec.md", &spec), ("lean/A.lean", &lean)]), COMMANDS);
            let is_ours = |finding: &Finding| finding.message.starts_with("FR1: ");
            let [findings, soon] = [checked.findings, checked.soon]
                .map(|found| found.into_iter().filter(is_ours).collect::<Vec<_>>());
            [WHOLE_FROM - 1, WHOLE_FROM].map(|time| {
                let (refused, told) = refused_at(time, findings.clone(), soon.clone());
                (refused.len(), told.len())
            })
        };
        // A line for what is found, and one for how many.
        assert_eq!(of("`theorem one_holds`"), [(0, 2), (1, 0)]);
        assert_eq!(of("`theorem two_holds`"), [(1, 0), (1, 0)]);
        assert_eq!(of("`xtask demo`"), [(0, 0), (0, 0)]);
    }

    /// spec 005 FR14: a theorem of a table says which requirement it holds, as a test does.
    #[test]
    fn theorems_cite_what_they_prove() {
        let with = |comment: &str| {
            let lean = format!("{comment}theorem one_holds : True := trivial\n");
            let files = [("lean/A.lean", lean.as_str()), ("specs/901-demo/plan.md", "# Plan")];
            findings(&SPEC.replace("`TODO one_holds`", "`theorem one_holds`"), &files)
        };
        assert_eq!(with("/-- § 901 FR2, FR1: it holds. -/\n"), Vec::<String>::new());
        for comment in ["", "/-- it holds (§ 901 FR1). -/\n", "/-- § 901 FR2: it holds. -/\n"] {
            let found = with(comment);
            let message = "the comment of `one_holds` does not start with § 901 FR1";
            assert!(found.len() == 1 && found[0].contains(message), "{comment}: {found:#?}");
        }
    }

    /// spec 005 FR14: what is to be built says so only until it is there. A test of another requirement with that name is
    /// another.
    #[test]
    fn what_is_there_is_not_to_be_built() {
        let with = |entry: &str, comment: &str| {
            let lean = format!("namespace A\n/-- {comment} -/\ntheorem one_holds : True := trivial\n");
            let files = [("lean/A.lean", lean.as_str()), ("specs/901-demo/plan.md", "# Plan")];
            findings(&SPEC.replace("`TODO one_holds`", entry), &files)
        };
        for entry in ["`TODO one_holds`", "`TODO theorem A.one_holds`"] {
            let found = with(entry, "§ 901 FR1: it holds.");
            assert!(
                found.len() == 1 && found[0].ends_with("one_holds` is there, as `A.one_holds`"),
                "{found:?}"
            );
            assert_eq!(with(entry, "§ 901 FR2: it holds."), Vec::<String>::new());
        }
        assert_eq!(with("`TODO theorem B.one_holds`", "§ 901 FR1: it holds."), Vec::<String>::new());
    }

    /// spec 005 FR14, spec 060 FR3: what a table runs of a sub-project is in one of its crates.
    #[test]
    fn a_table_runs_what_a_crate_has() {
        let toml = "[package]\nname = \"crypto-vectors\"\nversion.workspace = true\n\
            [package.metadata.suites.cavp]\nrunner = \"lean-web-crypto\"\ninputs = []\n\
            [package.metadata.comparisons.node]\nrunner = \"lean-web-crypto\"\ninputs = []\n";
        let tree = Tree::of(&[("subprojects/crypto/crates/crypto-vectors/Cargo.toml", toml)]);
        let resolver = Resolver { tree: &tree, tests: &[], commands: crate::COMMANDS };
        for line in [
            "conformance crypto/cavp",
            "conformance crypto/cavp aes",
            "differential crypto/node",
            "conformance",
        ] {
            assert_eq!(resolver.command(line), Ok(true), "{line}");
        }
        for line in ["conformance crypto/node", "differential crypto/cavp", "conformance fonts/cavp"] {
            assert!(resolver.command(line).unwrap_err().contains("no crate has"), "{line}");
        }
    }

    /// spec 005 FR14, spec 060 FR3: a suite is that of the sub-project it is named with, and not another one's of that name.
    #[test]
    fn a_suite_belongs_to_its_sub_project() {
        let own = ("subprojects/compression/tests/expectations/vectors/latest.txt", "run zlib\n");
        let with = |entry: &str| findings(&SPEC.replace("`TODO one_holds`", entry), &[own]);
        for entry in ["`suite compression/vectors`", "`suite compression/vectors/zlib`"] {
            assert_eq!(with(entry), Vec::<String>::new(), "for {entry}");
        }
        for name in ["fonts/vectors", "vectors", "compression/vectors/brotli", "compression/encoders"] {
            let message = format!("FR1: suite {name} does not run yet; what is still to come says `TODO`");
            let found = with(&format!("`suite {name}`"));
            assert!(found.iter().any(|f| f.ends_with(&message)), "{name}: {found:#?}");
        }
    }

    /// spec 005 FR14: a slice that a table names is in the suite, and not only below a directory that runs.
    #[test]
    fn a_table_runs_what_test262_has() {
        let scratch = Scratch::new("slices");
        let tests = scratch.0.path("test");
        std::fs::create_dir_all(tests.join("language/asi")).unwrap();
        std::fs::write(tests.join("language/asi/S1.js"), "").unwrap();
        let missing = |entry: &str| -> Vec<String> {
            let tree = Tree::of(&[("specs/901-demo/spec.md", &SPEC.replace("`TODO one_holds`", entry))]);
            let found = missing_slices(&specs::read(&tree).0, &tests);
            found.into_iter().map(|finding| finding.message).collect()
        };
        for entry in [
            "`suite test262/language/asi`",
            "`suite test262/language/asi/S1.js`; `suite test262`",
            "`TODO suite test262/other`",
            "`suite wpt/dom`",
            "`xtask conformance test262 language/asi --jobs 2`; `xtask conformance crypto/cavp aes`",
        ] {
            assert_eq!(missing(entry), Vec::<String>::new(), "{entry}");
        }
        assert_eq!(missing("`xtask conformance test262 a/b language`"), ["FR1: test262 has no `a/b`"]);
        assert_eq!(missing("`suite test262/language/{asi,b}`"), ["FR1: test262 has no `language/{asi,b}`"]);
        assert_eq!(missing("`a` (`suite test262/language/b`)"), ["FR1: test262 has no `language/b`"]);
    }

    /// spec 003 FR6: a bare `TODO`, with what is to do in plain text after it, is told as something to
    /// be built, and not as a missing test of that name.
    #[test]
    fn a_bare_todo_is_to_be_built() {
        let spec = SPEC.replace("Draft", "Active").replace("`TODO one_holds`", "`TODO` both halves");
        let found = findings(&spec, &[]);
        assert!(found.iter().any(|f| f.ends_with("FR1 of an Active spec: TODO")), "{found:#?}");
        assert!(!found.iter().any(|f| f.contains("no test")), "{found:#?}");
    }

    /// spec 003 FR6: the requirements the command line says it serves exist.
    #[test]
    fn served_requirements_exist() {
        let found = findings(&SPEC.replace("FR1", "FR3"), &[]);
        assert!(
            found.iter().any(|f| f.contains("`demo` serves § 901 FR1, which does not exist")),
            "{found:#?}"
        );
    }
}
