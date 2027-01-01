//! Reading `specs/`, and those of the sub-projects: each `spec.md` as its header, requirements, verification plan and decisions,
//! with everything malformed reported (specs/README.md).

use std::collections::{BTreeMap, BTreeSet};

use crate::citations::{self, Item};
use crate::layout;
use crate::tree::{Finding, Tree};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Draft,
    Active,
}

#[derive(Clone, Debug)]
pub struct Requirement {
    pub number: u16,
    /// Marked *(review)*: checked by reading.
    pub review: bool,
    pub line: usize,
}

/// One entry of a Verification cell (specs/README.md, "Verification entries").
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    Test(String),
    Xtask(String),
    Suite(String),
    Theorem(String),
    Review,
    Todo(String),
}

/// One row of the verification plan.
#[derive(Clone, Debug)]
pub struct Row {
    pub requirement: u16,
    pub entries: Vec<Entry>,
    /// What the explanations name with a word before it: a theorem, a suite, a command, or what is to be built. What
    /// explains something that is to be built is not here.
    pub explained: Vec<Entry>,
    /// Whether something here is held to what somebody else's program does.
    pub is_differential: bool,
    /// Where it stands among others of its requirement.
    pub sorts_by: String,
    pub line: usize,
}

#[derive(Clone, Debug)]
pub struct Spec {
    pub number: u16,
    /// Its directory: `003-repository-and-tooling`.
    pub id: String,
    /// The path of its `spec.md`.
    pub path: String,
    pub status: Status,
    pub owners: Vec<String>,
    pub requirements: Vec<Requirement>,
    pub rows: Vec<Row>,
    pub decisions: BTreeSet<u16>,
    pub questions: BTreeSet<u16>,
    /// What each of these is called.
    pub titles: BTreeMap<Item, String>,
    pub has_plan: bool,
}

impl Spec {
    pub fn has(&self, item: Item) -> bool {
        match item {
            Item::Requirement(n) => self.requirements.iter().any(|r| r.number == n),
            Item::Decision(n) => self.decisions.contains(&n),
            Item::Question(n) => self.questions.contains(&n),
        }
    }

    pub fn is_active(&self) -> bool {
        self.status == Status::Active
    }

    /// The lines of the verification plan for a requirement: one, or one for each entry.
    pub fn rows_of(&self, requirement: u16) -> impl Iterator<Item = &Row> {
        self.rows.iter().filter(move |row| row.requirement == requirement)
    }
}

/// Every spec, by number, and what is malformed.
pub fn read(tree: &Tree) -> (BTreeMap<u16, Spec>, Vec<Finding>) {
    let mut specs: BTreeMap<u16, Spec> = BTreeMap::new();
    let mut findings = Vec::new();
    // The directories, by the folder of the part that they are in.
    let mut directories: BTreeMap<(&str, &str), Vec<&str>> = BTreeMap::new();
    let binary = tree.binary.iter().map(String::as_str);
    for path in tree.files.keys().map(String::as_str).chain(binary) {
        let Some(inside) = layout::inside(path, "specs/") else { continue };
        let folder = layout::part(path).0;
        match inside.split_once('/') {
            Some((directory, file)) => directories.entry((folder, directory)).or_default().push(file),
            None if folder.is_empty() && matches!(inside, "README.md" | "TEMPLATE.md") => {}
            None => findings.push(Finding::new(
                path,
                0,
                "specs/ holds one directory per spec, and the main project's README.md and TEMPLATE.md too",
            )),
        }
    }
    for ((folder, directory), files) in directories {
        let place = format!("{folder}specs/{directory}");
        let path = format!("{place}/spec.md");
        let Some(number) = directory_number(directory) else {
            findings.push(Finding::new(
                &place,
                0,
                "a spec's directory is `NNN-slug`, with 3 digits and lowercase words",
            ));
            continue;
        };
        for file in files.iter().filter(|file| !matches!(**file, "spec.md" | "plan.md")) {
            findings.push(Finding::new(
                &format!("{place}/{file}"),
                0,
                "a spec's directory holds spec.md and an optional plan.md",
            ));
        }
        let Some(text) = tree.files.get(&path) else {
            findings.push(Finding::new(&place, 0, "no spec.md"));
            continue;
        };
        let mut reader = Reader { path: &path, findings: &mut findings };
        let mut spec = reader.spec(directory, number, text);
        spec.has_plan = files.contains(&"plan.md");
        if let Some(other) = specs.get(&number) {
            let message = format!("number {number:03} is already used by {}", other.id);
            findings.push(Finding::new(&path, 0, message));
            continue;
        }
        specs.insert(number, spec);
    }
    (specs, findings)
}

fn directory_number(directory: &str) -> Option<u16> {
    let (number, slug) = directory.split_once('-')?;
    let slug_ok = slug
        .split('-')
        .all(|word| !word.is_empty() && word.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit()));
    (number.len() == 3 && number.bytes().all(|b| b.is_ascii_digit()) && slug_ok)
        .then(|| number.parse().ok())?
}

/// The sections every spec has, in order, and whether it must have them.
const SECTIONS: [(&str, bool); 6] = [
    ("Intent", true),
    ("Terms", false),
    ("Requirements", true),
    ("Verification plan", true),
    ("Decision log", true),
    ("Open questions", false),
];

const LEVELS: [&str; 6] = ["unit", "integration", "conformance", "differential", "proof", "review"];

struct Reader<'a> {
    path: &'a str,
    findings: &'a mut Vec<Finding>,
}

impl Reader<'_> {
    fn find(&mut self, line: usize, message: impl Into<String>) {
        self.findings.push(Finding::new(self.path, line, message));
    }

    fn spec(&mut self, id: &str, number: u16, text: &str) -> Spec {
        let mut spec = Spec {
            number,
            id: id.to_string(),
            path: self.path.to_string(),
            status: Status::Draft,
            owners: Vec::new(),
            requirements: Vec::new(),
            rows: Vec::new(),
            decisions: BTreeSet::new(),
            questions: BTreeSet::new(),
            titles: BTreeMap::new(),
            has_plan: false,
        };
        self.header(&mut spec, text.lines().next().unwrap_or_default());
        let mut sections: Vec<&str> = Vec::new();
        let mut in_code = false;
        for (i, line) in text.lines().enumerate() {
            let n = i + 1;
            if line.trim_start().starts_with("```") {
                in_code = !in_code;
            }
            if in_code {
                continue;
            }
            if let Some(section) = line.strip_prefix("## ") {
                if sections.contains(&section) {
                    self.find(n, format!("a second section `{section}`"));
                }
                sections.push(section);
                continue;
            }
            match sections.last().copied() {
                Some("Requirements") if line.starts_with(['-', '*']) => {
                    // Its text goes on in the indented lines below it.
                    let more = text.lines().skip(n).take_while(|l| l.starts_with("  "));
                    let all: Vec<&str> = std::iter::once(line).chain(more).collect();
                    self.requirement(&mut spec, n, &all.join("\n"));
                }
                Some("Verification plan") if line.starts_with('|') => self.row(&mut spec, n, line),
                Some("Decision log") if line.starts_with("### ") => {
                    match numbered(line.strip_prefix("### ").unwrap_or(line), "DEC-") {
                        Some((d, title)) if !title.is_empty() => {
                            if !spec.decisions.insert(d) {
                                self.find(n, format!("DEC-{d} is numbered twice"));
                            }
                            spec.titles.insert(Item::Decision(d), title.to_string());
                        }
                        _ => self.find(n, "a decision is `### DEC-<n> — <title>`"),
                    }
                }
                Some("Open questions") if line.starts_with(['-', '*']) => {
                    let title = line.strip_prefix("- **").and_then(|l| l.split_once("**"));
                    match title.and_then(|(title, _)| numbered(title, "OQ")) {
                        Some((q, title)) => {
                            if !spec.questions.insert(q) {
                                self.find(n, format!("OQ{q} is numbered twice"));
                            }
                            spec.titles.insert(Item::Question(q), title.to_string());
                        }
                        None => self.find(n, "an open question is `- **OQ<n> — <question>.**`"),
                    }
                }
                _ => {}
            }
        }
        self.sections(&sections);
        self.plan(&spec);
        spec
    }

    /// `**ID**: `NNN-slug` · **Created**: YYYY-MM-DD · **Status**: Draft | Active · **Decider**: vjeux ·
    /// **Owner**: <lane> · **Builds on**: spec NNN, …`
    fn header(&mut self, spec: &mut Spec, line: &str) {
        let names = ["ID", "Created", "Status", "Decider", "Owner", "Builds on"];
        let parts: Vec<&str> = line.split(" · ").collect();
        let mut values = Vec::new();
        for (part, name) in parts.iter().zip(names) {
            if let Some(value) = part.strip_prefix(&format!("**{name}**: ")) {
                values.push(value.trim());
            }
        }
        if parts.len() != names.len() || values.len() != names.len() {
            let shape: Vec<String> = names.iter().map(|n| format!("**{n}**: …")).collect();
            self.find(1, format!("the first line of a spec is `{}`", shape.join(" · ")));
            return;
        }
        if values[0] != format!("`{}`", spec.id) {
            self.find(1, format!("the ID is `{}`, as its directory is named", spec.id));
        }
        if !is_date(values[1]) {
            self.find(1, format!("`{}` is not a date YYYY-MM-DD", values[1]));
        }
        match values[2] {
            "Draft" => spec.status = Status::Draft,
            "Active" => spec.status = Status::Active,
            other => self.find(1, format!("status `{other}`: a spec is Draft or Active")),
        }
        if values[3] != "vjeux" {
            self.find(1, "the decider is vjeux");
        }
        spec.owners = values[4].split(", ").map(str::to_string).collect();
        if values[5] != "none" && citations::spec_numbers(values[5]).is_empty() {
            self.find(1, format!("`Builds on` names specs or `none`, not `{}`", values[5]));
        }
    }

    fn sections(&mut self, sections: &[&str]) {
        let mut last = 0;
        for (name, required) in SECTIONS {
            match sections.iter().position(|s| *s == name) {
                Some(at) if at < last => self.find(0, format!("section `{name}` is out of order")),
                Some(at) => last = at,
                None if required => self.find(0, format!("no section `{name}`")),
                None => {}
            }
        }
    }

    /// `- **FR<n> — <title>.** *(review)* <text with a keyword>`
    fn requirement(&mut self, spec: &mut Spec, n: usize, bullet: &str) {
        let shape = "a requirement is `- **FR<n> — <title>.** <text>`";
        let Some((title, text)) = bullet.strip_prefix("- **").and_then(|l| l.split_once("**")) else {
            return self.find(n, shape);
        };
        let Some((number, title)) = numbered(title, "FR") else { return self.find(n, shape) };
        if !title.ends_with(['.', '?', '!']) || title.len() < 2 {
            self.find(n, format!("FR{number}: {shape}"));
        }
        if spec.requirements.iter().any(|r| r.number == number) {
            self.find(n, format!("FR{number} is numbered twice"));
            return;
        }
        let review = text.trim_start().starts_with("*(review)*");
        if !["MUST", "SHOULD", "MAY"].iter().any(|word| text.contains(word)) {
            self.find(n, format!("FR{number} promises nothing: it has no MUST, SHOULD or MAY"));
        }
        spec.requirements.push(Requirement { number, review, line: n });
        spec.titles.insert(Item::Requirement(number), title.trim_end_matches('.').to_string());
    }

    /// `| FR1 | `entry`; `entry` | unit, proof |`. A requirement can have several of these behind each other, a line for each entry: a row to which several lanes add their tests is no line that all of them change.
    fn row(&mut self, spec: &mut Spec, n: usize, line: &str) {
        let cells = cells(line);
        if cells.first().is_some_and(|c| c.chars().all(|c| matches!(c, '-' | ':'))) {
            return;
        }
        if cells == ["Req", "Verification", "Level"] {
            return;
        }
        let [requirement, verification, levels] = &cells[..] else {
            return self.find(n, "a row of the verification plan is `| FR<n> | <entries> | <level> |`");
        };
        let Some(number) = requirement.strip_prefix("FR").and_then(|r| r.parse().ok()) else {
            return self.find(n, format!("`{requirement}` is not a requirement"));
        };
        let before = spec.rows.last().map(|row| (row.requirement, row.line));
        if before != Some((number, n - 1)) && spec.rows.iter().any(|r| r.requirement == number) {
            self.find(n, format!("FR{number} has two rows that are not behind each other"));
        }
        for level in levels.split(", ") {
            if !LEVELS.contains(&level) {
                self.find(n, format!("FR{number}: level `{level}` is not one of {}", LEVELS.join(", ")));
            }
        }
        let mut entries = Vec::new();
        let mut explained = Vec::new();
        for (text, is_entry) in quoted(verification) {
            match entry(text) {
                Some(entry) if is_entry => entries.push(entry),
                None if is_entry => {
                    self.find(n, format!("FR{number}: `{text}` is no verification entry (specs/README.md)"))
                }
                // A word alone can be anything: a file of a suite, a parameter.
                Some(Entry::Test(_) | Entry::Review) | None => {}
                Some(_) if matches!(entries.last(), Some(Entry::Todo(_))) => {}
                Some(entry) => explained.push(entry),
            }
        }
        if verification.matches('`').count() % 2 == 1 {
            self.find(n, format!("FR{number}: a backtick is not closed"));
        }
        let is_differential = levels.split(", ").any(|level| level == "differential");
        let sorts_by = first_name(line);
        spec.rows.push(Row { requirement: number, entries, explained, is_differential, sorts_by, line: n });
    }

    /// The verification plan has something for each requirement, and review entries only where they count.
    fn plan(&mut self, spec: &Spec) {
        for requirement in &spec.requirements {
            let number = requirement.number;
            let rows: Vec<&Row> = spec.rows_of(number).collect();
            let [first, ..] = rows[..] else {
                self.find(requirement.line, format!("FR{number} has no row in the verification plan"));
                continue;
            };
            for row in rows.iter().filter(|row| row.entries.is_empty()) {
                self.find(row.line, format!("FR{number} has no verification entry"));
            }
            if rows.len() > 1 {
                let how = format!(
                    "`cargo xtask spec-check --lines \"{:03} FR{number}\"` writes it so",
                    spec.number
                );
                for row in rows.iter().filter(|row| row.entries.len() > 1) {
                    self.find(
                        row.line,
                        format!(
                            "FR{number} has a line for each of its tests, and this one has {}: {how}",
                            row.entries.len()
                        ),
                    );
                }
                let names: Vec<(String, usize)> =
                    rows.iter().map(|row| (row.sorts_by.clone(), row.line)).collect();
                if let Some(two) = names.windows(2).find(|two| two[0].0 > two[1].0) {
                    self.find(
                        two[1].1,
                        format!("the tests of FR{number} are not in the order of their names: {how}"),
                    );
                }
            }
            let mut entries = rows.iter().flat_map(|row| &row.entries).peekable();
            let has_some = entries.peek().is_some();
            if has_some && entries.all(|entry| *entry == Entry::Review) && !requirement.review {
                let message = format!("FR{number} is checked by review alone, and is not marked *(review)*");
                self.find(first.line, message);
            }
        }
        for row in &spec.rows {
            if !spec.requirements.iter().any(|r| r.number == row.requirement) {
                self.find(row.line, format!("a row for FR{}, which is not a requirement", row.requirement));
            }
        }
    }
}

/// The plan of a spec with a line for each entry of the requirements that are named, in the order of what they say, and each with what explains it. Words before an entry go with it, and so do levels.
pub fn with_a_line_for_each(text: &str, requirements: &BTreeSet<u16>) -> String {
    let mut out: Vec<String> = Vec::new();
    let mut of_one: Vec<String> = Vec::new();
    let mut last = None;
    let is_named = |line: &str| -> Option<u16> {
        let number = line.strip_prefix("| FR")?.split_once(' ')?.0.parse().ok()?;
        requirements.contains(&number).then_some(number)
    };
    for line in text.split('\n') {
        let number = is_named(line);
        if number != last {
            of_one.sort_by_key(|line| first_name(line));
            out.append(&mut of_one);
            last = number;
        }
        match (number, &cells(line)[..]) {
            (Some(number), [_, verification, levels]) => {
                let parts = parts(verification).into_iter();
                of_one.extend(parts.map(|part| format!("| FR{number} | {part} | {levels} |")));
            }
            _ => out.push(line.to_string()),
        }
    }
    of_one.sort_by_key(|line| first_name(line));
    out.append(&mut of_one);
    out.join("\n")
}

/// What a line is sorted by: its first entry without the word before it, whatever its case, so that neighbors are about the same.
fn first_name(line: &str) -> String {
    line.split('`').nth(1).unwrap_or_default().to_lowercase()
}

/// A Verification cell cut before each entry but the first one, where a `;` or a `,` stands in no parentheses and no backticks; what separated them is gone.
fn parts(cell: &str) -> Vec<String> {
    let (mut found, mut part) = (Vec::new(), String::new());
    let (mut depth, mut in_code) = (0, false);
    for c in cell.chars() {
        match c {
            '`' => in_code = !in_code,
            '(' if !in_code => depth += 1,
            ')' if !in_code => depth -= 1,
            _ => {}
        }
        if matches!(c, ';' | ',') && depth == 0 && !in_code && part.contains('`') {
            found.push(std::mem::take(&mut part));
        } else {
            part.push(c);
        }
    }
    // What stands behind the last separator without an entry explains the one before it.
    match found.last_mut() {
        Some(before) if !part.contains('`') => *before = format!("{before},{part}"),
        _ => found.push(part),
    }
    found.into_iter().map(|part| part.trim().trim_start_matches("and ").to_string()).collect()
}

/// `FR12 — Title` as `(12, "Title")`.
fn numbered<'a>(text: &'a str, prefix: &str) -> Option<(u16, &'a str)> {
    let (number, title) = text.strip_prefix(prefix)?.split_once(" — ")?;
    Some((number.parse().ok()?, title.trim()))
}

fn is_date(text: &str) -> bool {
    let parts: Vec<&str> = text.split('-').collect();
    let number = |i: usize, len: usize, max: u16| {
        parts.get(i).is_some_and(|p| p.len() == len && p.parse::<u16>().is_ok_and(|n| n >= 1 && n <= max))
    };
    parts.len() == 3 && number(0, 4, 9999) && number(1, 2, 12) && number(2, 2, 31)
}

/// The cells of a table row; a `|` inside backticks does not separate them.
fn cells(line: &str) -> Vec<String> {
    let mut cells = vec![String::new()];
    let mut in_code = false;
    for c in line.trim().trim_start_matches('|').chars() {
        match c {
            '|' if !in_code => cells.push(String::new()),
            _ => {
                in_code ^= c == '`';
                cells.last_mut().expect("never empty").push(c);
            }
        }
    }
    if cells.last().is_some_and(|c| c.trim().is_empty()) {
        cells.pop();
    }
    cells.iter().map(|c| c.trim().to_string()).collect()
}

/// What a Verification cell has in backticks, and whether each is an entry: the first one, and one after `;`, `,`, `or` or
/// `and`, with words before it or not. What is in parentheses explains the entry before it, and so does what follows it
/// without any of these.
fn quoted(cell: &str) -> Vec<(&str, bool)> {
    let mut found = Vec::new();
    let mut between = String::new();
    let mut depth = 0;
    for (k, text) in cell.split('`').enumerate() {
        if k % 2 == 0 {
            for c in text.chars() {
                match c {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    _ if depth <= 0 => between.push(c),
                    _ => {}
                }
            }
            continue;
        }
        let is_first = !found.iter().any(|(_, is_entry)| *is_entry);
        let is_next = between.contains([';', ',']) || matches!(between.trim(), "or" | "and");
        found.push((text, depth <= 0 && (is_first || is_next)));
        // What explains something in parentheses is no end of the entry.
        if depth <= 0 {
            between.clear();
        }
    }
    found
}

fn entry(text: &str) -> Option<Entry> {
    let after = |word: &str| text.strip_prefix(word).map(str::trim).filter(|rest| !rest.is_empty());
    if text == "TODO" {
        // What is to do is said after it, in plain text.
        return Some(Entry::Todo(String::new()));
    }
    if let Some(what) = after("TODO ") {
        return Some(Entry::Todo(what.to_string()));
    }
    if text == "review" || after("review:").is_some() {
        return Some(Entry::Review);
    }
    if let Some(command) = after("xtask ") {
        return Some(Entry::Xtask(command.to_string()));
    }
    if let Some(suite) = after("suite ") {
        return Some(Entry::Suite(suite.to_string()));
    }
    let is_name = |name: &str| {
        name.starts_with(|c: char| c.is_alphabetic() || c == '_')
            && name.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '\''))
    };
    if let Some(theorem) = after("theorem ") {
        return is_name(theorem).then(|| Entry::Theorem(theorem.to_string()));
    }
    is_name(text).then(|| Entry::Test(text.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR6, spec 006 FR10: a row of many tests is cut into a line for each, in their order, with what explains each, so that two lanes that add one change no line of each other's. Nothing is lost by that, and nothing changes the next time.
    #[test]
    fn a_row_is_cut_into_lines() {
        let row = "| FR1 | `suite a/b` (100 runs, each of `c`, and one more), `z_last`; the theorem `theorem A.b`, `TODO xtask x --y`; `b_test` (x; y), and what it says | unit, proof |\n";
        let text = format!(
            "## Verification plan\n\n| Req | Verification | Level |\n|---|---|---|\n{row}| FR2 | `one`, `two` | unit |\n\nAfter.\n"
        );
        let cut = with_a_line_for_each(&text, &[1].into());
        let lines: Vec<&str> = cut.lines().filter(|line| line.starts_with("| FR")).collect();
        assert_eq!(
            lines,
            [
                "| FR1 | `b_test` (x; y), and what it says | unit, proof |",
                "| FR1 | `suite a/b` (100 runs, each of `c`, and one more) | unit, proof |",
                "| FR1 | the theorem `theorem A.b` | unit, proof |",
                "| FR1 | `TODO xtask x --y` | unit, proof |",
                "| FR1 | `z_last` | unit, proof |",
                "| FR2 | `one`, `two` | unit |",
            ]
        );
        assert_eq!(with_a_line_for_each(&cut, &[1].into()), cut);
        assert!(cut.ends_with("| unit |\n\nAfter.\n") && cut.starts_with("## Verification plan\n\n| Req |"));
        let entries = |text: &str| -> BTreeSet<String> {
            let of = |line: &str| {
                quoted(&cells(line)[1])
                    .into_iter()
                    .map(|(name, is_entry)| format!("{name} {is_entry}"))
                    .collect::<Vec<_>>()
            };
            text.lines().filter(|line| line.starts_with("| FR1")).flat_map(of).collect()
        };
        assert_eq!(entries(&text), entries(&cut));
    }

    /// spec 003 FR6: explanations in a Verification cell are not entries, and every entry is one.
    #[test]
    fn verification_cells_are_read() {
        for (cell, expected) in [
            ("`TODO a`", vec!["TODO a"]),
            (
                "`a`; `suite b/c`, `suite b/d` (as `e` says); `review: f`",
                vec!["a", "suite b/c", "suite b/d", "review: f"],
            ),
            ("`theorem A.b` or `xtask c` listing `D.e`", vec!["theorem A.b", "xtask c"]),
            ("`TODO theorem` statements in `lean/A.lean`; `review`", vec!["TODO theorem", "review"]),
            ("text first (`x`, `y`)", vec![]),
            // Words before an entry do not hide it.
            (
                "`a`; for curves `theorem B.c`, in `xtask d`; e (`f`, g), `h`",
                vec!["a", "theorem B.c", "xtask d", "h"],
            ),
            ("`a` (`b`; `c`) in `d`", vec!["a"]),
        ] {
            let entries: Vec<&str> =
                quoted(cell).into_iter().filter(|(_, is)| *is).map(|(text, _)| text).collect();
            assert_eq!(entries, expected, "in {cell}");
        }
    }

    /// spec 003 FR6: each kind of verification entry is told apart, and anything else is refused.
    #[test]
    fn verification_entries_are_read() {
        assert_eq!(entry("run_cases"), Some(Entry::Test("run_cases".into())));
        assert_eq!(entry("xtask gen --check"), Some(Entry::Xtask("gen --check".into())));
        assert_eq!(entry("suite test262/language"), Some(Entry::Suite("test262/language".into())));
        assert_eq!(entry("theorem A.b'"), Some(Entry::Theorem("A.b'".into())));
        assert_eq!(entry("review: the layout"), Some(Entry::Review));
        assert_eq!(entry("TODO theorem shapes"), Some(Entry::Todo("theorem shapes".into())));
        assert_eq!(entry("TODO"), Some(Entry::Todo(String::new())));
        for text in ["", "TODO ", "lean/A.lean", "two words", "theorem A.*"] {
            assert_eq!(entry(text), None, "for `{text}`");
        }
    }
}
