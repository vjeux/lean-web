//! `cargo xtask coverage --hold <text> <file>` (spec 006 FR15, DEC-26): what somebody has found who held Lean against sentences that had only a mark. A mark says where the Lean for a sentence is, and
//! nobody knows from it whether anyone has compared the two. So there is a line for each sentence, and it says what only a reader knows: which line of the Lean does it. The number of the sentence goes
//! there, as `-- [RFC 5652: 5.4/3]`, where whoever reads the Lean later sees what that line is for.
//!
//! The file stands outside of the repository. A line of it is
//!
//! ```text
//! @ Cms/Signed.lean
//! @ m = Cms/Message.lean
//! 5.4/3 123
//! /4 wrong: it takes an empty list, too
//! /5 131 instead
//! 5.5/1 m:40 44
//! 5.5/2 reader
//! ```
//!
//! a sentence, or `/4` for one of the section of the line before, with the number of a line in the module behind the last `@` or in the one that it names, or those of several where it takes more than one; `@ m = …` gives a module a
//! short name. `instead` is for a mark that names other Lean: it gets the declarations around these lines, and keeps what it has besides, or has what stands behind a `;`, as in `131 instead; issue a-page`. `wrong:` says what the
//! Lean does instead: the mark goes, and the sentence is open again. Any mark that names no Lean takes the place of the one that is there. Several sentences at once have no line, for nobody has read them one by one then.
//!
//! What stands on a line by itself only to have such numbers is not counted among the lines, so that these stay the same while the numbers of several texts go to one module.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::Range;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::grouped;
use units::lean::split;
use units::marks::{Declared, MARKED, Mark, marks};
use units::numbers::without_lists;

use crate::cli::Verdict;
use crate::coverage::Marker;
use crate::marking::{BEGINNING, NONE, Sentence};
use crate::repo::Repo;
use crate::seen;
use crate::tree::Tree;

/// What a line of the file says of a sentence.
#[derive(Debug, PartialEq, Eq)]
enum Says {
    /// These lines do it, each in its module; and what the mark has beside them, if it gets another one.
    Does { lines: Vec<(String, usize)>, is_instead: bool, others: String },
    /// The mark that it gets, which names no Lean.
    Mark(String),
    /// What the Lean does instead.
    Wrong(String),
}

/// The lines of a file, each with its number and its sentence.
fn parse(text: &str) -> Result<Vec<(usize, String, Says)>> {
    let (mut found, mut wrong) = (Vec::<(usize, String, Says)>::new(), Vec::new());
    let (mut module, mut section, mut there) = (None, String::new(), BTreeSet::new());
    let mut short: BTreeMap<String, String> = BTreeMap::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(own) = line.strip_prefix("@ ") {
            let own = own.trim();
            match own.split_once(" = ") {
                Some((name, own)) => drop(short.insert(name.trim().to_string(), own.trim().to_string())),
                None => module = Some(own.to_string()),
            }
            continue;
        }
        match read(line, module.as_deref(), &short, &mut section) {
            Ok((unit, _)) if !there.insert(unit.clone()) => {
                wrong.push(format!("line {}: {unit} has two lines", i + 1));
            }
            Ok((unit, says)) => found.push((i + 1, unit, says)),
            Err(why) => wrong.push(format!("line {}: {why:#}", i + 1)),
        }
    }
    all_right(&wrong)?;
    Ok(found)
}

fn all_right(wrong: &[String]) -> Result<()> {
    let lines = wrong.join("\n");
    ensure!(wrong.is_empty(), "{} lines are wrong, and nothing was written:\n{lines}", wrong.len());
    Ok(())
}

/// What one line says, and of what. `short` has the modules by their short names.
fn read(
    line: &str,
    module: Option<&str>,
    short: &BTreeMap<String, String>,
    section: &mut String,
) -> Result<(String, Says)> {
    let (name, rest) = line.split_once(' ').with_context(|| format!("it says nothing of `{line}`"))?;
    let unit = match name.strip_prefix('/') {
        Some(part) => {
            ensure!(!section.is_empty(), "`{name}` has no section in front of it");
            format!("{section}/{part}")
        }
        None => name.to_string(),
    };
    ensure!(seen::range(&unit).is_none(), "`{unit}` are several sentences, and each has a line of its own");
    *section = unit.rsplit_once('/').map_or(unit.as_str(), |(section, _)| section).to_string();
    let rest = rest.trim();
    if let Some(why) = rest.strip_prefix("wrong:") {
        ensure!(!why.trim().is_empty(), "what does the Lean instead?");
        return Ok((unit, Says::Wrong(why.trim().to_string())));
    }
    // What else the mark has: `34 instead; issue a-page`.
    let (own, others) = rest.split_once(';').unwrap_or((rest, ""));
    let words: Vec<&str> = own.split_whitespace().collect();
    let (places, is_instead) = match &words[..] {
        [places @ .., "instead"] => (places, true),
        places => (places, false),
    };
    let line = |place: &&str| -> Option<(Option<String>, usize)> {
        let (own, number) = place.rsplit_once(':').map_or((None, *place), |(own, line)| (Some(own), line));
        Some((own.map(str::to_string), number.parse().ok()?))
    };
    if let Some(lines) = places.iter().map(line).collect::<Option<Vec<_>>>().filter(|own| !own.is_empty()) {
        // One without a module is in that of the line before it.
        let mut there = module.map(str::to_string);
        let mut of_module = |(own, line): (Option<String>, usize)| {
            there = own.or_else(|| there.take()).map(|own| short.get(&own).cloned().unwrap_or(own));
            Ok((there.clone().context("no `@ <module>` stands in front of it")?, line))
        };
        let lines = lines.into_iter().map(&mut of_module).collect::<Result<_>>()?;
        let others = others.trim();
        ensure!(
            others.is_empty() || is_instead,
            "`; {others}` needs an `instead`, for the mark is another one then"
        );
        if !others.is_empty() {
            let is_beside = |mark: &Mark| matches!(mark, Mark::Choice(_) | Mark::Issue(_) | Mark::Text(_));
            ensure!(marks(others)?.iter().all(is_beside), "`{others}` can't stand beside Lean");
        }
        return Ok((unit, Says::Does { lines, is_instead, others: others.to_string() }));
    }
    let names_lean = marks(rest)?.iter().any(|mark| matches!(mark, Mark::Lean(_)));
    ensure!(!names_lean, "`{rest}` names Lean and no line of it: `Cms/Signed.lean:123`");
    Ok((unit, Says::Mark(rest.to_string())))
}

/// A section in the order of its numbers: `5.4` stands before `5.10`.
type Section = (Vec<(usize, String)>, String);

fn section(name: &str) -> Section {
    let words = name.split(|c: char| !c.is_alphanumeric()).filter(|word| !word.is_empty());
    let key = words.map(|word| match word.parse() {
        Ok(number) => (number, String::new()),
        Err(_) => (usize::MAX, word.to_string()),
    });
    (key.collect(), name.to_string())
}

/// The numbers of some sections of a text.
type Sections = BTreeMap<Section, BTreeSet<usize>>;

/// The numbers beside a line, by what comments call their text, and by section: `[RFC 5652: 5.4/1 to 7; 5.6/2; RFC 3370: 2.1/3]`. A name without a number at its end stands for itself, `grid/prose-3`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct List(Vec<(Option<String>, Sections)>);

impl List {
    fn add(&mut self, text: Option<&str>, of: &str, number: Option<usize>) {
        let at = self.0.iter().position(|(own, _)| own.as_deref() == text).unwrap_or_else(|| {
            self.0.push((text.map(str::to_string), BTreeMap::new()));
            self.0.len() - 1
        });
        self.0[at].1.entry(section(of)).or_default().extend(number);
    }

    fn join(&mut self, other: &List) {
        for (text, sections) in &other.0 {
            for ((_, of), numbers) in sections {
                let own = numbers.iter().copied().map(Some).chain(numbers.is_empty().then_some(None));
                own.for_each(|number| self.add(text.as_deref(), of, number));
            }
        }
    }

    /// One that has the form that `show` gives it. Somebody can write others, and another list stands beside them.
    fn read(list: &str) -> Option<List> {
        let inside = list.strip_prefix('[')?.strip_suffix(']')?;
        let inside = inside.split_whitespace().collect::<Vec<_>>().join(" ");
        let (mut out, mut text) = (List::default(), None);
        for group in inside.split("; ") {
            let place = match group.split_once(": ") {
                Some((own, place)) => {
                    text = Some(own.to_string());
                    place
                }
                None => group,
            };
            // An erratum is one by itself, without a number behind it.
            if text.is_some() && place.starts_with("erratum ") && !place.contains('/') {
                out.add(text.as_deref(), place, None);
                continue;
            }
            let (of, parts) = match text {
                Some(_) => place.split_once('/')?,
                None => place.rsplit_once('/').filter(|(of, _)| !of.contains(','))?,
            };
            for part in parts.split(", ") {
                let (first, last) = part.split_once(" to ").unwrap_or((part, part));
                let (first, last): (usize, usize) = (first.parse().ok()?, last.parse().ok()?);
                (first..=last).for_each(|number| out.add(text.as_deref(), of, Some(number)));
            }
        }
        Some(out)
    }

    fn show(&self) -> String {
        let mut groups = Vec::new();
        for (text, sections) in &self.0 {
            for (i, ((_, of), numbers)) in sections.iter().enumerate() {
                let text = text.as_ref().filter(|_| i == 0).map_or(String::new(), |own| format!("{own}: "));
                let parts = if numbers.is_empty() { String::new() } else { format!("/{}", runs(numbers)) };
                groups.push(format!("{text}{of}{parts}"));
            }
        }
        format!("[{}]", groups.join("; "))
    }
}

/// `1 to 3, 5, 6`.
fn runs(numbers: &BTreeSet<usize>) -> String {
    let mut runs: Vec<(usize, usize)> = Vec::new();
    for &number in numbers {
        match runs.last_mut().filter(|(_, last)| last + 1 == number) {
            Some((_, last)) => *last = number,
            None => runs.push((number, number)),
        }
    }
    let show = |&(first, last): &(usize, usize)| match last - first {
        0 => first.to_string(),
        1 => format!("{first}, {last}"),
        _ => format!("{first} to {last}"),
    };
    runs.iter().map(show).collect::<Vec<_>>().join(", ")
}

/// Whether a line only has numbers of sentences.
fn is_only_a_list(line: &str) -> bool {
    let own = line.trim();
    (own.starts_with("-- [") || own.starts_with("/-- [")) && without_lists(own).trim().is_empty()
}

/// Whether a line of code only has attributes, `@[simp]`, for the declaration below it.
fn is_only_attributes(code: &str) -> bool {
    let own = code.trim();
    own.starts_with("@[") && own.ends_with(']') && !own.split_whitespace().any(|word| DECLARE.contains(&word))
}

/// Whether what starts at a line has the comment of another declaration, `@[inherit_doc open']`, and so may have none of its own.
fn has_anothers_comment(code: &[String]) -> bool {
    let is_first = |line: &&String| !line.split_whitespace().any(|word| DECLARE.contains(&word));
    let attributes = code.iter().take_while(is_first).count();
    code.iter().take(attributes + 1).any(|line| line.trim().starts_with("@[") && line.contains("inherit_doc"))
}

/// A module that somebody has written.
struct Module {
    lines: Vec<String>,
    /// The lines without comments and without what is in strings.
    code: Vec<String>,
    /// Where each line is that counts.
    counted: Vec<usize>,
    declared: Vec<Declared>,
    /// The lines of the comments that say what stands behind them.
    says: Vec<Range<usize>>,
    /// The lines that start in the middle of a string.
    in_strings: BTreeSet<usize>,
}

/// The words that declare something.
const DECLARE: [&str; 8] =
    ["theorem", "def", "structure", "inductive", "abbrev", "instance", "class", "opaque"];

impl Module {
    fn of(text: &str) -> Module {
        let lines: Vec<String> = text.split('\n').map(str::to_string).collect();
        let split = split(text);
        let breaks = |text: &str| text.matches('\n').count();
        let says = split.comments.iter().filter(|own| own.text.starts_with("/--"));
        let in_strings =
            split.literals.iter().flat_map(|own| own.line..own.line + breaks(&own.text)).collect();
        Module {
            code: split.code.split('\n').map(str::to_string).collect(),
            counted: (0..lines.len()).filter(|&i| !is_only_a_list(&lines[i])).collect(),
            declared: Declared::of(text),
            says: says.map(|own| own.line - 1..own.line + breaks(&own.text)).collect(),
            in_strings,
            lines,
        }
    }

    /// These lines with the numbers that they have for a reader, without the lists of sentences in them.
    fn numbered(&self, lines: &BTreeSet<usize>) -> Vec<(usize, String)> {
        let plain = without_lists(&self.lines.join("\n"));
        let plain: Vec<&str> = plain.split('\n').collect();
        // Somebody can have written a list over several lines, and then the lines stand here as they are.
        let is_plain = plain.len() == self.counted.len();
        let shown =
            |i: usize, at: usize| if is_plain { plain[i].to_string() } else { self.lines[at].clone() };
        let own = self.counted.iter().enumerate().filter(|(_, at)| lines.contains(at));
        own.map(|(i, at)| (i + 1, shown(i, *at))).collect()
    }

    /// Where a line is that does something, and the declaration that it is in: one of these, or the whole one around it where none is asked for.
    fn place(&self, line: usize, names: Option<&BTreeSet<String>>) -> Result<(usize, String)> {
        let at = line.checked_sub(1).and_then(|i| self.counted.get(i));
        let at = *at.with_context(|| format!("the module has {} lines", self.counted.len()))?;
        let code = self.code[at].trim();
        ensure!(
            !code.is_empty() && !self.in_strings.contains(&at),
            "line {line} is no Lean that does something"
        );
        let around = self.declared.iter().filter(|own| own.lines.contains(&at));
        let whole = around.clone().max_by_key(|own| own.lines.len());
        let whole = whole.with_context(|| format!("line {line} is in no declaration: `{code}`"))?;
        ensure!(!self.is_proof(whole, at), "line {line} is in the proof of {}: `{code}`", whole.name);
        let Some(names) = names else { return Ok((at, whole.name.clone())) };
        let own = around.clone().find(|own| names.contains(&own.name)).with_context(|| {
            let names = names.iter().map(String::as_str).collect::<Vec<_>>().join(", ");
            format!("line {line} is in {}, and the mark names {names}: `{code}`", whole.name)
        })?;
        Ok((at, own.name.clone()))
    }

    /// Whether a line is behind what a theorem states.
    fn is_proof(&self, own: &Declared, at: usize) -> bool {
        let words = self.code[own.lines.clone()].iter().flat_map(|line| line.split_whitespace());
        let is_theorem = words.clone().find(|word| DECLARE.contains(word)) == Some("theorem");
        // What the theorem has from its sections stands in a line of its own in front.
        let stated = own.said.lines().count() - usize::from(own.said.starts_with("variable "));
        is_theorem && at >= own.lines.start + stated
    }

    /// Put these numbers beside the lines where they belong: into the list that stands there; to the end of the comment of what starts there, or into one of its own; or above the line.
    fn put(&mut self, given: &BTreeMap<usize, List>) {
        // From the last line to the first, so that the places of the others stay.
        for (&at, list) in given.iter().rev() {
            if let Some(above) = at.checked_sub(1).filter(|above| is_only_a_list(&self.lines[*above]))
                && join(&mut self.lines[above], list)
            {
                continue;
            }
            let indent = |line: &str| line[..line.len() - line.trim_start().len()].to_string();
            let mut first = at;
            // Attributes that have a line to themselves belong to what stands below them.
            while first > 0 && is_only_attributes(&self.code[first - 1]) {
                first -= 1;
            }
            if let Some(says) = self.says.iter().find(|says| says.end == first) {
                // Its last line with words.
                let end = says.end - 1;
                let is_alone = self.lines[end].trim() == "-/" && end > says.start;
                let line = &mut self.lines[end - usize::from(is_alone)];
                if !join(line, list) {
                    let close = if is_alone { line.len() } else { line.rfind("-/").unwrap_or(line.len()) };
                    let (own, close) = (line[..close].trim_end(), &line[close..]);
                    let space = if is_alone { "" } else { " " };
                    *line = format!("{own} {}{space}{close}", list.show());
                }
            } else if self.declared.iter().any(|own| own.lines.start == first) {
                if has_anothers_comment(&self.code[first..]) {
                    // Behind the line, for above it is no place that is in the declaration.
                    if !join(&mut self.lines[at], list) {
                        self.lines[at] = format!("{} -- {}", self.lines[at], list.show());
                    }
                } else {
                    self.lines.insert(first, format!("{}/-- {} -/", indent(&self.lines[first]), list.show()));
                }
            } else {
                self.lines.insert(at, format!("{}-- {}", indent(&self.lines[at]), list.show()));
            }
        }
    }
}

/// Put numbers into the list at the end of a comment's line, if one is there.
fn join(line: &mut String, list: &List) -> bool {
    let end = line.trim_end().trim_end_matches("-/").trim_end().len();
    let Some(start) = line[..end].rfind('[').filter(|_| line[..end].ends_with(']')) else { return false };
    let is_list = without_lists(&format!("-- a {}", &line[start..end])) == "-- a";
    let Some(mut own) = List::read(&line[start..end]).filter(|_| is_list) else { return false };
    own.join(list);
    *line = format!("{}{}{}", &line[..start], own.show(), &line[end..]);
    true
}

/// What comments call a text in front of these sections of it (`units::citations`), by its name in `external.toml`; `first_page` is for a draft, which has its name there.
fn called(name: &str, of: &str, first_page: &dyn Fn() -> Result<String>) -> Result<String> {
    let number = |start: &str| {
        name.strip_prefix(start)
            .filter(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
            .map(str::to_string)
    };
    // `Part 2, 5.5` of a text in several files that each have a name.
    let part =
        |start: &str| of.strip_prefix(start).and_then(|rest| rest.split_once(", ")).map(|(own, _)| own);
    Ok(match name {
        "sm2" => format!("GB/T 32918.{}", part("Part ").context("a section of SM2 is in a part")?),
        "sm3" => "GB/T 32905".to_string(),
        "sm4" => "GB/T 32907".to_string(),
        "pkcs3" => "PKCS #3".to_string(),
        "etsi-en-319122-1" => "EN 319 122-1".to_string(),
        "wtls" => "WAP-261-WTLS".to_string(),
        "iso23008-12" => "ISO/IEC 23008-12".to_string(),
        "icc" => "ICC.1:2022".to_string(),
        "icc-v2" => "ICC.1:2001-04".to_string(),
        "zic" => "zic(8)".to_string(),
        _ => {
            if let Some(number) = number("rfc") {
                format!("RFC {number}")
            } else if let Some(number) = number("fips") {
                format!("FIPS {number}")
            } else if let Some(number) = number("sp800-") {
                let add = if of.starts_with("Addendum, ") { "-Add" } else { "" };
                format!("SP 800-{}{add}", number.to_uppercase())
            } else if let Some(number) = number("sec") {
                let version = part("Version ").filter(|version| *version == "1.0");
                version.map_or(format!("SEC {number}"), |own| format!("SEC {number} version {own}"))
            } else if let Some(number) = number("x") {
                format!("X.{number}")
            } else if let Some(number) = number("h") {
                format!("H.{number}")
            } else {
                let page = first_page()?;
                let own = page
                    .split_whitespace()
                    .map(|word| word.trim_matches(['<', '>']).trim_end_matches(".txt"));
                let own =
                    own.filter(|word| word.starts_with("draft-")).map(units::citations::without_version);
                own.map(str::to_string)
                    .next()
                    .with_context(|| format!("nobody knows what comments call {name}"))?
            }
        }
    })
}

/// A sentence by what a list says of it: its section, and its number there.
fn place_of(unit: &str) -> (&str, Option<usize>) {
    let own = unit.rsplit_once('/').and_then(|(of, number)| Some((of, Some(number.parse().ok()?))));
    own.unwrap_or((unit, None))
}

/// `coverage --hold <text> [<section> …]` without a file: the sentences that have only a mark, in these sections or all, each with that and its words; and then the Lean that the marks name, each declaration once, with the numbers
/// that a file for `hold` has for its lines.
pub fn show(repo: &Repo, name: &str, sections: &[String]) -> Result<Verdict> {
    let marker = Marker::of(repo, &[name.to_string()])?;
    let list = marker.lists()?.remove(0);
    let sentences = list.lines().map(Sentence::read).collect::<Result<Vec<_>>>()?;
    let is_asked = |own: &&Sentence| {
        let is_in = |section: &String| {
            let rest = own.name.strip_prefix(section.as_str());
            rest.is_some_and(|rest| rest.is_empty() || rest.starts_with(['/', '.']))
        };
        own.waits.contains(MARKED) && (sections.is_empty() || sections.iter().any(is_in))
    };
    let waiting: Vec<&Sentence> = sentences.iter().filter(is_asked).collect();
    println!("{name}: {} sentences have only a mark", grouped(waiting.len()));
    let mut names = BTreeSet::new();
    for own in &waiting {
        println!("{} [{}] {}", own.name, own.mark, own.words);
        // A comment of the library accounts for some, and these have no mark: `coverage --show` says which one.
        let marks = if own.mark == NONE { Vec::new() } else { marks(own.mark)? };
        for mark in marks {
            if let Mark::Lean(own) = mark {
                names.extend(own);
            }
        }
    }
    let tree = Tree::load(repo)?;
    for (path, text) in tree.under("", ".lean").filter(|(path, _)| !path.contains("/Gen/")) {
        // Most modules have none of them, and need not be taken apart.
        let is_likely = names.iter().any(|name| text.contains(name.rsplit('.').next().unwrap_or(name)));
        if !is_likely {
            continue;
        }
        let module = Module::of(text);
        let own = module.declared.iter().filter(|own| names.contains(&own.name));
        let lines: BTreeSet<usize> = own.flat_map(|own| own.lines.clone()).collect();
        if !lines.is_empty() {
            println!("\n{path}");
            module.numbered(&lines).iter().for_each(|(number, line)| println!("{number:>5}  {line}"));
        }
    }
    Ok(Verdict::Pass)
}

pub fn hold(repo: &Repo, name: &str, file: &str) -> Result<Verdict> {
    let written = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
    let given = parse(&written).with_context(|| format!("in {file}"))?;
    let marker = Marker::of(repo, &[name.to_string()])?;
    let list = marker.lists()?.remove(0);
    let sentences = list.lines().map(Sentence::read).collect::<Result<Vec<_>>>()?;
    let by_name: BTreeMap<&str, &Sentence> = sentences.iter().map(|own| (own.name, own)).collect();
    let tree = Tree::load(repo)?;
    let module_of = |own: &str| -> Result<&str> {
        let is_one =
            |path: &&str| *path == own || path.strip_suffix(own).is_some_and(|rest| rest.ends_with('/'));
        let all: Vec<&str> = tree.under("", ".lean").map(|(path, _)| path).filter(is_one).collect();
        let [path] = all[..] else { bail!("{} modules are called `{own}`", all.len()) };
        ensure!(
            !path.contains("/Gen/"),
            "a program has written {path} from the text, and that holds it already"
        );
        Ok(path)
    };
    let directory = marker.directory(0)?;
    let first_page = || -> Result<String> {
        let path = directory.as_ref().context("a web standard has no first page")?.join("draft.txt");
        let text = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        Ok(String::from_utf8_lossy(&text[..text.len().min(8000)]).into_owned())
    };
    let mut modules: BTreeMap<&str, (Module, BTreeMap<usize, List>)> = BTreeMap::new();
    let (mut wrong, mut changed) = (Vec::new(), BTreeMap::<&str, String>::new());
    let (mut held, mut opened) = (Vec::new(), Vec::new());
    for (at, unit, says) in &given {
        let mut one = || -> Result<()> {
            let sentence = by_name.get(unit.as_str()).context("it is no sentence that counts")?;
            match says {
                Says::Wrong(why) => {
                    ensure!(sentence.mark != "-", "it has no mark that could go");
                    changed.insert(sentence.name, "-".to_string());
                    opened.push((sentence.name, why.as_str()));
                }
                Says::Mark(mark) => drop(changed.insert(sentence.name, mark.clone())),
                Says::Does { lines, is_instead, others: given } => {
                    let (mut names, mut others) = (BTreeSet::new(), Vec::new());
                    for part in sentence.mark.split("; ").filter(|part| *part != "-") {
                        match &marks(part).unwrap_or_default()[..] {
                            [Mark::Lean(own)] => names.extend(own.iter().cloned()),
                            [Mark::Choice(_) | Mark::Issue(_) | Mark::Text(_)] => {
                                others.push(part.to_string())
                            }
                            _ => {}
                        }
                    }
                    if !given.is_empty() {
                        others = vec![given.clone()];
                    }
                    ensure!(
                        *is_instead || !names.is_empty(),
                        "its mark is `{}`, which names no Lean",
                        sentence.mark
                    );
                    let (mut all, mut places) = (Vec::new(), Vec::new());
                    for (module, line) in lines {
                        let path = module_of(module)?;
                        let (own, _) = modules
                            .entry(path)
                            .or_insert_with(|| (Module::of(&tree.files[path]), BTreeMap::new()));
                        let (place, around) = own.place(*line, (!is_instead).then_some(&names))?;
                        places.push((path, place));
                        if !all.contains(&around) {
                            all.push(around);
                        }
                    }
                    let mark = [vec![all.join(", ")], others].concat().join("; ");
                    if *is_instead && sentence.mark != mark {
                        changed.insert(sentence.name, mark);
                    }
                    let (of, number) = place_of(unit);
                    let of = if directory.is_some() { of.replace('_', " ") } else { of.to_string() };
                    let text = directory.as_ref().map(|_| called(name, &of, &first_page)).transpose()?;
                    for (path, place) in places {
                        let (_, numbers) = modules.get_mut(path).context("it was read")?;
                        numbers.entry(place).or_default().add(text.as_deref(), &of, number);
                    }
                    held.push(sentence.name);
                }
            }
            Ok(())
        };
        if let Err(why) = one() {
            wrong.push(format!("line {at}: {unit}: {why:#}"));
        }
    }
    all_right(&wrong).with_context(|| format!("in {file}"))?;
    for (path, (module, numbers)) in &mut modules {
        module.put(numbers);
        std::fs::write(repo.path(path), module.lines.join("\n"))
            .with_context(|| format!("writing {path}"))?;
        println!("{path}: numbers beside {} lines", grouped(numbers.len()));
    }
    if !changed.is_empty() {
        let mut lines = String::new();
        for (unit, mark) in &changed {
            let sentence = by_name[unit];
            let _ = writeln!(lines, "{unit} {mark}");
            if let Some(under) = marker.under(0, sentence.words, sentence.beginning(BEGINNING)) {
                let _ = writeln!(lines, "  {under}");
            }
        }
        let path = repo.path(format!("target/marks/{name}.txt"));
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        std::fs::write(&path, lines)?;
        marker.take(&[(0, path)])?.iter().for_each(|line| println!("{line}"));
    }
    // Who finds something wrong has looked at it, and it waits for its Lean now.
    let (path, before) = marker.seen(0)?;
    let words = |unit: &str| by_name.get(unit).map(|own| own.words.to_string());
    let mut looked_at = seen::still(&before, &words).with_context(|| format!("in {path}"))?;
    looked_at.retain(|unit| !changed.contains_key(unit.as_str()));
    looked_at.extend(opened.iter().map(|(unit, _)| unit.to_string()));
    let own = sentences.iter().filter(|own| looked_at.contains(own.name)).map(|own| (own.name, own.words));
    let now = seen::show(&own.collect::<Vec<_>>())?;
    marker.keep_seen(&path, &before, now.as_deref())?.iter().for_each(|line| println!("{line}"));
    println!(
        "{name}: {} sentences are held, {} marks are other ones, and {} sentences are open again",
        grouped(held.len()),
        grouped(changed.len() - opened.len()),
        grouped(opened.len())
    );
    opened.iter().for_each(|(unit, why)| println!("open again: {unit}: {why}"));
    // Whether the numbers say so, for the one who counts.
    let list = marker.lists()?.remove(0);
    let waits: BTreeMap<&str, &str> = list
        .lines()
        .map(|line| Sentence::read(line).map(|own| (own.name, own.waits)))
        .collect::<Result<_>>()?;
    let open = held.iter().filter(|unit| waits.get(*unit).is_none_or(|waits| waits.contains(MARKED)));
    let open: Vec<&str> = open.copied().collect();
    if !open.is_empty() {
        println!("nobody counts the numbers of {}: {}", grouped(open.len()), open.join(", "));
    }
    Ok(Verdict::pass_if(open.is_empty()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEAN: &str = "\
namespace Box

/-- Whether a lid is blue. -/
def isBlue (n : Nat) : Bool :=
  let a := n + 1
  a = 2

/-- A box,
with a lid.
-/
structure Lid where
  /-- Its color. -/
  color : Nat
  size : Nat

@[simp]
def open' := \"a
b\"

theorem blue (h : n = 1) :
    isBlue n := by
  simp [h]

@[simp] theorem one : 1 = 1 := rfl
@[simp] theorem two : 2 = 2 := rfl

end Box
";

    fn with(text: &str, given: &[(usize, &str, &str, usize)]) -> String {
        let mut module = Module::of(text);
        let mut lists: BTreeMap<usize, List> = BTreeMap::new();
        for (line, name, of, number) in given {
            let at = module.place(*line, None).unwrap().0;
            lists.entry(at).or_default().add(Some(name), of, Some(*number));
        }
        module.put(&lists);
        module.lines.join("\n")
    }

    /// spec 006 FR15, DEC-26: the number of a sentence goes to the line that somebody has named, into the comment of what starts there or above it, joined with what is there; the numbers of the lines stay the same, and no
    /// signature is about it.
    #[test]
    fn numbers_go_to_the_lines_that_are_named() {
        let (lid, other) = ("RFC 9000", "RFC 9001");
        let once = with(
            LEAN,
            &[
                (4, lid, "5.4", 1),
                (5, lid, "5.10", 2),
                (5, lid, "5.4", 3),
                (11, lid, "6", 1),
                (13, lid, "6", 2),
            ],
        );
        for line in [
            "/-- Whether a lid is blue. [RFC 9000: 5.4/1] -/\ndef isBlue",
            "  -- [RFC 9000: 5.4/3; 5.10/2]\n  let a := n + 1",
            "/-- A box,\nwith a lid. [RFC 9000: 6/1]\n-/\nstructure",
            "  /-- Its color. [RFC 9000: 6/2] -/\n  color",
        ] {
            assert!(once.contains(line), "{line}\n{once}");
        }
        assert_eq!(without_lists(&once), LEAN);
        // The same lines have the same numbers, and a second text stands beside the first.
        let twice = with(
            &once,
            &[
                (5, lid, "5.4", 4),
                (5, lid, "5.4", 5),
                (5, other, "2", 1),
                (4, lid, "5.4", 1),
                (14, lid, "6", 3),
            ],
        );
        for line in [
            "/-- Whether a lid is blue. [RFC 9000: 5.4/1] -/",
            "  -- [RFC 9000: 5.4/3 to 5; 5.10/2; RFC 9001: 2/1]\n  let a := n + 1",
            "  /-- [RFC 9000: 6/3] -/\n  size",
        ] {
            assert!(twice.contains(line), "{line}\n{twice}");
        }
        assert_eq!(without_lists(&twice), LEAN);
        let third = with(
            &twice,
            &[(17, lid, "7", 1), (20, lid, "7", 2), (21, lid, "7", 3), (24, lid, "8", 1), (25, lid, "8", 2)],
        );
        for line in [
            "/-- [RFC 9000: 8/1] -/\n@[simp] theorem one : 1 = 1 := rfl\n/-- [RFC 9000: 8/2] -/\n@[simp] theorem two",
            "/-- [RFC 9000: 7/1] -/\n@[simp]\ndef open'",
            "/-- [RFC 9000: 7/2] -/\ntheorem blue",
            "    -- [RFC 9000: 7/3]\n    isBlue n := by",
        ] {
            assert!(third.contains(line), "{line}\n{third}");
        }
        assert_eq!(without_lists(&third), LEAN);
    }

    /// spec 006 FR15, DEC-26: Lean refuses a comment of its own for a declaration that has another one's, so its numbers stand behind its line.
    #[test]
    fn who_has_the_comment_of_another_one_gets_none() {
        let lean = "/-- It is blue. -/\ndef lid := 1\n@[inherit_doc lid] def box := 2\n@[inline, inherit_doc lid]\ndef key : Nat :=\n  3\n";
        let given = [(3, "RFC 9000", "5", 1), (5, "RFC 9000", "5", 2), (6, "RFC 9000", "5", 3)];
        let once = with(lean, &given);
        for line in [
            "def lid := 1\n@[inherit_doc lid] def box := 2 -- [RFC 9000: 5/1]\n",
            "\n@[inline, inherit_doc lid]\ndef key : Nat := -- [RFC 9000: 5/2]\n",
            "\n  -- [RFC 9000: 5/3]\n  3",
        ] {
            assert!(once.contains(line), "{line}\n{once}");
        }
        assert_eq!(without_lists(&once), lean);
        let twice = with(&once, &[(3, "RFC 9000", "5", 4)]);
        assert!(twice.contains("@[inherit_doc lid] def box := 2 -- [RFC 9000: 5/1, 4]\n"), "{twice}");
    }

    /// spec 006 FR15, DEC-26: an erratum has no section. Its number stands in a list like the others, the next one joins it, and its line is none that counts.
    #[test]
    fn an_erratum_stands_in_a_list() {
        let mut module = Module::of(LEAN);
        let at = module.place(5, None).unwrap().0;
        let mut own = List::default();
        own.add(Some("RFC 9000"), "erratum 12", None);
        module.put(&BTreeMap::from([(at, own)]));
        let once = module.lines.join("\n");
        assert!(once.contains("  -- [RFC 9000: erratum 12]\n  let a := n + 1"), "{once}");
        assert_eq!(without_lists(&once), LEAN);
        let twice = with(&once, &[(5, "RFC 9000", "5.4", 3), (6, "RFC 9000", "5.4", 4)]);
        for line in
            ["  -- [RFC 9000: 5.4/3; erratum 12]\n  let a := n + 1", "  -- [RFC 9000: 5.4/4]\n  a = 2"]
        {
            assert!(twice.contains(line), "{line}\n{twice}");
        }
        assert_eq!(without_lists(&twice), LEAN);
    }

    /// spec 006 FR15, DEC-26: who holds Lean against sentences sees its lines with the numbers that the file takes, without the lists that are there already.
    #[test]
    fn lines_are_shown_with_their_numbers() {
        let once = with(LEAN, &[(4, "RFC 9000", "5.4", 1), (5, "RFC 9000", "5.4", 2)]);
        let shown = |text: &str| {
            let module = Module::of(text);
            let own = module.declared.iter().find(|own| own.name == "Box.isBlue").unwrap();
            module.numbered(&own.lines.clone().collect())
        };
        assert_eq!(shown(&once), shown(LEAN));
        assert_eq!(shown(&once)[2], (5, "  let a := n + 1".to_string()));
    }

    /// spec 006 FR15, DEC-26: nobody holds a sentence to a comment, to a proof, to the middle of a string, to what is in no declaration, or to other Lean than its mark names.
    #[test]
    fn what_does_nothing_holds_nothing() {
        let module = Module::of(LEAN);
        let why = |line: usize| format!("{:#}", module.place(line, None).unwrap_err());
        assert!(
            why(3).contains("no Lean that does something") && why(18).contains("no Lean that does something")
        );
        assert!(why(1).contains("in no declaration") && why(22).contains("in the proof of Box.blue"));
        assert!(why(0).contains("lines") && why(99).contains("lines"));
        let names = |name: &str| BTreeSet::from([name.to_string()]);
        assert!(module.place(5, Some(&names("Box.isBlue"))).is_ok());
        assert!(module.place(13, Some(&names("Box.Lid.color"))).is_ok());
        assert!(module.place(13, Some(&names("Box.Lid"))).is_ok());
        let why = format!("{:#}", module.place(5, Some(&names("Box.blue"))).unwrap_err());
        assert!(why.contains("in Box.isBlue, and the mark names Box.blue"), "{why}");
    }

    /// spec 006 FR15, DEC-26: each sentence has a line of its own in the file, which says what does it, or what is wrong.
    #[test]
    fn a_reader_says_something_of_each_sentence() {
        let found = parse(
            "# a comment\n@ Box/Lid.lean\n@ b = Box.lean\n5.4/3 12\n/4 wrong: it is red\n/5 13 instead\n5.5/1 b:4 6 Lid.lean:2\n/2 7 9 instead; issue a-lid\nPart_1,_2/1 reader\n",
        );
        let does = |lines: &[(&str, usize)], is_instead, others: &str| Says::Does {
            lines: lines.iter().map(|(module, line)| (module.to_string(), *line)).collect(),
            is_instead,
            others: others.to_string(),
        };
        let lid = "Box/Lid.lean";
        let expected = [
            (4, "5.4/3", does(&[(lid, 12)], false, "")),
            (5, "5.4/4", Says::Wrong("it is red".to_string())),
            (6, "5.4/5", does(&[(lid, 13)], true, "")),
            (7, "5.5/1", does(&[("Box.lean", 4), ("Box.lean", 6), ("Lid.lean", 2)], false, "")),
            (8, "5.5/2", does(&[(lid, 7), (lid, 9)], true, "issue a-lid")),
            (9, "Part_1,_2/1", Says::Mark("reader".to_string())),
        ];
        assert_eq!(found.unwrap(), expected.map(|(at, unit, says)| (at, unit.to_string(), says)));
        for (line, why) in [
            ("@ A.lean\n5.4/1 3; issue a-lid", "needs an `instead`"),
            ("@ A.lean\n5.4/1 3 instead; Box.isBlue", "can't stand beside Lean"),
            ("@ A.lean\n5.4/1..7 3", "several sentences"),
            ("@ A.lean\n5.4/1,3 3", "several sentences"),
            ("5.4/1 3", "no `@ <module>`"),
            ("/1 3", "no section"),
            ("5.4/1", "says nothing"),
            ("5.4/1 wrong:", "what does the Lean instead"),
            ("5.4/1 Box.isBlue", "no line of it"),
            ("@ A.lean\n5.4/1 3\n5.4/1 4", "two lines"),
        ] {
            let found = format!("{:#}", parse(line).unwrap_err());
            assert!(found.contains(why), "{line}: {found}");
        }
    }

    /// spec 006 FR15, DEC-26: a list is read back as it was written, and what has another form stays as it is.
    #[test]
    fn lists_are_read_back() {
        for list in [
            "[RFC 9000: 10.3.2/14, 16; 8.1/3 to 5; RFC 9001: 5.4/2]",
            "[GB/T 32918.1: Part 1, 4.2.8/1, 2; Part 1, 4.2.10/3]",
            "[flow-content/prose-47/2, 4; grid/item-3/1]",
        ] {
            let own = List::read(list).unwrap();
            let sorted = own.show();
            assert_eq!(List::read(&sorted).unwrap(), own, "{sorted}");
        }
        assert_eq!(List::read("[RFC 9000: 10.3.2/14, 16]").unwrap().show(), "[RFC 9000: 10.3.2/14, 16]");
        for other in ["[RFC 9000: 4.1/2, 4.2/3]", "[a/prose-3/2, prose-4/1]", "[x]", "[grid/prose-3]"] {
            assert_eq!(List::read(other), None, "{other}");
        }
    }

    /// spec 003 FR8, spec 006 DEC-26: what comments call a text is what `units::citations` knows it by.
    #[test]
    fn texts_are_called_as_comments_call_them() {
        let page = || Ok("Network Working Group\n\n   draft-author-old-cipher-04.txt\n".to_string());
        for (name, of, cited) in [
            ("rfc5652", "5.4", "rfc5652"),
            ("fips186-5", "Algorithm 8", "fips186-5"),
            ("sp800-38a", "6.1", "sp800-38a"),
            ("sp800-38a", "Addendum, 3", "sp800-38a-add"),
            ("sec1", "2.3.3", "sec1"),
            ("sec2", "Version 1.0, 2.1", "sec2-1.0"),
            ("x681", "11.5", "x681"),
            ("sm2", "Part 2, 5.5", "sm2-2"),
            ("sm3", "4.1", "sm3"),
            ("pkcs3", "4", "pkcs3"),
            ("etsi-en-319122-1", "5.2.1", "etsi-en-319122-1"),
            ("icc", "10.16.2.2", "icc"),
            ("icc-v2", "6.5.11", "icc-v2"),
            ("h273", "8.3", "h273"),
            ("old-cipher", "2", "draft-author-old-cipher"),
        ] {
            let own = called(name, of, &page).unwrap();
            let texts = units::citations::citations(&own, None).texts;
            assert_eq!(texts.into_iter().collect::<Vec<_>>(), [cited], "{own}");
        }
    }
}
