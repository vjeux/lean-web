//! `cargo xtask mark` (spec 006 FR15): marks for the many sentences of a text that ask for nothing, by rules that somebody writes while reading it. About half of what a
//! text says explains something or introduces what stands under it, and texts repeat themselves: each of HTML's elements has the same box.
//!
//! Whoever marks a text reads the next sentences that no rule is about, some three hundred at a time, writes rules for them into a file, and starts the command again:
//! nothing that somebody has looked at comes a second time. The file stands outside of the repository, which has the marks themselves (`crates/units`). A line of it is
//!
//! ```text
//! D := out what a server does is a choice
//! 5.3/2 R
//! 5.3/4..9 R
//! 5.4/2,5,7..9 R
//! 1.1* R
//! [Accessibility considerations:] A
//! = The following example* => R
//! ! A lid of a box* => A
//! 5.4/1 ?
//! @ rfc9000 rfc9114
//! ```
//!
//! a short name for a mark beside those of `SHORT`, as `R` is `reader`, which can also be one part of a mark, as in `D; issue x` or `a, b`; a sentence, some that stand
//! behind each other, or all whose names begin so, but `1.1*` is not `1.10`;
//! all that stands under a heading with these words, up to the next one that has a rule, if only `.`; and what has these words, where `*` is anything: `=` is for prose, and
//! `!` for what asks for something in so many
//! words, which a pattern would hit too easily. `?` is for a sentence that somebody has looked at and that does something: it stays open, and `spec-data/<text>/<version>/seen.txt` keeps that
//! (`seen.rs`), so that nobody is shown it again, whoever comes with whichever rules. A name is stronger than words,
//! words than a heading, and that than the beginning of a name; among rules of a kind the last one holds. One file can be for several texts, `mark <text> … <rules>`, as the
//! modules of CSS have the same sentences all over: what stands behind `@` and the names of some texts is for these alone, up to the next `@`.
//!
//! The marks follow from the rules: one that these made and that no rule makes any more goes away. What they made stands beside them, in `<rules>.made`, or in
//! `<rules>.<text>.made` where they are for several texts. Any other mark stays, and only a rule with the name of its sentence takes its place.
//!
//! What stands in a section that does not count (`units::scope`) is not shown, for nobody has to look at it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::grouped;

use crate::cli::{Args, Verdict};
use crate::coverage;
use crate::generate;
use crate::repo::Repo;
use crate::seen::{self, is_range, range};

/// What leaves a sentence open that somebody has looked at.
const OPEN: &str = "?";

/// What a heading has whose sentences each have a rule of their own: it only ends what stands under the one before it.
const END: &str = ".";

/// What needs one letter, for it is there by the hundred. A file of rules can have more of them.
const SHORT: [(&str, &str); 7] = [
    ("R", "reader"),
    ("H", "head"),
    ("A", "out it asks something of authors, and nothing of who reads what they make"),
    ("S", "out it says how standards are to be written"),
    ("C", "out it says what others may consider"),
    ("U", "out it is about a user interface, which no program can see"),
    (
        "T",
        "out it asks something of tools that check or write documents, or of user agents that are no browser",
    ),
];

/// The mark of what has none, and what takes one away.
pub const NONE: &str = "-";

/// How many sentences are shown that no rule is about, and how many letters of each.
const NEXT: usize = 300;
const LETTERS: usize = 300;

/// How many letters stand under a mark, and of how many sentences that a pattern has caught anew the beginnings are shown.
pub const BEGINNING: usize = 72;
const SHOWN: usize = 3;

/// A sentence as its reader lists it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sentence<'a> {
    pub name: &'a str,
    kind: &'a str,
    pub waits: &'a str,
    pub mark: &'a str,
    pub words: &'a str,
}

impl<'a> Sentence<'a> {
    pub fn read(line: &'a str) -> Result<Sentence<'a>> {
        let mut cells = line.splitn(5, '\t');
        let mut next = || {
            cells.next().with_context(|| format!("no sentence with its kind, state, mark and words: {line}"))
        };
        Ok(Sentence { name: next()?, kind: next()?, waits: next()?, mark: next()?, words: next()?.trim() })
    }

    /// Whether it can have a mark. The steps of a web standard have an entry instead, under the name of their algorithm, and so has a helper; a numbered step in another text is a
    /// sentence of its section, `5.3/2`.
    fn is_one(&self) -> bool {
        let is_numbered = || {
            let number = self.name.rsplit_once('/').map_or("", |(_, number)| number);
            !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit())
        };
        self.kind != "helper" && (self.kind != "algorithm" || is_numbered())
    }

    /// Whether nothing accounts for it yet: no comment, no reading and no mark.
    fn is_open(&self) -> bool {
        let is_open = |waits: &str| !waits.is_empty() && !waits.starts_with("a second reader");
        self.mark == NONE && !self.waits.starts_with('(') && self.waits.split("; ").any(is_open)
    }

    fn is_prose(&self) -> bool {
        self.kind == "prose"
    }

    pub fn beginning(&self, most: usize) -> &'a str {
        let Some((end, _)) = self.words.char_indices().nth(most) else { return self.words };
        self.words[..end].rsplit_once(' ').map_or(&self.words[..end], |(own, _)| own)
    }
}

/// What rules say, each with the number of its line.
#[derive(Debug, Default)]
struct Rules {
    names: BTreeMap<String, (usize, String)>,
    /// `5.3/4..9` with all that it names.
    ranges: Vec<(usize, String, Vec<String>)>,
    starts: Vec<(usize, String, String)>,
    headings: BTreeMap<String, (usize, String)>,
    /// For prose, and for what asks for something in so many words.
    prose: Vec<(usize, String, String)>,
    asked: Vec<(usize, String, String)>,
    /// The lines as they are written.
    lines: BTreeMap<usize, String>,
}

/// The rule that holds for a sentence: its line, what it gives, and whether it names the sentence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct By<'a> {
    at: usize,
    mark: &'a str,
    is_name: bool,
}

/// Whether words are those of a pattern, in which `*` is anything.
fn fits(pattern: &str, words: &str) -> bool {
    let mut parts = pattern.split('*');
    let first = parts.next().unwrap_or_default();
    let Some(mut rest) = words.strip_prefix(first) else { return false };
    let parts: Vec<&str> = parts.collect();
    let Some((last, middle)) = parts.split_last() else { return rest.is_empty() };
    for part in middle {
        let Some(at) = rest.find(part) else { return false };
        rest = &rest[at + part.len()..];
    }
    rest.ends_with(last)
}

/// Whether a name begins so. `1.1` is the beginning of `1.1/2` and of `1.1.3`, and not of `1.10`.
fn begins(name: &str, start: &str) -> bool {
    let is_digit = |text: Option<char>| text.is_some_and(|letter| letter.is_ascii_digit());
    name.strip_prefix(start)
        .is_some_and(|rest| !(is_digit(start.chars().next_back()) && is_digit(rest.chars().next())))
}

/// A mark with whole names. Each of its parts can be a short name, as in `a, b; c`, and a name of Lean can begin with one that ends with a point: `P.run` is
/// `Pdf.Fax.run` by `P. := Pdf.Fax.`. What stands behind `out`, `issue` and `text` are words, in which nothing is short.
fn written_out(mark: &str, short: &BTreeMap<String, String>) -> String {
    if let Some(own) = short.get(mark) {
        return own.clone();
    }
    let name = |part: &str| -> String {
        let begins = || {
            let (start, rest) = part.split_once('.')?;
            Some(format!("{}{rest}", short.get(&format!("{start}."))?))
        };
        short.get(part).cloned().or_else(begins).unwrap_or_else(|| part.to_string())
    };
    let one = |part: &str| -> String {
        if ["out ", "issue ", "text "].iter().any(|words| part.starts_with(words)) {
            return part.to_string();
        }
        let mut names: Vec<String> = Vec::new();
        for own in part.split(", ").map(name) {
            names.extend(
                own.split(", ").map(str::to_string).filter(|own| !names.contains(own)).collect::<Vec<_>>(),
            );
        }
        names.join(", ")
    };
    mark.split("; ").map(one).collect::<Vec<_>>().join("; ")
}

/// The names behind an `@`, where the line begins with one.
fn names_of(line: &str) -> Option<Vec<&str>> {
    line.strip_prefix('@').map(|names| names.split_whitespace().collect())
}

impl Rules {
    /// The rules that a file has for a text: those that are for all, and those behind an `@` with its name.
    fn read(written: &str, text: &str) -> Result<Rules> {
        let mut is_for_it = true;
        let mut lines: Vec<(usize, &str)> = Vec::new();
        for (i, line) in written.lines().enumerate() {
            match names_of(line) {
                Some(names) => is_for_it = names.is_empty() || names.contains(&text),
                None if line.trim().is_empty() || line.starts_with('#') || !is_for_it => {}
                None => lines.push((i, line)),
            }
        }
        let mut short: BTreeMap<String, String> =
            SHORT.iter().map(|(name, mark)| (name.to_string(), mark.to_string())).collect();
        for (name, mark) in lines.iter().filter_map(|(_, line)| line.split_once(" := ")) {
            let mark = written_out(mark, &short);
            short.insert(name.to_string(), mark);
        }
        let (mut rules, mut wrong) = (Rules::default(), Vec::new());
        for (i, line) in lines.into_iter().filter(|(_, line)| !line.contains(" := ")) {
            rules.lines.insert(i + 1, line.to_string());
            if let Err(why) = rules.add(i + 1, line, &short) {
                wrong.push(format!("line {}: {why:#}", i + 1));
            }
        }
        ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
        Ok(rules)
    }

    fn add(&mut self, at: usize, line: &str, short: &BTreeMap<String, String>) -> Result<()> {
        let split = |rest: &str, by: &str| -> Result<(String, String)> {
            let (about, mark) = rest.rsplit_once(by).with_context(|| format!("no mark: `{line}`"))?;
            let mark = written_out(mark, short);
            // A word of one letter is a short name that nobody has given, and `.` is for headings.
            ensure!(
                mark == OPEN || mark.chars().count() > 1,
                "`{mark}` is no mark: `{mark} := <mark>` says what it is short for"
            );
            Ok((about.to_string(), mark))
        };
        if let Some(rest) = line.strip_prefix("= ") {
            let (words, mark) = split(rest, " => ")?;
            self.prose.push((at, words, mark));
        } else if let Some(rest) = line.strip_prefix("! ") {
            let (words, mark) = split(rest, " => ")?;
            self.asked.push((at, words, mark));
        } else if let Some(rest) = line.strip_prefix('[') {
            let ends = rest.strip_suffix("] .").map(|words| (words.to_string(), END.to_string()));
            let (words, mark) = ends.map_or_else(|| split(rest, "] "), Ok)?;
            self.headings.insert(words, (at, mark));
        } else {
            let (name, rest) = line.split_once(' ').with_context(|| format!("no mark: `{line}`"))?;
            let (_, mark) = split(&format!("{name}\t{rest}"), "\t")?;
            if let Some(start) = name.strip_suffix('*') {
                self.starts.push((at, start.to_string(), mark));
            } else if is_range(name) {
                let names = range(name).with_context(|| format!("`{name}` is no range"))?;
                self.names.extend(names.iter().map(|name| (name.clone(), (at, mark.clone()))));
                self.ranges.push((at, name.to_string(), names));
            } else {
                self.names.insert(name.to_string(), (at, mark));
            }
        }
        Ok(())
    }

    /// The rule that holds for a sentence, which stands under a heading that has one, or under none.
    fn about(&self, sentence: &Sentence<'_>, heading: Option<&str>) -> Option<By<'_>> {
        fn one(at: usize, mark: &str) -> By<'_> {
            By { at, mark, is_name: false }
        }
        let by_words = if sentence.is_prose() { &self.prose } else { &self.asked };
        let words = by_words.iter().rev().find(|(_, words, _)| fits(words, sentence.words));
        let under = heading.and_then(|heading| self.headings.get(heading)).filter(|(_, mark)| *mark != END);
        let start = self.starts.iter().rev().find(|(_, start, _)| begins(sentence.name, start));
        let name = self.names.get(sentence.name).map(|(at, mark)| By { is_name: true, ..one(*at, mark) });
        name.or_else(|| words.map(|(at, _, mark)| one(*at, mark)))
            .or_else(|| under.map(|(at, mark)| one(*at, mark)))
            .or_else(|| start.map(|(at, _, mark)| one(*at, mark)))
    }
}

/// What rules make of a text.
#[derive(Debug, Default, PartialEq, Eq)]
struct Made<'a> {
    /// The marks that they give, those that are there already too.
    marks: BTreeMap<&'a str, &'a str>,
    /// What is another one than in the text: a new mark, or `-` for one that goes away.
    changes: Vec<(Sentence<'a>, &'a str)>,
    /// Those that a rule says somebody has looked at, and that stay open.
    seen: Vec<Sentence<'a>>,
    /// Those that no rule is about, and of which the repository has that.
    seen_before: Vec<Sentence<'a>>,
    /// Those that no rule is about.
    open: Vec<Sentence<'a>>,
    /// What each rule that does not name its sentence has caught that had no mark, by its line.
    caught: BTreeMap<usize, Vec<Sentence<'a>>>,
    /// The names in rules of which there is no sentence that nothing accounts for.
    idle: Vec<String>,
}

impl<'a> Made<'a> {
    /// `before` are the marks that rules have made before, by the names, with `?` for what they said was looked at; and `seen` is what the repository has of that.
    fn of(
        rules: &'a Rules,
        sentences: &[Sentence<'a>],
        before: &BTreeMap<String, String>,
        seen: &BTreeSet<String>,
    ) -> Made<'a> {
        let mut made = Made::default();
        let mut used = BTreeSet::new();
        // The heading with a rule that the next sentences stand under, in its section.
        let mut under: Option<(&str, &str)> = None;
        for sentence in sentences.iter().filter(|sentence| sentence.is_one()) {
            let section = sentence.name.split('/').next().unwrap_or_default();
            if rules.headings.contains_key(sentence.words) {
                under = Some((section, sentence.words));
            }
            let is_under = |(own, heading): &(&str, &str)| {
                *own == section && *heading != sentence.words && sentence.is_prose()
            };
            let is_ours = before.get(sentence.name).is_some_and(|mark| mark == sentence.mark);
            let by = rules.about(sentence, under.filter(is_under).map(|(_, heading)| heading));
            let is_named = by.is_some_and(|by| by.is_name);
            // What a comment accounts for, or a mark that somebody has written by hand, is no rule's matter but that of one with its name.
            if !(sentence.is_open() || is_ours || is_named && sentence.mark != NONE) {
                continue;
            }
            if is_named {
                used.insert(sentence.name);
            }
            // What these rules have said before and say no more is as if nobody had.
            let is_of_others =
                seen.contains(sentence.name) && before.get(sentence.name).is_none_or(|mark| mark != OPEN);
            match by {
                None if is_ours => {
                    made.changes.push((*sentence, NONE));
                    made.open.push(*sentence);
                }
                None if is_of_others => made.seen_before.push(*sentence),
                None => made.open.push(*sentence),
                Some(By { mark: OPEN, .. }) => {
                    made.seen.push(*sentence);
                    if sentence.mark != NONE {
                        made.changes.push((*sentence, NONE));
                    }
                }
                Some(By { at, mark, is_name }) => {
                    made.marks.insert(sentence.name, mark);
                    if sentence.mark != mark {
                        made.changes.push((*sentence, mark));
                    }
                    if !is_name && sentence.mark == NONE {
                        made.caught.entry(at).or_default().push(*sentence);
                    }
                }
            }
        }
        let in_ranges: BTreeSet<&String> = rules.ranges.iter().flat_map(|(_, _, names)| names).collect();
        let is_idle = |name: &&String| !used.contains(name.as_str()) && !in_ranges.contains(name);
        made.idle.extend(rules.names.keys().filter(is_idle).cloned());
        let ranges = rules
            .ranges
            .iter()
            .filter(|(_, _, names)| !names.iter().any(|name| used.contains(name.as_str())));
        made.idle.extend(ranges.map(|(_, range, _)| range.clone()));
        made
    }

    /// The marks that change, as the reader of the text takes them, each with what this one wants to see under it for its words and their beginning.
    fn given(&self, under: &dyn Fn(&str, &str) -> Option<String>) -> String {
        let mut out = String::new();
        for (sentence, mark) in &self.changes {
            let _ = writeln!(out, "{} {mark}", sentence.name);
            if let Some(under) = under(sentence.words, sentence.beginning(BEGINNING)) {
                let _ = writeln!(out, "  {under}");
            }
        }
        out
    }

    /// What `<rules>.made` has.
    fn record(&self) -> String {
        let marks = self.marks.iter().map(|(name, mark)| (*name, *mark));
        let all: BTreeMap<&str, &str> =
            marks.chain(self.seen.iter().map(|sentence| (sentence.name, OPEN))).collect();
        all.into_iter().map(|(name, mark)| format!("{name} {mark}\n")).collect()
    }

    /// What was looked at and stays open, whoever says so, in the order of the text.
    fn looked_at(&self, sentences: &[Sentence<'a>]) -> Vec<(&'a str, &'a str)> {
        let own: BTreeSet<&str> =
            self.seen.iter().chain(&self.seen_before).map(|sentence| sentence.name).collect();
        let is_one = |sentence: &&Sentence<'_>| own.contains(sentence.name);
        sentences.iter().filter(is_one).map(|sentence| (sentence.name, sentence.words)).collect()
    }
}

/// The texts that a file of rules is for, each with what these make of it.
struct All<'a>(Vec<(&'a str, Made<'a>)>);

impl<'a> All<'a> {
    /// The name of a sentence, with that of its text where there are several.
    fn name(&self, text: &str, sentence: &Sentence<'_>) -> String {
        match self.0.len() {
            1 => sentence.name.to_string(),
            _ => format!("{text} {}", sentence.name),
        }
    }

    /// The rules with their lines, and what each has caught, in all texts together.
    fn caught(&self) -> BTreeMap<usize, Vec<(&'a str, Sentence<'a>)>> {
        let mut all: BTreeMap<usize, Vec<(&str, Sentence<'_>)>> = BTreeMap::new();
        for (text, made) in &self.0 {
            for (at, caught) in &made.caught {
                all.entry(*at).or_default().extend(caught.iter().map(|sentence| (*text, *sentence)));
            }
        }
        all
    }

    /// The sentences that no rule is about, those with the same words together: the names of all, and the first one.
    fn open(&self) -> Vec<(Vec<String>, Sentence<'a>)> {
        let mut found: Vec<(Vec<String>, Sentence<'a>)> = Vec::new();
        let mut places: BTreeMap<(&str, bool), usize> = BTreeMap::new();
        for (text, made) in &self.0 {
            for sentence in &made.open {
                let at = *places.entry((sentence.words, sentence.is_prose())).or_insert(found.len());
                // In one text each stands for itself: there it is what is around a sentence that says what it is.
                match found.get_mut(at).filter(|_| self.0.len() > 1) {
                    Some((names, _)) => names.push(self.name(text, sentence)),
                    None => found.push((vec![self.name(text, sentence)], *sentence)),
                }
            }
        }
        found
    }

    /// What has become of it, for who writes the rules: how much, what the patterns have caught, and what comes next.
    fn show(&self, lines: &BTreeMap<usize, String>, idle: &[String], next: Next<'_>) -> Result<String> {
        let sum = |of: &dyn Fn(&Made<'_>) -> usize| self.0.iter().map(|(_, made)| of(made)).sum::<usize>();
        let gone = sum(&|made| made.changes.iter().filter(|(_, mark)| *mark == NONE).count());
        let whose = match &self.0[..] {
            [(text, _)] => text.to_string(),
            all => format!("{} texts", all.len()),
        };
        let mut out = format!(
            "{whose}: {} marks by these rules, {} of them new or other ones; {gone} go away; {} were looked at and stay open; no rule is about {}\n",
            grouped(sum(&|made| made.marks.len())),
            grouped(sum(&|made| made.changes.len()) - gone),
            grouped(sum(&|made| made.seen.len() + made.seen_before.len())),
            grouped(sum(&|made| made.open.len()))
        );
        for (at, caught) in &self.caught() {
            let line = lines.get(at).context("the rule stands in one of them")?;
            let _ = writeln!(out, "  line {at}, `{line}`: {} new", caught.len());
            // A pattern is too wide anywhere, and what stands under a heading goes too far at its end.
            let last = caught.last().filter(|_| caught.len() > SHOWN);
            for (text, sentence) in caught.iter().take(SHOWN).chain(last) {
                let _ =
                    writeln!(out, "    {} {}", self.name(text, sentence), sentence.beginning(BEGINNING * 2));
            }
        }
        if !idle.is_empty() {
            let _ =
                writeln!(out, "  no such sentence, or one that something accounts for: {}", idle.join(", "));
        }
        let all = self.open();
        let is_asked_for =
            |(_, sentence): &&(_, Sentence<'_>)| next.kinds.is_empty() || next.kinds.contains(&sentence.kind);
        let mut open = all.iter();
        if let Some(from) = next.from {
            ensure!(
                open.any(|(names, _)| names.iter().any(|name| name == from)),
                "no rule is about all but these, and `{from}` is none of them"
            );
        }
        let shown: Vec<_> = open.filter(is_asked_for).take(next.most).collect();
        if !shown.is_empty() {
            let _ = writeln!(
                out,
                "\nThe next {} that no rule is about, with `!` in front of what asks for something in so many words:",
                shown.len()
            );
        }
        // The names of a section stand under it, where there are several texts: they are long there.
        let mut section = "";
        for (names, sentence) in shown {
            let sign = if sentence.is_prose() { "" } else { "! " };
            let more = match names.len() {
                1 => String::new(),
                times => format!(" ({times} times)"),
            };
            let own = names[0].rfind('/').filter(|_| self.0.len() > 1).map_or("", |at| &names[0][..=at]);
            if own != section {
                section = own;
                let _ = writeln!(out, "{own}");
            }
            let name = &names[0][own.len()..];
            let _ = writeln!(out, "{name}{more}\t{sign}{}", sentence.beginning(LETTERS));
        }
        Ok(out)
    }
}

/// Which of the sentences that no rule is about are shown.
#[derive(Clone, Copy, Debug)]
struct Next<'a> {
    /// How many, and those that stand behind which one.
    most: usize,
    from: Option<&'a str>,
    /// Of these kinds, or of all.
    kinds: &'a [&'a str],
}

pub fn mark(repo: &Repo, args: &Args) -> Result<Verdict> {
    let Some((file, texts)) = args.positional.split_last().filter(|(_, texts)| !texts.is_empty()) else {
        bail!("`mark <text> … <rules>`")
    };
    let most = args.value("next").map_or(Ok(NEXT), str::parse).context("`--next` takes a number")?;
    let kinds: Vec<&str> = args.value("kind").map(|kinds| kinds.split(',').collect()).unwrap_or_default();
    let next = Next { most, from: args.value("from"), kinds: &kinds };
    let written = std::fs::read_to_string(file).with_context(|| format!("reading {file}"))?;
    let rules = texts
        .iter()
        .map(|text| Rules::read(&written, text))
        .collect::<Result<Vec<_>>>()
        .with_context(|| format!("in {file}"))?;
    let records: Vec<PathBuf> = texts
        .iter()
        .map(|text| match texts.len() {
            1 => format!("{file}.made").into(),
            _ => format!("{file}.{text}.made").into(),
        })
        .collect();
    let before = |record: &PathBuf| -> Result<BTreeMap<String, String>> {
        let before = if record.is_file() { std::fs::read_to_string(record)? } else { String::new() };
        let lines = before.lines().filter_map(|line| line.split_once(' '));
        Ok(lines.map(|(name, mark)| (name.to_string(), mark.to_string())).collect())
    };
    // A mark can name generated Lean, and a generator that has changed has to write it first.
    generate::write_silently(repo)?;
    let reader = coverage::Marker::of(repo, texts)?;
    for name in written.lines().filter_map(names_of).flatten() {
        ensure!(reader.has(name), "in {file}: there is no text `{name}`");
    }
    let lists = reader.lists()?;
    let (mut all, mut looked_at) = (Vec::new(), Vec::new());
    for (i, text) in texts.iter().enumerate() {
        let sentences = lists[i].lines().map(Sentence::read).collect::<Result<Vec<_>>>()?;
        if !records[i].is_file() && sentences.iter().any(|sentence| sentence.mark != NONE) {
            println!(
                "{} is not there, so nobody knows which marks rules have made: those that are there stay, but where a rule names their sentence",
                records[i].display()
            );
        }
        let (path, was) = reader.seen(i)?;
        let words: BTreeMap<&str, &str> =
            sentences.iter().map(|sentence| (sentence.name, sentence.words)).collect();
        let still = seen::still(&was, &|name| words.get(name).map(ToString::to_string));
        let still = still.with_context(|| format!("in {path}"))?;
        let made = Made::of(&rules[i], &sentences, &before(&records[i])?, &still);
        looked_at.push((path, was, seen::show(&made.looked_at(&sentences))?));
        all.push((text.as_str(), made));
    }
    let all = All(all);
    let lines: BTreeMap<usize, String> =
        rules.iter().flat_map(|rules| rules.lines.iter().map(|(at, line)| (*at, line.clone()))).collect();
    let shown = all.show(&lines, &idle(&rules, &all), next)?;
    let mut given = Vec::new();
    for (i, (text, made)) in all.0.iter().enumerate().filter(|(_, (_, made))| !made.changes.is_empty()) {
        let path = repo.path(format!("target/marks/{text}.txt"));
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        std::fs::write(&path, made.given(&|words, beginning| reader.under(i, words, beginning)))?;
        given.push((i, path));
    }
    if !given.is_empty() {
        reader.take(&given)?.iter().for_each(|line| println!("{line}"));
    }
    for (path, was, now) in &looked_at {
        reader.keep_seen(path, was, now.as_deref())?.iter().for_each(|line| println!("{line}"));
    }
    for ((_, made), record) in all.0.iter().zip(&records) {
        std::fs::write(record, made.record()).with_context(|| format!("writing {}", record.display()))?;
    }
    print!("{shown}");
    Ok(Verdict::Pass)
}

/// The names in rules that are about no sentence of any text that they are for.
fn idle(rules: &[Rules], all: &All<'_>) -> Vec<String> {
    let mut left: BTreeMap<&String, usize> = BTreeMap::new();
    for (_, made) in &all.0 {
        made.idle.iter().for_each(|name| *left.entry(name).or_default() += 1);
    }
    let is_of = |rules: &Rules, name: &String| {
        rules.names.contains_key(name) || rules.ranges.iter().any(|(_, range, _)| range == name)
    };
    let times = |name: &String| rules.iter().filter(|rules| is_of(rules, name)).count();
    left.into_iter().filter(|(name, idle)| *idle == times(name)).map(|(name, _)| name.clone()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIST: &str = "\
1.1/1\tprose\tsomebody to look at it\t-\tA box is a thing.
1.1/2\trequirement\ta sentence that says what must be\t-\tA lid MUST be blue.
1.10/1\tprose\tsomebody to look at it\t-\tThe following example has a box.
1.10/2\tprose\tsomebody to look at it\t-\tThe following example has a lid, too.
2/1\tprose\tsomebody to look at it\t-\tFor authors:
2/2\tprose\tsomebody to look at it\t-\tUse a box.
2/3\trequirement\ta sentence that says what must be\t-\tA lid MUST be used.
2/4\tprose\t\t-\tA lid is a thing.
2/5\tprose\ta second reader\tNet.lid\tA lid is on a box.
2/6\tprose\t(it explains, and asks for nothing)\treader\tIt is so.
steps\talgorithm\ta table\t-\tTo open a box
";

    fn sentences(list: &str) -> Vec<Sentence<'_>> {
        list.lines().map(|line| Sentence::read(line).unwrap()).collect()
    }

    /// What rules make of a list, with what they had made before: the changes, what is open, and what was looked at.
    fn made(rules: &str, list: &str, before: &[(&str, &str)]) -> (Vec<String>, Vec<String>, usize) {
        let rules = Rules::read(rules, "rfc1").unwrap();
        let before = before.iter().map(|(name, mark)| (name.to_string(), mark.to_string())).collect();
        let sentences = sentences(list);
        let made = Made::of(&rules, &sentences, &before, &BTreeSet::new());
        let changes = made.changes.iter().map(|(sentence, mark)| format!("{} {mark}", sentence.name));
        (changes.collect(), made.open.iter().map(|own| own.name.to_string()).collect(), made.seen.len())
    }

    /// spec 006 FR15: a sentence that somebody has looked at is shown to nobody again, whatever rules they come with, until it has a mark or its Lean; and what a rule said that is gone counts
    /// for nothing.
    #[test]
    fn a_sentence_is_looked_at_once() {
        let of =
            |rules: &str, before: &[(&str, &str)], seen: &[&str]| -> (Vec<String>, String, Vec<String>) {
                let rules = Rules::read(rules, "rfc1").unwrap();
                let before = before.iter().map(|(name, mark)| (name.to_string(), mark.to_string())).collect();
                let sentences = sentences(LIST);
                let made =
                    Made::of(&rules, &sentences, &before, &seen.iter().map(ToString::to_string).collect());
                let open = made.open.iter().map(|own| own.name.to_string()).collect();
                let looked_at = made.looked_at(&sentences).iter().map(|(name, _)| name.to_string()).collect();
                (open, made.record(), looked_at)
            };
        let all = ["1.1/1", "1.1/2", "1.10/1", "1.10/2", "2/1", "2/2", "2/3"];
        let without = |gone: &[&str]| -> Vec<String> {
            all.iter().filter(|name| !gone.contains(name)).map(ToString::to_string).collect()
        };
        // The rules of one who looks at them, also at one that asks for something in so many words.
        let (open, record, looked_at) = of("1.1/1..2 ?\n1.10* R\n", &[], &[]);
        assert_eq!(
            (open, looked_at),
            (vec!["2/1".into(), "2/2".into(), "2/3".into()], vec!["1.1/1".into(), "1.1/2".into()])
        );
        assert_eq!(record, "1.1/1 ?\n1.1/2 ?\n1.10/1 reader\n1.10/2 reader\n");
        // Somebody else, whose rules know nothing of it.
        let (open, record, looked_at) = of("2/1 ?\n", &[], &["1.1/1", "1.1/2"]);
        assert_eq!((open, record.as_str()), (without(&["1.1/1", "1.1/2", "2/1"]), "2/1 ?\n"));
        assert_eq!(looked_at, ["1.1/1", "1.1/2", "2/1"]);
        // A mark takes its place, what is accounted for needs none, and a rule that is gone has said nothing.
        assert_eq!(of("1.1/1 R\n", &[], &["1.1/1", "1.1/2", "2/4", "2/5"]).2, ["1.1/2"]);
        let (open, _, looked_at) = of("# none\n", &[("1.1/1", "?")], &["1.1/1", "1.1/2"]);
        assert_eq!((open, looked_at), (without(&["1.1/2"]), vec!["1.1/2".to_string()]));
    }

    /// spec 006 FR15: each form of a rule is about the sentences that it says, the stronger one holds, and what nobody has looked at is what is left.
    #[test]
    fn rules_say_what_a_sentence_is() {
        let all = ["1.1/1", "1.1/2", "1.10/1", "1.10/2", "2/1", "2/2", "2/3"];
        assert_eq!(made("# nothing\n", LIST, &[]), (vec![], all.map(str::to_string).to_vec(), 0));
        let of = |rules: &str| made(rules, LIST, &[]).0;
        assert_eq!(of("1.1/1 R\n"), ["1.1/1 reader"]);
        assert_eq!(of("1.10/1..2 R\n1.10/2 H\n"), ["1.10/1 reader", "1.10/2 head"]);
        assert_eq!(
            of("2/1,3 H\n1.10/1,2..2 R\n"),
            ["1.10/1 reader", "1.10/2 reader", "2/1 head", "2/3 head"]
        );
        // A list without a range, in a section whose number has a point.
        assert_eq!(of("1.10/1,2 R\n"), ["1.10/1 reader", "1.10/2 reader"]);
        // The section of an amendment has a comma in its name.
        let names = |name: &str| range(name).unwrap_or_default();
        assert!(
            !is_range("Amendment_1,_6.4.5/2") && is_range("Amendment_1,_6.4.5/2,4") && is_range("5.3/4..9")
        );
        assert_eq!(names("Amendment_1,_6.4.5/2..3"), ["Amendment_1,_6.4.5/2", "Amendment_1,_6.4.5/3"]);
        assert_eq!(names("Amendment_2,_O.1/1,4"), ["Amendment_2,_O.1/1", "Amendment_2,_O.1/4"]);
        // The beginning of a number is no number.
        assert_eq!(of("1.1* R\n"), ["1.1/1 reader", "1.1/2 reader"]);
        // Words are those of prose, unless the rule says that it is for the others.
        assert_eq!(of("= The following example* => R\n"), ["1.10/1 reader", "1.10/2 reader"]);
        assert_eq!(of("= A lid MUST* => R\n"), [""; 0]);
        assert_eq!(of("! A lid MUST* used. => out so\n"), ["2/3 out so"]);
        // What stands under a heading, but not what asks for something there.
        assert_eq!(of("D := out a server does it\n[For authors:] D\n"), ["2/2 out a server does it"]);
        assert_eq!(
            of("[For authors:] A\n"),
            ["2/2 out it asks something of authors, and nothing of who reads what they make"]
        );
        assert_eq!(of("[For authors:] H\n[Use a box.] .\n1.10/1 R\n"), ["1.10/1 reader"]);
        // A name, words, a heading, a beginning; and the last of a kind.
        let strong = "2* H\n[For authors:] text x\n= Use* => R\n= Use a* => choice\n2/2 issue y\n";
        for (gone, mark) in [
            ("none", "issue y"),
            ("2/2 ", "choice"),
            ("= Use a", "reader"),
            ("= Use", "text x"),
            ("[", "head"),
        ] {
            let rules: String = strong
                .lines()
                .filter(|line| *line != gone)
                .fold(String::new(), |out, line| out + line + "\n");
            let kept: Vec<&str> = rules.lines().collect();
            let end = kept.iter().position(|line| line.starts_with(gone)).unwrap_or(kept.len());
            let first = if gone == "none" { kept.len() } else { end };
            let of = of(&(kept[..first].join("\n") + "\n"));
            assert!(of.contains(&format!("2/2 {mark}")), "{gone}: {of:?}");
        }
        let (changes, open, seen) = made("1.1/1 ?\n1.10* R\n2* R\n", LIST, &[]);
        assert_eq!((changes.len(), open, seen), (5, vec!["1.1/2".to_string()], 1));
        for (wrong, why) in [
            ("5.3/2\n", "no mark"),
            ("5.3/2 D\n", "`D := <mark>`"),
            ("5.3/2 .\n", "`.` is no mark"),
            ("5.3/9..2 R\n", "is no range"),
            ("5.3/1,a R\n", "is no range"),
            ("= The words\n", "no mark"),
        ] {
            let error = format!("{:#}", Rules::read(&format!("# rules\n{wrong}"), "rfc1").unwrap_err());
            assert!(error.starts_with("line 2: ") && error.contains(why), "{wrong}: {error}");
        }
    }

    /// spec 006 FR15: a mark can have several short names, each for its own, and names of Lean that begin with one. What says why something is left out are words.
    #[test]
    fn short_names_are_parts_of_a_mark() {
        let rules = "\
P. := Pdf.Fax.
r := P.run, P.line
I := issue some-page
1.1/1 r; I
1.1/2 P.lines, r, P.run
1.10/1 out it is short, r; I
1.10/2 P.x
2/1 Q.run
";
        assert_eq!(
            made(rules, LIST, &[]).0,
            [
                "1.1/1 Pdf.Fax.run, Pdf.Fax.line; issue some-page",
                "1.1/2 Pdf.Fax.lines, Pdf.Fax.run, Pdf.Fax.line",
                "1.10/1 out it is short, r; issue some-page",
                "1.10/2 Pdf.Fax.x",
                "2/1 Q.run",
            ]
        );
    }

    /// spec 006 FR15: a numbered step in an RFC or in a text of the ITU has a mark like every other sentence, and is shown while it has none. The steps of a web standard and helpers have
    /// entries of their own.
    #[test]
    fn numbered_steps_have_marks() {
        let list = "3/1\tprose\tsomebody to look at it\t-\tTo open a box:\n3/2\talgorithm\tsteps\t-\t1) Take the lid off.\n3/3\talgorithm\tsteps\t-\t2) Look.\n\
                    to-open\talgorithm\ta table\t-\tTo open a box\nto-open/steps-1\talgorithm\ta table\t-\tTake it\nlook\thelper\ta table\t-\tTo look\n";
        let (changes, open, _) = made("3/1 H\n3/2 Net.open\n", list, &[]);
        assert_eq!(
            (changes, open),
            (vec!["3/1 head".to_string(), "3/2 Net.open".to_string()], vec!["3/3".to_string()])
        );
    }

    /// spec 006 FR15: marks follow from the rules, so one goes away that no rule makes any more. A mark of another hand stays, as long as no rule names its sentence, and
    /// what a comment accounts for needs none.
    #[test]
    fn marks_follow_from_their_rules() {
        let marked = LIST
            .replace("1.10/1\tprose\tsomebody to look at it\t-", "1.10/1\tprose\ta second reader\treader");
        let ours = [("1.10/1", "reader")];
        let of = |rules: &str, before: &[(&str, &str)]| made(rules, &marked, before);
        assert_eq!(of("1.10/1 R\n", &ours).0, [""; 0]);
        assert_eq!(of("1.10/1 H\n", &ours).0, ["1.10/1 head"]);
        let (changes, open, _) = of("# none\n", &ours);
        assert_eq!(changes, ["1.10/1 -"]);
        assert!(open.contains(&"1.10/1".to_string()));
        assert_eq!(of("1.10/1 ?\n", &ours).0, ["1.10/1 -"]);
        // Somebody else has marked it, or has changed the mark since.
        assert_eq!(of("# none\n", &[]).0, [""; 0]);
        assert_eq!(of("= The following* => H\n", &[("1.10/1", "head")]).0, ["1.10/2 head"]);
        assert_eq!(of("1.10/1 H\n", &[]).0, ["1.10/1 head"]);
        assert_eq!(made("2/4..5 R\n= A lid is* => R\n2/6 H\n", LIST, &[]).0, ["2/5 reader", "2/6 head"]);
        assert_eq!(made("= A lid is* => R\n", LIST, &[]).0, [""; 0]);
    }

    /// spec 006 FR15: who writes the rules sees what the patterns have caught, which names are about nothing, and the next sentences.
    #[test]
    fn what_rules_catch_is_shown() {
        let rules = Rules::read("= The following* => R\n9/1 R\n2/4..5 R\n9/2..3 R\n", "rfc1").unwrap();
        let sentences = sentences(LIST);
        let of = || Made::of(&rules, &sentences, &BTreeMap::new(), &BTreeSet::new());
        let (made, all) = (of(), All(vec![("rfc1", of())]));
        let show = |from| all.show(&rules.lines, &made.idle, Next { most: 2, from, kinds: &[] });
        let shown = show(Some("1.1/1")).unwrap();
        for line in [
            "rfc1: 3 marks by these rules, 3 of them new or other ones; 0 go away; 0 were looked at and stay open; no rule is about 5",
            "  line 1, `= The following* => R`: 2 new",
            "    1.10/1 The following example has a box.",
            "  no such sentence, or one that something accounts for: 9/1, 9/2..3",
            "1.1/2\t! A lid MUST be blue.",
            "2/1\tFor authors:",
        ] {
            assert!(shown.lines().any(|own| own == line), "{line}\n{shown}");
        }
        assert!(!shown.contains("Use a box"), "{shown}");
        assert!(show(Some("1.10/1")).is_err());
        assert_eq!(made.given(&|_, _| None), "1.10/1 reader\n1.10/2 reader\n2/5 reader\n");
        let given = made.given(&|_, beginning| Some(beginning.to_string()));
        assert!(given.starts_with("1.10/1 reader\n  The following example has a box.\n"));
        assert_eq!(made.record(), "1.10/1 reader\n1.10/2 reader\n2/5 reader\n");
        // Also what stands under a heading or has the beginning of a name, with the last one that it has taken: where the heading ends nobody has said.
        let list: String =
            (1..=6).map(|i| format!("3/{i}\tprose\tsomebody to look at it\t-\tSentence {i}.\n")).collect();
        let sentences: Vec<_> = list.lines().map(|line| Sentence::read(line).unwrap()).collect();
        for (text, number) in [("[Sentence 1.] A", 5), ("3* R", 6)] {
            let rules = Rules::read(text, "rfc1").unwrap();
            let all = All(vec![("rfc1", Made::of(&rules, &sentences, &BTreeMap::new(), &BTreeSet::new()))]);
            let shown = all.show(&rules.lines, &[], Next { most: 0, from: None, kinds: &[] }).unwrap();
            assert!(shown.contains(&format!("  line 1, `{text}`: {number} new\n")), "{shown}");
            assert!(shown.ends_with("    3/6 Sentence 6.\n") && !shown.contains("    3/5 "), "{shown}");
        }
    }

    /// spec 006 FR15: one file can have the rules of several texts, some for all and some behind `@` for one. What many texts say is shown once.
    #[test]
    fn one_file_is_for_several_texts() {
        let written = "\
= A lid is* => R
1.1/1 R
@ rfc1
2/1 H
D := out a server does it
@ rfc2 rfc3
2/1 A
9/9 R
@
2/2 ?
";
        let names = ["rfc1", "rfc2"];
        let rules: Vec<Rules> = names.iter().map(|text| Rules::read(written, text).unwrap()).collect();
        assert_eq!((rules[0].names["2/1"].1.as_str(), rules[0].names.contains_key("9/9")), ("head", false));
        assert!(rules[1].names["2/1"].1.starts_with("out it asks something of authors"));
        // A short name is for the texts that its line is for.
        assert!(Rules::read("@ rfc1\nD := reader\n@ rfc2\n1/1 D\n", "rfc2").is_err());
        let sentences = sentences(LIST);
        let made = |rules| Made::of(rules, &sentences, &BTreeMap::new(), &BTreeSet::new());
        let all = All(names.iter().zip(&rules).map(|(text, rules)| (*text, made(rules))).collect());
        let idle = idle(&rules, &all);
        assert_eq!(idle, ["9/9"]);
        let next = Next { most: 2, from: Some("rfc2 1.1/2"), kinds: &["prose"] };
        let shown = all.show(&rules[1].lines, &idle, next).unwrap();
        for line in [
            "2 texts: 4 marks by these rules, 4 of them new or other ones; 0 go away; 2 were looked at and stay open; no rule is about 8",
            "rfc1 1.10/",
            "1 (2 times)\tThe following example has a box.",
        ] {
            assert!(shown.lines().any(|own| own == line), "{line}\n{shown}");
        }
    }
}
