//! Corrections of a standard: steps that can not be run as they are written (spec 010 FR7).
//!
//! The transcription always says what the standard says, so the round trip stays byte for byte. Where
//! the text contradicts itself, the generated Lean needs an answer all the same. `corrections.txt`
//! lists every step that is generated differently, with the step as it is written and the page of
//! `docs/spec-issues/` that explains it:
//!
//! ```text
//! correction async-block-start-awaits
//!   in sec-asyncblockstart AsyncBlockStart
//!   step 7
//!     assert result is a normal(~unused~)
//!   becomes
//!     assert result is ~empty~ or result is a normal(~unused~)
//! ```
//!
//! `…` after a line that has steps under it says that those stay as they are: `for each x in xs …`. Other steps can stand in front of it and behind it.
//!
//! Several steps can take the place of one. They all have its number, so that a run that stops still
//! says the standard's.
//!
//! What only some engines do depends on the profile: `#has(~name~)` asks whether the profile has the
//! correction with that name, which is the one that asks (spec 012 FR8). A transcription has no such
//! question.
//!
//! A profile can have a property that the standard does not have, and lack one that it has:
//! ```text
//! correction internal-error
//!   in sec-constructor-properties-of-the-global-object-rangeerror
//!   adds
//!     property InternalError
//!       where see(~sec-native-error-types-used-in-this-standard-rangeerror~)
//!       where #has(~internal-error~)
//!
//! correction no-sum-precise
//!   in sec-math.sumprecise Math.sumPrecise
//!   leaves out
//! ```
//!
//! A correction can also add items to a clause, with `adds` and the items under it, where the text
//! has no rule for something that it says there is one for. And it can have another production in the
//! place of one, with `production` in the place of the step, or only another alternative:
//! ```text
//! correction one-of-two
//!   in sec-a
//!   production A, alternative 2 #af63dd4c8601b1a5
//!   becomes
//!     [+In] B
//! ```
//! Several alternatives can take the place of one: it and those that a text adds behind it.
//!
//! Where a later text says in a sentence that an operation takes another parameter, its header is corrected, with `header` in the place of the step:
//! ```text
//! correction arguments-of-a-call
//!   in sec-a F
//!   header
//!     operation F(x: String): String
//!   becomes
//!     operation F(x: String, y: Number): String
//! ```
//!
//! And a member that a table lists can have another type, with `member` in the place of the step:
//! ```text
//! correction sizes-of-hats
//!   in sec-hats Hat Record
//!   member
//!     [[Size]]: ~small~
//!   becomes
//!     [[Size]]: ~small~ | ~huge~
//! ```
//!
//! The number at the end is made of what stands there, so that nothing of a text has to be here whose words must not be (`places.rs`). A
//! step can have one as well, `step 7 #cbf29ce484222325`, with `becomes` right after it. Where only a part of its line is another one, that
//! part is enough:
//! ```text
//! correction names-of-hats
//!   in sec-a F
//!   step 2 #cbf29ce484222325
//!   has
//!     "%Hat.prototype%"
//!   in the place of
//!     "%HatPrototype%"
//! ```

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::{self, Alternatives, Production};

use crate::code::{self, Code, Definitions, Module};
#[cfg(test)]
use crate::edition::Edition;
use crate::edition::Transcribed;
use crate::file::{self, Header, Item, Kind};
use crate::later;
use crate::parse;
use crate::places;
use crate::print;
use crate::term::{Line, SEVERAL, Term};

/// Something that is generated differently from how the standard writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Correction {
    /// The name of its page, `docs/spec-issues/<name>.md`.
    pub name: String,
    pub clause: String,
    change: Change,
    /// What the file says of it.
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Change {
    Step(Box<Step>),
    /// Another production in the place of one.
    Production(Box<(Production, Production)>),
    Alternative(Box<Alternative>),
    /// Items that the clause does not have.
    Adds(Vec<Item>),
    /// A property that the profiles with the correction do not have, by its path.
    LeavesOut(String),
    /// Another header in the place of one, which says no facts: those stay.
    Header(Box<(Header, Header)>),
    /// Another member in the place of one that a table lists of something, `ImportEntry Record`.
    Member(Box<(String, Term, Term)>),
}

/// Another alternative in the place of one of a production.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Alternative {
    production: String,
    /// From 1.
    at: usize,
    /// The number of the one that is there.
    number: String,
    /// One, or several with the others behind them.
    becomes: Vec<grammar::Alternative>,
}

/// What an item says that a correction leaves out: the profiles with it do not have the property. No file can say it: its name has a
/// space.
pub const LEFT_OUT: &str = "left out";

/// Another step in the place of one.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Step {
    /// The name of the algorithm, or the first production of the rule.
    item: String,
    /// The place of the step: `[3, 1]` is step 3.a.
    path: Vec<usize>,
    written: Written,
    /// What takes its place, a step or several.
    becomes: Vec<Line>,
    /// Whether the steps under the line stay, and which of those in its place has them, from 0.
    keeps: Option<usize>,
    /// A part of the line, and what is in its place, where all else stays: then `becomes` has nothing.
    part: Option<(Term, Term)>,
}

/// The step that is there.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Written {
    Line(Line),
    /// A number that is made of it, as the notation prints it.
    Number(String),
}

/// Read the corrections of an edition.
pub fn parse(text: &str) -> Result<Vec<Correction>> {
    let mut out = Vec::new();
    let lines: Vec<&str> = text.lines().filter(|line| !line.starts_with('#')).collect();
    let starts = (0..lines.len()).filter(|&i| lines[i].starts_with("correction "));
    let starts: Vec<usize> = starts.chain([lines.len()]).collect();
    ensure!(
        lines[..starts[0]].iter().all(|line| line.trim().is_empty()),
        "something before the first correction"
    );
    for block in starts.windows(2).map(|w| &lines[w[0]..w[1]]) {
        let read = one(block).and_then(Correction::asks_for_itself);
        let text = block.join("\n").trim_end().to_string();
        let read = read.map(|correction| Correction { text, ..correction });
        out.push(read.with_context(|| format!("in `{}`", block[0]))?);
    }
    Ok(out)
}

fn one(lines: &[&str]) -> Result<Correction> {
    let name = lines[0]["correction ".len()..].to_string();
    let field = |i: usize, start: &str| {
        let line = lines.get(i).and_then(|line| line.strip_prefix(start));
        line.with_context(|| format!("line {} does not start with `{start}`", i + 1))
    };
    let place = field(1, "  in ")?;
    if field(2, "  adds").is_ok() {
        let lines: Vec<&str> = lines[3..].iter().map(|line| line.get(2..).unwrap_or("")).collect();
        let text = format!("clause {place}\n{}\n", lines.join("\n"));
        let clauses = file::parse(&text)?;
        let items = clauses.into_iter().next().context("no items")?.items;
        ensure!(!items.is_empty(), "nothing is added");
        for item in &items {
            // Every realm has the object, which nobody can reach where no property has it.
            let Item::Object(id, facts) = item else { continue };
            ensure!(
                !facts.iter().any(|fact| fact.is("pred")),
                "%{id}% is in every realm: a property can ask `#has`"
            );
        }
        return Ok(Correction {
            name,
            clause: place.to_string(),
            change: Change::Adds(items),
            text: String::new(),
        });
    }
    if let Ok(what) = field(2, "  production ") {
        let read = || {
            let (production, rest) = what.split_once(", alternative ")?;
            let (at, number) = rest.split_once(" #")?;
            Some((production.to_string(), at.parse().ok()?, number.to_string()))
        };
        let (production, at, number) = read().context("`production A, alternative 2 #<number>` expected")?;
        let lines: Vec<&str> =
            lines[3..].iter().map(|line| line.trim()).filter(|line| !line.is_empty()).collect();
        let ["becomes", first, others @ ..] = lines.as_slice() else {
            bail!("`becomes` and at least one alternative expected")
        };
        let becomes = [first]
            .into_iter()
            .chain(others)
            .map(|line| grammar::alternative(line))
            .collect::<Result<_>>()?;
        let change = Change::Alternative(Box::new(Alternative { production, at, number, becomes }));
        return Ok(Correction { name, clause: place.to_string(), change, text: String::new() });
    }
    if field(2, "  production").is_ok() {
        let becomes = lines.iter().position(|line| *line == "  becomes").context("no `becomes`")?;
        let one = |lines: &[&str]| -> Result<Production> {
            let lines: Vec<&str> = lines.iter().map(|line| line.get(4..).unwrap_or("")).collect();
            let mut found = grammar::productions(&lines)?;
            ensure!(found.len() == 1, "one production is corrected, and here are {}", found.len());
            Ok(found.remove(0))
        };
        let change = Change::Production(Box::new((one(&lines[3..becomes])?, one(&lines[becomes + 1..])?)));
        return Ok(Correction { name, clause: place.to_string(), change, text: String::new() });
    }
    let (clause, item) = place.split_once(' ').context("a clause without an item")?;
    if lines.get(2) == Some(&"  leaves out") {
        ensure!(lines[3..].iter().all(|line| line.trim().is_empty()), "nothing goes under `leaves out`");
        let change = Change::LeavesOut(item.to_string());
        return Ok(Correction { name, clause: clause.to_string(), change, text: String::new() });
    }
    if lines.get(2) == Some(&"  header") {
        let lines: Vec<&str> = lines[3..].iter().copied().filter(|line| !line.trim().is_empty()).collect();
        let [written, "  becomes", becomes] = lines.as_slice() else {
            bail!("a header, `becomes` and another one expected")
        };
        let (written, becomes) = (file::header(written.trim())?, file::header(becomes.trim())?);
        ensure!(written.name == item, "it is the header of {}", written.name);
        ensure!(
            (&becomes.name, becomes.kind) == (&written.name, written.kind),
            "it is one of something else"
        );
        let change = Change::Header(Box::new((written, becomes)));
        return Ok(Correction { name, clause: clause.to_string(), change, text: String::new() });
    }
    if lines.get(2) == Some(&"  member") {
        let lines: Vec<&str> = lines[3..].iter().copied().filter(|line| !line.trim().is_empty()).collect();
        let [written, "  becomes", becomes] = lines.as_slice() else {
            bail!("a member, `becomes` and another one expected")
        };
        let one = |line: &str| -> Result<Term> {
            let (member, row) = parse::member(line.trim())?;
            ensure!(row.parts().len() == 1, "a member has a name and a type, and no cells");
            Ok(member)
        };
        let change = Change::Member(Box::new((item.to_string(), one(written)?, one(becomes)?)));
        return Ok(Correction { name, clause: clause.to_string(), change, text: String::new() });
    }
    let place = field(2, "  step ")?;
    let (path, number) = place.split_once(" #").map_or((place, None), |(path, number)| (path, Some(number)));
    let path = path.split('.').map(str::parse).collect::<Result<_, _>>()?;
    if lines.get(3) == Some(&"  has") {
        let written = Written::Number(number.context("the step has no number")?.to_string());
        let lines: Vec<&str> = lines[4..].iter().copied().filter(|line| !line.trim().is_empty()).collect();
        let [becomes, "  in the place of", was] = lines.as_slice() else {
            bail!("a part of the step, `in the place of` and another one expected")
        };
        let part = Some((parse::expr(was.trim())?, parse::expr(becomes.trim())?));
        let step = Step { item: item.to_string(), path, written, becomes: Vec::new(), keeps: None, part };
        let change = Change::Step(Box::new(step));
        return Ok(Correction { name, clause: clause.to_string(), change, text: String::new() });
    }
    let becomes = lines.iter().position(|line| *line == "  becomes").context("no `becomes`")?;
    let steps = |lines: &[&str]| -> Result<(Vec<Line>, Option<usize>)> {
        let lines: Vec<&str> = lines.iter().copied().filter(|line| !line.trim().is_empty()).collect();
        let Some(at) = lines.iter().position(|line| line.ends_with(" …")) else {
            let steps = file::steps(&lines, 1, 4)?;
            ensure!(!steps.is_empty(), "no step");
            return Ok((steps, None));
        };
        let (step, opens) = parse::line(lines[at].trim().trim_end_matches(" …"))?;
        ensure!(opens, "`…` after a step that has none under it");
        ensure!(
            lines[at].starts_with("    ") && !lines[at].starts_with("     "),
            "`…` in a step under another one"
        );
        let some = |lines: &[&str]| if lines.is_empty() { Ok(vec![]) } else { file::steps(lines, 1, 4) };
        let before = some(&lines[..at])?;
        let kept = before.len();
        Ok(([before, vec![Line::of(step)], some(&lines[at + 1..])?].concat(), Some(kept)))
    };
    let below = &lines[3..becomes];
    let (becomes, keeps) = steps(&lines[becomes + 1..])?;
    let written = match number {
        Some(number) => {
            ensure!(below.is_empty(), "a step with a number is not written down");
            Written::Number(number.to_string())
        }
        None => {
            let (mut written, kept) = steps(below)?;
            ensure!(written.len() == 1, "one step is corrected, and here are {}", written.len());
            ensure!(keeps.is_some() == kept.is_some(), "`…` in one of the two steps only");
            Written::Line(written.remove(0))
        }
    };
    let change =
        Change::Step(Box::new(Step { item: item.to_string(), path, written, becomes, keeps, part: None }));
    Ok(Correction { name, clause: clause.to_string(), change, text: String::new() })
}

/// A term with something else wherever `was` is in it, and how often that is.
fn with_part(term: &Term, was: &Term, becomes: &Term, found: &mut usize) -> Term {
    if term == was {
        *found += 1;
        return becomes.clone();
    }
    let mut inside = |parts: &[Term]| parts.iter().map(|part| with_part(part, was, becomes, found)).collect();
    match term {
        Term::Node(head, parts) => Term::Node(head, inside(parts)),
        Term::List(parts) => Term::List(inside(parts)),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    }
}

/// Visit every question for a correction of the profile in some steps, `#has(~name~)`, with what it asks for.
fn questions(steps: &[Line], visit: &mut impl FnMut(&Term) -> Result<()>) -> Result<()> {
    steps.iter().try_for_each(|line| {
        questions_of(&line.step, visit)?;
        questions(&line.body, visit)
    })
}

fn questions_of(term: &Term, visit: &mut impl FnMut(&Term) -> Result<()>) -> Result<()> {
    match term {
        Term::Node("pred", parts) if parts[0].text() == "has" => visit(&parts[1]),
        _ => term.parts().iter().try_for_each(|part| questions_of(part, visit)),
    }
}

/// The same in an item of a clause: in its steps, and in whatever else it says.
fn questions_in(item: &Item, visit: &mut impl FnMut(&Term) -> Result<()>) -> Result<()> {
    let (terms, steps): (&[Term], &[Line]) = match item {
        Item::Grammar(_) => (&[], &[]),
        Item::Algorithm(header, steps) => (&header.facts, steps),
        Item::Rule(_, steps) => (&[], steps),
        Item::Property(_, facts, steps) => (facts, steps),
        Item::Table(table) => (&table.rows, &[]),
        Item::Members(members) => (&members.all, &[]),
        Item::Abstract(..) | Item::Closure(_) => (&[], &[]),
        Item::Extension(facts, _)
        | Item::Rules(_, facts)
        | Item::Errors(_, facts)
        | Item::Defaults(facts)
        | Item::Constants(facts)
        | Item::Object(_, facts) => (facts, &[]),
    };
    terms.iter().try_for_each(|term| questions_of(term, visit))?;
    questions(steps, visit)
}

impl Change {
    /// The questions in what a correction puts there.
    fn questions(&self, visit: &mut impl FnMut(&Term) -> Result<()>) -> Result<()> {
        match self {
            Change::Step(step) => {
                step.part.iter().try_for_each(|(_, becomes)| questions_of(becomes, visit))?;
                questions(&step.becomes, visit)
            }
            Change::Production(_) | Change::Alternative(_) => Ok(()),
            Change::Adds(items) => items.iter().try_for_each(|item| questions_in(item, visit)),
            Change::LeavesOut(_) | Change::Header(_) | Change::Member(_) => Ok(()),
        }
    }
}

impl Correction {
    /// Whether it puts other steps in the place of some, or another header in the place of theirs.
    pub fn is_of_steps(&self) -> bool {
        matches!(self.change, Change::Step(_) | Change::Header(_))
    }

    /// Whether it only adds rows to tables.
    pub fn adds_rows(&self) -> bool {
        matches!(&self.change, Change::Adds(items) if items.iter().all(|item| matches!(item, Item::Table(_))))
    }

    /// Whether it is about a clause.
    pub fn is_about(&self, clause: &str) -> bool {
        self.clause == clause
    }

    /// Whether it changes steps of this algorithm.
    pub fn is_of_the_steps_of(&self, algorithm: &str) -> bool {
        match &self.change {
            Change::Step(step) => step.item == algorithm,
            Change::Header(headers) => headers.0.name == algorithm,
            _ => false,
        }
    }

    /// A correction asks for itself only: a wrong name would switch it off without a word.
    fn asks_for_itself(self) -> Result<Correction> {
        let own = Term::List(vec![Term::node("enum", vec![Term::word(&self.name)])]);
        self.change.questions(&mut |asked| {
            ensure!(*asked == own, "`#has` asks for another correction: {asked:?}");
            Ok(())
        })?;
        Ok(self)
    }
}

/// The corrections that only some profiles have, by name.
pub fn by_profile(corrections: &[Correction]) -> Result<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    for correction in corrections {
        if matches!(correction.change, Change::LeavesOut(_)) {
            out.insert(correction.name.clone());
        }
        correction.change.questions(&mut |_| {
            out.insert(correction.name.clone());
            Ok(())
        })?;
    }
    Ok(out)
}

/// The names of the corrections that only some profiles have, from the steps that ask for them and the properties that they leave out.
pub fn asked_for(parts: &[&Transcribed]) -> Result<BTreeSet<String>> {
    fn in_items(item: &Item, out: &mut BTreeSet<String>) -> Result<()> {
        let facts = match item {
            Item::Algorithm(header, _) => &header.facts[..],
            Item::Property(_, facts, _) => facts,
            _ => &[],
        };
        for fact in facts.iter().filter(|fact| fact.is("fact") && fact.parts()[0].text() == LEFT_OUT) {
            out.insert(name_of(&fact.parts()[1])?);
        }
        questions_in(item, &mut |asked| {
            out.insert(name_of(asked)?);
            Ok(())
        })
    }
    fn name_of(asked: &Term) -> Result<String> {
        match asked.parts() {
            [Term::Node("enum", name)] => Ok(name[0].text().to_string()),
            _ => bail!("not the name of a correction: {asked:?}"),
        }
    }
    let mut out = BTreeSet::new();
    let items = parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
    items.into_iter().try_for_each(|item| in_items(item, &mut out))?;
    Ok(out)
}

/// The generated module with their names: whoever says what a profile has reads them.
pub fn module(namespace: &str, names: &BTreeSet<String>) -> String {
    let mut definitions = Definitions::new();
    let names = Code::List(names.iter().map(|name| code::name(name)).collect());
    let doc = "The corrections that some profiles have and others do not, by their names in DIFFERENCES.md.";
    code::define("corrections", "List Name", doc, &names, &mut definitions);
    let doc = "What `#has` asks for in the steps.".to_string();
    code::module(
        &Module { imports: vec!["Ecma.Notation.NameMap".into()], doc, definitions, ..Module::default() },
        namespace,
    )
}

/// The transcription with the corrected steps in it.
pub fn apply(mut parts: Vec<Transcribed>, corrections: &[Correction]) -> Result<Vec<Transcribed>> {
    // Whether a profile has a correction is nothing that a standard says.
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        questions_in(item, &mut |asked| bail!("a transcription asks for a correction: {asked:?}"))?;
    }
    for correction in corrections {
        correction.apply(&mut parts).with_context(|| format!("the correction {}", correction.name))?;
    }
    Ok(parts)
}

/// The corrections of clauses that a later text has itself, and those of clauses that are in a text before it.
pub fn by_place(
    parts: &[Transcribed],
    corrections: &[Correction],
    older: &BTreeSet<String>,
) -> (Vec<Correction>, Vec<Correction>) {
    let clauses = || parts.iter().flat_map(|part| &part.clauses);
    let own =
        |one: &Correction| clauses().any(|clause| clause.id == one.clause && !older.contains(&clause.id));
    corrections.iter().cloned().partition(own)
}

impl Correction {
    /// The production that it is about, if it is about one.
    pub fn production(&self) -> Option<&str> {
        match &self.change {
            Change::Production(change) => Some(&change.0.name),
            Change::Alternative(change) => Some(&change.production),
            _ => None,
        }
    }

    pub fn apply(&self, parts: &mut [Transcribed]) -> Result<()> {
        // A text of the web has several entries with one id: the algorithm, and the operations of ours beside it. The algorithm that is corrected says which.
        let has_it = |clause: &crate::file::Clause| {
            let is_it = |item: &Item| matches!(item, Item::Algorithm(header, _) if self.is_of_the_steps_of(&header.name));
            clause.id == self.clause && clause.items.iter().any(is_it)
        };
        let is_there = parts.iter().flat_map(|part| &part.clauses).any(&has_it);
        let clauses = &mut parts.iter_mut().flat_map(|part| &mut part.clauses);
        let clause = clauses.find(|clause| if is_there { has_it(clause) } else { clause.id == self.clause });
        let clause = clause.with_context(|| format!("no clause {}", self.clause))?;
        let Step { item, path, written, becomes, keeps, part } = match &self.change {
            Change::Step(step) => step.as_ref(),
            Change::Production(change) => {
                let (written, becomes) = change.as_ref();
                let mut productions = clause.items.iter_mut().filter_map(|item| match item {
                    Item::Grammar(productions) | Item::Extension(_, productions) => Some(productions),
                    _ => None,
                });
                let known = productions.find_map(|all| all.iter_mut().find(|p| *p == written));
                *known.with_context(|| format!("no such production of {}", written.name))? = becomes.clone();
                return Ok(());
            }
            Change::Alternative(change) => {
                let Alternative { production, at, number, becomes } = change.as_ref();
                let productions = clause.items.iter_mut().filter_map(|item| match item {
                    Item::Grammar(productions) | Item::Extension(_, productions) => Some(productions),
                    _ => None,
                });
                let mut of = productions.flatten().filter(|p| p.name == *production);
                let of = of.next().with_context(|| format!("the clause has no production {production}"))?;
                let Alternatives::Lines(all) = &mut of.alternatives else {
                    bail!("{production} is a `one of`")
                };
                let place = at.checked_sub(1).filter(|place| *place < all.len());
                let place = place.with_context(|| format!("{production} has no alternative {at}"))?;
                let there = places::number_of(&grammar::show_alternative(&all[place]));
                ensure!(
                    there == *number,
                    "alternative {at} of {production} has the number {there}, and not {number}"
                );
                all.splice(place..=place, becomes.iter().cloned());
                return Ok(());
            }
            // Members and methods go to those of the same kind of thing.
            Change::Adds(items) => return items.iter().try_for_each(|item| later::add(clause, item)),
            Change::Member(change) => {
                let (of, written, becomes) = change.as_ref();
                let mut members = clause.items.iter_mut().filter_map(|item| match item {
                    Item::Members(members) if members.of == *of => Some(&mut members.all),
                    _ => None,
                });
                let members = members.next().with_context(|| format!("the clause lists nothing of {of}"))?;
                let member = members.iter_mut().find(|member| member.parts()[0] == written.parts()[0]);
                let member = member.with_context(|| format!("no such member of {of}"))?;
                ensure!(member == written, "the standard has another one: {}", print::member(member));
                *member = becomes.clone();
                return Ok(());
            }
            Change::Header(headers) => {
                let (written, becomes) = headers.as_ref();
                let header = clause.items.iter_mut().find_map(|item| match item {
                    Item::Algorithm(header, _) if header.name == written.name => Some(header),
                    _ => None,
                });
                let header = header.with_context(|| format!("no item `{}`", written.name))?;
                let there = Header { facts: vec![], ..header.clone() };
                ensure!(there == *written, "the standard has another header: {}", file::show_header(&there));
                *header = Header { facts: std::mem::take(&mut header.facts), ..becomes.clone() };
                return Ok(());
            }
            Change::LeavesOut(path) => {
                let facts = clause.items.iter_mut().find_map(|item| match item {
                    Item::Algorithm(header, _) if header.kind == Kind::Function && header.name == *path => {
                        Some(&mut header.facts)
                    }
                    Item::Property(name, facts, _) if name == path => Some(facts),
                    _ => None,
                });
                let facts = facts.with_context(|| format!("no property {path} in the clause"))?;
                let is_left_out = |fact: &Term| fact.parts()[0].text() == LEFT_OUT;
                ensure!(!facts.iter().any(is_left_out), "another correction leaves out {path} already");
                let name = Term::List(vec![Term::node("enum", vec![Term::word(&self.name)])]);
                facts.push(Term::node("fact", vec![Term::word(LEFT_OUT), name]));
                return Ok(());
            }
        };
        let mut found = clause.items.iter_mut().filter_map(|known| match known {
            Item::Algorithm(header, steps) if header.name == *item => Some(steps),
            Item::Rule(productions, steps)
                if productions.iter().flat_map(grammar::show_lines).next().as_ref() == Some(item) =>
            {
                Some(steps)
            }
            _ => None,
        });
        let mut steps = found.next().with_context(|| format!("no item `{item}`"))?;
        ensure!(found.next().is_none(), "several items `{item}`");
        let (last, above) = path.split_last().context("no step")?;
        for at in above {
            steps = &mut steps.get_mut(at - 1).with_context(|| format!("no step {path:?}"))?.body;
        }
        let step = steps.get_mut(last - 1).with_context(|| format!("no step {path:?}"))?;
        match written {
            Written::Line(written) => {
                let same = step.step == written.step && (keeps.is_some() || step.body == written.body);
                ensure!(same, "the standard has something else at step {path:?}: {:?}", step.step);
            }
            Written::Number(number) => {
                let shown = {
                    let one = if keeps.is_some() { Line::of(step.step.clone()) } else { step.clone() };
                    let mut out = String::new();
                    print::lines(&[one], 4, &mut out);
                    out
                };
                let there = places::number_of(&shown);
                let place = path.iter().map(usize::to_string).collect::<Vec<_>>().join(".");
                ensure!(there == *number, "step {place} has the number {there}, and not {number}:\n{shown}");
            }
        }
        if let Some((was, becomes)) = part {
            let mut found = 0;
            step.step = with_part(&step.step, was, becomes, &mut found);
            ensure!(found == 1, "that part is in the step {found} times");
            return Ok(());
        }
        // The steps under the line go with the one that keeps them.
        let mut becomes = becomes.clone();
        if let Some(at) = keeps {
            becomes[*at].body = std::mem::take(&mut step.body);
        }
        match becomes.as_slice() {
            [one] => (step.step, step.body) = (one.step.clone(), one.body.clone()),
            several => (step.step, step.body) = (Term::node(SEVERAL, vec![]), several.to_vec()),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::alternatives::Alternatives;
    use crate::lean::Writer;
    use std::path::PathBuf;

    /// spec 010 FR7, spec 003 FR15: every correction in the repository is about the step it quotes, and has a page that
    /// explains it.
    #[test]
    fn corrections_have_a_page_and_fit() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut all = 0;
        let inside = |of: PathBuf| {
            std::fs::read_dir(of).expect("it is there").map(|one| one.expect("it reads").path())
        };
        // The editions of ECMA-262, and the texts that come after one, which can be another standard's.
        let is_later = |data: &PathBuf| data.join("about.txt").is_file();
        let standards = inside(root.join("spec-data")).filter(|standard| standard.is_dir());
        let texts: Vec<PathBuf> = standards
            .flat_map(|standard| {
                let is_language = standard.ends_with("ecma262");
                inside(standard).filter(move |data| is_language || is_later(data)).collect::<Vec<_>>()
            })
            .collect();
        assert!(texts.iter().any(|data| data.ends_with("ecma402/13")));
        for data in texts {
            let name = data.file_name().expect("an edition has a name").to_string_lossy().into_owned();
            let edition = Edition { data, ..Edition::new(&name, std::path::Path::new("")) };
            let corrections = edition.corrections().expect("the corrections read");
            for correction in &corrections {
                let page = root.join(format!("docs/spec-issues/{}.md", correction.name));
                assert!(page.is_file(), "no page {}", page.display());
            }
            all += corrections.len();
            // `gen` tries those of a text whose transcription is not here.
            if edition.is_committed() {
                apply(edition.read().expect("the transcription reads"), &corrections).expect("they fit");
            }
        }
        assert!(all > 0, "no correction was looked at");
    }

    /// A part of a standard with these clauses.
    fn part(text: &str) -> Transcribed {
        Transcribed {
            id: "sec-a".into(),
            top: "sec-a".into(),
            clauses: file::parse(text).expect("the clauses read"),
            layout: String::new(),
            words: crate::layout::Words::default(),
        }
    }

    /// The operation F with these steps, and with step 1 corrected: its steps then.
    fn corrected(steps: &str, written: &str, becomes: &str) -> Result<String> {
        let text = format!("correction x\n  in sec-a F\n  step 1\n{written}  becomes\n{becomes}");
        let corrections = parse(&text)?;
        let part = part(&format!("clause sec-a\n\n  operation F(x: String): String\n{steps}"));
        let parts = apply(vec![part], &corrections)?;
        let shown = file::show(&parts[0].clauses);
        Ok(shown.split_once(": String\n").context("the operation is there")?.1.to_string())
    }

    /// spec 010 FR7, spec 020 FR1: of several entries with one id, as a text of the web has them, the one with the algorithm is corrected, wherever it stands.
    #[test]
    fn the_entry_with_the_algorithm_is_corrected() {
        const BOTH: &str = "clause sec-a\n\n  operation G(x: String): String\n    return x\n\nclause sec-a\n\n  operation F(x: String): String\n    return x\n";
        let correct = |item: &str| {
            let text = format!(
                "correction x\n  in sec-a {item}\n  step 1\n    return x\n  becomes\n    return \"b\"\n"
            );
            parse(&text).and_then(|corrections| apply(vec![part(BOTH)], &corrections))
        };
        let shown = |item: &str| file::show(&correct(item).expect("it is corrected")[0].clauses);
        let with = |item: &str| {
            BOTH.replacen(
                &format!("{item}(x: String): String\n    return x"),
                &format!("{item}(x: String): String\n    return \"b\""),
                1,
            )
        };
        assert_eq!(shown("F").trim_end(), with("F").trim_end());
        assert_eq!(shown("G").trim_end(), with("G").trim_end());
        assert!(format!("{:#}", correct("H").expect_err("nothing is called H")).contains("no item `H`"));
    }

    /// spec 010 FR7: a correction of a step that the standard does not have is refused, also when only the steps
    /// under it are others.
    #[test]
    fn a_correction_of_another_step_is_refused() {
        let error = corrected("    return x\n", "    return y\n", "    return z\n");
        let error = format!("{:#}", error.expect_err("the step is another one"));
        assert!(error.contains("something else at step [1]"), "{error}");
        let block = "    if x is \"\" then\n      set x = \"a\"\n      return x\n";
        let other = block.replace("return x", "return \"b\"");
        let error = corrected(block, &other, "    return x\n");
        let error = format!("{:#}", error.expect_err("the steps under it are others"));
        assert!(error.contains("something else at step [1]"), "{error}");
    }

    /// spec 010 FR7, FR10: a step of a text whose words are not here is named by a number, which is made of the notation of what stands there:
    /// of the line alone when the steps under it stay.
    #[test]
    fn a_step_is_named_by_a_number() {
        let block = "    if x is \"\" then\n      set x = \"a\"\n      return x\n";
        let of = |number: &str, becomes: &str| {
            let text = format!("correction x\n  in sec-a F\n  step 1 #{number}\n  becomes\n{becomes}");
            let part = part(&format!("clause sec-a\n\n  operation F(x: String): String\n{block}"));
            let parts = parse(&text).and_then(|corrections| apply(vec![part], &corrections));
            parts.map(|parts| file::show(&parts[0].clauses)).map_err(|e| format!("{e:#}"))
        };
        let (whole, line) = (places::number_of(block), places::number_of("    if x is \"\" then\n"));
        assert!(of(&whole, "    return x\n").expect("it is that step").ends_with(": String\n    return x\n"));
        let kept = of(&line, "    if x is not \"\" then …\n").expect("it is that line");
        assert!(kept.ends_with(&block.replace("is", "is not")), "{kept}");
        let error = of(&line, "    return x\n").unwrap_err();
        assert!(
            error.contains(&format!("step 1 has the number {whole}, and not {line}:\n{block}")),
            "{error}"
        );
        let error = of(&format!("{whole}\n    return x"), "    return x\n").unwrap_err();
        assert!(error.contains("a step with a number is not written down"), "{error}");
    }

    /// spec 010 FR7, FR10: where a part of a step is another one, all else of it stays, and nothing else of it is written here. The part has to be there
    /// once.
    #[test]
    fn a_part_of_a_step_is_corrected() {
        let block = "    if x is \"cap\" then\n      set x = \"hat\" + \"hat\"\n      return x\n";
        let of = |number: &str, becomes: &str, was: &str| {
            let text = format!(
                "correction x\n  in sec-a F\n  step 1{number}\n  has\n    {becomes}\n  in the place of\n    {was}\n"
            );
            let part = part(&format!("clause sec-a\n\n  operation F(x: String): String\n{block}"));
            let parts = parse(&text).and_then(|corrections| apply(vec![part], &corrections));
            parts.map(|parts| file::show(&parts[0].clauses)).map_err(|e| format!("{e:#}"))
        };
        let number = format!(" #{}", places::number_of(block));
        let shown = of(&number, "\"top\"", "\"cap\"").expect("it is there");
        assert!(shown.ends_with(&block.replace("\"cap\"", "\"top\"")), "{shown}");
        // What is under the line is no part of it.
        assert!(of(&number, "\"top\"", "\"hat\"").unwrap_err().contains("in the step 0 times"));
        assert!(of("", "\"top\"", "\"cap\"").unwrap_err().contains("the step has no number"));
        assert!(
            of(" #cbf29ce484222325", "\"top\"", "\"cap\"").unwrap_err().contains("step 1 has the number")
        );
        let error = of(&number, "\"top\"", "\"cap\"\n    \"hat\"").unwrap_err();
        assert!(error.contains("`in the place of` and another one expected"), "{error}");
        // It asks for no other correction either.
        let asks = |name: &str| of(&number, &format!("the r in xs satisfying (#has(~{name}~))"), "\"cap\"");
        assert!(asks("y").unwrap_err().contains("asks for another correction") && asks("x").is_ok());
    }

    /// spec 010 FR7, FR10: a header becomes another one of the same operation, and what is said of the operation beside it stays. One that the text does not have is refused.
    #[test]
    fn a_header_is_corrected() {
        let old = "    operation F(x: String): String\n";
        let of = |written: &str, becomes: &str| {
            let text = format!("correction x\n  in sec-a F\n  header\n{written}  becomes\n{becomes}");
            let part = part(
                "clause sec-a\n\n  operation F(x: String): String\n    where name(\"f\")\n    return x\n",
            );
            let parts = parse(&text).and_then(|corrections| apply(vec![part], &corrections));
            parts.map(|parts| file::show(&parts[0].clauses)).map_err(|e| format!("{e:#}"))
        };
        let new = "    operation F(x: String, y: Number | undefined): String\n";
        let shown = of(old, new).expect("it is that header");
        assert!(shown.ends_with(&format!("{}    where name(\"f\")\n    return x\n", &new[2..])), "{shown}");
        let error = of(&old.replace("x: String", "x: Number"), new).unwrap_err();
        assert!(error.contains("the standard has another header: operation F(x: String): String"), "{error}");
        assert!(of(old, &new.replace("F(", "G(")).unwrap_err().contains("it is one of something else"));
        assert!(of(&old.replace("F(", "G("), new).unwrap_err().contains("it is the header of G"));
        assert!(of(old, "").unwrap_err().contains("another one expected"));
    }

    /// spec 010 FR7: `…` changes a line and leaves the steps under it; without it, they are a part of the step.
    #[test]
    fn the_steps_under_a_line_stay_or_go() {
        let block = "    if x is \"\" then\n      set x = \"a\"\n      return x\n";
        let kept = corrected(block, "    if x is \"\" then …\n", "    if x is not \"\" then …\n");
        assert_eq!(kept.expect("the line is changed"), block.replace("is", "is not"));
        let gone = corrected(block, block, "    return x\n");
        assert_eq!(gone.expect("the step is changed"), "    return x\n");
        let behind =
            corrected(block, "    if x is \"\" then …\n", "    if x is \"\" then …\n    return \"\"\n");
        let both = format!("{block}    return \"\"\n").replace("\n    ", "\n      ");
        assert_eq!(behind.expect("a step comes after it"), format!("    in one step\n  {both}"));
        assert!(corrected(block, "    if x is \"\" then …\n", "    return x\n").is_err());
        assert!(corrected("    return x\n", "    return x …\n", "    return \"\" …\n").is_err());
    }

    /// spec 010 FR7: steps can stand in front of the one that keeps what is under it, and that one can be the next branch behind an “if” that a correction brings: `else if … then …`. The
    /// branches make one chain then, so nothing runs twice.
    #[test]
    fn a_branch_stands_in_front_of_another_one() {
        let block = "    if x is \"\" then\n      return \"a\"\n    else\n      return x\n";
        let step = |becomes: &str| corrected(block, "    if x is \"\" then …\n", becomes);
        let both = "    if x is \"b\" then return \"c\"\n    else if x is \"\" then …\n";
        let shown = step(both).expect("a branch comes before it");
        let part = part(&format!("clause sec-a\n\n  operation F(x: String): String\n{shown}"));
        let Item::Algorithm(_, steps) = &part.clauses[0].items[0] else { panic!("an algorithm") };
        let kinds: Vec<&str> = crate::term::in_chains(steps)
            .iter()
            .map(|(_, line)| match &line.step {
                Term::Node(label, _) => *label,
                _ => "",
            })
            .collect();
        assert_eq!(kinds, ["ifthen", "elseif", "else"], "{shown}");
        assert!(crate::term::is_else(&steps[1]) && !crate::term::is_else(&steps[0]));
        // In front of one that goes on with an “if” itself.
        let block = "    if x is \"a\" then return x\n    else if x is \"\" then return \"a\"\n";
        let text = "correction x\n  in sec-a F\n  step 2\n    else if x is \"\" then return \"a\"\n  becomes\n    else if x is \"b\" then return \"c\"\n    else if x is \"\" then return \"a\"\n";
        let own = super::tests::part(&format!(
            "clause sec-a\n\n  operation F(x: String): String\n{block}    return x\n"
        ));
        let parts = apply(vec![own], &parse(text).expect("it reads")).expect("it fits");
        let Item::Algorithm(_, steps) = &parts[0].clauses[0].items[0] else { panic!("an algorithm") };
        assert!(crate::term::is_else(&steps[1]));
        assert_eq!(
            crate::term::in_chains(steps).iter().map(|(place, _)| *place).collect::<Vec<_>>(),
            [0, 1, 1, 2]
        );
        let several = step("    set x = \"b\"\n    if x is \"\" then …\n").expect("a step comes before it");
        assert!(several.contains("set x = \"b\"") && several.contains("return \"a\""), "{several}");
        assert!(step("    set x = \"b\"\n    return x …\n").is_err());
    }

    /// spec 010 FR7: what a correction adds to a table of fields or of methods joins those that are there, and one that is there already is refused.
    #[test]
    fn methods_and_fields_join_the_others() {
        let with = |more: &str| {
            let text = format!("correction x\n  in sec-a\n  adds\n{more}");
            let part = part("clause sec-a\n\n  abstract Hat Record\n    Lift(): String\n");
            Ok::<_, anyhow::Error>(file::show(&apply(vec![part], &parse(&text)?)?[0].clauses))
        };
        let shown = with("    abstract Hat Record\n      Tip(): String\n").expect("it is new");
        assert!(shown.contains("abstract Hat Record\n    Lift(): String\n    Tip(): String\n"), "{shown}");
        let error = format!("{:#}", with("    abstract Hat Record\n      Lift(): String\n").unwrap_err());
        assert!(error.contains("Hat Record has Lift already"), "{error}");
    }

    /// spec 010 FR7: a field that a table lists can have another type, and only the one that is there: a name that the table does not have is refused, and so is another type than it has.
    #[test]
    fn a_member_has_another_type() {
        let with = |of: &str, written: &str| {
            let text = format!(
                "correction x\n  in sec-a {of}\n  member\n    {written}\n  becomes\n    [[Size]]: ~small~ | ~huge~\n"
            );
            let part =
                part("clause sec-a\n\n  fields Hat Record\n    [[Size]]: ~small~\n    [[Color]]: String\n");
            Ok::<_, anyhow::Error>(file::show(&apply(vec![part], &parse(&text)?)?[0].clauses))
        };
        let shown = with("Hat Record", "[[Size]]: ~small~").expect("the table has it");
        assert!(
            shown.contains("[[Size]]: ~small~ | ~huge~") && shown.contains("[[Color]]: String"),
            "{shown}"
        );
        for (of, written, why) in [
            ("Hat Record", "[[Size]]: ~large~", "the standard has another one"),
            ("Hat Record", "[[Brim]]: ~small~", "no such member of Hat Record"),
            ("Coat Record", "[[Size]]: ~small~", "the clause lists nothing of Coat Record"),
        ] {
            let error = format!("{:#}", with(of, written).unwrap_err());
            assert!(error.contains(why), "{error}");
        }
    }

    /// spec 010 FR7, spec 004 FR17: several steps can take the place of one. In the generated Lean all of them have its
    /// number, so a run that stops in one names a step of the standard.
    #[test]
    fn several_steps_have_the_number_of_one() {
        let becomes = "    set x = \"a\"\n    if x is \"\" then\n      return x\n    return x\n";
        let text = format!("correction x\n  in sec-a F\n  step 2\n    return x\n  becomes\n{becomes}");
        let text = &parse(&text).expect("the correction reads");
        let part =
            part("clause sec-a\n\n  operation F(x: String): String\n    set x = \"b\"\n    return x\n");
        let parts = apply(vec![part], text).expect("it fits");
        let Item::Algorithm(_, steps) = &parts[0].clauses[0].items[0] else { panic!("an algorithm") };
        let alternatives = Alternatives::new(&[]).expect("there are none");
        let (shorthands, errors) = Default::default();
        let code = Writer {
            shorthands,
            alternatives,
            errors,
            types: &[],
            on_symbols: BTreeSet::new(),
            web: false,
            within: Default::default(),
            scopes: Default::default(),
        }
        .lines(steps, &[]);
        let Code::List(code) = code.expect("they are steps") else { panic!("steps are a list") };
        let numbers: Vec<_> = code
            .iter()
            .map(|step| match step {
                Code::Apply(_, args) => args[0].clone(),
                other => panic!("a step has a number: {other:?}"),
            })
            .collect();
        assert_eq!(numbers, ["0x01", "0x02", "0x02", "0x02"].map(code::atom));
        let Code::Apply(_, branch) = &code[2] else { panic!("a step") };
        assert_eq!(
            branch[2],
            Code::List(vec![code::apply(
                ".return_",
                vec![code::atom("0x0201"), code::apply(".var", vec![code::name("x")])],
            )])
        );
    }

    /// spec 010 FR7: a production is corrected as a whole, and only the one that the standard has. It can be one of an
    /// annex.
    #[test]
    fn a_production_is_corrected() {
        let with = |item: &str, written: &str| {
            let text = format!(
                "correction x\n  in sec-a\n  production\n    {written}\n  becomes\n    A[In] :\n      B[~In]\n"
            );
            let part = part(&format!("clause sec-a\n\n  {item}\n    A[In] :\n      B[?In]\n"));
            Ok::<_, anyhow::Error>(file::show(&apply(vec![part], &parse(&text)?)?[0].clauses))
        };
        for item in ["grammar", "extension\n    where nonstrict()"] {
            let corrected = with(item, "A[In] :\n      B[?In]").expect("it is the standard's");
            assert!(corrected.contains("B[~In]"), "{corrected}");
            assert!(with(item, "A[In] :\n      C[?In]").is_err());
        }
    }

    /// spec 012 FR8, spec 010 FR7: what only some engines do asks whether the profile has the correction, by its own
    /// name. A transcription asks nothing of the kind.
    #[test]
    fn a_profile_has_a_correction() {
        let of = |name: &str| {
            format!(
                "correction x\n  in sec-a F\n  step 1\n    return x\n  becomes\n    if #has(~{name}~) then return \"\"\n    return x\n"
            )
        };
        let own = parse(&of("x")).expect("it asks for itself");
        assert_eq!(by_profile(&own).expect("they read"), BTreeSet::from(["x".to_string()]));
        assert!(parse(&of("y")).is_err(), "it asks for another one");
        let asked = corrected("    return x\n    assert #has(~x~)\n", "    return x\n", "    return x\n");
        let error = format!("{:#}", asked.expect_err("the transcription asks"));
        assert!(error.contains("a transcription asks for a correction"), "{error}");
        // The steps that make the value of a property ask nothing either.
        let property = "clause sec-a\n\n  property A.b\n    if #has(~x~) then return 1\n    return 2\n";
        assert!(apply(vec![part(property)], &[]).is_err());
        assert!(module("N", &by_profile(&own).expect("they read")).contains("[n%\"x\"]"));
    }

    /// spec 010 FR7 (§15.2.6): the steps that take the place of a function's evaluation (Annex B.3.2) give what that
    /// evaluation gives, `empty`, so that no value of the standard's own reaches a program.
    #[test]
    fn replaced_evaluations_have_no_value() {
        fn replacements<'a>(lines: &'a [Line], out: &mut Vec<&'a [Line]>) {
            for line in lines {
                if print::step(&line.step).starts_with("#replaceEvaluation(") {
                    out.push(&line.body);
                }
                replacements(&line.body, out);
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec-data/ecma262");
        for data in std::fs::read_dir(root).expect("there are editions") {
            let data = data.expect("the entry reads").path();
            let name = data.file_name().expect("an edition has a name").to_string_lossy().into_owned();
            let edition = Edition { data, ..Edition::new(&name, std::path::Path::new("")) };
            if !edition.is_committed() {
                continue;
            }
            let corrections = edition.corrections().expect("the corrections read");
            let parts =
                apply(edition.read().expect("the transcription reads"), &corrections).expect("they fit");
            let mut found = Vec::new();
            for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
                if let Item::Algorithm(_, steps) = item {
                    replacements(steps, &mut found);
                }
            }
            assert_eq!(found.len(), 3, "one for functions, one for scripts, one for `eval`");
            for steps in found {
                let last = steps.last().expect("it has steps");
                assert_eq!(print::step(&last.step), "return ~empty~");
            }
        }
    }
}
