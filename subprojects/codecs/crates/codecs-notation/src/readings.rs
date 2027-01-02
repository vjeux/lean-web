//! What is said by hand about the words of a text: which of them are remarks for people, and what those mean that `words` does not read, in the
//! notation of the text. Each stands by its place, and none of the text's words is here.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::checks;
use crate::columns;
use crate::constants::Constant;
use crate::markdown::{Block, Kind, Section};
use crate::parse;
use crate::processes::Sets;
use crate::scopes;
use crate::signs::{Form, Piece, Sign};
use crate::tree::{Expr, Function, Item, Stmt};
use crate::words::Paragraph;
use crate::words::forms::{self, Wording};
use crate::words::phrases::{self, Phrases, Place};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reading {
    Remark,
    /// `marks.txt` or `checks.txt` says what makes it true.
    Elsewhere,
    /// What stands under it is done, and it says nothing itself.
    Head,
    /// What streams have to keep to.
    Requires,
    /// Statements, as they are written there with the line that they begin on.
    Means(String, usize),
    /// Functions.
    Defines(String, usize),
    /// What stands behind it, up to this paragraph, is done when this holds.
    Case(Expr, usize),
    /// The same for every number of a variable, from one to another, where the condition holds.
    Each(String, Expr, Expr, Option<Expr>, usize),
    /// A variable is the array of probabilities that another syntax element has.
    As(String, String),
}

/// Write each line that has the name of a set as often as the set has names.
fn unfold(source: &str, sets: &Sets) -> String {
    let mut out = String::new();
    for line in source.lines() {
        let set = sets.iter().find(|(name, _)| line.contains(&***name));
        match set {
            Some((name, all)) => {
                for (own, is_array) in all {
                    // What is zero is so in all places of an array.
                    let zero = if *is_array { "every( 0 )" } else { "0" };
                    out.push_str(&line.replace(&**name, own).replace("$zero", zero));
                    out.push('\n');
                }
            }
            None => {
                out.push_str(line);
                out.push('\n');
            }
        }
    }
    out
}

/// Statements that are written here from this line on.
pub fn steps(source: &str, line: usize) -> Result<Vec<Stmt>> {
    let items = parse::items(&Piece::cut(source, Form::Code, line)?.signs)
        .with_context(|| format!("what is said from line {line} on"))?;
    let step = |item| match item {
        Item::Step(step) => Ok(built_in(step)),
        _ => bail!("line {line}: no step"),
    };
    items.into_iter().map(step).collect()
}

impl Reading {
    /// What it means, with the names of the sets in their places.
    pub fn steps(&self, sets: &Sets) -> Result<Vec<Stmt>> {
        let Reading::Means(source, line) = self else { return Ok(vec![]) };
        steps(&unfold(source, sets), *line)
    }
}

/// The same for what stands in a condition: `is_written( a )`.
fn asked(own: Expr) -> Expr {
    let inside = |own: Box<Expr>| Box::new(asked(*own));
    match own {
        Expr::Call(name, mut inputs) if name == "is_written" && inputs.len() == 1 => {
            Expr::There(Box::new(inputs.remove(0)))
        }
        Expr::Paren(a) => Expr::Paren(inside(a)),
        Expr::Before(mark, a) => Expr::Before(mark, inside(a)),
        Expr::Between(mark, a, b) => Expr::Between(mark, inside(a), inside(b)),
        Expr::Choice(a, b, c) => Expr::Choice(inside(a), inside(b), inside(c)),
        other => other,
    }
}

/// The same with the place of what is said there.
fn placed(mut all: Vec<Stmt>, section: &str, numbers: &str) -> Vec<Stmt> {
    all.iter_mut().for_each(|own| own.placed(&format!("{section}/{numbers}")));
    all
}

/// What the notation has no signs for is written as a call: `copy( a, b )`, `forget( a )`, `x = every( 0 )`.
pub fn built_in(own: Stmt) -> Stmt {
    let inside = |own: Box<Stmt>| Box::new(built_in(*own));
    match own {
        Stmt::Do(Expr::Call(name, mut inputs)) if name == "copy" && inputs.len() == 2 => {
            let from = inputs.remove(1);
            Stmt::Copy(inputs.remove(0), from)
        }
        Stmt::Do(Expr::Call(name, mut inputs)) if name == "forget" && inputs.len() == 1 => {
            Stmt::Forget(inputs.remove(0))
        }
        Stmt::Do(Expr::Call(name, mut inputs)) if name == "require" && inputs.len() == 1 => {
            Stmt::Require(asked(inputs.remove(0)))
        }
        Stmt::Set(to, mark, Expr::Call(name, mut inputs)) if name == "every" && inputs.len() == 1 => {
            Stmt::Set(to, mark, Expr::Every(Box::new(inputs.remove(0))))
        }
        Stmt::Block(all) => Stmt::Block(all.into_iter().map(built_in).collect()),
        Stmt::If(condition, yes, no) => Stmt::If(asked(condition), inside(yes), no.map(inside)),
        Stmt::While(condition, body) => Stmt::While(condition, inside(body)),
        Stmt::DoWhile(body, condition) => Stmt::DoWhile(inside(body), condition),
        Stmt::For(first, condition, next, body) => Stmt::For(first, condition, next, inside(body)),
        other => other,
    }
}

/// What is read by hand, by section and paragraph.
#[derive(Debug, Default)]
pub struct Readings {
    all: BTreeMap<(String, usize), Reading>,
    /// Sections with the title of a process that describe none, or none that is read.
    others: BTreeSet<String>,
    /// Sections that describe one although their titles do not say so.
    processes: BTreeSet<String>,
    /// Constants that the text calls by another name where it uses them.
    names: Vec<(String, String)>,
    /// Tables whose rows end behind the last value that they need.
    short: BTreeSet<String>,
    /// Variables of a process that begin with a capital letter and are its own.
    own: BTreeSet<(String, String)>,
    /// The variables that a decoder has from the start, with their values.
    given: Vec<(String, i64)>,
    /// What functions of the pseudo-code do first, by their names: statements with the line that they begin on.
    first: Vec<(String, String, usize, String)>,
    /// The numbers of a line that says what several sentences do, by the first of them.
    with_number: BTreeMap<(String, usize), String>,
    /// Signs that are remarks, by section and paragraph: their numbers, from 1.
    remarks: BTreeMap<(String, usize), Vec<usize>>,
    /// Signs of a paragraph that are others than they should be.
    slips: BTreeMap<(String, usize), Vec<Slip>>,
    /// Cells of tables that have something else than they should.
    cells: Vec<Cell>,
    /// Phrases that the reader looks for, by their names and their places in the text.
    phrases: Vec<(String, Place)>,
    /// Wordings that mean others.
    forms: Vec<Wording>,
    /// The sections about luma that hold for each component, with those below them.
    components: Vec<String>,
    /// Tables whose columns are the cases: how many rows say which one it is, and what the last row gives.
    chosen: BTreeMap<(String, usize), (usize, String)>,
    /// Processes whose values are only worked out where the table at their end asks for them.
    lazy: BTreeSet<String>,
    /// What functions of the pseudo-code do behind each place where a name gets its value.
    after: Vec<After>,
    /// The tables that say what is called for each value of an element.
    calls: Vec<Calls>,
    /// What functions write to a number that they are given and that stays with who calls them.
    gives: Vec<(String, String)>,
    /// Sections that say what elements mean and whose formulas are about something else.
    apart: BTreeSet<String>,
    /// The values of elements that are not there, by section and unit, where the text does not name the element.
    inferred: Vec<(String, usize, Expr, Expr)>,
    /// What a process is given and what it gives, where its sentences say it in words of their own: inputs that differ from call to call, or that its text only describes.
    takes: BTreeMap<String, (Vec<String>, Vec<String>)>,
    /// Variables of a function that those see which it calls.
    everywhere: BTreeSet<String>,
    constants: Vec<Constant>,
    /// Tables that call the values of an element by names: the section, the table, the columns of the value and of the name, and what the value is more than there.
    values: Vec<(String, usize, usize, usize, usize)>,
    /// Tables whose rows are the values of an array: the columns, each with its head's meaning.
    arrays: Vec<Rows>,
    /// Tables whose lines say what holds when, with the columns that are read of them.
    decided: BTreeMap<(String, usize), BTreeSet<usize>>,
    /// Sections whose variables follow from the elements of a syntax table: they are calculated in the table, before what its own semantics say.
    behind: Vec<(String, String)>,
}

/// `[1.2]` is the section with this number, one sign of a sentence.
fn linked(own: &str) -> String {
    match own.strip_prefix('[') {
        Some(number) if number.starts_with(|own: char| own.is_ascii_digit()) => format!("[section {number}"),
        _ => own.to_string(),
    }
}

/// A cell of a table with a slip.
#[derive(Debug)]
struct Cell {
    section: String,
    table: usize,
    line: usize,
    column: usize,
    is: String,
    should: String,
    page: String,
}

/// A slip in a sentence.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Slip {
    /// The number of the sign, from 1.
    at: usize,
    is: String,
    /// Nothing, or several signs.
    should: Vec<String>,
    /// The page of `docs/spec-issues/` that says why.
    page: String,
}

/// Steps that stand in a function behind each place where a name gets its value, or behind each call of a function with this name.
#[derive(Clone, Debug, PartialEq, Eq)]
struct After {
    /// Before it, and not behind it.
    is_before: bool,
    function: String,
    name: String,
    steps: Vec<Stmt>,
    line: usize,
}

/// A table that says which function is called for each value of an element: a column has the values, and another one the calls among its words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Calls {
    pub section: String,
    pub table: usize,
    pub value: usize,
    pub call: usize,
    /// What the function is called that does so.
    pub name: String,
}

/// A table that is an array by its columns, `array 1.2 3 Name 1 2`, or codes of variable length by a column of their bits, `codes 1.2 3 Name 3 1 2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rows {
    pub section: String,
    pub tables: Vec<usize>,
    pub name: String,
    /// `array`, `codes`, `places` or `line`.
    pub kind: String,
    pub rest: Vec<String>,
    pub line: usize,
}

/// `3-5,8`
pub fn numbers(own: &str) -> Result<Vec<usize>> {
    let mut all = Vec::new();
    for part in own.split(',') {
        let (from, to) = part.split_once('-').unwrap_or((part, part));
        let number = |own: &str| own.parse::<usize>().with_context(|| format!("`{own}` is no number"));
        all.extend(number(from)?..=number(to)?);
    }
    Ok(all)
}

impl Readings {
    /// The lines that `readings.txt` says at its beginning.
    pub fn parse(source: &str) -> Result<Readings> {
        let mut own = Readings::default();
        let mut own_forms = Vec::new();
        let mut lines = source.lines().enumerate().peekable();
        while let Some((at, line)) = lines.next() {
            let words: Vec<&str> = line.split_whitespace().collect();
            let what = || format!("line {}: `{line}`", at + 1);
            match words[..] {
                [] => {}
                [first, ..] if first.starts_with('#') => {}
                ["own", section, ..] => {
                    own.own.extend(words[2..].iter().map(|name| (section.to_string(), name.to_string())));
                }
                ["remark", section, paragraph, signs] => {
                    let key = (section.to_string(), paragraph.parse().with_context(what)?);
                    own.remarks.entry(key).or_default().extend(numbers(signs).with_context(what)?);
                }
                [kind @ ("remarks" | "requires" | "head" | "elsewhere"), section, all] => {
                    let reading = match kind {
                        "remarks" => Reading::Remark,
                        "requires" => Reading::Requires,
                        "elsewhere" => Reading::Elsewhere,
                        _ => Reading::Head,
                    };
                    for number in numbers(all).with_context(what)? {
                        own.add(section, number, reading.clone())?;
                    }
                }
                ["case", section, all, ..] => {
                    let all = numbers(all).with_context(what)?;
                    let condition = words[3..].join(" ");
                    let condition =
                        asked(parse::expression(&Piece::cut(&condition, Form::Code, at + 1)?.signs)?);
                    own.add(section, all[0], Reading::Case(condition, all[all.len() - 1]))?;
                }
                // `each 1.2 3-9 C 1 2`, and with `i>0||j>0` behind it for the others alone.
                ["each", section, all, name, from, to, ref condition @ ..] if condition.len() < 2 => {
                    let all = numbers(all).with_context(what)?;
                    let of = |own: &str| parse::expression(&Piece::cut(own, Form::Code, at + 1)?.signs);
                    let condition = condition.first().map(|own| of(own)).transpose()?;
                    let until = all[all.len() - 1];
                    let own_loop = Reading::Each(name.into(), of(from)?, of(to)?, condition, until);
                    own.add(section, all[0], own_loop)?;
                }
                ["as", section, all, name, element] => {
                    for number in numbers(all).with_context(what)? {
                        own.add(section, number, Reading::As(name.into(), element.into()))?;
                    }
                }
                ["everywhere", ..] => own.everywhere.extend(words[1..].iter().map(|own| own.to_string())),
                // `constant Name 3 1.2 4`, a name that the text gives no number.
                ["constant", name, value, section, unit] => {
                    let (value, table): (u32, usize) =
                        (value.parse().with_context(what)?, unit.parse().with_context(what)?);
                    own.constants.push(Constant {
                        name: name.into(),
                        section: section.into(),
                        table,
                        value: Expr::Number(value.to_string()),
                    });
                }
                // `values 1.2 3 1 2 30`: the names of the values of an element, each 30 more than its table says.
                ["values", section, table, value, name, more] => {
                    let of = |own: &str| own.parse::<usize>().with_context(what);
                    let table = of(table)?;
                    own.values.push((section.into(), table, of(value)?, of(name)?, of(more)?));
                    let key = (section.to_string(), table);
                    own.all.entry(key).or_insert(Reading::Defines(String::new(), at + 1));
                }
                ["given", name, value] => own.given.push((name.into(), value.parse().with_context(what)?)),
                ["phrase", name, section, paragraph, signs, of] => {
                    ensure!(phrases::is_known(name), "{}: nobody looks for `{name}`", what());
                    let place = Place {
                        section: section.into(),
                        paragraph: paragraph.parse().with_context(what)?,
                        signs: numbers(signs).with_context(what)?,
                        of: of.parse().with_context(what)?,
                    };
                    own.phrases.push((name.into(), place));
                }
                ["reads", ..] => {
                    let own = line.trim_start().trim_start_matches("reads ");
                    own_forms.push(Wording::read(own).with_context(what)?);
                }
                ["reads-at", ..] => {
                    let own = line.trim_start().trim_start_matches("reads-at ");
                    own_forms.push(Wording::placed(own).with_context(what)?);
                }
                ["components", ref all @ ..] => own.components.extend(all.iter().map(|one| one.to_string())),
                ["behind", section, table] => own.behind.push((section.into(), table.into())),
                // `takes 1.2 a b -> c d`
                ["takes", section, ..] => {
                    let at = words.iter().position(|own| *own == "->").with_context(what)?;
                    let of = |own: &[&str]| own.iter().map(|own| own.to_string()).collect();
                    let old = own.takes.insert(section.into(), (of(&words[2..at]), of(&words[at + 1..])));
                    ensure!(old.is_none(), "{}: it is there twice", what());
                }
                [
                    "rows",
                    kind @ ("array" | "names" | "codes" | "places" | "line" | "drawn" | "signs" | "column"
                    | "levels" | "ratios" | "row" | "contexts" | "bins" | "increments" | "priors"
                    | "halves" | "lines" | "offsets"),
                    section,
                    tables,
                    name,
                    ..,
                ] => {
                    let tables = numbers(tables).with_context(what)?;
                    for number in &tables {
                        if !own.all.contains_key(&(section.to_string(), *number)) {
                            own.add(section, *number, Reading::Defines(String::new(), at + 1))?;
                        }
                    }
                    own.arrays.push(Rows {
                        section: section.into(),
                        tables,
                        name: name.into(),
                        kind: kind.into(),
                        rest: words[5..].iter().map(|own| own.to_string()).collect(),
                        line: at + 1,
                    });
                }
                // `chosen 1.2 3 2 value`: a table whose columns are the cases, by the names of its first two rows; `lazy 1.2`: what stands before it is worked out where it is asked.
                ["chosen", section, table, count, name] => {
                    let place = (section.to_string(), table.parse().with_context(what)?);
                    own.chosen.insert(place, (count.parse().with_context(what)?, name.to_string()));
                }
                ["lazy", section] => {
                    own.lazy.insert(section.to_string());
                }
                ["apart", section] => {
                    own.apart.insert(section.into());
                }
                ["gives", function, parameter] => own.gives.push((function.into(), parameter.into())),
                ["infers", section, unit, element, ..] => {
                    let unit = unit.parse().with_context(what)?;
                    own.add(section, unit, Reading::Defines(String::new(), at + 1))?;
                    let of = |own: &str| parse::expression(&Piece::cut(own, Form::Code, at + 1)?.signs);
                    own.inferred.push((section.to_string(), unit, of(element)?, of(&words[4..].join(" "))?));
                }
                ["calls", section, table, value, call, name] => {
                    let of = |own: &str| own.parse::<usize>().with_context(what);
                    own.calls.push(Calls {
                        section: section.into(),
                        table: of(table)?,
                        value: of(value)?,
                        call: of(call)?,
                        name: name.into(),
                    });
                    own.add(section, of(table)?, Reading::Defines(String::new(), at + 1))?;
                }
                ["short", name] => {
                    own.short.insert(name.into());
                }
                ["process", section] => {
                    own.processes.insert(section.into());
                }
                ["name", is, other, _] => own.names.push((is.into(), other.into())),
                ["other", section] => {
                    own.others.insert(section.into());
                }
                // `cell 1.2 3 4 5 6 7 page`: in line 4 of the table, and there in column 5, stands 6, and 7 is meant.
                ["cell", section, table, line, column, is, should, page] => own.cells.push(Cell {
                    section: section.into(),
                    table: table.parse().with_context(what)?,
                    line: line.parse().with_context(what)?,
                    column: column.parse().with_context(what)?,
                    is: is.into(),
                    should: should.into(),
                    page: page.into(),
                }),
                ["slip", section, paragraph, sign, is, .., page] => {
                    let key = (section.to_string(), paragraph.parse().with_context(what)?);
                    own.slips.entry(key).or_default().push(Slip {
                        at: sign.parse().with_context(what)?,
                        is: linked(is),
                        should: words[5..words.len() - 1].iter().map(|own| linked(own)).collect(),
                        page: page.into(),
                    });
                }
                [kind @ ("means" | "defines" | "first" | "after" | "before"), section, all, ..] => {
                    let mut code = String::new();
                    while let Some((_, line)) = lines.next_if(|(_, line)| line.starts_with(' ')) {
                        code.push_str(line);
                        code.push('\n');
                    }
                    if let ("after" | "before", [function, name]) = (kind, &words[3..]) {
                        own.after.push(After {
                            is_before: kind == "before",
                            function: function.to_string(),
                            name: name.to_string(),
                            steps: placed(steps(&code, at + 2)?, section, all),
                            line: at + 1,
                        });
                        for number in numbers(all).with_context(what)? {
                            // Of one sentence there can be several.
                            let key = (section.to_string(), number);
                            own.all.entry(key).or_insert(Reading::Defines(String::new(), at + 2));
                        }
                        continue;
                    }
                    if let ("first", [function]) = (kind, &words[3..]) {
                        own.first.push((function.to_string(), code, at + 2, format!("{section}/{all}")));
                        for number in numbers(all).with_context(what)? {
                            let key = (section.to_string(), number);
                            own.all.entry(key).or_insert(Reading::Defines(String::new(), at + 2));
                        }
                        continue;
                    }
                    ensure!(words.len() == 3, "{}: no reading", what());
                    let first = numbers(all).with_context(what)?[0];
                    own.with_number.insert((section.to_string(), first), all.to_string());
                    for (index, number) in numbers(all).with_context(what)?.into_iter().enumerate() {
                        // Several paragraphs that say one thing: the first has it.
                        let code = if index == 0 { code.clone() } else { String::new() };
                        let reading = if kind == "means" { Reading::Means } else { Reading::Defines };
                        own.add(section, number, reading(code, at + 2))?;
                    }
                }
                _ => bail!("{}: no reading", what()),
            }
        }
        own.forms = own_forms;
        Ok(own)
    }

    fn add(&mut self, section: &str, number: usize, reading: Reading) -> Result<()> {
        let old = self.all.insert((section.into(), number), reading);
        ensure!(old.is_none(), "{section} {number} is read twice");
        Ok(())
    }

    /// The functions that are defined by hand, with their sections.
    pub fn defined(&self, sets: &Sets) -> Result<Vec<(String, Function)>> {
        let mut all = Vec::new();
        for ((section, number), reading) in &self.all {
            let Reading::Defines(source, line) = reading else { continue };
            // The line says several, and its first one has the code.
            let place = self.with_number.get(&(section.clone(), *number));
            let place = place.map_or_else(|| format!("{section}/{number}"), |all| format!("{section}/{all}"));
            let items = parse::items(&Piece::cut(&unfold(source, sets), Form::Code, *line)?.signs)
                .with_context(|| format!("what is defined from line {line} on"))?;
            for item in items {
                let Item::Function(mut own) = item else { bail!("line {line}: no function") };
                own.body = own.body.into_iter().map(built_in).collect();
                own.body.iter_mut().for_each(|own| own.placed(&place));
                all.push((section.clone(), own));
            }
        }
        Ok(all)
    }

    pub fn of(&self, section: &str, number: usize) -> Option<&Reading> {
        self.all.get(&(section.to_string(), number))
    }

    /// The variables that a process has although their names begin with a capital letter.
    pub fn own(&self, section: &str) -> BTreeSet<String> {
        self.own.iter().filter(|(own, _)| own == section).map(|(_, name)| name.clone()).collect()
    }

    /// The signs of a paragraph but for those that are remarks.
    pub fn without_remarks(&self, section: &str, number: usize, signs: &[Sign]) -> Result<Vec<Sign>> {
        let none = Vec::new();
        let remarks = self.remarks.get(&(section.to_string(), number)).unwrap_or(&none);
        let is_there = remarks.iter().all(|at| (1..=signs.len()).contains(at));
        ensure!(is_there, "{section} {number} has {} signs, and a remark behind them", signs.len());
        Ok(signs
            .iter()
            .enumerate()
            .filter(|(at, _)| !remarks.contains(&(at + 1)))
            .map(|(_, own)| own.clone())
            .collect())
    }

    /// The signs of a paragraph in the wordings that they mean.
    pub fn reworded(&self, signs: &[Sign]) -> Vec<Sign> {
        if self.forms.is_empty() { signs.to_vec() } else { forms::rewritten(signs, &self.forms).0 }
    }

    /// The signs of a paragraph that are called remarks: some of them, or all.
    pub fn called_remarks<'a>(&self, section: &str, number: usize, signs: &'a [Sign]) -> Vec<&'a str> {
        let is_all = matches!(self.of(section, number), Some(Reading::Remark));
        let some = self.remarks.get(&(section.to_string(), number));
        let is_one = |at: usize| is_all || some.is_some_and(|own| own.contains(&at));
        signs.iter().enumerate().filter(|(at, _)| is_one(at + 1)).map(|(_, own)| &*own.text).collect()
    }

    /// The phrases with their words, which are those of the text.
    /// Whether what a section says of luma is done for each component.
    pub fn is_of_each_component(&self, section: &str) -> bool {
        let is_below = |own: &String| {
            section.strip_prefix(&**own).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        self.components.iter().any(is_below)
    }

    /// Take the signs of wordings that are said by their places.
    pub fn take_wordings(&mut self, sections: &[Section]) -> Result<()> {
        self.forms.iter_mut().try_for_each(|own| own.take(sections))
    }

    pub fn phrases(&self, sections: &[Section]) -> Result<Phrases> {
        Phrases::read(&self.phrases, sections)
    }

    pub fn given(&self) -> &[(String, i64)] {
        &self.given
    }

    /// What a function of the pseudo-code does before what its text has.
    pub fn first(&self, function: &str) -> Result<Vec<Stmt>> {
        let mut all = Vec::new();
        for (_, code, line, place) in self.first.iter().filter(|(own, ..)| own == function) {
            let mut own = steps(code, *line)?;
            own.iter_mut().for_each(|own| own.placed(place));
            all.extend(own);
        }
        Ok(all)
    }

    /// The sections whose variables follow from the elements of the table of a section.
    pub fn behind<'a>(&'a self, table: &'a str) -> impl Iterator<Item = &'a str> {
        self.behind.iter().filter(move |(_, own)| own == table).map(|(section, _)| &**section)
    }

    /// The same of all tables.
    pub fn all_behind(&self) -> impl Iterator<Item = &String> {
        self.behind.iter().map(|(section, _)| section)
    }

    pub fn is_apart(&self, section: &str) -> bool {
        self.apart.contains(section)
    }

    pub fn chosen(&self, section: &str, table: usize) -> Option<&(usize, String)> {
        self.chosen.get(&(section.to_string(), table))
    }

    pub fn is_lazy(&self, section: &str) -> bool {
        self.lazy.contains(section)
    }

    pub fn inferred(&self) -> &[(String, usize, Expr, Expr)] {
        &self.inferred
    }

    /// Have a function give back what it writes to a number of who calls it, and who calls such a function put it there.
    pub fn give(&self, function: &mut Function, parameters: &BTreeMap<String, Vec<String>>) -> Result<()> {
        for (own, parameter) in &self.gives {
            if function.name == *own {
                function.body.push(Stmt::Return(Some(Expr::Name(parameter.clone()))));
            }
            let all = parameters.get(own).with_context(|| format!("no function {own}"))?;
            let at = all.iter().position(|one| one == parameter);
            let at = at.with_context(|| format!("{own} has no {parameter}"))?;
            function.body.iter_mut().for_each(|step| {
                step.each(&mut |step| {
                    let Stmt::Do(Expr::Call(name, inputs)) = step else { return };
                    if name == own
                        && let Some(to) = inputs.get(at).cloned()
                    {
                        *step = Stmt::Set(to, "=".into(), Expr::Call(own.clone(), inputs.clone()));
                    }
                });
            });
        }
        Ok(())
    }

    pub fn calls(&self) -> &[Calls] {
        &self.calls
    }

    /// Put the steps into a function that stand behind some of its own.
    pub fn put_after(&self, function: &mut Function) -> Result<()> {
        for own in self.after.iter().filter(|own| own.function == function.name) {
            // `a[1]` is that place alone, and `a` any.
            let is_place = |to: &Expr| scopes::written(to).replace(' ', "") == own.name;
            let is_it = |step: &Stmt| match step {
                // `call:a` is the call whose first argument is `a`, or a place of it.
                Stmt::Do(Expr::Call(name, all)) => match own.name.split_once(':') {
                    Some((called, first)) => {
                        name == called && all.first().and_then(Expr::base) == Some(first)
                    }
                    None => *name == own.name,
                },
                Stmt::Read(to, _) | Stmt::Set(to, ..) if own.name.contains('[') => is_place(to),
                other => checks::gives(other, own.name.trim_end_matches("#1")),
            };
            let steps = Stmt::Block(own.steps.clone());
            // `a#1`: only where the variable gets its first value.
            let is_open = std::cell::Cell::new(true);
            let first = |step: &Stmt| is_it(step) && (!own.name.ends_with("#1") || is_open.replace(false));
            let count = checks::put(&mut function.body, &steps, &first, own.is_before);
            ensure!(count > 0, "line {}: {} has no such place", own.line, own.function);
        }
        Ok(())
    }

    /// What a process is given and what it gives, if it is said here.
    pub fn takes(&self, section: &str) -> Option<&(Vec<String>, Vec<String>)> {
        self.takes.get(section)
    }

    pub fn everywhere(&self) -> &BTreeSet<String> {
        &self.everywhere
    }

    pub fn constants(&self) -> &[Constant] {
        &self.constants
    }

    pub fn values(&self) -> &[(String, usize, usize, usize, usize)] {
        &self.values
    }

    pub fn arrays(&self) -> &[Rows] {
        &self.arrays
    }

    pub fn is_process(&self, section: &str) -> bool {
        self.processes.contains(section)
    }

    pub fn is_short(&self, table: &str) -> bool {
        self.short.contains(table)
    }

    pub fn names(&self) -> &[(String, String)] {
        &self.names
    }

    pub fn is_no_process(&self, section: &str) -> bool {
        self.others.contains(section)
    }

    /// Put the signs of a paragraph right.
    pub fn correct(&self, section: &str, number: usize, own: &mut Paragraph) -> Result<()> {
        let Some(all) = self.slips.get(&(section.to_string(), number)) else { return Ok(()) };
        let first = own.piece.signs.len() - own.signs().len();
        for Slip { at, is, should, .. } in all.iter().rev() {
            let place = first + at - 1;
            let sign = own.piece.signs.get(place).filter(|sign| sign.text == *is);
            let sign = sign.with_context(|| format!("{section} {number}: sign {at} is no `{is}`"))?.clone();
            own.piece.signs.splice(place..=place, should.iter().map(|own| sign.instead(own)));
        }
        Ok(())
    }

    /// Put the cells of tables right.
    pub fn correct_cells(&self, sections: &mut [Section]) -> Result<()> {
        for own in &self.cells {
            let place = || format!("{} {}, line {}", own.section, own.table, own.line);
            let found = columns::block(sections, &own.section, own.table).with_context(place)?;
            let mut rows = columns::rows(found);
            let cell = rows
                .get_mut(own.line.wrapping_sub(1))
                .and_then(|row| row.get_mut(own.column.wrapping_sub(1)))
                .filter(|cell| **cell == own.is);
            *cell.with_context(|| format!("{}: no `{}` in column {}", place(), own.is, own.column))? =
                own.should.clone();
            ensure!(rows.iter().flatten().all(|own| !own.contains('|')), "{}: a cell with a bar", place());
            let at = (found.line, found.units.clone(), found.source.clone());
            let line = |row: &Vec<String>| format!("| {} |\n", row.join(" | "));
            let blocks =
                sections.iter_mut().filter(|one| one.number == own.section).flat_map(|one| &mut one.blocks);
            // Several blocks can begin on one line of a page.
            let is_it = |one: &&mut Block| {
                one.kind == Kind::Table && (one.line, &one.units, &one.source) == (at.0, &at.1, &at.2)
            };
            let all: Vec<&mut Block> = blocks.filter(is_it).collect();
            ensure!(all.len() == 1, "{}: it is there {} times", place(), all.len());
            all.into_iter().for_each(|one| one.source = rows.iter().map(line).collect());
        }
        Ok(())
    }

    /// Put what tables decide where it is asked for: a line `table <unit> <conditions> <results>` in what a sentence means (`columns::decided`), `table 19 1-4,6 8=other,9`.
    pub fn take_tables(&mut self, sections: &[Section]) -> Result<()> {
        let Readings { all, decided, .. } = self;
        for ((section, _), reading) in all {
            let Reading::Means(code, line) = reading else { continue };
            let mut out = String::new();
            for own in code.lines() {
                let ["table", unit, conditions, results] = own.split_whitespace().collect::<Vec<_>>()[..]
                else {
                    out.push_str(own);
                    out.push('\n');
                    continue;
                };
                let what = || format!("from line {line} on: `{}`", own.trim());
                let unit: usize = unit.parse().with_context(what)?;
                let conditions = numbers(conditions).with_context(what)?;
                let of = |own: &str| match own.split_once('=') {
                    Some((column, name)) => Ok((column.parse::<usize>()?, Some(name.to_string()))),
                    None => Ok((own.parse::<usize>()?, None)),
                };
                let results: Vec<(usize, Option<String>)> =
                    results.split(',').map(of).collect::<Result<_>>().with_context(what)?;
                let named: Vec<(usize, Option<&str>)> =
                    results.iter().map(|(column, name)| (*column, name.as_deref())).collect();
                let block = columns::block(sections, section, unit).with_context(what)?;
                out.push_str(&columns::decided(block, &conditions, &named).with_context(what)?);
                let read = decided.entry((section.clone(), unit)).or_default();
                read.extend(conditions.into_iter().chain(results.into_iter().map(|(column, _)| column)));
            }
            *code = out;
        }
        Ok(())
    }

    /// The tables that decide something, with the numbers of their columns that are read.
    pub fn decided(&self) -> &BTreeMap<(String, usize), BTreeSet<usize>> {
        &self.decided
    }

    /// Every place of which something is said, to see that each is there.
    pub fn places(&self) -> impl Iterator<Item = &(String, usize)> {
        self.all.keys().chain(self.remarks.keys()).chain(self.slips.keys())
    }

    /// The pages that say why a slip is one.
    pub fn pages(&self) -> BTreeSet<&str> {
        let cells = self.cells.iter().map(|own| &*own.page);
        self.slips.values().flatten().map(|own| &*own.page).chain(cells).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::markdown::Units;

    /// spec 068 FR9, FR21: steps stand behind each place where a table gives something a value, or before it; a function gives back what it writes to a number of its caller, who puts
    /// it there; and a line whose place is not there is an error.
    #[test]
    fn steps_stand_beside_others() {
        let table = |source: &str| {
            let signs = Piece::cut(source, Form::Code, 1).unwrap().signs;
            let own = parse::items(&signs).unwrap().into_iter().find_map(|own| match own {
                Item::Function(own) => Some(own),
                _ => None,
            });
            own.expect("a function")
        };
        let says = |own: &Function| {
            let own = own.body.iter().map(|step| {
                let mut signs = Vec::new();
                step.signs(&mut signs);
                signs.join(" ")
            });
            own.collect::<Vec<_>>().join("\n")
        };
        let made = |readings: &str| {
            let mut own = table("shear( ) { wool = 1 if ( wet ) wool = 2 hay = 3 }");
            Readings::parse(readings)?.put_after(&mut own).map(|()| says(&own))
        };
        let own = made("after 7.1 3 shear wool\n  dry = wool\n").unwrap();
        assert_eq!(own.matches("dry = wool").count(), 2, "{own}");
        assert!(own.find("wool = 1").unwrap() < own.find("dry = wool").unwrap(), "{own}");
        let own = made("before 7.1 3 shear hay\n  dry = 1\n").unwrap();
        assert!(own.find("dry = 1").unwrap() < own.find("hay = 3").unwrap(), "{own}");
        // `#1` is the first of these places alone.
        let own = made("after 7.1 3 shear wool#1\n  dry = wool\n").unwrap();
        assert!(own.starts_with("wool = 1\n{ dry = wool }\n") && own.matches("dry").count() == 1, "{own}");
        assert!(made("after 7.1 3 shear goat\n  dry = 1\n").is_err());
        let own = Readings::parse("gives wash foam\n").unwrap();
        let parameters = BTreeMap::from([("wash".to_string(), vec!["coat".to_string(), "foam".to_string()])]);
        let mut wash = table("wash( coat, foam ) { foam = coat * 2 }");
        own.give(&mut wash, &parameters).unwrap();
        assert!(says(&wash).ends_with("return foam"), "{}", says(&wash));
        let mut dry = table("dry( ) { wash( 5, Foam[ 1 ] ) }");
        own.give(&mut dry, &parameters).unwrap();
        assert_eq!(says(&dry), "Foam [ 1 ] = wash ( 5 , Foam [ 1 ] )");
        assert!(own.give(&mut dry, &BTreeMap::from([("wash".to_string(), vec![])])).is_err());
    }

    /// spec 068 FR9, FR21: a cell of a table is put right by its place, and only where it has what is said to stand there; of two tables that begin on one line, only the one that is meant (H.264 §9.3.1.1).
    #[test]
    fn cells_are_put_right() {
        let table = |source: &str, unit: usize| Block {
            kind: Kind::Table,
            line: 1,
            depth: 0,
            source: source.into(),
            units: Some(Units::of(unit, vec![source.to_string()])),
        };
        let sections = || {
            let blocks = vec![table("| a | b |\n| 1 | 9 |\n", 3), table("| a | b |\n| 1 | 9 |\n", 4)];
            vec![Section { number: "7.1".into(), title: String::new(), file: "own.md", blocks }]
        };
        let made = |line: &str| {
            let mut own = sections();
            Readings::parse(line)?.correct_cells(&mut own)?;
            Ok::<_, anyhow::Error>(own[0].blocks.iter().map(|own| own.source.clone()).collect::<Vec<_>>())
        };
        let own = made("cell 7.1 4 2 2 9 2 wool-slips\n").unwrap();
        assert_eq!(own, ["| a | b |\n| 1 | 9 |\n", "| a | b |\n| 1 | 2 |\n"]);
        for wrong in ["4 2 2 8 2", "4 3 2 9 2", "4 2 3 9 2", "5 2 2 9 2", "4 0 2 9 2"] {
            assert!(made(&format!("cell 7.1 {wrong} wool-slips\n")).is_err(), "{wrong}");
        }
        let pages = Readings::parse("cell 7.1 4 2 2 9 2 wool-slips\n").unwrap();
        assert!(pages.pages().contains("wool-slips"));
        // `[7.2]` is one sign, the section with this number.
        assert_eq!((&*linked("[7.2]"), &*linked("[")), ("[section 7.2]", "["));
    }
}
