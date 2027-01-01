//! Transcription files: the clauses of one part of the standard, in the notation
//! (`docs/notation.md`).
//!
//! ```text
//! clause sec-isstrictlyequal
//!
//!   operation IsStrictlyEqual(x: language value, y: language value): Boolean
//!     if SameType(x, y) is false then return false
//!     …
//! ```

use crate::grammar::{self, Production};
use anyhow::{Context, Result, bail, ensure};

use crate::parse::{self, Parser};
use crate::print;
use crate::term::{Line, Term};

/// What a header declares, by the word it starts with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// An abstract operation.
    Operation,
    /// An operation of a numeric type, `Number::add`.
    Numeric,
    /// A host-defined abstract operation. Steps under it are its default implementation.
    Host,
    /// The steps a standard gives to a host-defined operation that another one declares: HTML defines
    /// HostPromiseRejectionTracker.
    Definition,
    /// An implementation-defined abstract operation, without steps.
    Implementation,
    /// A syntax-directed operation; its rules follow.
    Sdo,
    /// A method of the Records of a schema.
    Method,
    /// An internal method of a kind of object.
    Internal,
    /// A built-in function, constructor or accessor.
    Function,
    /// A name for some steps that are written out where it stands: `IfAbruptCloseIterator`.
    Shorthand,
    /// Other steps for an operation that the main text declares: Annex B's ParsePattern.
    Redefinition,
    /// A function of mathematical values that an equation defines, with a step for each of its cases.
    Equation,
}

/// The words of the headers, and the `type` attribute of their clauses.
pub const KINDS: &[(Kind, &str, &str)] = &[
    (Kind::Operation, "operation", "abstract operation"),
    (Kind::Numeric, "numeric operation", "numeric method"),
    (Kind::Host, "host operation", "host-defined abstract operation"),
    (Kind::Definition, "definition", ""),
    (Kind::Implementation, "implementation operation", "implementation-defined abstract operation"),
    (Kind::Sdo, "sdo", "sdo"),
    (Kind::Method, "method", "concrete method"),
    (Kind::Internal, "internal method", "internal method"),
    (Kind::Function, "function", "built-in function"),
    (Kind::Shorthand, "shorthand", ""),
    (Kind::Redefinition, "redefinition", ""),
    (Kind::Equation, "equation", ""),
];

/// The header of an algorithm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub kind: Kind,
    /// `IsStrictlyEqual`, `[[Get]]`, `Promise.prototype.then`, `get Promise [ %Symbol.species% ]`.
    pub name: String,
    /// `param` terms.
    pub params: Vec<Term>,
    /// The type of the result; none for a built-in function.
    pub returns: Option<Term>,
    /// For a method: what it is a method of, and the alias of the receiver.
    pub receiver: Option<(Term, Option<String>)>,
    /// “skip return checks” (§5.2.4.1).
    pub skip_return_checks: bool,
    /// What the text says about a built-in function beside its steps: `fact` terms.
    pub facts: Vec<Term>,
}

/// The parameters that a sentence gives a function without a name of its own: `called(F, x, y)`. Each of them can be missing, as in every
/// built-in function.
pub fn called_with(args: &[Term]) -> Vec<Term> {
    let param = |alias: &Term| {
        Term::node(
            "param",
            vec![Term::word("optional"), alias.parts()[0].clone(), Term::node("tany", vec![])],
        )
    };
    args.iter().skip(1).map(param).collect()
}

impl Header {
    /// What the steps have when they start: the parameters, and for a method the alias of its receiver.
    pub fn given(&self) -> Vec<Term> {
        let alias = self.receiver.as_ref().and_then(|(_, alias)| alias.as_ref());
        let of = |alias: &String| {
            Term::node("param", vec![Term::word("required"), Term::word(alias), Term::node("tany", vec![])])
        };
        alias.map(of).into_iter().chain(self.params.iter().cloned()).collect()
    }

    /// What the text says about the function, by the name of the fact.
    pub fn fact(&self, name: &str) -> Option<&[Term]> {
        let is_it = |fact: &&Term| fact.is("fact") && fact.parts()[0].text() == name;
        self.facts.iter().find(is_it).map(|fact| fact.parts()[1].parts())
    }

    /// Whether sentences have all of the header, and no heading: a kind of function that steps create (ECMA-402, §10.3.3.1).
    pub fn is_in_sentences(&self) -> bool {
        self.kind == Kind::Function
            && self.fact("anonymousFunction").is_some_and(|args| args[0].parts()[0].text() == self.name)
            && self.fact("called").is_some_and(|args| called_with(args) == self.params)
    }
}

/// A table that algorithms look something up in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub id: String,
    /// The headings of its columns, where a step names a column.
    pub columns: Vec<String>,
    /// The rows, each a `row` term with its cells.
    pub rows: Vec<Term>,
}

/// What a table says that every Record of a schema has, or every object of a kind, and so on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Members {
    /// One of `MEMBERS`.
    pub kind: &'static str,
    /// `Iterator Record`, `bound function exotic object`.
    pub of: String,
    /// `member` terms: the name, the type (`tdefault` with the value that it has at first), and what it is there for, unless for all.
    pub all: Vec<Term>,
    /// The table itself, when steps look something up in its other columns: a row for each member, which starts with its name.
    pub table: Option<Table>,
}

impl Item {
    /// The table that the item is, or has.
    pub fn table(&self) -> Option<&Table> {
        match self {
            Item::Table(table) => Some(table),
            Item::Members(members) => members.table.as_ref(),
            _ => None,
        }
    }
}

/// Fields of Records, internal slots of objects, attributes of properties, state components of execution contexts, the properties of
/// interfaces, and what the operations of the numeric types return.
pub const MEMBERS: &[&str] =
    &["fields", "slots", "attributes", "components", "properties", "optional properties", "results"];

/// One thing a clause defines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// Productions.
    Grammar(Vec<Production>),
    /// Productions of an annex, which add to those of the main text or take their place, with what the
    /// text says about them: `fact` terms.
    Extension(Vec<Term>, Vec<Production>),
    /// An algorithm, or the header of a syntax-directed operation.
    Algorithm(Header, Vec<Line>),
    /// The operation that the rules after it define more of: `Evaluation`. In an annex, with the rules of
    /// the main text that are also for its alternatives: `fact` terms.
    Rules(String, Vec<Term>),
    /// The definition of the operation for some alternatives.
    Rule(Vec<Production>, Vec<Line>),
    /// Early errors for some alternatives: `error`, `mustcover` and `when` terms.
    Errors(Vec<Production>, Vec<Term>),
    Table(Table),
    Members(Members),
    /// The abstract methods of the Records of a schema, which its subclasses have steps for, or the essential internal methods of
    /// objects: headers. A parameter that the text gives no name is called `_`.
    Abstract(String, Vec<Header>),
    /// A kind of Abstract Closure, by what it takes and returns: a `closurekind` term.
    Closure(Term),
    /// What holds for built-in objects unless a clause says otherwise (§18): `fact` terms.
    Defaults(Vec<Term>),
    /// Constants with their values, for the algorithms of other clauses (§21.4.1.2): `fact` terms.
    Constants(Vec<Term>),
    /// An intrinsic object, and what the clause says about it: `fact` terms.
    Object(String, Vec<Term>),
    /// A property of an intrinsic object or of the global object that is not a function of its own
    /// clause: its path as the heading writes it, what the clause says about it, and the steps that
    /// make its value when it is “an object created by the following steps”.
    Property(String, Vec<Term>, Vec<Line>),
}

impl Header {
    /// The same with all of its terms changed.
    pub fn map_terms(&self, change: &impl Fn(&Term) -> Term) -> Header {
        Header {
            params: self.params.iter().map(change).collect(),
            returns: self.returns.as_ref().map(change),
            receiver: self.receiver.as_ref().map(|(of, alias)| (change(of), alias.clone())),
            facts: self.facts.iter().map(change).collect(),
            ..self.clone()
        }
    }
}

impl Item {
    /// The same with all of its terms changed: those of its header, its steps and its tables.
    pub fn map_terms(&self, change: &impl Fn(&Term) -> Term) -> Item {
        let all = |terms: &[Term]| terms.iter().map(change).collect::<Vec<_>>();
        let lines = |lines: &[Line]| lines.iter().map(|line| line.map_steps(change)).collect::<Vec<_>>();
        let header = |header: &Header| header.map_terms(change);
        let table = |table: &Table| Table { rows: all(&table.rows), ..table.clone() };
        match self {
            Item::Grammar(productions) => Item::Grammar(productions.clone()),
            Item::Extension(facts, productions) => Item::Extension(all(facts), productions.clone()),
            Item::Algorithm(own, steps) => Item::Algorithm(header(own), lines(steps)),
            Item::Rules(name, facts) => Item::Rules(name.clone(), all(facts)),
            Item::Rule(productions, steps) => Item::Rule(productions.clone(), lines(steps)),
            Item::Errors(productions, errors) => Item::Errors(productions.clone(), all(errors)),
            Item::Table(own) => Item::Table(table(own)),
            Item::Members(members) => Item::Members(Members {
                all: all(&members.all),
                table: members.table.as_ref().map(table),
                ..members.clone()
            }),
            Item::Abstract(of, methods) => Item::Abstract(of.clone(), methods.iter().map(header).collect()),
            Item::Closure(kind) => Item::Closure(change(kind)),
            Item::Defaults(facts) => Item::Defaults(all(facts)),
            Item::Constants(facts) => Item::Constants(all(facts)),
            Item::Object(name, facts) => Item::Object(name.clone(), all(facts)),
            Item::Property(path, facts, steps) => Item::Property(path.clone(), all(facts), lines(steps)),
        }
    }
}

/// A clause and what it defines, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub id: String,
    /// In a text that changes an edition: the clause of the edition that it is about.
    pub of: Option<Of>,
    pub items: Vec<Item>,
}

/// What a clause of a later text does to one of the edition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Of {
    pub clause: String,
    /// Whether it adds to that clause. Otherwise it takes its place.
    pub adds: bool,
    /// Whether a sentence of its own says so (ECMA-402, clause 20), and not its id or its heading.
    pub is_said: bool,
}

impl Of {
    /// What stands between the two ids on the line of the clause.
    fn words(adds: bool, is_said: bool) -> &'static str {
        match (adds, is_said) {
            (true, _) => " adds to ",
            (false, false) => " in the place of ",
            (false, true) => " takes the place of ",
        }
    }
}

/// The lines of a file that belong to one thing: its first line and the deeper ones after it.
struct Block<'a> {
    line: usize,
    head: &'a str,
    body: &'a [&'a str],
}

/// Cut lines into blocks by their indentation.
fn blocks<'a>(lines: &'a [&'a str], first: usize, indent: usize) -> Result<Vec<Block<'a>>> {
    let mut out: Vec<Block> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        if line.trim().is_empty() {
            i += 1;
            continue;
        }
        let depth = line.len() - line.trim_start_matches(' ').len();
        ensure!(
            depth == indent,
            "line {}: expected {indent} spaces in front of `{}`",
            first + i,
            line.trim()
        );
        let mut end = i + 1;
        while end < lines.len()
            && (lines[end].trim().is_empty() || lines[end].starts_with(&" ".repeat(indent + 1)))
        {
            end += 1;
        }
        out.push(Block { line: first + i, head: line.trim(), body: &lines[i + 1..end] });
        i = end;
    }
    Ok(out)
}

/// Read a transcription file.
pub fn parse(text: &str) -> Result<Vec<Clause>> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    for block in blocks(&lines, 1, 0)? {
        let named = block.head.strip_prefix("clause ").with_context(|| {
            format!("line {}: expected `clause <id>`, found `{}`", block.line, block.head)
        })?;
        // `clause sec-temporal-date in the place of sec-date`
        let of = [(false, false), (true, false), (false, true)].into_iter().find_map(|(adds, is_said)| {
            let (id, clause) = named.split_once(Of::words(adds, is_said))?;
            Some((id, Of { clause: clause.to_string(), adds, is_said }))
        });
        let (id, of) = of.map_or((named, None), |(id, of)| (id, Some(of)));
        let items = items(block.body, block.line + 1).with_context(|| format!("in clause {id}"))?;
        out.push(Clause { id: id.to_string(), of, items });
    }
    Ok(out)
}

fn items(lines: &[&str], first: usize) -> Result<Vec<Item>> {
    let mut out = Vec::new();
    // Rules without steps share the steps of the one after them.
    let mut waiting: Vec<Production> = Vec::new();
    for block in blocks(lines, first, 2)? {
        let at = || format!("line {}: `{}`", block.line, block.head);
        let (word, rest) = block.head.split_once(' ').unwrap_or((block.head, ""));
        ensure!(
            waiting.is_empty() || matches!(word, "rule" | "errors"),
            "a rule without steps before {}",
            at()
        );
        let members =
            MEMBERS.iter().find_map(|kind| Some((*kind, block.head.strip_prefix(kind)?.strip_prefix(' ')?)));
        if let Some((kind, of)) = members {
            let lines = blocks(block.body, block.line + 1, 4)?;
            // `fields Calendar Fields Record in table-… ("Field Name", "Default", …)`, with a cell for each column behind the member.
            let (of, named) = of.split_once(" in ").map_or((of, None), |(of, table)| (of, Some(table)));
            let (mut all, mut rows) = (Vec::new(), Vec::new());
            for line in lines {
                let (member, row) = parse::member(line.head).with_context(at)?;
                ensure!(row.parts().len() == 1 || named.is_some(), "cells of no table, {}", at());
                all.push(member);
                rows.push(row);
            }
            let table = match named {
                Some(named) => {
                    let (id, columns) = named.split_once(' ').with_context(at)?;
                    let columns = parse::columns(columns).with_context(at)?;
                    Some(Table { id: id.to_string(), columns, rows })
                }
                None => None,
            };
            out.push(Item::Members(Members { kind, of: of.to_string(), all, table }));
            continue;
        }
        match word {
            "abstract" => {
                let kind = |line: &str| if line.starts_with("[[") { "internal method" } else { "method" };
                let all = blocks(block.body, block.line + 1, 4)?;
                let all = all.iter().map(|line| header(&format!("{} {}", kind(line.head), line.head)));
                out.push(Item::Abstract(rest.to_string(), all.collect::<Result<_>>().with_context(at)?));
            }
            "closure" => out.push(Item::Closure(parse::closure_kind(rest).with_context(at)?)),
            "grammar" => {
                let lines: Vec<&str> = block.body.iter().map(|l| l.get(4..).unwrap_or("")).collect();
                out.push(Item::Grammar(grammar::productions(&lines).with_context(at)?));
            }
            "extension" => {
                let (facts, more) = facts(block.body, 4).with_context(at)?;
                let lines: Vec<&str> = more.iter().map(|l| l.get(4..).unwrap_or("")).collect();
                out.push(Item::Extension(facts, grammar::productions(&lines).with_context(at)?));
            }
            "rules" => {
                let (facts, more) = facts(block.body, 4).with_context(at)?;
                ensure!(more.iter().all(|line| line.is_empty()), "only facts can be under {}", at());
                out.push(Item::Rules(rest.to_string(), facts));
            }
            "defaults" | "constants" | "object" | "property" => {
                let (facts, more) = facts(block.body, 4).with_context(at)?;
                let steps = steps(more, block.line + 1 + facts.len(), 4)?;
                ensure!(steps.is_empty() || word == "property", "only facts can be under {}", at());
                out.push(match word {
                    "defaults" => Item::Defaults(facts),
                    "constants" => Item::Constants(facts),
                    "object" => {
                        let name = rest.strip_prefix('%').and_then(|n| n.strip_suffix('%'));
                        let name = name.with_context(|| format!("no intrinsic name, {}", at()))?;
                        Item::Object(name.to_string(), facts)
                    }
                    _ => Item::Property(rest.to_string(), facts, steps),
                });
            }
            "table" => {
                let (id, columns) = rest.split_once(' ').unwrap_or((rest, ""));
                let rows = blocks(block.body, block.line + 1, 4)?;
                let rows =
                    rows.iter().map(|row| parse::row(row.head)).collect::<Result<_>>().with_context(at)?;
                let columns = parse::columns(columns).with_context(at)?;
                out.push(Item::Table(Table { id: id.to_string(), columns, rows }));
            }
            "rule" | "errors" => {
                let production = grammar::productions(&[rest]).with_context(at)?;
                waiting.extend(production);
                if block.body.iter().all(|l| l.trim().is_empty()) {
                    continue;
                }
                let productions = std::mem::take(&mut waiting);
                out.push(match word {
                    "rule" => Item::Rule(productions, steps(block.body, block.line + 1, 4)?),
                    _ => Item::Errors(productions, errors(block.body, block.line + 1)?),
                });
            }
            _ => {
                let mut header = header(block.head).with_context(at)?;
                let (facts, body) = facts(block.body, 4).with_context(at)?;
                let first = block.line + 1 + facts.len();
                header.facts = facts;
                out.push(Item::Algorithm(header, steps(body, first, 4)?));
            }
        }
    }
    ensure!(waiting.is_empty(), "a rule without steps at the end of the clause");
    Ok(out)
}

/// The facts at the start of an item's lines, `where length(1𝔽)`, and the lines after them.
fn facts<'a, 'b>(lines: &'a [&'b str], indent: usize) -> Result<(Vec<Term>, &'a [&'b str])> {
    let start = format!("{}where ", " ".repeat(indent));
    let count = lines.iter().take_while(|line| line.starts_with(&start)).count();
    let facts = lines[..count].iter().map(|line| parse::fact(&line[start.len()..]));
    Ok((facts.collect::<Result<_>>()?, &lines[count..]))
}

fn show_facts(facts: &[Term], out: &mut String) {
    for fact in facts {
        *out += &format!("    where {}\n", print::fact(fact));
    }
}

/// Whether a built-in function is the getter or the setter of an accessor property. The standard
/// writes its name without parameters.
pub fn is_accessor(name: &str) -> bool {
    name.starts_with("get ") || name.starts_with("set ")
}

/// The header of an algorithm, from its line.
pub fn header(line: &str) -> Result<Header> {
    let (kind, rest) = KINDS
        .iter()
        .filter_map(|(kind, word, _)| Some((*kind, line.strip_prefix(word)?.strip_prefix(' ')?)))
        .next()
        .context("no such item")?;
    let (rest, skip_return_checks) = match rest.strip_suffix(" skipping return checks") {
        Some(rest) => (rest, true),
        None => (rest, false),
    };
    if kind == Kind::Function && is_accessor(rest) && !rest.contains('(') {
        let name = rest.to_string();
        let (params, facts) = (vec![], vec![]);
        return Ok(Header { kind, name, params, returns: None, receiver: None, skip_return_checks, facts });
    }
    // The name is everything up to the parameters; it can hold brackets of its own.
    let open = rest.find('(').context("no parameters")?;
    let name = rest[..open].trim_end().to_string();
    ensure!(!name.is_empty(), "no name");
    let mut parser = Parser::new(&rest[open + 1..])?;
    let Term::List(params) = parser.params()? else { bail!("no parameters") };
    let returns = match parser.take_symbol(":") {
        true => Some(parser.ty()?),
        false => None,
    };
    let receiver = match parser.take_word("for") {
        true => {
            let of = parser.ty()?;
            let alias = match parser.take_word("captures") || parser.at_end() {
                true => None,
                false => {
                    parser.keyword("as")?;
                    Some(parser.alias()?.text().to_string())
                }
            };
            Some((of, alias))
        }
        false => None,
    };
    parser.finish()?;
    Ok(Header { kind, name, params, returns, receiver, skip_return_checks, facts: vec![] })
}

/// The steps of an algorithm, from their lines at `indent`.
pub fn steps(lines: &[&str], first: usize, indent: usize) -> Result<Vec<Line>> {
    let mut out = Vec::new();
    for block in blocks(lines, first, indent)? {
        let at = || format!("line {}: `{}`", block.line, block.head);
        let (label, text) = match block.head.strip_prefix('[').and_then(|l| l.split_once("] ")) {
            Some((label, text)) if !label.starts_with('[') => (Some(label.to_string()), text),
            _ => (None, block.head),
        };
        let (step, opens) = parse::line(text).with_context(at)?;
        let body = steps(block.body, block.line + 1, indent + 2)?;
        ensure!(
            opens != body.is_empty(),
            "{} {}",
            if opens { "no steps under" } else { "steps under" },
            at()
        );
        out.push(Line { label, step, body });
    }
    Ok(out)
}

fn errors(lines: &[&str], first: usize) -> Result<Vec<Term>> {
    blocks(lines, first, 4)?
        .iter()
        .map(|block| {
            ensure!(
                block.body.iter().all(|l| l.trim().is_empty()),
                "line {}: lines under a rule",
                block.line
            );
            parse::error(block.head).with_context(|| format!("line {}: `{}`", block.line, block.head))
        })
        .collect()
}

/// A header, on one line.
pub fn show_header(header: &Header) -> String {
    let (_, word, _) = KINDS.iter().find(|(kind, ..)| *kind == header.kind).expect("every kind has a word");
    if header.kind == Kind::Function && is_accessor(&header.name) && header.params.is_empty() {
        return format!("{word} {}", header.name);
    }
    let params: Vec<String> = header.params.iter().map(print::param).collect();
    let space = if header.name.ends_with(']') && !header.name.starts_with('[') { " " } else { "" };
    let mut text = format!("{word} {}{space}({})", header.name, params.join(", "));
    if let Some(returns) = &header.returns {
        text += &format!(": {}", print::ty(returns));
    }
    if let Some((of, alias)) = &header.receiver {
        text += &format!(" for {}", print::ty(of));
        if let Some(alias) = alias {
            text += &format!(" as {alias}");
        }
    }
    if header.skip_return_checks {
        text += " skipping return checks";
    }
    text
}

/// The headings of a table's columns, ` ("Element Type", "Element Size")`.
fn columns(table: &Table) -> String {
    let columns: Vec<String> = table.columns.iter().map(|c| format!("\"{c}\"")).collect();
    if columns.is_empty() { String::new() } else { format!(" ({})", columns.join(", ")) }
}

/// Write a transcription file.
pub fn show(clauses: &[Clause]) -> String {
    let mut out = String::new();
    for clause in clauses {
        if !out.is_empty() {
            out.push('\n');
        }
        let of = clause
            .of
            .as_ref()
            .map_or(String::new(), |of| format!("{}{}", Of::words(of.adds, of.is_said), of.clause));
        out += &format!("clause {}{of}\n", clause.id);
        for item in &clause.items {
            out.push('\n');
            match item {
                Item::Grammar(productions) => {
                    out += "  grammar\n";
                    show_grammar(productions, &mut out);
                }
                Item::Extension(facts, productions) => {
                    out += "  extension\n";
                    show_facts(facts, &mut out);
                    show_grammar(productions, &mut out);
                }
                Item::Algorithm(header, steps) => {
                    out += &format!("  {}\n", show_header(header));
                    show_facts(&header.facts, &mut out);
                    print::lines(steps, 4, &mut out);
                }
                Item::Rules(name, facts) => {
                    out += &format!("  rules {name}\n");
                    show_facts(facts, &mut out);
                }
                Item::Closure(kind) => out += &format!("  closure {}\n", print::closure_kind(kind)),
                Item::Defaults(facts) => {
                    out += "  defaults\n";
                    show_facts(facts, &mut out);
                }
                Item::Constants(facts) => {
                    out += "  constants\n";
                    show_facts(facts, &mut out);
                }
                Item::Object(name, facts) => {
                    out += &format!("  object %{name}%\n");
                    show_facts(facts, &mut out);
                }
                Item::Property(path, facts, steps) => {
                    out += &format!("  property {path}\n");
                    show_facts(facts, &mut out);
                    print::lines(steps, 4, &mut out);
                }
                Item::Table(table) => {
                    out += &format!("  table {}{}\n", table.id, columns(table));
                    for row in &table.rows {
                        out += &format!("    {}\n", print::row(row));
                    }
                }
                Item::Members(members) => {
                    let of_table = members.table.as_ref();
                    let table = of_table.map_or(String::new(), |t| format!(" in {}{}", t.id, columns(t)));
                    out += &format!("  {} {}{table}\n", members.kind, members.of);
                    for (i, member) in members.all.iter().enumerate() {
                        let cells = of_table.map_or(&[][..], |table| &table.rows[i].parts()[1..]);
                        let cells: String = cells.iter().map(|c| format!(" => {}", print::expr(c))).collect();
                        out += &format!("    {}{cells}\n", print::member(member));
                    }
                }
                Item::Abstract(of, methods) => {
                    out += &format!("  abstract {of}\n");
                    for method in methods {
                        let shown = show_header(method);
                        let shown = shown.trim_start_matches("internal ").trim_start_matches("method ");
                        out += &format!("    {shown}\n");
                    }
                }
                Item::Rule(productions, steps) => {
                    show_alternatives("rule", productions, &mut out);
                    print::lines(steps, 4, &mut out);
                }
                Item::Errors(productions, errors) => {
                    show_alternatives("errors", productions, &mut out);
                    for error in errors {
                        out += &format!("    {}\n", print::error(error));
                    }
                }
            }
        }
    }
    out
}

fn show_grammar(productions: &[Production], out: &mut String) {
    for line in grammar::show_productions(productions) {
        *out += if line.is_empty() { "" } else { "    " };
        *out += &line;
        out.push('\n');
    }
}

/// One line for each alternative that shares a definition.
fn show_alternatives(word: &str, productions: &[Production], out: &mut String) {
    for line in productions.iter().flat_map(grammar::show_lines) {
        *out += &format!("  {word} {line}\n");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR3: every transcription in the repository is written the way the printer writes it,
    /// so reading and writing it changes nothing.
    #[test]
    fn printing_then_parsing_gives_the_same_data() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec-data/ecma262");
        let mut open = vec![root];
        let mut files = 0;
        while let Some(dir) = open.pop() {
            for entry in std::fs::read_dir(&dir).expect("the directory reads") {
                let path = entry.expect("the entry reads").path();
                if path.is_dir() {
                    open.push(path);
                } else if path.extension().is_some_and(|e| e == "notation") {
                    let text = std::fs::read_to_string(&path).expect("the file reads");
                    let clauses = parse(&text).unwrap_or_else(|e| panic!("{}: {e:#}", path.display()));
                    assert!(show(&clauses) == text, "{} is not as it is printed", path.display());
                    files += 1;
                }
            }
        }
        assert!(files > 100, "only {files} transcription files");
    }
}
