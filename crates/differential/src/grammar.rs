//! Writes programs. How they can be written is data (`grammar.txt`); this file chooses among the ways, and
//! knows which names are declared and what is allowed where.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use numbers::Random;

use crate::tree::{Kind, Node, Part};

const GRAMMAR: &str = include_str!("grammar.txt");

/// One line of the grammar.
struct Line {
    /// Only inside of all these things, or outside of one with `!`.
    inside: Vec<&'static str>,
    /// Taken when the program has become large enough.
    is_small: bool,
    weight: u64,
    pieces: Vec<Piece>,
    /// How deep the smallest thing is that can be written with it.
    height: usize,
}

/// A piece of a line's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Piece {
    Text(&'static str),
    One(&'static str),
    Many(&'static str),
    Enter(&'static str),
    Leave,
    /// The name this line declared as its first, second, ….
    Name(usize),
}

pub struct Grammar {
    sorts: BTreeMap<&'static str, Vec<Line>>,
}

/// Sorts that the generator writes itself.
const NAMES: [&str; 10] =
    ["let", "letobject", "letarray", "letfunction", "var", "fun", "class", "param", "count", "label"];
const OTHERS: [&str; 9] =
    ["name", "written", "filled", "changed", "deleted", "tag", "code", "valued", "nothing"];

/// Higher than anything that can be written.
const NEVER: usize = usize::MAX / 2;

fn pieces(text: &'static str) -> Result<Vec<Piece>> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find('$') {
        // `${` is JavaScript's own.
        let (before, mark) = rest.split_at(at);
        if mark.starts_with("${") {
            let (own, after) = rest.split_at(at + 2);
            found.push(Piece::Text(own));
            rest = after;
            continue;
        }
        found.push(Piece::Text(before));
        if let Some(after) = mark.strip_prefix("$$") {
            found.push(Piece::Text(&mark[..1]));
            rest = after;
            continue;
        }
        let mark = &mark[1..];
        if let Some(after) = mark.strip_prefix(']') {
            found.push(Piece::Leave);
            rest = after;
        } else if let Some(after) = mark.strip_prefix('[') {
            let (word, after) = after.split_once(']').context("`$[` without its `]`")?;
            found.push(Piece::Enter(word));
            rest = after;
        } else {
            let end = mark.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(mark.len());
            let (word, after) = mark.split_at(end);
            ensure!(!word.is_empty(), "`$` without a word");
            let (piece, after) = match (word.parse::<usize>(), after.strip_prefix('*')) {
                (Ok(number), _) => (Piece::Name(number), after),
                (_, Some(after)) => (Piece::Many(word), after),
                _ => (Piece::One(word), after),
            };
            found.push(piece);
            rest = after;
        }
    }
    found.push(Piece::Text(rest));
    found.retain(|piece| *piece != Piece::Text(""));
    Ok(found)
}

impl Grammar {
    pub fn load() -> Result<Grammar> {
        Grammar::read(GRAMMAR)
    }

    pub fn read(text: &'static str) -> Result<Grammar> {
        let mut sorts: BTreeMap<&'static str, Vec<Line>> = BTreeMap::new();
        for (i, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty() && !l.starts_with('#')) {
            let read = || -> Result<(&'static str, Line)> {
                let mut words = line.splitn(3, ' ');
                let mut next = || words.next().context("a sort, a weight and a text");
                let (sort, weight, text) = (next()?, next()?.parse()?, next()?);
                let (sort, inside) = sort.split_once('@').unwrap_or((sort, ""));
                let inside = inside.split(',').filter(|thing| !thing.is_empty()).collect();
                let (sort, is_small) = sort.strip_suffix('!').map_or((sort, false), |sort| (sort, true));
                Ok((sort, Line { inside, is_small, weight, pieces: pieces(text)?, height: NEVER }))
            };
            let (sort, line) = read().with_context(|| format!("grammar.txt, line {}: {line}", i + 1))?;
            sorts.entry(sort).or_default().push(line);
        }
        let mut grammar = Grammar { sorts };
        grammar.measure();
        for (sort, lines) in &grammar.sorts {
            ensure!(grammar.height(sort) < NEVER, "no `{sort}` ever ends");
            for word in lines.iter().flat_map(|line| &line.pieces).filter_map(Piece::sort) {
                let is_known =
                    grammar.sorts.contains_key(word) || NAMES.contains(&word) || OTHERS.contains(&word);
                ensure!(is_known, "nothing says what `{word}` is");
            }
        }
        Ok(grammar)
    }

    /// The height of the smallest thing of a sort that can be written everywhere.
    fn height(&self, sort: &str) -> usize {
        match self.sorts.get(sort) {
            Some(lines) => {
                lines.iter().filter(|l| l.inside.is_empty()).map(|l| l.height).min().unwrap_or(NEVER)
            }
            None => 0,
        }
    }

    fn measure(&mut self) {
        loop {
            let heights: BTreeMap<&str, usize> =
                self.sorts.keys().map(|sort| (*sort, self.height(sort))).collect();
            let mut has_changed = false;
            for line in self.sorts.values_mut().flatten() {
                // A few of something can be none, but then the line does nothing: it counts as if it had one.
                let holes = line.pieces.iter().filter_map(Piece::sort);
                let holes = holes.map(|word| heights.get(word).copied().unwrap_or(0));
                let height = holes.max().unwrap_or(0).saturating_add(1).min(NEVER);
                has_changed |= height != line.height;
                line.height = height;
            }
            if !has_changed {
                return;
            }
        }
    }
}

impl Line {
    /// Whether it can be taken inside of these.
    fn is_allowed(&self, flags: &BTreeSet<&str>) -> bool {
        self.inside.iter().all(|inside| match inside.strip_prefix('!') {
            Some(word) => !flags.contains(word),
            None => flags.contains(inside),
        })
    }
}

impl Piece {
    fn sort(&self) -> Option<&'static str> {
        match self {
            Piece::One(word) | Piece::Many(word) => Some(word),
            _ => None,
        }
    }
}

/// The names that are most of the time taken where a sort is needed, by their first letters.
fn fitting(sort: &str) -> &'static [char] {
    match sort {
        "object" => &['o', 'u', 'v'],
        "array" | "iterable" => &['l', 'm', 'n'],
        "function" => &['f', 'g', 'h', 'j', 'k'],
        "constructor" => &['A', 'B', 'C'],
        _ => &[],
    }
}

/// What a sort is for the one who makes a program smaller.
fn kind(sort: &str) -> Kind {
    match sort {
        "statement" | "top" | "setup" => Kind::Statement,
        "expression" | "number" | "string" | "boolean" | "bigint" | "symbol" | "conversion" | "object"
        | "array" | "iterable" | "function" | "constructor" | "promise" | "builtin" | "source" | "key"
        | "name" => Kind::Expression,
        _ => Kind::Other,
    }
}

/// Names a thing can declare: apart by what declares them, since `let` cannot declare what `var` has, and by
/// what they are for.
fn pool(sort: &str) -> &'static [&'static str] {
    match sort {
        "let" => &["a", "b", "c", "d"],
        "letobject" => &["o", "u", "v"],
        "letarray" => &["l", "m", "n"],
        "letfunction" => &["j", "k"],
        "var" => &["x", "y", "z"],
        "fun" => &["f", "g", "h"],
        "class" => &["A", "B", "C"],
        _ => &["p", "q", "r"],
    }
}

/// Where the generator is.
#[derive(Clone, Default)]
struct Scope {
    names: BTreeSet<String>,
    /// Those of them that are constants.
    constants: BTreeSet<String>,
    /// Names of the places around it that something in here writes to. For JavaScriptCore this scope does not declare them any more, for then they would have no value yet
    /// where they are written (known: uninitialized-before-the-value, for-of-an-uninitialized-variable).
    written: BTreeSet<String>,
    /// Names of the places around it that something in here asks for. For SpiderMonkey a pattern among its parameters does not declare them any more (known: parameter-of-a-pattern-without-a-value).
    /// For JavaScriptCore a function of this scope is not called so afterwards: it would be there from the start, and run before the variables that it writes to have a value
    /// (known: uninitialized-before-the-value, for-of-an-uninitialized-variable). Nor does the pattern of a loop declare them for it (known: name-of-a-loop-in-its-next-round).
    asked: BTreeSet<String>,
    flags: BTreeSet<&'static str>,
    /// What it was entered as.
    what: &'static str,
}

impl Scope {
    fn is_a_function(&self) -> bool {
        self.what.contains("function") || self.what.contains("arrow")
    }
}

/// What of the place around it holds inside of a thing. A name is always seen.
fn kept(what: &str) -> &'static [&'static str] {
    if what.contains("arrow") {
        &[
            "function",
            "method",
            "proxied",
            "parented",
            "called",
            "private",
            "sloppy",
            "field",
            "nested",
            "fieldparams",
        ]
    } else if what.starts_with("class") {
        &["private"]
    } else if what.contains("function") || what.contains("method") {
        &["private", "sloppy"]
    } else if what == "code" {
        &["sloppy", "parameters", "assigned", "with"]
    } else if what == "head" {
        // What a class extends: strict code, whatever is around the class.
        &["function", "method", "private", "field", "nested", "fieldparams", "generator", "async"]
    } else {
        &[
            "function",
            "return",
            "method",
            "proxied",
            "parented",
            "called",
            "parameters",
            "evaluated",
            "assigned",
            "head",
            "with",
            "private",
            "sloppy",
            "field",
            "nested",
            "fieldparams",
            "generator",
            "async",
            "loop",
            "switch",
        ]
    }
}

/// The engines, by their profiles: which one a program is for holds everywhere in it.
const ENGINES: [&str; 3] = ["v8", "spidermonkey", "javascriptcore"];

pub struct Writer<'a> {
    grammar: &'a Grammar,
    random: Random,
    scopes: Vec<Scope>,
    /// Names that have no value yet, for what is being written declares them, each with the place of its scope.
    soon: Vec<(usize, String)>,
    /// Those of them that are in a pattern among the parameters.
    in_patterns: BTreeSet<String>,
    /// How many more things may be written that need others inside of them.
    left: usize,
    tags: usize,
    /// Whether what is declared here is a constant.
    is_constant: bool,
}

/// The deepest that things are inside of each other.
const DEEPEST: usize = 14;

impl Writer<'_> {
    /// One thing of a sort by itself, outside of any program.
    pub fn thing(grammar: &Grammar, sort: &'static str, random: Random) -> Node {
        Writer::new(grammar, random, Scope::default(), 200).write(sort, 0)
    }

    /// The program of a seed for an engine, and its mode.
    pub fn program(grammar: &Grammar, engine: &'static str, seed: u64) -> (Node, &'static str) {
        let mut random = Random(seed);
        let is_strict = random.below(2) == 0;
        let left = usize::try_from(40 + random.below(200)).unwrap_or(40);
        let mut flags = BTreeSet::from([engine]);
        if !is_strict {
            flags.insert("sloppy");
        }
        let mut writer = Writer::new(grammar, random, Scope { flags, ..Scope::default() }, left);
        (writer.write("program", 0), if is_strict { "strict" } else { "non-strict" })
    }

    fn new(grammar: &Grammar, random: Random, scope: Scope, left: usize) -> Writer<'_> {
        Writer {
            grammar,
            random,
            scopes: vec![scope],
            soon: Vec::new(),
            in_patterns: BTreeSet::new(),
            left,
            tags: 0,
            is_constant: false,
        }
    }

    fn scope(&mut self) -> &mut Scope {
        self.scopes.last_mut().expect("the outermost scope is never left")
    }

    fn write(&mut self, sort: &'static str, depth: usize) -> Node {
        // A statement gets a part of what is left, so that the first one does not take it all.
        let left = self.left;
        if sort == "statement" || sort == "top" {
            let part = left / if sort == "top" { 2 } else { 3 };
            self.left = 6 + usize::try_from(self.random.below(part as u64 + 1)).unwrap_or(0);
        }
        let share = self.left;
        self.left = self.left.saturating_sub(1);
        // `const` holds for the names of a pattern, and not for what is declared in a value inside of it.
        let is_constant = self.is_constant;
        self.is_constant &= sort.starts_with("binding");
        let node = self.fill(sort, depth);
        self.is_constant = is_constant;
        self.left = left.saturating_sub(share - self.left);
        node
    }

    fn fill(&mut self, sort: &'static str, depth: usize) -> Node {
        let grammar = self.grammar;
        let flags = &self.scopes.last().expect("the outermost scope is never left").flags;
        let lines = &grammar.sorts[sort];
        let mut allowed: Vec<&Line> = lines.iter().filter(|line| line.is_allowed(flags)).collect();
        if self.left == 0 || depth >= DEEPEST {
            let least = allowed.iter().map(|line| line.height).min().unwrap_or(0);
            let has_small = allowed.iter().any(|line| line.is_small);
            allowed.retain(|line| if has_small { line.is_small } else { line.height == least });
        }
        let mut at = self.random.below(allowed.iter().map(|line| line.weight).sum::<u64>().max(1));
        let line = allowed.iter().find(|line| {
            let is_it = at < line.weight;
            at = at.saturating_sub(line.weight);
            is_it
        });
        let line = line.expect("a sort has a line that is allowed everywhere");

        let mut parts = Vec::new();
        let mut declared: Vec<String> = Vec::new();
        let soon = self.soon.len();
        let is_in_a_pattern = ["binding", "varbinding", "parambinding"].iter().any(|of| sort.starts_with(of));
        for piece in &line.pieces {
            match *piece {
                Piece::Text(text) => {
                    parts.push(Part::Text(text.to_string()));
                    if text.ends_with("const ") {
                        self.is_constant = true;
                    } else if text.contains(['=', ';', ')']) || text == " of " || text.starts_with(" in ") {
                        self.is_constant = false;
                    }
                    // After a declaration, or its head, its names have their values. A pattern is only a part of one: what stands in parentheses there ends nothing.
                    if text.contains([';', ')', '{']) && !is_in_a_pattern {
                        for (scope, name) in self.soon.split_off(soon) {
                            self.scopes.get_mut(scope).map(|scope| scope.names.insert(name));
                        }
                    }
                }
                Piece::One(word) => parts.push(self.one(sort, word, depth + 1, &mut declared)),
                Piece::Many(word) => {
                    let most = if self.left == 0 { 1 } else { 4 };
                    let count = self.random.below(most);
                    let items = (0..count).map(|_| self.write(word, depth + 1)).collect();
                    let separator = match word {
                        "statement" | "top" | "classmember" => "\n",
                        _ => ", ",
                    };
                    parts.push(Part::Many { separator, items });
                }
                Piece::Enter(what) => self.enter(what, sort),
                Piece::Leave => self.leave(),
                Piece::Name(number) => parts.push(Part::Text(declared[number - 1].clone())),
            }
        }
        Node { kind: kind(sort), parts }
    }

    /// One thing of a sort, for a text of the sort `of`.
    fn one(&mut self, of: &str, word: &'static str, depth: usize, declared: &mut Vec<String>) -> Part {
        match word {
            "nothing" => Part::Text(String::new()),
            "tag" => {
                self.tags += 1;
                Part::Text(format!("'t{}'", self.tags))
            }
            "name" | "written" | "filled" | "changed" | "deleted" => {
                Part::One(Node::text(kind("name"), &self.name(of, word)))
            }
            "code" | "valued" => {
                self.enter("code", of);
                let items = (0..1 + self.random.below(2)).map(|_| self.write("statement", depth)).collect();
                let mut parts = vec![Part::Many { separator: "\n", items }];
                // known: value-before-a-false-if. The last statement has a value, whatever came before it.
                if word == "valued" {
                    let last = self.write("expression", depth);
                    parts.extend([Part::Text("\n".into()), Part::One(last), Part::Text(";".into())]);
                }
                self.leave();
                Part::Code(Node { kind: Kind::Other, parts })
            }
            "count" | "label" => {
                self.tags += 1;
                declared.push(format!("{}{}", if word == "count" { "i" } else { "L" }, self.tags));
                Part::Text(declared[declared.len() - 1].clone())
            }
            _ if NAMES.contains(&word) => {
                let name = self.declare(word, of);
                declared.push(name.clone());
                Part::Text(name)
            }
            // `yield` and `await` are not allowed in parameters.
            "params" | "param" => {
                let flags = self.scope().flags.clone();
                let flags_here = &mut self.scope().flags;
                flags_here.retain(|flag| *flag != "generator" && *flag != "async");
                if flags_here.contains("javascriptcore") {
                    // known: eval-in-a-parameter
                    flags_here.insert("parameters");
                    // known: arguments-inside-of-a-field
                    if flags_here.contains("infield") {
                        flags_here.insert("fieldparams");
                    }
                }
                let node = self.write(word, depth);
                self.scope().flags = flags;
                Part::One(node)
            }
            _ => Part::One(self.write(word, depth)),
        }
    }

    /// A name that this scope does not have; for `var`, which can declare one again, any, and for a function one that
    /// no scope around it has (known: function-of-a-name-around-it).
    fn declare(&mut self, sort: &str, of: &str) -> String {
        let pool = pool(sort);
        let first = usize::try_from(self.random.below(pool.len() as u64)).unwrap_or(0);
        let place = self.scopes.len() - 1;
        let has = |flag: &str| self.scopes[place].flags.contains(flag);
        // In code that is not strict, and up to the function around it.
        let is_a_variable = sort == "fun" && has("sloppy") && !has("javascriptcore");
        let around = self.scopes.iter().rposition(Scope::is_a_function).unwrap_or(0);
        let from = if is_a_variable { around } else { place };
        // known: eval-in-a-parameter. What is declared there has a name that nothing else has.
        let is_there = has("parameters") && has("evaluated") && has("javascriptcore");
        // known: name-found-again-for-the-write. Nor does what an `eval` declares in the value that a name gets, which would be another place for it.
        let is_again = has("assigned") && has("evaluated") && has("sloppy") && !has("spidermonkey");
        let is_new = (is_there || is_again) && ["var", "fun"].contains(&sort);
        // known: name-of-a-loop-in-its-next-round. What the pattern has asked for in front of it is a name of the place around the loop.
        let is_of_a_loop = self.scopes[place].what.contains("round");
        let is_taken = |name: &str| {
            self.scopes[from..].iter().any(|scope| scope.names.contains(name))
                || self.scopes[place].written.contains(name)
                || (of == "parambinding" || (sort == "fun" || is_of_a_loop) && has("javascriptcore"))
                    && self.scopes[place].asked.contains(name)
                || self.soon.iter().any(|(at, soon)| *at == place && soon == name)
        };
        let free = (0..pool.len())
            .map(|i| pool[(first + i) % pool.len()])
            .find(|name| !is_new && (sort == "var" || !is_taken(name)));
        let name = match free {
            Some(name) => name.to_string(),
            None => {
                self.tags += 1;
                format!("{}{}", pool[0], self.tags)
            }
        };
        self.soon.push((place, name.clone()));
        if of == "parambinding" {
            self.in_patterns.insert(name.clone());
        } else {
            self.in_patterns.remove(&name);
        }
        // Inside of a class its name is one.
        if self.is_constant || sort == "class" {
            self.scope().constants.insert(name.clone());
        }
        name
    }

    /// A name that has a value, for a text of the sort `of`: most of the time one that fits there. `word` says what is done to it: `written` by an assignment, `changed`
    /// by one that reads it first, or `deleted`.
    fn name(&mut self, of: &str, word: &str) -> String {
        let is_for = |engine: &str| self.scopes.last().is_some_and(|scope| scope.flags.contains(engine));
        let (is_v8, is_javascriptcore) = (is_for("v8"), is_for("javascriptcore"));
        let is_parameter = |name: &str| name.starts_with(['p', 'q', 'r']);
        let is_written = word == "written" || word == "changed";
        let is_constant = |name: &str| {
            let declares = self.scopes.iter().rev().find(|scope| scope.names.contains(name));
            declares.is_some_and(|scope| scope.constants.contains(name))
        };
        let mut all: BTreeSet<&String> = self.scopes.iter().flat_map(|scope| &scope.names).collect();
        // Now and then a declaration sees its own name, which has no value yet.
        if self.random.below(40) > 0 || is_written && is_javascriptcore {
            all.retain(|name| !self.soon.iter().any(|(_, soon)| soon == *name));
        }
        // known: name-of-a-loop-in-its-next-round. Nor does such a pattern ask for a name that it has itself, for only in any other one it has no value then.
        if is_javascriptcore {
            let is_of_a_loop = |name: &str| {
                let mut soon = self.soon.iter().filter(|(_, soon)| soon == name);
                soon.any(|(place, _)| {
                    self.scopes.get(*place).is_some_and(|scope| scope.what.contains("round"))
                })
            };
            all.retain(|name| !is_of_a_loop(name));
        }
        // known: parameter-of-a-pattern-without-a-value. What comes later in the function can be what makes it `undefined`.
        if is_for("spidermonkey") {
            let is_early = |name: &str| self.soon.iter().any(|(_, soon)| soon == name);
            all.retain(|name| !(self.in_patterns.contains(*name) && is_early(name)));
        }
        // A `switch` can go past a declaration, and then its name has no value.
        if is_written && is_javascriptcore {
            all.retain(|name| {
                let declares = self.scopes.iter().rev().find(|scope| scope.names.contains(*name));
                !declares.is_some_and(|scope| scope.flags.contains("switch"))
            });
        }
        let is_a_variable = |name: &str| name.starts_with(['x', 'y', 'z', 'f', 'g', 'h']);
        // known: with-reads-before-it-writes. Names of a `var` and of a function are written as they should be.
        // known: name-found-again-for-the-write. One in a pattern is looked for when its value is there, and what a `with` has can be something else by then.
        if is_javascriptcore && matches!(word, "written" | "filled") {
            all.retain(|name| {
                let inside = || self.scopes.iter().rev().take_while(|scope| !scope.names.contains(*name));
                let is_in = |what: &str| inside().any(|scope| scope.what.split(' ').any(|word| word == what));
                !is_in("with") || word == "written" && (is_a_variable(name) || !is_in("code"))
            });
        }
        // known: name-found-again-for-the-write. A variable of an `eval` can be deleted, and so can what a `with` has, also while it gets its value.
        if word == "deleted" && !is_for("spidermonkey") {
            all.retain(|name| {
                let mut inside = self.scopes.iter().rev().take_while(|scope| !scope.names.contains(*name));
                let declares = self.scopes.iter().rev().find(|scope| scope.names.contains(*name));
                !(is_a_variable(name) && declares.is_some_and(|scope| scope.flags.contains("evaluated")))
                    && !inside.any(|scope| scope.what.contains("with"))
            });
        }
        match word {
            // known: constant-before-the-value, constant-that-is-not-assigned
            "changed" if !is_v8 => all.retain(|name| {
                let inside = || self.scopes.iter().rev().take_while(|scope| !scope.names.contains(*name));
                let is_from_a_function = inside().any(Scope::is_a_function);
                let is_looked_for = inside().any(|scope| scope.what == "code" || scope.what.contains("with"));
                // JavaScriptCore finds it first where the function itself has the constant, and SpiderMonkey where it looks for the name when the program runs.
                let is_known = match is_javascriptcore {
                    true => !is_from_a_function && !is_looked_for,
                    false => is_from_a_function || is_looked_for,
                };
                !is_constant(name) || !is_known
            }),
            // known: delete-of-a-parameter. An arrow function has no `arguments` that could be kept.
            "deleted" if is_javascriptcore => all.retain(|name| {
                let declares = self.scopes.iter().rev().find(|scope| scope.names.contains(*name));
                !is_parameter(name) || declares.is_some_and(|scope| scope.what.contains("arrow"))
            }),
            _ => {}
        }
        let fits: Vec<&String> = all.iter().filter(|name| name.starts_with(fitting(of))).copied().collect();
        let names: Vec<&String> =
            if !fits.is_empty() && self.random.below(6) > 0 { fits } else { all.into_iter().collect() };
        let at = usize::try_from(self.random.below(names.len().max(1) as u64)).unwrap_or(0);
        // When there is none, something that is there everywhere.
        let name = names.get(at).map_or("undefined".to_string(), |name| name.to_string());
        let is_for_v8 = is_for("v8");
        for scope in self.scopes.iter_mut().rev().take_while(|scope| !scope.names.contains(&name)) {
            if is_written && is_javascriptcore {
                scope.written.insert(name.clone());
            }
            if !is_for_v8 {
                scope.asked.insert(name.clone());
            }
        }
        name
    }

    fn leave(&mut self) {
        self.scopes.pop();
        let place = self.scopes.len();
        self.soon.retain(|(at, _)| *at < place);
    }

    /// Go into a thing that a text of the sort `of` begins.
    fn enter(&mut self, what: &'static str, of: &str) {
        let mut scope = Scope::default();
        let kept = kept(what);
        let is_in = |place: &str| self.scopes.last().is_some_and(|scope| scope.flags.contains(place));
        // A function in the initializer of a field, or a method of an object there; a method of a class when the class is in one.
        let is_in_a_field = match of {
            "classmember" | "classrest" => is_in("nested"),
            _ => is_in("field") || is_in("fieldparams"),
        };
        if is_in_a_field && what.contains("function") {
            scope.flags.insert("infield");
        }
        if what.starts_with("class") && (is_in("field") || is_in("fieldparams") || is_in("nested")) {
            scope.flags.insert("nested");
        }
        let holds = |flag: &&str| kept.contains(flag) || ENGINES.contains(flag);
        scope.flags.extend(self.scope().flags.iter().copied().filter(holds));
        for word in what.split(' ') {
            match word {
                "function" | "arrow" => drop(scope.flags.insert("return")),
                // What is written there and in no function is in the initializer of a field.
                "class" => scope.flags.extend(["private", "method", "field"]),
                _ => {}
            }
            match word {
                "code" => drop(scope.flags.insert("evaluated")),
                "arrow" | "block" | "class" => {}
                _ => drop(scope.flags.insert(word)),
            }
        }
        scope.what = what;
        self.scopes.push(scope);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6: the same seed writes the same program, another seed another one, and every name in the
    /// grammar is one that something writes.
    #[test]
    fn programs_depend_on_the_seed_only() {
        let grammar = Grammar::load().unwrap();
        let program = |seed| Writer::program(&grammar, "v8", seed).0.to_string();
        assert_eq!(program(7), program(7));
        let all: BTreeSet<String> = (0..50).map(program).collect();
        assert!(all.len() > 40, "{} programs of 50 seeds", all.len());
        assert!((0..500).all(|seed| program(seed).len() < 100_000));
    }

    /// spec 004 FR6: what is declared in a block is a name there and not around it, or a program would write to one that is declared later.
    #[test]
    fn names_stay_in_their_block() {
        let is_open = |line: &Line| {
            let (mut braces, mut scopes) = (0, 0);
            line.pieces.iter().any(|piece| {
                match piece {
                    Piece::Text(text) => {
                        braces += text.matches(['{', '[']).count();
                        braces = braces.saturating_sub(text.matches(['}', ']']).count());
                    }
                    Piece::Enter(_) => scopes += 1,
                    Piece::Leave => scopes -= 1,
                    _ => {}
                }
                let declares = matches!(piece, Piece::One(word) if word.starts_with("let") || ["class", "fun"].contains(word));
                declares && braces > 0 && scopes == 0
            })
        };
        let wrong = |text| {
            let grammar = Grammar::read(text).unwrap();
            let lines = ["program", "setup", "top", "statement"]
                .into_iter()
                .filter_map(|sort| grammar.sorts.get(sort));
            lines.flatten().filter(|line| is_open(line)).count()
        };
        assert_eq!(wrong(GRAMMAR), 0);
        assert_eq!(wrong("program 1 { let $let = 1; }\n"), 1);
        assert_eq!(wrong("program 1 { $[block]let $let = 1; $] }\n"), 0);
    }

    /// spec 004 FR6: what the grammar calls is there. Without it a program would throw the same ReferenceError on all sides, and a search would say that nothing differs.
    #[test]
    fn what_programs_call_is_there() {
        let called = |text: &str| -> BTreeSet<String> {
            let is_word = |c: char| c.is_ascii_alphanumeric() || "_$#.".contains(c);
            let calls =
                text.match_indices('(').filter_map(|(at, _)| text[..at].rsplit(|c| !is_word(c)).next());
            // What is spread has three dots in front of it, which are no part of its name.
            let calls = calls.map(|name| name.trim_start_matches("..."));
            let is_name = |name: &&str| {
                name.starts_with(|c: char| c.is_ascii_lowercase()) && !name.contains(['.', '#', '$'])
            };
            calls.filter(is_name).map(str::to_string).collect()
        };
        let there = |text: &str| -> BTreeSet<String> {
            let names = text
                .lines()
                .filter_map(|line| Some(line.strip_prefix("function ")?.split_once('(')?.0.to_string()));
            names.collect()
        };
        // Words of the language, functions that it has, and the methods and parameters that a line has itself.
        let own = "async await b c catch constructor decodeURIComponent each encodeURIComponent eval for function get if m parseFloat parseInt reject resolve super switch typeof while with yield";
        let missing = |text: &str| -> Vec<String> {
            let there = there(&format!("{}\n{}", crate::PRELUDE, crate::WRITTEN));
            called(text)
                .into_iter()
                .filter(|name| !there.contains(name) && !own.split(' ').any(|own| own == name))
                .collect()
        };
        assert_eq!(missing(GRAMMAR), [""; 0]);
        assert_eq!(missing("expression 1 nowhere($expression)\n"), ["nowhere"]);
        let unused: Vec<String> =
            there(crate::WRITTEN).into_iter().filter(|name| !called(GRAMMAR).contains(name)).collect();
        assert_eq!(unused, [""; 0], "nothing of `written.js` is there for nobody");
    }

    /// spec 004 FR6: a mistake in the grammar is found when it is read.
    #[test]
    fn a_wrong_grammar_is_refused() {
        assert!(Grammar::read("program 1 $thing*\nthing 1 a\n").is_ok());
        for (text, why) in [
            ("program 1 $thing\n", "nothing says what `thing` is"),
            ("program 1 $program\n", "no `program` ever ends"),
            ("program 1 $a\na@b 1 x\n", "no `a` ever ends"),
            ("program x y\n", "line 1"),
            ("program 1 $[function\n", "line 1"),
        ] {
            let refused = format!("{:#}", Grammar::read(text).err().unwrap());
            assert!(refused.contains(why), "{refused}");
        }
    }

    /// How many of the programs of 2,000 seeds are as wanted.
    fn count(grammar: &'static str, engine: &'static str, wanted: impl Fn(&str) -> bool) -> usize {
        let grammar = Grammar::read(grammar).unwrap();
        let program = |seed| Writer::program(&grammar, engine, seed).0.to_string();
        (0..2000).map(program).filter(|text| wanted(text)).count()
    }

    /// spec 004 FR6: for JavaScriptCore, in which the names in the head of a loop keep the value of the round before, a default in the pattern of a loop asks for no name that the pattern has itself.
    #[test]
    fn a_loop_asks_for_no_name_of_its_head() {
        // name-of-a-loop-in-its-next-round. A default in the pattern of a declaration asks for one now and then, and so does one of a loop for the other engines.
        let asks_for_its_own = |around: &'static str, engine| {
            let text =
                format!("program 1 let $let = 1; {around}\nbinding 1 {{ a: $let = $name, b: $let }}\n");
            count(text.leak(), engine, |text| {
                let pattern = text.split("{ a: ").nth(1).expect("a pattern");
                let (first, rest) = pattern.split_once(" = ").expect("a default");
                let (asked, rest) = rest.split_once(", b: ").expect("a second name");
                [first, rest.split(' ').next().expect("a name")].contains(&asked)
            })
        };
        let (of_a_loop, declared) =
            ("for (const $[block round]$binding of []) {}$]", "{ $[block]const $binding = {};$] }");
        assert!(asks_for_its_own(of_a_loop, "v8") > 0 && asks_for_its_own(declared, "javascriptcore") > 0);
        assert_eq!(asks_for_its_own(of_a_loop, "javascriptcore"), 0);
    }

    /// spec 004 FR6: a program leaves out what its engine is known to do otherwise. SpiderMonkey and JavaScriptCore look at a constant before the value that is to change
    /// it, and JavaScriptCore at a name that has no value yet; it refuses `arguments` in the parameters of a function in a field, but not in those of a method of the class.
    #[test]
    fn known_departures_are_not_written() {
        // constant-before-the-value, constant-that-is-not-assigned. A constant is read first: JavaScriptCore finds it before that in the function that has it, and SpiderMonkey where it looks for its name.
        let changes = |around: &'static str, engine| {
            let text = format!("program 1 {{ $[block]const $let = 1; {around}$] }}\n");
            count(text.leak(), engine, |text| !text.contains("undefined +="))
        };
        let (here, inside, looked_for) = (
            "$changed += 1;",
            "() => { $[arrow]$changed += 1;$] }",
            "with ({}) { $[block with]$changed += 1;$] }",
        );
        let how = |around| ["v8", "spidermonkey", "javascriptcore"].map(|engine| changes(around, engine) > 0);
        assert_eq!(how(here), [true, true, false]);
        assert_eq!(how(inside), [true, false, true]);
        assert_eq!(how(looked_for), [true, false, true]);

        // uninitialized-before-the-value, for-of-an-uninitialized-variable. A block that writes to a name of the place around it does not declare it afterwards.
        let after = "program 1 let $let = 1; { $[block]$written = 1; let $let = 1; let $let = 2;$] }\n";
        let declares_it = |text: &str| {
            let inside = text.split_once("{ ").expect("a block").1;
            inside.contains(&format!("let {} ", inside.split(' ').next().expect("a name")))
        };
        assert!(count(after, "v8", declares_it) > 0);
        assert_eq!(count(after, "javascriptcore", declares_it), 0);

        // Nor is a name written that a `switch` declares: the case before it can be another one.
        let switch =
            "program 1 let $let = 1; switch (1) { $[switch]case 0: let $let = 1; case 1: $written = 1;$] }\n";
        let writes_to_it = |text: &str| {
            let inside = text.split_once("case 0: let ").expect("a declaration").1;
            inside.contains(&format!("case 1: {} =", inside.split(' ').next().expect("a name")))
        };
        assert!(count(switch, "v8", writes_to_it) > 0);
        assert_eq!(count(switch, "javascriptcore", writes_to_it), 0);
        assert!(count(switch, "javascriptcore", |text| !text.contains("undefined =")) > 0);

        // The value of a declaration does not write to its name.
        let inside = "program 1 let $let = 1; { $[block]let $let = ($written = 2);$] }\n";
        let writes_its_own = |text: &str| {
            ["a", "b", "c", "d"].iter().any(|name| text.contains(&format!("let {name} = ({name} =")))
        };
        assert!(count(inside, "v8", writes_its_own) > 0);
        assert_eq!(count(inside, "javascriptcore", writes_its_own), 0);

        // A name of a pattern has no value before all of it has, also behind a default in parentheses.
        let pattern = "program 1 function $fun() {} let { a: $binding = $source } = {};\n\
                       binding 1 [$let = same(0), ...$let]\nsource 1 function () { $[function]$written = 1;$] }\n";
        let writes_to_one = |text: &str| {
            let (pattern, source) = text.split_once(" = function ").expect("a source");
            let name = source.split("{ ").nth(1).and_then(|inside| inside.split(' ').next()).expect("a name");
            pattern.contains(&format!("[{name} = ")) || pattern.contains(&format!("...{name}]"))
        };
        assert!(count(pattern, "javascriptcore", |text| text.contains("{ f = 1; }")) > 0);
        assert_eq!(count(pattern, "javascriptcore", writes_to_one), 0);

        // A function gets no name that was called before in its place: it would be there from the start, and write to what has no value yet.
        let called = "program 1 function $fun() {} { $[block]let $let = $name(); function $fun() { $[function]$written = 1;$] }$] }\n";
        let calls_it = |text: &str| {
            ["f", "g", "h"].iter().any(|name| text.contains(&format!("= {name}(); function {name}(")))
        };
        assert!(count(called, "spidermonkey", calls_it) > 0);
        assert_eq!(count(called, "javascriptcore", calls_it), 0);
        assert!(count(called, "javascriptcore", |text| text.contains("(); function ")) > 0);

        // arguments-inside-of-a-field. `f` is a function in a field, `m` a method of the class, and `n` one of a class in a field.
        let field = "program 1 class A { $[class]$classmember$] }\n\
                     classmember 1 f = $value;\nvalue 1 function ($[function]$params) {}$]\n\
                     classmember 1 m($[method function]$params) {}$]\n\
                     classmember 1 c = class { $[class]n($[method function]$params) {}$]$] };\n\
                     params 1 $e\ne 1 any\ne@fieldparams 9 in\ne@!fieldparams 9 out\n";
        let refused = |text: &str| text.contains("function (in)") || text.contains("n(in)");
        let taken = |text: &str| text.contains("function (out)") || text.contains("n(out)");
        assert!(count(field, "javascriptcore", refused) > 0 && count(field, "v8", taken) > 0);
        assert_eq!((count(field, "javascriptcore", taken), count(field, "v8", refused)), (0, 0));
        assert!(count(field, "javascriptcore", |text| text.contains("m(out)")) > 0);
        assert_eq!(count(field, "javascriptcore", |text| text.contains("m(in)")), 0);

        // parameter-of-a-pattern-without-a-value. A name of a pattern among the parameters is not asked for before it has a value, whoever asks; one without a pattern around it is.
        let early = |list: &'static str, asks: &'static str| {
            let text = format!(
                "program 1 (function ($[function]$param) {{ return function ($[function]{list}) {{}}$]; }}$])(1);\nparambinding 1 [$param = $asks]\nasks 1 {asks}\n"
            );
            let text: &'static str = text.leak();
            ["v8", "spidermonkey"].map(|engine| {
                count(text, engine, |text| {
                    ["p", "q", "r"].iter().any(|name| {
                        let list = text.split_once("return function (").expect("a function").1;
                        list.contains(&format!("{name} = {name}]"))
                            || list.contains(&format!("{name} = () => {name}"))
                    })
                }) > 0
            })
        };
        assert_eq!(early("$parambinding", "() => $[arrow]$name$]"), [true, false]);
        assert_eq!(early("$parambinding", "$name"), [true, false]);
        // Nor does a pattern declare a name that a key in it has asked for, of a place around it.
        let key = "program 1 (function ($[function]$param) { return function ($[function]$parambinding) {}$]; }$])(1);\nparambinding 1 { [$name]: $param }\n";
        let has_it =
            |text: &str| ["p", "q", "r"].iter().any(|name| text.contains(&format!("[{name}]: {name}")));
        assert_eq!(["v8", "spidermonkey"].map(|engine| count(key, engine, has_it) > 0), [true, false]);
        assert_eq!(early("$param = () => $[arrow]$name$]", "$name"), [true, true]);

        // with-reads-before-it-writes. In a `with` and an `eval`, a name of a `let` around both is not written, and one of a `var` is.
        let writes = |text: String, engine: &'static str| {
            let text: &'static str = format!("{text}\ninner 1 $written = 1;\n").leak();
            count(text, engine, |text| !text.contains("undefined =")) > 0
        };
        let how = |text: &str| ["v8", "javascriptcore"].map(|engine| writes(text.to_string(), engine));
        assert_eq!(
            how("program 1 let $let = 1; eval($code)\nstatement 1 with (o) { $[block with]$inner$] }"),
            [true, false]
        );
        assert_eq!(
            how("program 1 let $let = 1; with (o) { $[block with]eval($code)$] }\nstatement 1 $inner"),
            [true, false]
        );
        assert_eq!(
            how("program 1 var $var = 1; eval($code)\nstatement 1 with (o) { $[block with]$inner$] }"),
            [true, true]
        );
        assert_eq!(
            how("program 1 let $let = 1; eval($code)\nstatement 1 { $[block]$inner$] }"),
            [true, true]
        );
        assert_eq!(how("program 1 let $let = 1; with (o) { $[block with]$inner$] }"), [true, true]);

        // name-found-again-for-the-write. An `eval` in the value that a name gets declares names that nothing else has, and one in a function there or without a name takes any.
        let has_two = |inside: &'static str| {
            let text = format!(
                "program 1 $only\nonly@sloppy 1 var $var = 1; (function () {{ $[function]{inside}$] }})();\nonly@!sloppy 1 strict\nonly! 1 none\n\
                 e 1 eval($code)\ne! 1 2\nstatement 1 var $var = 5;\nstatement 1 {{ $[block]var $var = 5;$] }}\n"
            );
            let text: &'static str = text.leak();
            ["v8", "spidermonkey", "javascriptcore"].map(|engine| {
                count(text, engine, |text| {
                    ["x", "y", "z"].iter().any(|name| text.contains(&format!("var {name} = 5")))
                }) > 0
            })
        };
        assert_eq!(has_two("x = $[assigned]$e$];"), [false, true, false]);
        assert_eq!(has_two("x = $[assigned](() => $[arrow]$e$])()$];"), [true, true, true]);
        assert_eq!(has_two("$e;"), [true, true, true]);
        // Nor is a variable of an `eval` deleted.
        let deletes = |text: &'static str| {
            ["v8", "spidermonkey", "javascriptcore"].map(|engine| {
                count(text, engine, |text| {
                    ["x", "y", "z"].iter().any(|name| text.contains(&format!("delete {name};")))
                }) > 0
            })
        };
        assert_eq!(
            deletes("program 1 eval($code)\nstatement 1 { $[block]var $var = 1; delete $deleted;$] }\n"),
            [false, true, false]
        );
        assert_eq!(deletes("program 1 { $[block]var $var = 1; delete $deleted;$] }\n"), [true, true, true]);
        let of_a_with =
            "program 1 { $[block]var $var = 1; with (o) { $[block with]delete $deleted;$] }$] }\n";
        assert_eq!(deletes(of_a_with), [false, true, false]);
        // For JavaScriptCore a pattern in a `with` writes to no name from around it.
        let fills = |text: &str| {
            let text: &'static str = format!("{text}\ninner 1 [$filled] = [];\n").leak();
            ["v8", "spidermonkey", "javascriptcore"]
                .map(|engine| count(text, engine, |text| !text.contains("[undefined]")) > 0)
        };
        assert_eq!(
            fills("program 1 let $let = 1; with (o) { $[block with](() => { $[arrow]$inner$] })()$] }"),
            [true, true, false]
        );
        assert_eq!(fills("program 1 with (o) { $[block with]let $let = 1; $inner$] }"), [true, true, true]);
        assert_eq!(fills("program 1 let $let = 1; { $[block]$inner$] }"), [true, true, true]);

        // sloppy-eval-in-the-head-of-a-class. There is no `eval` in what a class extends, but in a function there, and everywhere else.
        let head = "program 1 class A extends $[head]$e$] { $[class]m = $e;$] }\ne 1 (() => { $[arrow]$x$] })()\ne 1 $x\nx@!head 1 eval\nx@head 1 refused\nx! 1 small\n";
        let has = |text: &str| count(head, "javascriptcore", |program| program.contains(text)) > 0;
        assert_eq!(
            ["extends eval", "extends refused", "extends (() => { eval", "m = eval", "m = refused"].map(has),
            [false, true, true, true, false]
        );

        // eval-in-a-parameter. An `eval` in a parameter declares names that nothing else has, and one in the body takes any.
        let declares = |at: &'static str| {
            let text = format!(
                "program 1 let $let = 1; {{ $[block]function $fun($[function]{at}$] }}\nparams 1 p = eval($code)\nstatement 1 var $var = 1;\n"
            );
            let text: &'static str = text.leak();
            ["v8", "javascriptcore"].map(|engine| {
                count(text, engine, |text| {
                    ["x", "y", "z"].iter().any(|name| text.contains(&format!("var {name} ")))
                }) > 0
            })
        };
        assert_eq!(declares("$params) { }"), [true, false]);
        assert_eq!(declares("p) { eval($code); }"), [true, true]);

        // delete-of-a-parameter. A parameter of a function is not deleted, for JavaScriptCore does that once `arguments` is kept somewhere; one of an arrow function is.
        let deletes = |function: &'static str| {
            let text = format!("program 1 let $let = 1; ({function})(2);\nparams 1 $param\n");
            let text: &'static str = text.leak();
            ["v8", "javascriptcore"].map(|engine| {
                count(text, engine, |text| {
                    ["p", "q", "r"].iter().any(|name| text.contains(&format!("delete {name};")))
                }) > 0
            })
        };
        assert_eq!(deletes("function ($[function]$params) { delete $deleted; }$]"), [true, false]);
        assert_eq!(deletes("($[arrow]$params) => { delete $deleted; }$]"), [true, true]);

        // A function in a block has the name of none in a block around it, up to the function that both are in, where V8 and SpiderMonkey make a variable of it.
        let functions = |between: &'static str, engine| {
            let (open, close) = between.split_once('.').expect("what is around");
            let text = format!(
                "program 1 {{ $[block]function $fun() {{ }} {open}{{ $[block]function $fun() {{ }}$] }}{close}$] }}\n"
            );
            count(text.leak(), engine, |text| {
                ["f", "g", "h"].iter().any(|name| text.matches(&format!("function {name}(")).count() == 2)
            }) > 0
        };
        let how = |between| ["v8", "spidermonkey", "javascriptcore"].map(|engine| functions(between, engine));
        assert_eq!(how("."), [true, true, true], "in strict code");
        assert_eq!(how("(() => { $[arrow].$] })();"), [true, true, true]);
        // The same in code that is not strict: only a function between them keeps the names apart there.
        let sloppy = |between: &'static str, engine: &'static str| {
            let (open, close) = between.split_once('.').expect("what is around");
            let text = format!(
                "program 1 $only\nonly@sloppy 1 {{ $[block]function $fun() {{ }} {open}{{ $[block]function $fun() {{ }}$] }}{close}$] }}\nonly@!sloppy 1 strict\nonly! 1 none\n"
            );
            let has_two = |text: &str| {
                ["f", "g", "h"].iter().any(|name| text.matches(&format!("function {name}(")).count() == 2)
            };
            count(text.leak(), engine, has_two) > 0
        };
        let how = |between| ["v8", "spidermonkey", "javascriptcore"].map(|engine| sloppy(between, engine));
        assert_eq!(how("."), [false, false, true]);
        assert_eq!(how("(() => { $[arrow].$] })();"), [true, true, true]);

        // `super` is asked for in a constructor, but for one whose class extends a Proxy in JavaScriptCore. An arrow function in there is in it, too, and a function there is not.
        let proxied = "program 1 class A extends B { $[class]constructor($[method function proxied]) { $e; }$]$] }\n\
                       e 1 $x\ne 1 ($[arrow]) => $x$]\ne 1 function ($[function]) { $x; }$]\nx@proxied 1 in\nx@!proxied 1 out\nx! 1 any\n";
        let seen = |wanted: fn(&str) -> bool| count(proxied, "v8", wanted);
        assert!(seen(|text| text.contains("{ in; }")) > 0 && seen(|text| text.contains("=> in")) > 0);
        assert!(seen(|text| text.contains("{ out; }; }")) > 0);
        assert_eq!(seen(|text| text.contains("=> out") || text.contains("function () { in")), 0);
    }

    #[test]
    fn lines_are_taken_apart() {
        use Piece::*;
        assert_eq!(
            pieces("a$[loop]$b* `${$c}` $1$]").unwrap(),
            [Text("a"), Enter("loop"), Many("b"), Text(" `${"), One("c"), Text("}` "), Name(1), Leave]
        );
    }
}
