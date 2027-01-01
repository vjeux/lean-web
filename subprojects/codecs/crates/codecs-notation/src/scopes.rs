//! What the names in the functions of a text are: which variables stay for what comes later and which are of one function, and how many
//! levels of indices each has.
//!
//! The texts say the first by how a name is written: a variable that begins with a capital letter, and every syntax element, is there for
//! all that follows. The second follows from how a variable is used. Everything that is found here is checked again where a program is
//! linked (`Codecs.Notation.Link`), which refuses a function whose names do not fit.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};

use crate::tree::{Expr, Function, Stmt};

/// A function of a text, or a process that its words describe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Routine {
    pub section: String,
    pub function: Function,
    /// How many statements at its beginning the pseudo-code does not have: they are what the words say.
    pub first: usize,
    /// The variables that a process has for a result, by the order in which the words give them.
    pub outputs: Vec<String>,
    /// What the words call a variable of the process, although a syntax element has the same name.
    pub own: BTreeSet<String>,
    pub kind: Kind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The text writes it as a function.
    Code,
    /// Its words describe a process. The functions that are defined beside it see its variables.
    Process,
    /// How a syntax element is read as a symbol. It sees the variables of the function that reads the element.
    Symbol,
}

/// What a text has beside its functions.
pub struct Names<'a> {
    /// The tables, with the number of their sizes.
    pub tables: BTreeMap<&'a str, usize>,
    pub constants: BTreeSet<&'a str>,
    /// What is the same as another function: a call that starts a process.
    pub calls: BTreeMap<&'a str, &'a str>,
    /// Variables that all see although their names begin with a small letter.
    pub everywhere: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Variable {
    pub name: String,
    pub levels: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub variable: Variable,
    /// Whether what the function writes there stays with the caller.
    pub is_reference: bool,
}

/// The variables of a function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scope {
    pub parameters: Vec<Parameter>,
    pub locals: Vec<Variable>,
    /// Those of the process beside it, with the names that they have for everybody.
    pub outer: Vec<(String, String)>,
    /// What it gives back: a number (0) or an array.
    pub gives: Option<usize>,
}

#[derive(Debug, Default)]
pub struct Scopes {
    pub shared: Vec<Variable>,
    /// In the order of the functions.
    pub all: Vec<Scope>,
    /// What does not fit, for each function with why.
    pub problems: Vec<String>,
    /// Variables for all that nobody writes, each with a function that reads it.
    pub unwritten: BTreeMap<String, String>,
}

/// The functions that are there without a text, with the number of their arguments.
const BUILT_IN: &[(&str, usize)] = &[
    ("Abs", 1),
    ("Min", 2),
    ("Max", 2),
    ("read_bit", 0),
    ("bit_at", 1),
    ("get_position", 0),
    ("advance", 1),
    ("show", 0),
    (LENGTH, 1),
    (WITHOUT_COUNTS, 1),
];

/// The arrays of probabilities with zero in their last places, where they count.
const WITHOUT_COUNTS: &str = "without_counts";

/// How many items an array has.
const LENGTH: &str = "length";

pub fn is_built_in(name: &str) -> bool {
    BUILT_IN.iter().any(|(own, _)| *own == name)
}

/// How a name is used in a function.
#[derive(Clone, Copy, Debug, Default)]
struct Use {
    is_read: bool,
    is_written: bool,
}

/// The names of a function with their uses, in the order in which they come.
fn uses(function: &Function, references: &BTreeMap<String, BTreeSet<usize>>) -> Vec<(String, Use)> {
    let mut all: Vec<(String, Use)> = Vec::new();
    let mut add = |name: &str, is_written: bool| {
        let at = all.iter().position(|(own, _)| own == name).unwrap_or_else(|| {
            all.push((name.to_string(), Use::default()));
            all.len() - 1
        });
        all[at].1.is_read |= !is_written;
        all[at].1.is_written |= is_written;
    };
    // What is written has a name, and indices that are read.
    fn place(own: &Expr, add: &mut dyn FnMut(&str, bool), references: &BTreeMap<String, BTreeSet<usize>>) {
        match own {
            Expr::Name(name) => add(name, true),
            Expr::At(array, index) => {
                place(array, add, references);
                read(index, add, references);
            }
            other => read(other, add, references),
        }
    }
    fn read(own: &Expr, add: &mut dyn FnMut(&str, bool), references: &BTreeMap<String, BTreeSet<usize>>) {
        match own {
            Expr::Number(_) => {}
            Expr::Name(name) => add(name, false),
            Expr::Paren(a) | Expr::Before(_, a) | Expr::There(a) | Expr::Every(a) | Expr::Of(_, a) => {
                read(a, add, references)
            }
            Expr::After(a, _) => {
                place(a, add, references);
                read(a, add, references);
            }
            Expr::At(a, b) | Expr::Between(_, a, b) => {
                read(a, add, references);
                read(b, add, references);
            }
            Expr::Set(to, from) => {
                read(from, add, references);
                place(to, add, references);
            }
            Expr::Choice(a, b, c) => [a, b, c].into_iter().for_each(|one| read(one, add, references)),
            Expr::List(all, _) => all.iter().for_each(|one| read(one, add, references)),
            Expr::Call(name, all) => given(name, all, add, references),
        }
    }
    fn given(
        name: &str,
        all: &[Expr],
        add: &mut dyn FnMut(&str, bool),
        references: &BTreeMap<String, BTreeSet<usize>>,
    ) {
        for (at, one) in all.iter().enumerate() {
            read(one, add, references);
            if references.get(name).is_some_and(|own| own.contains(&at)) {
                place(one, add, references);
            }
        }
    }
    let mut look = |step: &Stmt| match step {
        Stmt::Read(element, how) => {
            how.iter().for_each(|how| read(how, &mut add, references));
            place(element, &mut add, references);
        }
        Stmt::Set(to, mark, from) => {
            read(from, &mut add, references);
            place(to, &mut add, references);
            if mark != "=" {
                read(to, &mut add, references);
            }
        }
        Stmt::Forget(own) => place(own, &mut add, references),
        Stmt::Copy(to, from) => {
            read(from, &mut add, references);
            place(to, &mut add, references);
        }
        Stmt::Invoke(process, inputs, outputs) => {
            given(process, inputs, &mut add, references);
            outputs.iter().for_each(|own| place(&own.to, &mut add, references));
        }
        other => other.expressions().into_iter().for_each(|own| read(own, &mut add, references)),
    };
    function.body.iter().for_each(|step| step.walk(&mut look));
    all
}

/// The arrays that a function writes to although they are parameters, by their places. A parameter that a function only gives a new value as a
/// whole is a variable of its own.
fn references(routines: &[Routine], calls: &BTreeMap<&str, &str>) -> BTreeMap<String, BTreeSet<usize>> {
    let mut all: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    loop {
        let mut next = all.clone();
        for own in routines {
            let mut add = |to: &Expr| {
                if let Some(base) = to.base()
                    && let Some(at) = own.function.parameters.iter().position(|name| name == base)
                {
                    next.entry(own.function.name.clone()).or_default().insert(at);
                }
            };
            let given = |name: &str, inputs: &[Expr], add: &mut dyn FnMut(&Expr)| {
                let places = all.get(name).into_iter().flatten();
                places.filter_map(|&at| inputs.get(at)).for_each(&mut *add);
            };
            let mut look = |step: &Stmt| {
                match step {
                    Stmt::Set(to @ Expr::At(..), ..)
                    | Stmt::Copy(to @ Expr::At(..), _)
                    | Stmt::Read(to @ Expr::At(..), _) => add(to),
                    Stmt::Invoke(process, inputs, outputs) => {
                        given(process, inputs, &mut add);
                        outputs
                            .iter()
                            .filter(|own| matches!(own.to, Expr::At(..)))
                            .for_each(|own| add(&own.to));
                    }
                    _ => {}
                }
                for own in step.expressions() {
                    own.walk(&mut |one| match one {
                        Expr::Call(name, inputs) => given(name, inputs, &mut add),
                        Expr::After(to, _) | Expr::Set(to, _) if matches!(**to, Expr::At(..)) => add(to),
                        _ => {}
                    });
                }
            };
            own.function.body.iter().for_each(|step| step.walk(&mut look));
        }
        for (name, process) in calls {
            if let Some(own) = next.get(*process).cloned() {
                next.insert(name.to_string(), own);
            }
        }
        if next == all {
            return all;
        }
        all = next;
    }
}

/// Levels that are the same, found by joining: each has another one that it is so many levels above.
#[derive(Default)]
struct Levels {
    above: Vec<Option<(usize, i32)>>,
}

/// A number of levels: so many more than those of a variable.
type Term = (usize, i32);

/// What has no levels.
const NUMBER: Term = (0, 0);

impl Levels {
    fn new() -> Levels {
        Levels { above: vec![None] }
    }

    fn add(&mut self) -> usize {
        self.above.push(None);
        self.above.len() - 1
    }

    fn root(&self, (mut at, mut more): Term) -> Term {
        while let Some((next, own)) = self.above[at] {
            (at, more) = (next, more + own);
        }
        (at, more)
    }

    /// Whether both can have the same number.
    fn join(&mut self, a: Term, b: Term) -> bool {
        let ((a, more_a), (b, more_b)) = (self.root(a), self.root(b));
        if a == b {
            return more_a == more_b;
        }
        // What is known stays at the root.
        let (from, to, more) = if a == 0 { (b, a, more_a - more_b) } else { (a, b, more_b - more_a) };
        self.above[from] = Some((to, more));
        true
    }

    /// What nothing says a number for has as few levels as can be.
    fn settle(&mut self) {
        let mut least: BTreeMap<usize, i32> = BTreeMap::new();
        for at in 1..self.above.len() {
            let (root, more) = self.root((at, 0));
            let own = least.entry(root).or_insert(more);
            *own = more.min(*own);
        }
        for (root, more) in least.into_iter().filter(|(root, _)| *root != 0) {
            self.above[root] = Some((0, -more));
        }
    }

    /// The number of levels, when all is settled.
    fn of(&self, at: usize) -> i32 {
        self.root((at, 0)).1
    }
}

/// The scope that is worked on: where each of its names is.
struct Inside<'a> {
    levels: &'a mut Levels,
    places: &'a BTreeMap<String, usize>,
    names: &'a Names<'a>,
    /// Of every function: its parameters, what it gives back, and its outputs.
    signatures: &'a BTreeMap<String, Signature>,
    gives: usize,
    problems: Vec<String>,
}

#[derive(Clone, Debug)]
struct Signature {
    parameters: Vec<(String, usize)>,
    gives: usize,
    outputs: Vec<(String, usize)>,
}

impl Inside<'_> {
    fn join(&mut self, a: Term, b: Term, what: &dyn Fn() -> String) {
        if !self.levels.join(a, b) {
            self.problems.push(what());
        }
    }

    fn number(&mut self, own: &Expr) {
        let term = self.expression(own);
        self.join(term, NUMBER, &|| format!("`{}` is no number", written(own)));
    }

    fn expression(&mut self, own: &Expr) -> Term {
        match own {
            Expr::Number(_) => NUMBER,
            Expr::Name(name) => match (self.places.get(name), self.names.tables.get(&**name)) {
                (Some(&at), _) => (at, 0),
                (None, Some(&levels)) => (0, levels as i32),
                _ => NUMBER,
            },
            Expr::Paren(inside) | Expr::Of(_, inside) => self.expression(inside),
            Expr::Before(_, a) | Expr::After(a, _) => {
                self.number(a);
                NUMBER
            }
            Expr::There(a) => {
                self.expression(a);
                NUMBER
            }
            Expr::Every(a) => {
                self.number(a);
                // As many as what it is given to.
                (self.levels.add(), 0)
            }
            Expr::At(array, index) => {
                self.number(index);
                let (at, more) = self.expression(array);
                (at, more - 1)
            }
            Expr::Between(mark, a, b) => {
                if matches!(&**mark, "==" | "!=") {
                    let (left, right) = (self.expression(a), self.expression(b));
                    self.join(left, right, &|| format!("`{}` compares different things", written(own)));
                } else {
                    self.number(a);
                    self.number(b);
                }
                NUMBER
            }
            Expr::Choice(condition, yes, no) => {
                self.number(condition);
                let (left, right) = (self.expression(yes), self.expression(no));
                self.join(left, right, &|| format!("`{}` chooses between different things", written(own)));
                left
            }
            Expr::List(all, _) => {
                let first = (self.levels.add(), 0);
                for one in all {
                    let term = self.expression(one);
                    self.join(first, term, &|| format!("`{}` has different things", written(own)));
                }
                (first.0, 1)
            }
            Expr::Set(to, from) => {
                let (left, right) = (self.expression(to), self.expression(from));
                self.join(left, right, &|| format!("`{}` is given another thing", written(own)));
                left
            }
            Expr::Call(name, all) if name == WITHOUT_COUNTS && all.len() == 1 => self.expression(&all[0]),
            Expr::Call(name, all) => {
                self.given(name, all);
                let name = self.names.calls.get(&**name).copied().unwrap_or(name);
                match self.signatures.get(name) {
                    Some(Signature { outputs, .. }) if outputs.len() == 1 => (outputs[0].1, 0),
                    Some(signature) => (signature.gives, 0),
                    None => NUMBER,
                }
            }
        }
    }

    fn given(&mut self, name: &str, all: &[Expr]) {
        let terms: Vec<Term> = all.iter().map(|one| self.expression(one)).collect();
        let process = self.names.calls.get(name).copied().unwrap_or(name);
        if let Some(own) = self.signatures.get(process) {
            if own.parameters.len() != all.len() {
                self.problems.push(format!(
                    "{name} has {} parameters, and {} are given",
                    own.parameters.len(),
                    all.len()
                ));
            }
            for (((parameter, at), term), one) in own.parameters.clone().into_iter().zip(terms).zip(all) {
                self.join((at, 0), term, &|| format!("`{}` for {parameter} of {name}", written(one)));
            }
        } else if !["show", LENGTH].contains(&name) && is_built_in(name) {
            for (term, one) in terms.into_iter().zip(all) {
                self.join(term, NUMBER, &|| format!("`{}` for {name}", written(one)));
            }
        }
    }

    fn statement(&mut self, step: &Stmt) {
        match step {
            Stmt::Read(element, how) => {
                self.number(element);
                match how {
                    // What decides about a symbol are variables with the same names here.
                    Some(Expr::Call(name, all)) if name == "S" && all.is_empty() => {
                        let function = symbol(element.base().unwrap_or_default());
                        if let Some(own) = self.signatures.get(&function) {
                            for (parameter, at) in own.parameters.clone() {
                                match self.places.get(&parameter) {
                                    Some(&own) => self
                                        .join((at, 0), (own, 0), &|| format!("{parameter} for {function}")),
                                    None => self
                                        .problems
                                        .push(format!("{function} asks for {parameter}, which is not here")),
                                }
                            }
                        }
                    }
                    Some(how) => self.number(how),
                    None => {}
                }
            }
            Stmt::Set(to, mark, from) if mark == "=" => {
                let (left, right) = (self.expression(to), self.expression(from));
                self.join(left, right, &|| format!("`{} = {}`", written(to), written(from)));
            }
            Stmt::Copy(to, from) => {
                let (left, right) = (self.expression(to), self.expression(from));
                self.join(left, right, &|| format!("`{} = {}`", written(to), written(from)));
            }
            Stmt::Set(to, _, from) => {
                self.number(to);
                self.number(from);
            }
            Stmt::Do(own) => {
                self.expression(own);
            }
            Stmt::If(own, ..)
            | Stmt::While(own, _)
            | Stmt::DoWhile(_, own)
            | Stmt::For(_, own, ..)
            | Stmt::Require(own) => self.number(own),
            Stmt::Forget(own) => {
                self.expression(own);
            }
            Stmt::Return(Some(own)) => {
                let term = self.expression(own);
                let gives = (self.gives, 0);
                self.join(gives, term, &|| format!("`{}` is given back beside another thing", written(own)));
            }
            Stmt::Invoke(process, inputs, outputs) => {
                self.given(process, inputs);
                let Some(signature) = self.signatures.get(process).cloned() else { return };
                for own in outputs {
                    let to = self.expression(&own.to);
                    let from = match &own.name {
                        None => Some(signature.gives),
                        Some(name) => {
                            signature.outputs.iter().find(|(own, _)| own == name).map(|(_, at)| *at)
                        }
                    };
                    match from {
                        Some(from) => self.join(to, (from, 0), &|| {
                            format!("an output of {process} for `{}`", written(&own.to))
                        }),
                        None => self.problems.push(format!("{process} has no such output")),
                    }
                }
            }
            Stmt::Block(_) | Stmt::Said(..) | Stmt::Return(None) | Stmt::Break => {}
        }
    }
}

/// The function that reads a syntax element as a symbol.
pub fn symbol(element: &str) -> String {
    format!("S {element}")
}

pub fn written(own: &Expr) -> String {
    let mut signs = Vec::new();
    own.signs(&mut signs);
    signs.join(" ")
}

/// Whether a variable is there for all that follows, by its name: it begins with a capital letter, or it is one of those with small letters and
/// underscores, as syntax elements are called.
pub fn is_shared(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase()) || name.contains('_')
}

/// The variables of a function by their names, and those of the process beside it with the names that they have for everybody.
struct Own {
    parameters: Vec<String>,
    locals: Vec<String>,
    outer: Vec<(String, String)>,
}

/// What the names of these functions are.
pub fn scopes(routines: &[Routine], names: &Names) -> Result<Scopes> {
    let mut elements = BTreeSet::new();
    for own in routines {
        let mut look = |step: &Stmt| {
            if let Stmt::Read(element, _) = step {
                elements.extend(element.base().map(str::to_string));
            }
        };
        own.function.body.iter().for_each(|step| step.walk(&mut look));
    }
    let references = references(routines, &names.calls);
    let mut problems = Vec::new();
    // Each name of a function is one of its variables, or shared, or one of the process beside it.
    let mut variables: Vec<Vec<(String, Use)>> = Vec::new();
    let mut unwritten: BTreeMap<String, String> = BTreeMap::new();
    for own in routines {
        let is_known = |name: &str| names.constants.contains(name) || names.tables.contains_key(name);
        let mut all = uses(&own.function, &references);
        // A letter can be a variable here, and something that is the same everywhere else.
        let is_own = |name: &String| own.function.parameters.contains(name) || own.own.contains(name);
        all.retain(|(name, _)| is_own(name) || !is_known(name));
        for name in &own.outputs {
            if !all.iter().any(|(own, _)| own == name) {
                problems.push(format!("{} {}: nothing writes {name}", own.section, own.function.name));
            }
        }
        variables.push(all);
    }
    let is_local = |own: &Routine, name: &str| {
        own.function.parameters.iter().any(|one| one == name)
            || own.own.contains(name) && !names.everywhere.contains(name)
            || !is_shared(name) && !elements.contains(name) && !names.everywhere.contains(name)
    };
    let mut shared: BTreeSet<String> = BTreeSet::new();
    let mut inside: Vec<Own> = Vec::new();
    for (at, own) in routines.iter().enumerate() {
        let (mut locals, mut outer) = (Vec::new(), Vec::new());
        let mut parameters = own.function.parameters.clone();
        let beside = routines.iter().enumerate().find(|(other, one)| {
            *other != at && one.section == own.section && one.kind == Kind::Process && own.kind == Kind::Code
        });
        for (name, how) in &variables[at] {
            if parameters.contains(name) {
                continue;
            }
            if !is_local(own, name) {
                shared.insert(name.clone());
                let place = || format!("{} {}", own.section, own.function.name);
                let by = unwritten.entry(name.clone()).or_insert_with(place);
                if how.is_written {
                    by.clear();
                }
                continue;
            }
            let is_there = beside.filter(|(other, one)| {
                is_local(one, name)
                    && (one.function.parameters.contains(name)
                        || variables[*other].iter().any(|(own, _)| own == name))
            });
            let is_free = !how.is_written;
            let is_left = !how.is_read && how.is_written;
            match is_there {
                Some(_) if is_free || is_left => {
                    let everywhere = format!("{}: {name}", own.section);
                    shared.insert(everywhere.clone());
                    outer.push((name.clone(), everywhere));
                }
                _ if is_free && own.kind == Kind::Symbol => parameters.push(name.clone()),
                _ if is_free => {
                    problems.push(format!("{} {}: nobody writes {name}", own.section, own.function.name));
                    locals.push(name.clone());
                }
                _ => locals.push(name.clone()),
            }
        }
        inside.push(Own { parameters, locals, outer });
    }
    unwritten.retain(|_, by| !by.is_empty());
    // What a function beside a process takes from it is no variable of the process alone.
    for at in 0..routines.len() {
        if routines[at].kind != Kind::Process {
            continue;
        }
        let own: BTreeMap<String, String> = routines
            .iter()
            .zip(&inside)
            .filter(|(one, _)| one.kind == Kind::Code && one.section == routines[at].section)
            .flat_map(|(_, own)| own.outer.iter().cloned())
            .collect();
        let Own { locals, outer, .. } = &mut inside[at];
        for (name, everywhere) in own {
            locals.retain(|one| *one != name);
            outer.push((name, everywhere));
        }
    }
    // The levels of each.
    let mut levels = Levels::new();
    let shared: BTreeMap<String, usize> = shared.into_iter().map(|name| (name, levels.add())).collect();
    let (mut places, mut signatures) = (Vec::new(), BTreeMap::new());
    for (own, Own { parameters, locals, outer }) in routines.iter().zip(&inside) {
        let mut all = shared.clone();
        for name in parameters.iter().chain(locals) {
            all.insert(name.clone(), levels.add());
        }
        let parameters: Vec<(String, usize)> =
            parameters.iter().map(|name| (name.clone(), all[name])).collect();
        for (name, everywhere) in outer {
            let at = *shared.get(everywhere).context("a variable that is shared")?;
            // An input that the functions beside a process see has two places.
            if let Some(place) = all.insert(name.clone(), at) {
                ensure!(
                    levels.join((place, 0), (at, 0)),
                    "{name} has other levels beside {}",
                    own.function.name
                );
            }
        }
        let outputs = own.outputs.iter().filter_map(|name| Some((name.clone(), *all.get(name)?)));
        let signature = Signature { parameters, gives: levels.add(), outputs: outputs.collect() };
        let name = &own.function.name;
        ensure!(signatures.insert(name.clone(), signature).is_none(), "{name} is defined twice");
        places.push(all);
    }
    for (own, places) in routines.iter().zip(&places) {
        let gives = signatures[&own.function.name].gives;
        let mut inside =
            Inside { levels: &mut levels, places, names, signatures: &signatures, gives, problems: vec![] };
        own.function.body.iter().for_each(|step| step.walk(&mut |one| inside.statement(one)));
        let own = format!("{} {}", own.section, own.function.name);
        problems.extend(inside.problems.into_iter().map(|why| format!("{own}: {why}")));
    }
    levels.settle();
    let mut variable = |name: &str, at: usize, of: &str| {
        let count = levels.of(at);
        if count < 0 {
            problems.push(format!("{of}: {name} has {count} levels"));
        }
        Variable { name: name.to_string(), levels: count.max(0) as usize }
    };
    let mut all = Vec::new();
    for ((own, Own { parameters, locals, outer }), places) in routines.iter().zip(inside).zip(&places) {
        let of = format!("{} {}", own.section, own.function.name);
        let empty = BTreeSet::new();
        let references = references.get(&own.function.name).unwrap_or(&empty);
        let parameters = parameters
            .iter()
            .enumerate()
            .map(|(at, name)| Parameter {
                variable: variable(name, places[name], &of),
                is_reference: references.contains(&at),
            })
            .collect();
        let locals = locals.iter().map(|name| variable(name, places[name], &of)).collect();
        let mut gives_back = false;
        let mut look = |step: &Stmt| gives_back |= matches!(step, Stmt::Return(Some(_)));
        own.function.body.iter().for_each(|step| step.walk(&mut look));
        let gives =
            gives_back.then(|| variable("what it gives", signatures[&own.function.name].gives, &of).levels);
        all.push(Scope { parameters, locals, outer, gives });
    }
    let shared = shared.iter().map(|(name, &at)| variable(name, at, "all")).collect();
    Ok(Scopes { shared, all, problems, unwritten })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;
    use crate::signs::{Form, Piece};
    use crate::tree::Item;

    fn routine(source: &str, kind: Kind) -> Routine {
        let items = parse::items(&Piece::cut(source, Form::Code, 1).unwrap().signs).unwrap();
        let [Item::Function(function)] = &items[..] else { panic!("{source}") };
        Routine {
            section: "1".into(),
            function: function.clone(),
            first: 0,
            outputs: vec![],
            own: BTreeSet::new(),
            kind,
        }
    }

    fn of(routines: &[Routine]) -> Scopes {
        let names = Names {
            tables: BTreeMap::from([("Tt", 2)]),
            constants: BTreeSet::from(["ONE"]),
            calls: BTreeMap::new(),
            everywhere: BTreeSet::from(["everywhere".into()]),
        };
        scopes(routines, &names).unwrap()
    }

    fn levels(all: &[Variable]) -> Vec<(&str, usize)> {
        all.iter().map(|own| (&*own.name, own.levels)).collect()
    }

    /// spec 068 FR21: a name with a capital letter is there for all, and the levels of a variable follow from its uses.
    #[test]
    fn names_are_shared_by_their_letters() {
        let all = of(&[
            routine("f( a, b ) {\n  c = a[ b ]\n  D[ c ] = Tt[ ONE ]\n  return c\n}", Kind::Code),
            routine("g( ) {\n  h = f( E, 2 )\n  a = D\n  if ( a[ 1 ] == E )\n    h++\n}", Kind::Code),
        ]);
        assert_eq!(all.problems, Vec::<String>::new());
        assert_eq!(levels(&all.shared), [("D", 2), ("E", 1)]);
        let [f, g] = &all.all[..] else { panic!() };
        let parameters: Vec<_> =
            f.parameters.iter().map(|own| (own.variable.levels, own.is_reference)).collect();
        assert_eq!(
            (parameters, levels(&f.locals), f.gives),
            (vec![(1, false), (0, false)], vec![("c", 0)], Some(0))
        );
        assert_eq!((levels(&g.locals), g.gives), (vec![("h", 0), ("a", 2)], None));
    }

    /// spec 068 FR21: an array that a function writes to is the caller's.
    #[test]
    fn arrays_are_given_by_reference() {
        let all = of(&[
            routine("f( a, b ) {\n  a[ 0 ] = b\n  b = 1\n}", Kind::Code),
            routine("g( a ) {\n  f( a, 1 )\n}", Kind::Code),
        ]);
        let own: Vec<Vec<bool>> =
            all.all.iter().map(|own| own.parameters.iter().map(|one| one.is_reference).collect()).collect();
        assert_eq!(own, [vec![true, false], vec![true]]);
    }

    /// spec 068 FR21: a function that is defined beside a process sees its variables: those that it reads and does not write, and those that it
    /// writes and does not read.
    #[test]
    fn functions_see_the_process_beside_them() {
        let all = of(&[
            routine("p( ) {\n  i = 1\n  u = 2\n  v = 3\n  f( )\n  return v\n}", Kind::Process),
            routine("f( ) {\n  i = u\n  if ( i )\n    v = 0\n}", Kind::Code),
        ]);
        assert_eq!(all.problems, Vec::<String>::new());
        assert_eq!(levels(&all.shared), [("1: u", 0), ("1: v", 0)]);
        assert_eq!(
            (levels(&all.all[0].locals), levels(&all.all[1].locals)),
            (vec![("i", 0)], vec![("i", 0)])
        );
    }

    /// spec 068 FR21: what decides about a symbol are the variables of the function that reads it.
    #[test]
    fn symbols_see_who_reads_them() {
        let mut read = routine("f( a ) {\n  b = 1\n}", Kind::Code);
        let how = Some(Expr::Call("S".into(), vec![]));
        read.function.body.push(Stmt::Read(Expr::Name("e".into()), how));
        let mut symbol = routine("s( ) {\n  c = a[ b ]\n  return c\n}", Kind::Symbol);
        symbol.function.name = "S e".into();
        let all = of(&[read, symbol]);
        assert_eq!(all.problems, Vec::<String>::new());
        assert_eq!(levels(&all.shared), [("e", 0)]);
        let own: Vec<_> = all.all[1].parameters.iter().map(|own| own.variable.clone()).collect();
        assert_eq!(levels(&own), [("a", 1), ("b", 0)]);
        assert_eq!(all.all[0].parameters[0].variable.levels, 1);
    }

    /// spec 068 FR21: what does not fit is said, by the function.
    #[test]
    fn what_does_not_fit_is_said() {
        for (source, why) in [
            ("f( ) {\n  a = b\n}", "nobody writes b"),
            ("f( a ) {\n  b = a + a[ 1 ]\n}", "`a [ 1 ]` is no number"),
            ("f( a ) {\n  f( a, 1 )\n}", "f has 1 parameters, and 2 are given"),
        ] {
            let all = of(&[routine(source, Kind::Code)]).problems;
            assert!(all.iter().any(|own| own.contains(why)), "{source}: {all:?}");
        }
    }
}
