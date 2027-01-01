//! The statements of a function: its variables, what ends when a scope is left, and the loops.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use anyhow::{Context, Result, bail};

use super::json::{Id, Node};
use super::lean::{Step, has_word, leaves};
use super::lower::{Lowering, ascii, has_this, returned, word};
use super::program::{Ty, is_reference_text};

/// Where a variable is.
#[derive(Clone, Debug)]
pub enum Spot {
    /// A variable of Lean.
    Name(String),
    /// A place in the store, by the text of its pointer.
    Place(String),
}

#[derive(Clone, Debug)]
enum End {
    /// An object, by its place, that ends with the scope.
    Object(Ty, String),
    /// The variable that a `return` gives: it ends only when the scope is left in another way.
    Given(Ty, String),
    /// An object that isn't always made: the variable with its place, which is null when it isn't.
    Maybe(Ty, String),
}

/// What `continue` does before the loop goes on.
#[derive(Clone, Copy)]
enum Next {
    Nothing,
    Do(Id),
    /// The last expression of `for`: the variable of the condition is still there for it.
    Last(Id),
    /// The condition behind the body of `do`.
    If(Id),
}

#[derive(Clone)]
enum Around {
    Block,
    Loop(Next),
    /// A `switch` runs once.
    Switch,
    /// A block with labels runs again from the one that `goto` names: the variable that says from which piece on, the piece of each label, and how many
    /// objects there were when a piece began.
    Labels(String, HashMap<u64, usize>, Vec<usize>),
    /// The same with a `switch` whose cases have labels: each time one piece, and `break` leads to the piece behind the `switch` that it is in.
    States(String, HashMap<u64, usize>, Option<usize>),
}

/// The one of some pieces that a number says, found by halves.
fn among(go: &str, first: usize, arms: &mut [Option<Step>]) -> Step {
    if arms.len() == 1 {
        return arms[0].take().unwrap();
    }
    let half = arms.len() / 2;
    let (a, b) = arms.split_at_mut(half);
    let (a, b) = (among(go, first, a), among(go, first + half, b));
    Step::If(format!("go < {}", first + half).replacen("go", go, 1), vec![a], vec![b])
}

/// A piece of a block with labels.
struct Piece {
    name: String,
    line: u32,
    items: Vec<Item>,
    /// The `switch` that it is in.
    within: Option<usize>,
}

enum Item {
    Statement(Id),
    /// The beginning of a `switch` whose cases are pieces: its number.
    Switch(Id, usize),
}

/// A `switch` whose cases are pieces: each case with its piece, and the piece behind it.
#[derive(Default)]
struct Opened {
    cases: Vec<(Option<Id>, usize)>,
    behind: usize,
}

/// A way out of something that is a loop in Lean.
#[derive(Clone, Copy, PartialEq)]
enum Jump {
    Break,
    Continue,
    Goto(u64),
}

struct Scope {
    /// The block that it is, when it is one.
    of: Option<Id>,
    around: Around,
    ends: Vec<End>,
    /// The jumps that lead further out than this loop, and the variable that says which of them it was.
    out: String,
    exits: Vec<Jump>,
}

impl Scope {
    fn block() -> Scope {
        Scope { of: None, around: Around::Block, ends: vec![], out: String::new(), exits: vec![] }
    }
}

pub struct Body<'l, 't> {
    pub l: &'l mut Lowering<'t>,
    pub root: Id,
    pub steps: Vec<Vec<Step>>,
    pub variables: HashMap<u64, Spot>,
    scopes: Vec<Scope>,
    names: BTreeSet<String>,
    /// How often each name has been asked for.
    counts: HashMap<String, usize>,
    fresh: usize,
    pub ret: Ty,
    /// Whether what the function gives is a reference.
    gives_place: bool,
    pub this: String,
    line: u32,
    /// The variables of a block with labels, which are declared before it: their names.
    hoisted: HashMap<Id, String>,
    /// Each `break` at the end of a case, where nothing has to be done for it.
    dropped: BTreeSet<Id>,
    /// The loops that a `goto` right before them enters, and the statement of the body with the label.
    entered: BTreeMap<Id, Id>,
    /// How many conditions of an expression are open: what is made there isn't always made. And in which list of steps the first one of them stands.
    pub maybe: usize,
    pub maybe_from: usize,
    /// The variables that a lambda has kept, by their names.
    pub kept_names: HashMap<String, Spot>,
    /// The parameters by their names in Lean, for a constructor that a class has from its base.
    pub given_names: Vec<String>,
    pub index: Vec<String>,
    pub opaque: Vec<Spot>,
    /// Where something is that stands for an expression: an element, for `*first` in a function of the library.
    pub replaced: HashMap<Id, String>,
    /// What stands for `...`: the object with the words.
    pub rest: Option<String>,
    /// The object that a list makes: `this` in the values that its fields have where they are declared.
    pub beginning: Option<String>,
}

impl<'l, 't> Body<'l, 't> {
    pub fn of(l: &'l mut Lowering<'t>, root: Id) -> Body<'l, 't> {
        Body {
            l,
            root,
            steps: vec![vec![]],
            variables: HashMap::new(),
            scopes: vec![],
            names: BTreeSet::new(),
            counts: HashMap::new(),
            fresh: 0,
            ret: Ty::Void,
            gives_place: false,
            beginning: None,
            this: "this".to_string(),
            line: 0,
            maybe: 0,
            maybe_from: 0,
            kept_names: HashMap::new(),
            given_names: vec![],
            hoisted: HashMap::new(),
            dropped: BTreeSet::new(),
            entered: BTreeMap::new(),
            index: vec![],
            opaque: vec![],
            replaced: HashMap::new(),
            rest: None,
        }
    }

    pub fn node(&self, id: Id) -> &'t Node {
        self.l.p.node(id)
    }

    pub fn take(self) -> Vec<Step> {
        self.steps.into_iter().next().unwrap_or_default()
    }

    pub fn emit(&mut self, step: Step) {
        self.steps.last_mut().unwrap().push(step);
    }

    pub fn act(&mut self, text: String) {
        self.emit(Step::Do(text));
    }

    pub fn fresh(&mut self) -> String {
        self.fresh += 1;
        format!("t{}", self.fresh)
    }

    pub fn bind(&mut self, ty: &'static str, text: String) -> String {
        let t = self.fresh();
        self.emit(Step::Bind(t.clone(), ty.to_string(), text));
        t
    }

    pub fn ty(&self, id: Id) -> Result<Ty> {
        self.l.p.ty_of(id)
    }

    /// Steps that are not always done.
    pub fn sometimes(&mut self, make: impl FnOnce(&mut Self) -> Result<()>) -> Result<Vec<Step>> {
        if self.maybe == 0 {
            self.maybe_from = self.steps.len();
        }
        self.maybe += 1;
        let steps = self.apart(make);
        self.maybe -= 1;
        steps
    }

    /// The steps that `make` adds, apart.
    pub fn apart(&mut self, make: impl FnOnce(&mut Self) -> Result<()>) -> Result<Vec<Step>> {
        self.steps.push(vec![]);
        let result = make(self);
        let steps = self.steps.pop().unwrap_or_default();
        result.map(|()| steps)
    }

    fn name(&mut self, like: &str) -> String {
        let like = if like.is_empty() { "unnamed".to_string() } else { word(like) };
        let is_known = |n: &str| {
            // `k.UV_EOF`: the constants that are in no namespace stand in this one.
            ["back", "answer", "k"].contains(&n)
                || [
                    "outside", "through", "result", "t", "σ", "alloc", "forward", "distance", "retype",
                    "settle", "countOf", "drop", "exact", "least", "most",
                ]
                .contains(&n)
        };
        let scopes = &self.l.p.scopes;
        let is_taken = |n: &str, names: &BTreeSet<String>| {
            names.contains(n)
                || is_known(n)
                || scopes.contains(n)
                || n.starts_with('t') && n[1..].parse::<u32>().is_ok()
        };
        let mut name = like.clone();
        // The first one of a name gets a `'`, and the others a number: a macro can declare the same one five hundred times.
        let next = self.counts.entry(like.clone()).or_insert(1);
        while is_taken(&name, &self.names) {
            name = if *next == 1 { format!("{like}'") } else { format!("{like}'{next}") };
            *next += 1;
        }
        self.names.insert(name.clone());
        name
    }

    pub fn function(&mut self, id: Id) -> Result<(Vec<(String, &'static str)>, &'static str)> {
        let n = self.node(id);
        if let Ok(class) = self.l.p.parent_class(id)
            && self.node(class).is("isLambda")
            && n.name == "__invoke"
        {
            return self.invoker(id, class);
        }
        (self.ret, self.gives_place) = returned(&self.l.p, n, id)?;
        let mut params = Vec::new();
        if self.ret.is_object() {
            params.push(("result".to_string(), "Ptr"));
        }
        if has_this(&self.l.p, n) {
            params.push(("this".to_string(), "Ptr"));
            self.names.insert("this".to_string());
        }
        self.scopes.push(Scope::block());
        let all: Vec<Id> = n.inner.iter().copied().filter(|c| self.node(*c).kind == "ParmVarDecl").collect();
        for c in all {
            let v = self.node(c);
            let ty = self.ty(c)?;
            let name = self.name(&v.name);
            params.push((name.clone(), ty.lean()));
            self.given_names.push(name.clone());
            let is_reference = is_reference_text(v.whole_type());
            let spot = if ty.is_object() || is_reference {
                Spot::Place(name)
            } else if self.is_direct(id, v.at) {
                let own = self.name(&v.name);
                self.emit(Step::Mut(own.clone(), ty.lean().to_string(), name));
                Spot::Name(own)
            } else {
                let at = self.name(&format!("at_{}", v.name));
                let cell = self.l.blank(&ty)?;
                self.emit(Step::Bind(at.clone(), "Ptr".to_string(), format!("alloc {cell}")));
                self.act(format!("store {at} {name}"));
                Spot::Place(at)
            };
            self.variables.insert(v.at, spot);
        }
        if super::object::is_variadic(n) {
            let rest = self.name("rest");
            params.push((rest.clone(), "Ptr"));
            self.rest = Some(rest);
        }
        self.captured(id)?;
        if n.kind == "CXXConstructorDecl" {
            self.begin_object(id)?;
        }
        if n.kind == "CXXDestructorDecl" {
            self.set_tables(id)?;
        }
        // clang says nothing in the copy of a union that nobody has written: its bytes are copied.
        let class = self.l.p.parent[id as usize];
        if n.say("explicitlyDefaulted").is_some()
            && params.len() == 2
            && super::program::is_class(self.node(class))
            && self.node(class).say("tagUsed") == Some("union")
        {
            let from = params[1].0.clone();
            if let Some(n) = self.l.own_bytes(&Ty::Class(class))? {
                self.act(format!("copy {} this {from}", paren(&n)));
            }
        }
        let bodies: Vec<Id> =
            n.inner.iter().copied().filter(|c| self.node(*c).kind == "CompoundStmt").collect();
        // What the compiler makes by itself has its steps in the tree, or is a copy or an end that is done above and below.
        let is_member = matches!(n.kind.as_str(), "CXXConstructorDecl" | "CXXDestructorDecl");
        let is_made = n.say("explicitlyDefaulted").is_some() || n.is("isImplicit");
        if bodies.is_empty() && !is_member && !is_made {
            bail!("a function whose steps are not in the compiler's tree");
        }
        for b in bodies {
            self.statement(b);
        }
        if n.kind == "CXXDestructorDecl" {
            self.end_parts(id)?;
        }
        let is_over = leaves(&self.steps[0]);
        if !is_over {
            self.leave(0, false);
            if self.ret != Ty::Void && !self.ret.is_object() {
                let why = if n.name == "main" {
                    "return 0"
                } else {
                    "undefined \"the end of a function that gives something\""
                };
                self.act(why.to_string());
            }
        }
        Ok((params, if self.ret.is_object() { "Unit" } else { self.ret.lean() }))
    }

    /// The function that a lambda without captures is as a pointer: clang's `__invoke`, of which its tree has no steps. It does what a call of a new one does ([expr.prim.lambda.closure], 7).
    fn invoker(&mut self, id: Id, class: Id) -> Result<(Vec<(String, &'static str)>, &'static str)> {
        let types = |f: Id| -> Vec<String> {
            let all = self.node(f).inner.iter().map(|c| self.node(*c));
            all.filter(|c| c.kind == "ParmVarDecl").map(|c| c.whole_type().to_string()).collect()
        };
        let own = types(id);
        let members = self.node(class).inner.iter().copied();
        let call = members
            .flat_map(|m| [m].into_iter().chain(self.node(m).inner.iter().copied()))
            .find(|f| {
                let n = self.node(*f);
                n.name == "operator()" && n.kind == "CXXMethodDecl" && types(*f) == own
            })
            .context("the call of a lambda")?;
        let (params, ret) = super::lower::signature(self.l, id);
        let (name, _) = self.l.function(call).context("the call of a lambda")?;
        self.scopes.push(Scope::block());
        let this = self.temporary(&Ty::Class(class))?;
        let mut args: Vec<String> = params.iter().map(|p| p.0.clone()).collect();
        args.insert(usize::from(args.first().is_some_and(|a| a == "result")), this);
        let text = format!("{name} {}", args.join(" "));
        if ret == "Unit" {
            self.act(text);
        } else {
            let given = self.bind(ret, text);
            self.emit(Step::Return(given));
        }
        Ok((params, ret))
    }

    /// The parameters of a function but those of a type, each known by its place or its value.
    pub fn parameters_but(&mut self, id: Id, ty: &str) -> Result<Vec<(String, &'static str)>> {
        let mut out = Vec::new();
        for c in self.node(id).inner.clone() {
            let v = self.node(c);
            if v.kind != "ParmVarDecl" || v.whole_type().contains(ty) {
                continue;
            }
            let of = self.ty(c)?;
            let name = self.name(&v.name);
            let is_place = of.is_object() || is_reference_text(v.whole_type());
            let spot = if is_place { Spot::Place(name.clone()) } else { Spot::Name(name.clone()) };
            self.variables.insert(v.at, spot);
            out.push((name, of.lean()));
        }
        Ok(out)
    }

    /// Whether a variable is only read and set by its name, so that nobody can have its address.
    pub fn is_direct(&self, within: Id, at: u64) -> bool {
        let n = self.node(within);
        if n.refer("referencedDecl") == Some(at) {
            return self.is_read_or_set(within);
        }
        let skipped = |c: &Id| {
            n.kind == "LambdaExpr" && matches!(self.node(*c).kind.as_str(), "CXXRecordDecl" | "CompoundStmt")
        };
        n.inner.iter().filter(|c| !skipped(c)).all(|c| self.is_direct(*c, at))
    }

    fn is_read_or_set(&self, mut id: Id) -> bool {
        loop {
            let up = self.l.p.parent[id as usize];
            let n = self.node(up);
            let is_first = n.inner.first() == Some(&id);
            match n.kind.as_str() {
                "ParenExpr" | "ExprWithCleanups" => {}
                "ImplicitCastExpr" | "CStyleCastExpr" | "CXXStaticCastExpr" => match n.say("castKind") {
                    Some("LValueToRValue" | "ToVoid") => return true,
                    Some("NoOp") => {}
                    _ => return false,
                },
                "BinaryOperator" => match n.say("opcode") {
                    Some("=") if is_first => {}
                    Some(",") => {
                        if is_first {
                            return true;
                        }
                    }
                    _ => return false,
                },
                "CompoundAssignOperator" if is_first => {}
                "UnaryOperator" => match n.say("opcode") {
                    Some("++" | "--") => {
                        if n.is("isPostfix") {
                            return true;
                        }
                    }
                    _ => return false,
                },
                "UnaryExprOrTypeTraitExpr" | "CXXNoexceptExpr" => return true,
                k if k.ends_with("Stmt") => return true,
                _ => return false,
            }
            id = up;
        }
    }

    /// The variables of Lean that some expressions set.
    pub fn sets(&self, of: &[Id], out: &mut BTreeSet<String>) {
        for id in of {
            let n = self.node(*id);
            let is_set =
                n.kind == "CompoundAssignOperator" || matches!(n.say("opcode"), Some("=" | "++" | "--"));
            if is_set && let Some(first) = n.inner.first() {
                let mut at = *first;
                while matches!(self.node(at).kind.as_str(), "ParenExpr") {
                    at = self.node(at).inner[0];
                }
                if let Some(Spot::Name(name)) =
                    self.node(at).refer("referencedDecl").and_then(|r| self.variables.get(&r))
                {
                    out.insert(name.clone());
                }
            }
            self.sets(&n.inner, out);
        }
    }

    /// A value that is used behind others: what a later one changes is kept first.
    pub fn kept(&mut self, text: String, ty: &'static str, later: &[Id]) -> String {
        let mut set = BTreeSet::new();
        self.sets(later, &mut set);
        if !set.iter().any(|v| has_word(&text, v)) {
            return text;
        }
        let t = self.fresh();
        self.emit(Step::Let(t.clone(), ty.to_string(), text));
        t
    }

    fn mark(&mut self, id: Id) {
        let line = self.node(id).line;
        if line != self.line {
            self.line = line;
            self.emit(Step::Line(line));
        }
    }

    /// A statement. When something in it isn't known, the function stops there, with its name.
    pub fn statement(&mut self, id: Id) {
        self.mark(id);
        let (depth, scopes) = (self.steps.len(), self.scopes.len());
        let ends: Vec<usize> = self.scopes.iter().map(|s| s.ends.len()).collect();
        let before = self.steps[depth - 1].len();
        // A statement inside of an expression is always done when that part of the expression is.
        let (maybe, maybe_from) = (std::mem::take(&mut self.maybe), self.maybe_from);
        let done = self.stated(id);
        (self.maybe, self.maybe_from) = (maybe, maybe_from);
        if let Err(why) = done {
            self.steps.truncate(depth);
            self.steps[depth - 1].truncate(before);
            self.scopes.truncate(scopes);
            self.scopes.iter_mut().zip(&ends).for_each(|(s, n)| s.ends.truncate(*n));
            self.maybe = maybe;
            self.not_known(&why);
            self.emit(Step::Line(self.node(id).line));
            self.emit(Step::Stop(format!("missing \"{}\"", ascii(&format!("{why:#}")))));
        }
    }

    /// The function has a part that stops, for nothing here knows it.
    pub fn not_known(&mut self, why: &anyhow::Error) {
        let node = self.node(self.root);
        let name = format!("{} ({})", node.name, self.l.p.place(node));
        self.l.refused.entry(name).or_insert_with(|| format!("{why:#}"));
    }

    fn block(&mut self, around: Around, make: impl FnOnce(&mut Self) -> Result<()>) -> Result<Vec<Step>> {
        self.scopes.push(Scope { around, ..Scope::block() });
        let steps = self.apart(|b| {
            make(b)?;
            if !leaves(b.steps.last().unwrap()) {
                b.leave(b.scopes.len() - 1, false);
            }
            Ok(())
        });
        self.scopes.pop();
        steps
    }

    /// What ends when all scopes from `from` on are left, the last one first.
    fn leave(&mut self, from: usize, is_return: bool) {
        for i in (from..self.scopes.len()).rev() {
            for end in self.scopes[i].ends.clone().into_iter().rev() {
                match end {
                    End::Given(..) if is_return => {}
                    end => self.ends(end),
                }
            }
        }
    }

    fn ends(&mut self, end: End) {
        match end {
            End::Object(ty, at) | End::Given(ty, at) => self.end_of(&ty, &at),
            End::Maybe(ty, at) => {
                self.steps.push(vec![]);
                self.end_of(&ty, &at);
                let steps = self.steps.pop().unwrap_or_default();
                self.emit(Step::If(format!("{at} != Ptr.null"), steps, vec![]));
            }
        }
    }

    /// An object ends with the full expression around it, or with the scope of its variable.
    pub fn ends_later(&mut self, ty: Ty, at: String, is_kept: bool) -> Result<()> {
        let n = self.scopes.len();
        let i = if is_kept && n >= 2 { n - 2 } else { n - 1 };
        if self.maybe > 0 {
            let name = self.fresh();
            let begin = Step::Mut(name.clone(), "Ptr".to_string(), "Ptr.null".to_string());
            self.steps[self.maybe_from - 1].push(begin);
            self.emit(Step::Set(name.clone(), at));
            self.scopes[i].ends.push(End::Maybe(ty, name));
            return Ok(());
        }
        self.scopes[i].ends.push(End::Object(ty, at));
        Ok(())
    }

    /// A whole expression, and what ends behind it.
    pub fn whole<T>(&mut self, make: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.scopes.push(Scope::block());
        let v = make(self);
        if v.is_ok() {
            self.leave(self.scopes.len() - 1, false);
        }
        self.scopes.pop();
        v
    }

    /// `({ …; x; })`: the statements, and the value of the last one. Its variables end with it.
    pub fn block_value(&mut self, id: Id) -> Result<String> {
        let block = *self.node(id).inner.first().context("a block")?;
        let (last, before) = self.node(block).inner.split_last().context("a block without a value")?;
        let (maybe, maybe_from) = (std::mem::take(&mut self.maybe), self.maybe_from);
        self.scopes.push(Scope::block());
        before.iter().for_each(|s| self.statement(*s));
        let value = self.whole_value(*last);
        let ty = self.ty(*last)?.lean();
        let value = value.map(|v| {
            let t = self.fresh();
            self.emit(Step::Let(t.clone(), ty.to_string(), v));
            self.leave(self.scopes.len() - 1, false);
            t
        });
        self.scopes.pop();
        (self.maybe, self.maybe_from) = (maybe, maybe_from);
        value
    }

    /// The value of a whole expression, which nothing that ends behind it can change.
    pub fn whole_value(&mut self, e: Id) -> Result<String> {
        self.whole(|b| {
            let v = b.value(e)?;
            if b.scopes.last().is_some_and(|s| s.ends.is_empty()) {
                return Ok(v);
            }
            let ty = b.ty(e)?.lean();
            let t = b.fresh();
            b.emit(Step::Let(t.clone(), ty.to_string(), v));
            Ok(t)
        })
    }

    /// Whether a condition holds, a whole expression.
    fn whole_truth(&mut self, e: Id) -> Result<String> {
        self.whole(|b| {
            let v = b.truth(e)?;
            if b.scopes.last().is_some_and(|s| s.ends.is_empty()) {
                return Ok(v);
            }
            let t = b.fresh();
            b.emit(Step::Let(t.clone(), "Bool".to_string(), v));
            Ok(t)
        })
    }

    fn stated(&mut self, id: Id) -> Result<()> {
        let n = self.node(id);
        match n.kind.as_str() {
            "CompoundStmt"
                if n.inner.iter().any(|s| self.node(*s).kind == "LabelStmt")
                    && self.is_reached_inside(id) =>
            {
                self.labelled(id)?
            }
            "CompoundStmt" => {
                self.scopes.push(Scope { of: Some(id), ..Scope::block() });
                for (i, s) in n.inner.clone().into_iter().enumerate() {
                    if leaves(self.steps.last().unwrap()) {
                        break;
                    }
                    if let Some(next) = n.inner.get(i + 1).copied()
                        && let Some(at) = self.enters(s, next)
                    {
                        self.entered.insert(next, at);
                        continue;
                    }
                    self.statement(s);
                }
                if !leaves(self.steps.last().unwrap()) {
                    self.leave(self.scopes.len() - 1, false);
                }
                self.scopes.pop();
            }
            "NullStmt" => {}
            "AttributedStmt" => self.stated(*n.inner.last().context("a statement")?)?,
            "DeclStmt" => {
                for d in n.inner.clone() {
                    self.declared(d)?;
                }
            }
            "ReturnStmt" => {
                let ret = self.ret.clone();
                let is_reference = self.gives_place;
                let e = n.inner.first().copied();
                let given = match (&ret, e) {
                    (_, None) => "()".to_string(),
                    (of, Some(e)) if of.is_object() => {
                        let nrvo = self.returned_variable(e);
                        if !nrvo {
                            self.whole(|b| b.build(e, "result"))?;
                        }
                        "()".to_string()
                    }
                    (Ty::Void, Some(e)) => {
                        self.whole(|b| b.effect(e))?;
                        "()".to_string()
                    }
                    (_, Some(e)) if is_reference && self.is_place(e) => self.whole(|b| b.address(e))?,
                    (_, Some(e)) => self.whole_value(e)?,
                };
                let ends = self.scopes.iter().any(|s| !s.ends.is_empty());
                let given = if ends && given != "()" {
                    let t = self.fresh();
                    self.emit(Step::Let(t.clone(), ret.lean().to_string(), given));
                    t
                } else {
                    given
                };
                self.leave(0, true);
                self.emit(Step::Return(given));
            }
            "IfStmt" => self.if_(id)?,
            "WhileStmt" | "ForStmt" | "CXXForRangeStmt" | "DoStmt" => self.loop_(id)?,
            "SwitchStmt" => self.switch(id)?,
            "BreakStmt" if self.dropped.contains(&id) => {}
            "BreakStmt" => self.jump(Jump::Break)?,
            "ContinueStmt" => self.jump(Jump::Continue)?,
            "GotoStmt" => {
                self.jump(Jump::Goto(n.refer("targetLabelDeclId").context("the label of a goto")?))?
            }
            // Whoever jumps there from elsewhere does what follows by itself: `jump_into`.
            "LabelStmt" => self.stated(*n.inner.last().context("a label of nothing")?)?,
            "CaseStmt" | "DefaultStmt" => bail!("a case that is not in the body of its switch"),
            // An instruction that lets the processor wait a little, and changes nothing.
            "GCCAsmStmt"
                if crate::config::PAUSES.iter().any(|(of, ..)| *of == &*self.node(self.root).name) => {}
            k if k.ends_with("Stmt") => bail!("{k}"),
            _ => self.whole(|b| b.effect(id))?,
        }
        Ok(())
    }

    fn returned_variable(&self, mut e: Id) -> bool {
        loop {
            let n = self.node(e);
            if let Some(at) = n.refer("referencedDecl") {
                return matches!(self.variables.get(&at), Some(Spot::Place(p)) if p == "result");
            }
            match n.inner[..] {
                [one] => e = one,
                _ => return false,
            }
        }
    }

    /// `goto` to a label in a later statement of a block around it, such as `if (…) { again: …; return; }`: what stands behind the label up to the `return` is done here, too.
    fn jump_into(&mut self, label: u64) -> Result<bool> {
        let mut left = vec![self.root];
        let mut found = None;
        while let Some(id) = left.pop() {
            let n = self.node(id);
            if n.kind == "LabelStmt" && n.refer("declId") == Some(label) {
                found = Some(id);
                break;
            }
            left.extend(&n.inner);
        }
        let Some(at) = found else { return Ok(false) };
        let block = self.l.p.parent[at as usize];
        if self.node(block).kind != "CompoundStmt" {
            return Ok(false);
        }
        let mut up = self.l.p.parent[block as usize];
        while up != super::program::NONE
            && !matches!(
                self.node(up).kind.as_str(),
                "CompoundStmt" | "ForStmt" | "WhileStmt" | "DoStmt" | "CXXForRangeStmt" | "SwitchStmt"
            )
        {
            up = self.l.p.parent[up as usize];
        }
        let Some(scope) = self.scopes.iter().rposition(|s| s.of == Some(up)) else { return Ok(false) };
        if self.scopes[scope..].iter().any(|s| !matches!(s.around, Around::Block)) {
            return Ok(false);
        }
        let all: Vec<Id> = self.node(block).inner.iter().copied().skip_while(|s| *s != at).collect();
        let is_last = all.last().is_some_and(|s| self.node(*s).kind == "ReturnStmt");
        let has_names =
            self.node(block).inner.iter().take_while(|s| **s != at).any(|s| self.node(*s).kind == "DeclStmt");
        if !is_last || has_names {
            return Ok(false);
        }
        // What the blocks between have made ends first.
        let inner = self.scopes.split_off(scope + 1);
        let ends: Vec<End> = inner.iter().rev().flat_map(|s| s.ends.iter().rev().cloned()).collect();
        ends.into_iter().for_each(|end| self.ends(end));
        self.scopes.push(Scope::block());
        for s in all {
            let mut s = s;
            while self.node(s).kind == "LabelStmt" {
                s = *self.node(s).inner.last().context("a label of nothing")?;
            }
            self.statement(s);
        }
        self.scopes.pop();
        self.scopes.extend(inner);
        Ok(true)
    }

    fn jump(&mut self, to: Jump) -> Result<()> {
        if let Jump::Goto(label) = to
            && !self.scopes.iter().any(|s| match &s.around {
                Around::Labels(_, of, _) | Around::States(_, of, _) => of.contains_key(&label),
                _ => false,
            })
            && self.jump_into(label)?
        {
            return Ok(());
        }
        let at = self
            .scopes
            .iter()
            .rposition(|s| !matches!(s.around, Around::Block))
            .context("a jump out of nothing")?;
        match (self.scopes[at].around.clone(), to) {
            (Around::Loop(_) | Around::Switch, Jump::Break) => {
                self.leave(at, false);
                self.emit(Step::Break);
            }
            (Around::Loop(next), Jump::Continue) => {
                self.leave(at + 1, false);
                self.goes_round(at, next)?;
                self.emit(Step::Continue);
            }
            (Around::States(go, of, _), Jump::Goto(label)) if of.contains_key(&label) => {
                self.leave(at + 1, false);
                self.emit(Step::Set(go, of[&label].to_string()));
                self.emit(Step::Continue);
            }
            (Around::States(go, _, Some(behind)), Jump::Break) => {
                self.leave(at + 1, false);
                self.emit(Step::Set(go, behind.to_string()));
                self.emit(Step::Continue);
            }
            (Around::Labels(go, of, starts), Jump::Goto(label)) if of.contains_key(&label) => {
                let k = of[&label];
                self.leave(at + 1, false);
                if let Some(start) = starts.get(k) {
                    // Back to before some objects of this block: they end.
                    let ends = self.scopes[at].ends[*start..].to_vec();
                    ends.into_iter().rev().for_each(|end| self.ends(end));
                }
                self.emit(Step::Set(go, k.to_string()));
                self.emit(Step::Continue);
            }
            _ => {
                let is_there = self.scopes[..at].iter().any(|s| match (&s.around, to) {
                    (Around::Loop(_), Jump::Break | Jump::Continue)
                    | (Around::Switch | Around::States(_, _, Some(_)), Jump::Break) => true,
                    (Around::Labels(_, of, _) | Around::States(_, of, _), Jump::Goto(l)) => {
                        of.contains_key(&l)
                    }
                    _ => false,
                });
                if !is_there {
                    bail!("a jump to a place that is not around it");
                }
                self.leave(at, false);
                let scope = &mut self.scopes[at];
                let i = scope.exits.iter().position(|j| *j == to).unwrap_or_else(|| {
                    scope.exits.push(to);
                    scope.exits.len() - 1
                });
                let out = scope.out.clone();
                self.emit(Step::Set(out, (i + 1).to_string()));
                self.emit(Step::Break);
            }
        }
        Ok(())
    }

    /// Something that is a loop in Lean, and the jumps behind it that lead further out. `make` says when it's left.
    fn repeated(
        &mut self,
        around: Around,
        line: u32,
        make: impl FnOnce(&mut Self) -> Result<()>,
    ) -> Result<()> {
        let out = self.name("out");
        self.scopes.push(Scope { around, out: out.clone(), ..Scope::block() });
        let steps = self.apart(make);
        let exits = self.scopes.pop().map(|s| s.exits).unwrap_or_default();
        let steps = steps?;
        if !exits.is_empty() {
            self.emit(Step::Mut(out.clone(), "Nat".to_string(), "0".to_string()));
        }
        self.emit(Step::Loop(line, steps));
        for (i, to) in exits.into_iter().enumerate() {
            let steps = self.apart(|b| b.jump(to))?;
            self.emit(Step::If(format!("{out} == {}", i + 1), steps, vec![]));
        }
        Ok(())
    }

    /// Whether a `goto` inside of a block leads to a label of it.
    fn is_reached_inside(&self, block: Id) -> bool {
        let label =
            |s: &Id| Some(self.node(*s)).filter(|n| n.kind == "LabelStmt").and_then(|n| n.refer("declId"));
        let labels: Vec<u64> = self.node(block).inner.iter().filter_map(label).collect();
        let mut left = vec![block];
        while let Some(id) = left.pop() {
            let n = self.node(id);
            if n.kind == "GotoStmt" && n.refer("targetLabelDeclId").is_some_and(|l| labels.contains(&l)) {
                return true;
            }
            left.extend(&n.inner);
        }
        // Nobody goes there from outside of it either.
        let mut all = vec![self.root];
        let mut is_named = false;
        while let Some(id) = all.pop() {
            let n = self.node(id);
            is_named |=
                n.kind == "GotoStmt" && n.refer("targetLabelDeclId").is_some_and(|l| labels.contains(&l));
            all.extend(&n.inner);
        }
        !is_named
    }

    /// Whether the cases of a `switch` have labels.
    fn is_opened(&self, id: Id) -> bool {
        let n = self.node(id);
        n.kind == "SwitchStmt"
            && n.inner.len() == 2
            && self.node(n.inner[1]).inner.iter().any(|s| {
                let mut at = *s;
                while matches!(self.node(at).kind.as_str(), "CaseStmt" | "DefaultStmt") {
                    at = *self.node(at).inner.last().unwrap();
                }
                self.node(at).kind == "LabelStmt"
            })
    }

    /// The pieces of a statement of a block with labels.
    fn gather(
        &self,
        s: Id,
        within: Option<usize>,
        pieces: &mut Vec<Piece>,
        opened: &mut Vec<Opened>,
        of: &mut HashMap<u64, usize>,
    ) -> Result<()> {
        let mut at = s;
        let mut is_new = false;
        loop {
            let n = self.node(at);
            if !matches!(n.kind.as_str(), "LabelStmt" | "CaseStmt" | "DefaultStmt") {
                break;
            }
            if !is_new {
                pieces.push(Piece { name: format!("from_{}", n.line), line: n.line, items: vec![], within });
            }
            is_new = true;
            let k = pieces.len() - 1;
            match n.kind.as_str() {
                "LabelStmt" => {
                    of.insert(n.refer("declId").context("a label")?, k);
                    pieces[k].name = word(&n.name);
                }
                _ => {
                    if n.kind == "CaseStmt" && n.inner.len() != 2 {
                        bail!("a case with a range")
                    }
                    let case = (n.kind == "CaseStmt").then(|| n.inner[0]);
                    opened[within.context("a case outside of a switch")?].cases.push((case, k));
                }
            }
            at = *n.inner.last().context("a label of nothing")?;
        }
        if !self.is_opened(at) {
            pieces.last_mut().unwrap().items.push(Item::Statement(at));
            return Ok(());
        }
        let i = opened.len();
        opened.push(Opened::default());
        pieces.last_mut().unwrap().items.push(Item::Switch(at, i));
        for c in &self.node(self.node(at).inner[1]).inner {
            self.gather(*c, Some(i), pieces, opened, of)?;
        }
        if opened[i].cases.len() != self.count_cases(self.node(at).inner[1]) {
            bail!("a case inside of another statement")
        }
        opened[i].behind = pieces.len();
        pieces.push(Piece {
            name: format!("behind_{}", self.node(at).line),
            line: self.node(at).line,
            items: vec![],
            within,
        });
        Ok(())
    }

    /// A block with a `switch` whose cases have labels: a loop that does one piece each time.
    fn states(&mut self, id: Id) -> Result<()> {
        let line = self.node(id).line;
        let (mut pieces, mut opened, mut of) = (
            vec![Piece { name: "start".to_string(), line, items: vec![], within: None }],
            vec![],
            HashMap::new(),
        );
        for s in self.node(id).inner.clone() {
            self.gather(s, None, &mut pieces, &mut opened, &mut of)?;
        }
        let steps = self.block(Around::Block, |b| {
            for i in pieces.iter().flat_map(|p| &p.items) {
                if let Item::Statement(s) = i {
                    b.hoist(*s)?;
                }
            }
            let go = b.name("go");
            b.emit(Step::Mut(go.clone(), "Nat".to_string(), "0".to_string()));
            b.repeated(Around::States(go.clone(), of, None), line, |b| {
                let mut arms = vec![];
                for (k, piece) in pieces.iter().enumerate() {
                    if let Around::States(_, _, behind) = &mut b.scopes.last_mut().unwrap().around {
                        *behind = piece.within.map(|i| opened[i].behind);
                    }
                    let steps = b.apart(|b| {
                        for item in &piece.items {
                            if leaves(b.steps.last().unwrap()) {
                                break;
                            }
                            match item {
                                Item::Statement(s) => b.statement(*s),
                                Item::Switch(s, i) => {
                                    let v = b.whole_value(b.node(*s).inner[0])?;
                                    let of = &opened[*i];
                                    let mut cases = vec![];
                                    for (case, k) in &of.cases {
                                        if let Some(c) = case {
                                            cases.push(format!("({}, {k})", b.value(*c)?));
                                        }
                                    }
                                    let otherwise =
                                        of.cases.iter().find(|c| c.0.is_none()).map_or(of.behind, |c| c.1);
                                    b.emit(Step::Set(
                                        go.clone(),
                                        format!("choose {} [{}] {otherwise}", paren(&v), cases.join(", ")),
                                    ));
                                    b.emit(Step::Continue);
                                }
                            }
                        }
                        if !leaves(b.steps.last().unwrap()) {
                            if k + 1 == pieces.len() {
                                b.emit(Step::Break);
                            } else {
                                b.emit(Step::Set(go.clone(), (k + 1).to_string()));
                                b.emit(Step::Continue);
                            }
                        }
                        Ok(())
                    })?;
                    if !b.scopes.last().unwrap().ends.is_empty() {
                        bail!("an object that ends between labels")
                    }
                    arms.push(Step::Named(piece.name.clone(), piece.line, steps));
                }
                let step = among(&go, 0, &mut arms.into_iter().map(Some).collect::<Vec<_>>());
                b.emit(step);
                Ok(())
            })
        })?;
        self.steps.last_mut().unwrap().extend(steps);
        Ok(())
    }

    /// A block with labels: its pieces run from the one on that the last `goto` names.
    fn labelled(&mut self, id: Id) -> Result<()> {
        if self.node(id).inner.iter().any(|s| self.is_opened(*s)) {
            return self.states(id);
        }
        let line = self.node(id).line;
        let steps = self.block(Around::Block, |b| {
            let mut pieces: Vec<Vec<Id>> = vec![vec![]];
            let mut of = HashMap::new();
            for s in b.node(id).inner.clone() {
                let mut at = s;
                let mut is_labelled = false;
                while b.node(at).kind == "LabelStmt" {
                    of.insert(b.node(at).refer("declId").context("a label")?, pieces.len());
                    is_labelled = true;
                    at = b.node(at).inner[0];
                }
                if is_labelled {
                    pieces.push(vec![]);
                }
                pieces.last_mut().unwrap().push(at);
            }
            for s in pieces.iter().flatten() {
                b.hoist(*s)?;
            }
            let go = b.name("go");
            b.emit(Step::Mut(go.clone(), "Nat".to_string(), "0".to_string()));
            b.repeated(Around::Labels(go.clone(), of, vec![]), line, |b| {
                for (k, all) in pieces.iter().enumerate() {
                    let scope = b.scopes.last_mut().unwrap();
                    let n = scope.ends.len();
                    if let Around::Labels(_, _, starts) = &mut scope.around {
                        starts.push(n);
                    }
                    let steps = b.apart(|b| {
                        for s in all {
                            if leaves(b.steps.last().unwrap()) {
                                break;
                            }
                            b.statement(*s);
                        }
                        Ok(())
                    })?;
                    b.emit(Step::If(format!("{go} ≤ {k}"), steps, vec![]));
                }
                b.leave(b.scopes.len() - 1, false);
                b.emit(Step::Break);
                Ok(())
            })
        })?;
        self.steps.last_mut().unwrap().extend(steps);
        Ok(())
    }

    /// Declares the variables of a statement before the block that it's in, since the pieces of that block don't see each other's.
    fn hoist(&mut self, s: Id) -> Result<()> {
        if self.node(s).kind != "DeclStmt" {
            return Ok(());
        }
        for d in self.node(s).inner.clone() {
            let v = self.node(d);
            if v.kind == "DecompositionDecl" {
                bail!("a declaration of names between labels");
            }
            if v.kind != "VarDecl" || matches!(v.say("storageClass"), Some("static" | "extern")) {
                continue;
            }
            let ty = self.ty(d)?;
            if v.is("nrvo") && ty == self.ret {
                continue;
            }
            let name = self.name(&v.name);
            let spot = if is_reference_text(v.whole_type()) {
                self.emit(Step::Mut(name.clone(), "Ptr".to_string(), "Ptr.null".to_string()));
                Spot::Place(name.clone())
            } else if ty.is_scalar() && self.is_direct(self.root, v.at) {
                self.emit(Step::Mut(
                    name.clone(),
                    ty.lean().to_string(),
                    format!("(default : {})", ty.lean()),
                ));
                Spot::Name(name.clone())
            } else {
                let cell = self.l.blank(&ty)?;
                self.emit(Step::Bind(name.clone(), "Ptr".to_string(), format!("alloc {cell}")));
                Spot::Place(name.clone())
            };
            self.variables.insert(v.at, spot);
            self.hoisted.insert(d, name);
        }
        Ok(())
    }

    fn next(&mut self, next: Next) -> Result<()> {
        match next {
            Next::Nothing => {}
            Next::Do(e) | Next::Last(e) => self.whole(|b| b.effect(e))?,
            Next::If(c) => {
                let c = self.whole_truth(c)?;
                self.emit(Step::If(format!("!{c}"), vec![Step::Break], vec![]));
            }
        }
        Ok(())
    }

    /// Leaves the loop when a condition doesn't hold. The variable that it declares ends then, too.
    fn goes_on(&mut self, cond: Id) -> Result<()> {
        let c = self.whole_truth(cond)?;
        let steps = self.apart(|b| {
            b.leave(b.scopes.len() - 1, false);
            b.emit(Step::Break);
            Ok(())
        })?;
        self.emit(Step::If(format!("!{c}"), steps, vec![]));
        Ok(())
    }

    /// Behind the body of the loop in the scope `at`: its own objects end, and what comes before the next round is done.
    fn goes_round(&mut self, at: usize, next: Next) -> Result<()> {
        if matches!(next, Next::Last(_)) {
            self.next(next)?;
        }
        for end in self.scopes[at].ends.clone().into_iter().rev() {
            self.ends(end);
        }
        if !matches!(next, Next::Last(_)) {
            self.next(next)?;
        }
        Ok(())
    }

    fn if_(&mut self, id: Id) -> Result<()> {
        let n = self.node(id);
        let mut parts: Vec<Id> = n.inner.clone();
        let steps = self.block(Around::Block, |b| {
            // `if (init; …)`, and `if (T x = …)`.
            if n.is("hasInit") && b.node(parts[0]).kind != "DeclStmt" {
                let first = parts.remove(0);
                b.stated(first)?;
            }
            while b.node(parts[0]).kind == "DeclStmt" {
                let d = parts.remove(0);
                b.stated(d)?;
            }
            let (c, yes, no) = (parts[0], parts[1], parts.get(2).copied());
            if n.is("isConstexpr")
                && let Some(v) = b.node(c).say("value")
            {
                let part = if v == "true" { Some(yes) } else { no };
                if let Some(p) = part {
                    b.statement(p);
                }
                return Ok(());
            }
            let c = b.whole_truth(c)?;
            let yes = b.block(Around::Block, |b| {
                b.statement(yes);
                Ok(())
            })?;
            let no = b.block(Around::Block, |b| {
                if let Some(no) = no {
                    b.statement(no);
                }
                Ok(())
            })?;
            b.emit(Step::If(c, yes, no));
            Ok(())
        })?;
        self.steps.last_mut().unwrap().extend(steps);
        Ok(())
    }

    /// Where a `goto` leads into the loop behind it, the statement with the label: `goto loop; for (; i < n; i++) { a(); loop: b(); }` does `b()` first, without the question and without `a()`, and goes on with `i++`. Nothing
    /// else may lead there, and neither the loop nor what stands before the label may declare something.
    fn enters(&self, s: Id, next: Id) -> Option<Id> {
        let (goto, n) = (self.node(s), self.node(next));
        let label = goto.refer("targetLabelDeclId").filter(|_| goto.kind == "GotoStmt")?;
        let is_there = |i: &Id| !self.node(*i).kind.is_empty();
        let body = match (n.kind.as_str(), &n.inner[..]) {
            ("ForStmt", [first, variable, _, _, body]) if !is_there(first) && !is_there(variable) => *body,
            ("WhileStmt", [_, body]) => *body,
            _ => return None,
        };
        let all = &self.node(body).inner;
        let at = all.iter().position(|s| {
            self.node(*s).kind == "LabelStmt" && self.node(*s).refer("declId") == Some(label)
        })?;
        let declares = all[..at].iter().any(|s| self.node(*s).kind == "DeclStmt");
        (self.node(body).kind == "CompoundStmt" && !declares && self.count_gotos(self.root, label) == 1)
            .then(|| all[at])
    }

    /// How often a part of a function jumps to a label.
    fn count_gotos(&self, id: Id, label: u64) -> usize {
        let n = self.node(id);
        let own = n.kind == "GotoStmt" && n.refer("targetLabelDeclId") == Some(label);
        usize::from(own) + n.inner.iter().map(|c| self.count_gotos(*c, label)).sum::<usize>()
    }

    fn loop_(&mut self, id: Id) -> Result<()> {
        let n = self.node(id);
        let parts = n.inner.clone();
        let line = n.line;
        let entered = self.entered.get(&id).copied();
        if n.kind == "DoStmt" && self.is_zero(parts[1]) && !self.has_jump(parts[0]) {
            // `do { … } while (0)` is how a macro becomes one statement: it's done once.
            let steps = self.block(Around::Block, |b| {
                b.statement(parts[0]);
                Ok(())
            })?;
            self.steps.last_mut().unwrap().extend(steps);
            return Ok(());
        }
        let steps = self.block(Around::Block, |b| {
            let is_there = |b: &Self, i: Id| !b.node(i).kind.is_empty();
            let (cond, next, variable, body) = match n.kind.as_str() {
                "WhileStmt" => (
                    Some(parts[parts.len() - 2]),
                    Next::Nothing,
                    (parts.len() > 2).then(|| parts[0]),
                    parts[parts.len() - 1],
                ),
                "DoStmt" => (None, Next::If(parts[1]), None, parts[0]),
                "ForStmt" => {
                    if is_there(b, parts[0]) {
                        b.stated(parts[0])?;
                    }
                    let cond = is_there(b, parts[2]).then_some(parts[2]);
                    let next = if is_there(b, parts[3]) { Next::Last(parts[3]) } else { Next::Nothing };
                    (cond, next, is_there(b, parts[1]).then_some(parts[1]), parts[4])
                }
                _ => {
                    for p in &parts[..4] {
                        if is_there(b, *p) {
                            b.stated(*p)?;
                        }
                    }
                    (Some(parts[4]), Next::Do(parts[5]), Some(parts[6]), parts[7])
                }
            };
            let is_each = n.kind == "CXXForRangeStmt";
            let enters = entered.map(|_| b.name("enters"));
            if let Some(enters) = &enters {
                b.emit(Step::Mut(enters.clone(), "Bool".to_string(), "true".to_string()));
            }
            b.repeated(Around::Loop(next), line, |b| {
                if !is_each && let Some(v) = variable {
                    b.stated(v)?;
                }
                if let (Some(enters), Some(at)) = (&enters, entered) {
                    // The question and what stands before the label are for the later rounds.
                    let first: Vec<Id> =
                        b.node(body).inner.iter().copied().take_while(|s| *s != at).collect();
                    let steps = b.apart(|b| {
                        cond.map_or(Ok(()), |c| b.goes_on(c))?;
                        first.into_iter().for_each(|s| b.statement(s));
                        Ok(())
                    })?;
                    b.emit(Step::If(format!("!{enters}"), steps, vec![]));
                    b.emit(Step::Set(enters.clone(), "false".to_string()));
                    let inner = b.block(Around::Block, |b| {
                        for s in b.node(body).inner.iter().copied().skip_while(|s| *s != at) {
                            if leaves(b.steps.last().unwrap()) {
                                break;
                            }
                            b.statement(s);
                        }
                        Ok(())
                    })?;
                    b.steps.last_mut().unwrap().extend(inner);
                    if !leaves(b.steps.last().unwrap()) {
                        b.goes_round(b.scopes.len() - 1, next)?;
                        b.scopes.last_mut().unwrap().ends.clear();
                    }
                    return Ok(());
                }
                if let Some(c) = cond {
                    b.goes_on(c)?;
                }
                if is_each && let Some(v) = variable {
                    b.stated(v)?;
                }
                b.statement(body);
                if !leaves(b.steps.last().unwrap()) {
                    b.goes_round(b.scopes.len() - 1, next)?;
                    b.scopes.last_mut().unwrap().ends.clear();
                }
                Ok(())
            })
        })?;
        self.steps.last_mut().unwrap().extend(steps);
        Ok(())
    }

    fn is_zero(&self, id: Id) -> bool {
        let n = self.node(id);
        match n.kind.as_str() {
            "ImplicitCastExpr" | "ParenExpr" => self.is_zero(n.inner[0]),
            "IntegerLiteral" => n.say("value") == Some("0"),
            "CXXBoolLiteralExpr" => n.say("value") == Some("false"),
            _ => false,
        }
    }

    /// Whether `break` or `continue` in a body means the loop around it.
    fn has_jump(&self, id: Id) -> bool {
        let n = self.node(id);
        match n.kind.as_str() {
            "ContinueStmt" | "BreakStmt" => true,
            "WhileStmt" | "ForStmt" | "CXXForRangeStmt" | "DoStmt" | "LambdaExpr" => false,
            // `continue` in a `switch` still means the loop.
            _ => n.inner.iter().any(|c| self.has_jump(*c)),
        }
    }

    /// Whether a statement at the end of a case leaves it. Each `break` there is written down.
    fn ends_case(&self, id: Id, breaks: &mut Vec<Id>) -> bool {
        let n = self.node(id);
        match n.kind.as_str() {
            "BreakStmt" => {
                breaks.push(id);
                true
            }
            "ReturnStmt" | "GotoStmt" | "ContinueStmt" => true,
            "CompoundStmt" => n.inner.last().is_some_and(|s| self.ends_case(*s, breaks)),
            "IfStmt" if n.is("hasElse") && n.inner.len() == 3 => {
                let (a, b) = (self.ends_case(n.inner[1], breaks), self.ends_case(n.inner[2], breaks));
                a && b
            }
            _ => false,
        }
    }

    /// The cases of a `switch`, each with its labels and the statements up to the next one. A block of its body in which there are more of them is taken apart: C lets a `case` stand
    /// inside of the braces of another one.
    fn cases_of(&self, body: Id, pieces: &mut Vec<(Vec<Option<Id>>, Vec<Id>)>) -> Result<()> {
        for s in &self.node(body).inner {
            let mut at = *s;
            let mut labels = vec![];
            while matches!(self.node(at).kind.as_str(), "CaseStmt" | "DefaultStmt") {
                let c = self.node(at);
                if c.kind == "CaseStmt" {
                    if c.inner.len() != 2 {
                        bail!("a case with a range")
                    }
                    labels.push(Some(c.inner[0]));
                } else {
                    labels.push(None);
                }
                at = *c.inner.last().unwrap();
            }
            if labels.is_empty() && pieces.is_empty() {
                bail!("a statement before the first case")
            }
            if !labels.is_empty() {
                pieces.push((labels, vec![]));
            }
            if self.node(at).kind == "CompoundStmt" && self.count_cases(at) > 0 {
                self.cases_of(at, pieces)?;
            } else {
                pieces.last_mut().unwrap().1.push(at);
            }
        }
        Ok(())
    }

    /// How many labels in a statement are of the `switch` around it.
    fn count_cases(&self, id: Id) -> usize {
        let n = self.node(id);
        let inner = || n.inner.iter().map(|c| self.count_cases(*c)).sum();
        match n.kind.as_str() {
            "CaseStmt" | "DefaultStmt" => 1 + inner(),
            "SwitchStmt" | "LambdaExpr" => 0,
            _ => inner(),
        }
    }

    /// Whether a statement has the name of a variable that another one declares.
    fn mentions(&self, id: Id, of: &[u64]) -> bool {
        let n = self.node(id);
        n.refer("referencedDecl").is_some_and(|at| of.contains(&at))
            || n.inner.iter().any(|c| self.mentions(*c, of))
    }

    /// How often `break` in a statement means the `switch` around it.
    fn count_breaks(&self, id: Id) -> usize {
        let n = self.node(id);
        match n.kind.as_str() {
            "BreakStmt" => 1,
            "WhileStmt" | "ForStmt" | "CXXForRangeStmt" | "DoStmt" | "SwitchStmt" | "LambdaExpr" => 0,
            _ => n.inner.iter().map(|c| self.count_breaks(*c)).sum(),
        }
    }

    /// A `switch` in which no case goes on in the next one, and `break` stands only at the end of a case: one branch behind the other.
    fn plain_switch(&mut self, pieces: &[(Vec<Option<Id>>, Vec<Id>)], of: &str) -> Result<bool> {
        let mut breaks = vec![];
        for (i, (_, all)) in pieces.iter().enumerate() {
            let before = breaks.len();
            let is_done = all.last().is_some_and(|s| self.ends_case(*s, &mut breaks));
            let count: usize = all.iter().map(|s| self.count_breaks(*s)).sum();
            let names: Vec<u64> = all
                .iter()
                .filter(|s| self.node(**s).kind == "DeclStmt")
                .flat_map(|s| self.node(*s).inner.iter().map(|d| self.node(*d).at))
                .collect();
            let others = pieces.iter().enumerate().filter(|(j, _)| *j != i).flat_map(|(_, (_, all))| all);
            let has_names = !names.is_empty() && others.into_iter().any(|s| self.mentions(*s, &names));
            if !is_done && i + 1 < pieces.len()
                || count != breaks.len() - before
                || has_names && pieces.len() > 1
            {
                return Ok(false);
            }
        }
        self.dropped.extend(breaks);
        let mut rest = vec![];
        // The one for everything else comes last, wherever it stands.
        let mut order: Vec<usize> = (0..pieces.len()).filter(|i| !pieces[*i].0.contains(&None)).collect();
        order.extend((0..pieces.len()).filter(|i| pieces[*i].0.contains(&None)));
        let mut arms = vec![];
        for i in order {
            let (labels, all) = &pieces[i];
            let mut test = vec![];
            for l in labels.iter().flatten() {
                test.push(format!("{of} == {}", self.value(*l)?));
            }
            let steps = self.block(Around::Block, |b| {
                for s in all {
                    if leaves(b.steps.last().unwrap()) {
                        break;
                    }
                    b.statement(*s);
                }
                Ok(())
            })?;
            arms.push((if labels.contains(&None) { None } else { Some(test.join(" || ")) }, steps));
        }
        for (test, steps) in arms.into_iter().rev() {
            rest = match test {
                None => steps,
                Some(t) => vec![Step::If(t, steps, rest)],
            };
        }
        self.steps.last_mut().unwrap().extend(rest);
        Ok(true)
    }

    fn switch(&mut self, id: Id) -> Result<()> {
        let mut parts = self.node(id).inner.clone();
        let line = self.node(id).line;
        let steps = self.block(Around::Block, |b| {
            if b.node(id).is("hasInit") && b.node(parts[0]).kind != "DeclStmt" {
                let first = parts.remove(0);
                b.stated(first)?;
            }
            while b.node(parts[0]).kind == "DeclStmt" {
                let d = parts.remove(0);
                b.stated(d)?;
            }
            let ty = b.ty(parts[0])?.lean();
            let v = b.whole_value(parts[0])?;
            let of = b.fresh();
            b.emit(Step::Let(of.clone(), ty.to_string(), v));
            // The labels, each with the statements up to the next one.
            let mut pieces: Vec<(Vec<Option<Id>>, Vec<Id>)> = vec![];
            b.cases_of(parts[1], &mut pieces)?;
            let found: usize = pieces.iter().map(|(labels, _)| labels.len()).sum();
            if found != b.count_cases(parts[1]) {
                bail!("a case inside of another statement")
            }
            if b.plain_switch(&pieces, &of)? {
                return Ok(());
            }
            // A name that one piece declares can be used in the next one.
            if pieces.len() > 1 {
                for s in pieces.iter().flat_map(|(_, all)| all) {
                    b.hoist(*s)?;
                }
            }
            let mut tests = vec![];
            for (labels, _) in &pieces {
                for l in labels.iter().flatten() {
                    tests.push((*l, format!("{of} == {}", b.value(*l)?)));
                }
            }
            let test_of = |l: Id| tests.iter().find(|(i, _)| *i == l).map(|(_, t)| t.clone()).unwrap();
            let none = if tests.is_empty() {
                "true".to_string()
            } else {
                format!("!({})", tests.iter().map(|(_, t)| t.clone()).collect::<Vec<_>>().join(" || "))
            };
            let on = b.name("on");
            b.emit(Step::Mut(on.clone(), "Bool".to_string(), "false".to_string()));
            b.repeated(Around::Switch, line, |b| {
                for (labels, all) in &pieces {
                    let test: Vec<String> = labels.iter().map(|l| l.map_or(none.clone(), test_of)).collect();
                    let steps = b.apart(|b| {
                        b.emit(Step::Set(on.clone(), "true".to_string()));
                        for s in all {
                            if leaves(b.steps.last().unwrap()) {
                                break;
                            }
                            b.statement(*s);
                        }
                        // No case can jump over an object that begins, so what began here ends here.
                        if !leaves(b.steps.last().unwrap()) {
                            b.leave(b.scopes.len() - 1, false);
                        }
                        b.scopes.last_mut().unwrap().ends.clear();
                        Ok(())
                    })?;
                    b.emit(Step::If(format!("{on} || {}", test.join(" || ")), steps, vec![]));
                }
                b.emit(Step::Break);
                Ok(())
            })
        })?;
        self.steps.last_mut().unwrap().extend(steps);
        Ok(())
    }

    pub fn declared(&mut self, id: Id) -> Result<()> {
        let v = self.node(id);
        if !matches!(v.kind.as_str(), "VarDecl" | "DecompositionDecl") {
            return Ok(());
        }
        let ty = self.ty(id)?;
        let init = v.inner.iter().copied().find(|c| {
            let k = &self.node(*c).kind;
            !k.ends_with("Attr") && k != "BindingDecl" && !k.ends_with("Type")
        });
        if v.say("storageClass") == Some("extern") {
            return Ok(());
        }
        if is_reference_text(v.whole_type()) {
            let e = init.context("a reference to nothing")?;
            if let Some(name) = self.hoisted.get(&id).cloned() {
                let at = self.whole_kept(|b| b.address(e))?;
                self.emit(Step::Set(name, at));
                return Ok(());
            }
            let name = self.name(&v.name);
            let at = self.whole_kept(|b| b.address(e))?;
            self.emit(Step::Let(name.clone(), "Ptr".to_string(), at));
            self.variables.insert(v.at, Spot::Place(name));
        } else if v.say("storageClass") == Some("static") {
            let i = self.l.global(id, ty.clone());
            let at = format!("(Ptr.to {i} 0)");
            self.variables.insert(v.at, Spot::Place(at.clone()));
            // A table that is known before the program runs is data, and no steps.
            let data = init.and_then(|e| Body::of(&mut *self.l, id).cell(&ty, e));
            if let Some(data) = data {
                self.l.known.insert(i, data);
            } else if let Some(e) = init
                && !v.is("constexpr")
            {
                let guard = format!("(Ptr.to {} 0)", self.l.guard(id));
                let begun = self.bind("Bool", format!("load Bool {guard}"));
                let steps = self.apart(|b| {
                    b.whole(|b| b.begin(&ty, &at, e))?;
                    b.act(format!("store {guard} true"));
                    Ok(())
                })?;
                self.emit(Step::If(format!("!{begun}"), steps, vec![]));
            }
        } else if let Some(name) = self.hoisted.get(&id).cloned() {
            match self.variables.get(&v.at) {
                Some(Spot::Name(_)) => {
                    if let Some(e) = init {
                        let text = self.whole_value(e)?;
                        self.emit(Step::Set(name, text));
                    }
                }
                _ => {
                    if let Some(n) = self.l.own_bytes(&ty)? {
                        self.act(format!("blankOut {} {name}", paren(&n)));
                    }
                    if let Some(e) = init {
                        self.whole_kept(|b| b.begin(&ty, &name, e))?;
                    }
                    if self.has_end(&ty)? {
                        self.scopes.last_mut().unwrap().ends.push(End::Object(ty.clone(), name));
                    }
                }
            }
        } else if ty.is_scalar() && self.is_direct(self.root, v.at) && v.kind == "VarDecl" {
            let text = match init {
                Some(e) => self.whole_value(e)?,
                None => format!("(default : {})", ty.lean()),
            };
            let name = self.name(&v.name);
            self.emit(Step::Mut(name.clone(), ty.lean().to_string(), text));
            self.variables.insert(v.at, Spot::Name(name));
        } else {
            let is_given = v.is("nrvo") && ty == self.ret;
            let at = if is_given {
                "result".to_string()
            } else {
                let at = self.name(&v.name);
                let cell = self.l.blank(&ty)?;
                self.emit(Step::Bind(at.clone(), "Ptr".to_string(), format!("alloc {cell}")));
                at
            };
            self.variables.insert(v.at, Spot::Place(at.clone()));
            if let Some(e) = init {
                self.whole_kept(|b| b.begin(&ty, &at, e))?;
            }
            if self.has_end(&ty)? {
                let end = if is_given {
                    End::Given(ty.clone(), at.clone())
                } else {
                    End::Object(ty.clone(), at.clone())
                };
                self.scopes.last_mut().unwrap().ends.push(end);
            }
        }
        let names: Vec<Id> =
            v.inner.iter().copied().filter(|c| self.node(*c).kind == "BindingDecl").collect();
        for b in names {
            let n = self.node(b);
            // The value of a name stands for a part of the object, or for a variable that has what `get` gave.
            let e = n
                .inner
                .iter()
                .copied()
                .find(|c| self.node(*c).kind != "VarDecl")
                .context("a name without a value")?;
            let hidden = n.inner.iter().copied().find(|c| self.node(*c).kind == "VarDecl");
            if let Some(h) = hidden {
                self.declared(h)?;
            }
            let at = self.address(e)?;
            self.variables.insert(n.at, Spot::Place(at));
        }
        Ok(())
    }

    /// A whole expression whose temporaries can live on as long as the variable.
    fn whole_kept<T>(&mut self, make: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.whole(make)
    }

    pub fn begin(&mut self, ty: &Ty, at: &str, e: Id) -> Result<()> {
        if ty.is_scalar() {
            let v = self.value(e)?;
            self.act(format!("store {at} {}", paren(&v)));
            return Ok(());
        }
        self.build(e, at)
    }
}

pub fn paren(text: &str) -> String {
    let is_word = text.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '\''));
    if is_word || text.starts_with('(') && text.ends_with(')') && closes(text) {
        text.to_string()
    } else {
        format!("({text})")
    }
}

fn closes(text: &str) -> bool {
    let mut depth = 0;
    text.char_indices().all(|(i, c)| {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        depth > 0 || i + 1 == text.len()
    })
}
