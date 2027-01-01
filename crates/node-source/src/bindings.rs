//! What each binding has. The functions that make the bindings are read and followed: which object or template gets which function, class or
//! constant under which name. They call few things (`SetMethod`, `NODE_DEFINE_CONSTANT`, V8's templates), and each is known here by its name. What
//! is done to a binding by something else is said, never passed over; `the_program_has_the_same` compares the result with the pinned program.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use crate::ast::*;
use crate::parse::unconst;
use crate::source::{Source, initializers, statements};
use crate::token::Place;
use crate::types::{Arg, Cx, Entity, Inst, Ty, last};

pub type Id = usize;

/// What an expression stands for, as far as it matters for what a binding has.
#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    /// `nullptr`, or a handle without a value.
    Empty,
    Object(Id),
    Template(Id),
    /// The template of a class's instances, and that of its prototype.
    Instance(Id),
    Prototype(Id),
    Text(String),
    /// A symbol by its description.
    Symbol(String),
    Number(i128),
    BigInt(i128),
    Bool(bool),
    Function(Callback),
    List(Vec<Val>),
    /// A value of a class with its fields in their order.
    Struct(Rc<Class>, Vec<Val>),
    /// `env`, `realm`, `isolate`, `context`: what keeps strings, symbols and templates by name, by its class.
    Env(&'static str),
    /// An array, or a vector of values, that gets its items one after another.
    Items(Id),
    /// `v8::Signature`: whose objects a function takes as its `this`.
    Signature(Id),
    /// An address: a variable by its name.
    Address(String),
    Lambda(Rc<Lambda>),
    /// Something else, as it is written.
    Other(String),
}

/// A function of C++ that a program can call.
#[derive(Clone, Debug, PartialEq)]
pub struct Callback {
    /// Its whole name with the arguments of templates.
    pub name: String,
    /// Where its body is.
    pub place: Option<Place>,
    /// The class whose objects it takes as its `this`. V8 refuses any other before the function runs.
    pub receiver: Option<Id>,
}

/// The name of a member.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Key {
    Text(String),
    Symbol(String),
}

impl Key {
    pub fn show(&self) -> String {
        match self {
            Key::Text(t) => t.clone(),
            Key::Symbol(s) => format!("[{s}]"),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Content {
    Value(Val),
    /// The functions of an accessor.
    Accessor(Val, Val),
    /// A value that is asked for each time: it looks like one that is there.
    Native(Val, Val),
    /// A value that is asked for once, when somebody wants it first.
    Lazy(Val),
}

/// `ReadOnly`, `DontEnum`, `DontDelete`
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Attributes {
    pub read_only: bool,
    pub dont_enum: bool,
    pub dont_delete: bool,
}

#[derive(Clone, Debug)]
pub struct Member {
    pub key: Key,
    pub content: Content,
    pub attributes: Attributes,
    /// Whether a function has the member's name as its `name`: `SetFastMethod` on an object does not give it one.
    pub is_named: bool,
    /// The condition that it is there under, when it depends on something.
    pub when: Option<String>,
    pub place: Place,
    /// Where the function is that puts it there.
    pub by: Place,
}

/// A class that C++ defines, `FunctionTemplate`.
#[derive(Clone, Debug, Default)]
pub struct Template {
    pub name: Option<String>,
    pub constructor: Option<Callback>,
    pub parent: Option<Id>,
    pub prototype: Vec<Member>,
    pub instance: Vec<Member>,
    pub statics: Vec<Member>,
    /// What is asked instead of the objects' own properties, by what for: `named getter`, `indexed query`.
    pub handlers: Vec<(String, Callback)>,
    /// What `length` says.
    pub length: i128,
    /// Whether it is only a function: `ConstructorBehavior::kThrow`.
    pub no_constructor: bool,
    /// Whether it is only the function of an accessor.
    pub is_accessor: bool,
    pub read_only_prototype: bool,
    pub place: Place,
}

#[derive(Clone, Debug, Default)]
pub struct Object {
    pub members: Vec<Member>,
    /// The class that it is made from.
    pub of: Option<Id>,
    /// Whether its prototype is `null`.
    pub bare: bool,
    /// The function that gives it its members, when these depend on how the program was built or runs.
    pub made: Option<Callback>,
    /// Whether it takes no more members.
    pub is_closed: bool,
}

#[derive(Clone, Debug)]
pub struct Binding {
    pub name: String,
    pub object: Id,
    pub place: Place,
}

/// All bindings, with the objects and classes that they have.
#[derive(Default)]
pub struct Bindings {
    pub bindings: Vec<Binding>,
    pub objects: Vec<Object>,
    /// The items of arrays by their places.
    pub arrays: Vec<BTreeMap<i128, Val>>,
    pub templates: Vec<Template>,
    /// What is done to a binding and could not be followed.
    pub open: Vec<(Place, String)>,
}

/// The names that `env` keeps: strings and symbols, by their getters.
#[derive(Default)]
pub struct Names {
    pub strings: BTreeMap<String, String>,
    pub symbols: BTreeMap<String, String>,
    /// The symbols in their order, and those that no program sees.
    pub own: Vec<(String, String)>,
    pub private: Vec<(String, String)>,
}

/// An activation of a function.
struct Frame {
    /// Where the function is.
    place: Place,
    vars: HashMap<String, Val>,
    cx: Cx,
    /// The conditions around the statement that nothing here decides.
    when: Vec<String>,
    returned: Option<Val>,
}

pub struct Reader<'s> {
    source: &'s Source,
    names: &'s Names,
    out: Bindings,
    /// What `env->set_x(…)` was given.
    kept: BTreeMap<String, Val>,
    /// The functions that were run.
    ran: BTreeSet<Place>,
    /// The types of the functions that were given to somebody, by their names.
    types: HashMap<String, Ty>,
    depth: usize,
}

/// The functions that are not followed: what they give an object is not in the source.
const OPAQUE: &[&str] = &["node::SetVersions"];

const ENVIRONMENT: Val = Val::Env("node::Environment");
const ISOLATE_DATA: Val = Val::Env("node::IsolateData");
const REALM: Val = Val::Env("node::Realm");
const CONTEXT: Val = Val::Env("v8::Context");
const ISOLATE: Val = Val::Env("v8::Isolate");

impl<'s> Reader<'s> {
    pub fn new(source: &'s Source, names: &'s Names) -> Reader<'s> {
        Reader {
            source,
            names,
            out: Bindings::default(),
            kept: BTreeMap::new(),
            ran: BTreeSet::new(),
            types: HashMap::new(),
            depth: 0,
        }
    }

    /// All bindings that the files register.
    pub fn read(mut self) -> Bindings {
        // For each binding, what the isolate's part of it is made by, and then the context's.
        let mut makers: BTreeMap<String, Vec<(bool, Name, Place, String)>> = BTreeMap::new();
        for used in &self.source.invocations {
            let per_context = match &*used.name {
                "NODE_BINDING_CONTEXT_AWARE_INTERNAL" => true,
                "NODE_BINDING_PER_ISOLATE_INIT" => false,
                _ => continue,
            };
            let [Expr { kind: ExprKind::Name(binding), .. }, Expr { kind: ExprKind::Name(function), .. }] =
                &used.args[..]
            else {
                self.out.open.push((used.place, format!("{} without two names", used.name)));
                continue;
            };
            makers.entry(binding.plain()).or_default().push((
                per_context,
                function.clone(),
                used.place,
                used.scope.clone(),
            ));
        }
        for (binding, mut makers) in makers {
            makers.sort_by_key(|m| m.0);
            let object = self.object();
            let place = makers.last().map_or(Place::default(), |m| m.2);
            for (per_context, function, place, scope) in makers {
                let cx = Cx { scope, file: place.file, ..Cx::default() };
                let args = if per_context {
                    vec![Val::Object(object), Val::Empty, CONTEXT, Val::Empty]
                } else {
                    vec![ISOLATE_DATA, Val::Object(object)]
                };
                match self.source.entity(&function, &cx) {
                    Some(Entity::Functions(found, inst)) if found.iter().any(|f| f.body.is_some()) => {
                        self.call_one(&found, inst.as_ref(), None, args);
                    }
                    _ => self.out.open.push((place, format!("{function} has no body"))),
                }
            }
            self.out.bindings.push(Binding { name: binding, object, place });
        }
        self.process();
        self.others();
        self.out
    }

    /// The object `process`, which C++ makes in two functions: before the start, and when `lib/internal/bootstrap/node.js` asks for the rest.
    fn process(&mut self) {
        let source = self.source;
        let run = |name: &str| {
            source.functions.get(name).and_then(|f| f.iter().find(|f| f.body.is_some())).cloned()
        };
        let (Some(create), Some(patch)) = (run("node::CreateProcessObject"), run("node::PatchProcessObject"))
        else {
            self.out.open.push((Place::default(), "`process` is made by something else".to_string()));
            return;
        };
        match self.run(&create, None, vec![], vec![REALM]) {
            Val::Object(object) => {
                self.run(&patch, None, vec![], vec![Val::List(vec![Val::Object(object)])]);
                self.out.bindings.push(Binding { name: "process".to_string(), object, place: create.place });
            }
            other => self.out.open.push((create.place, format!("`process` is not known: {other:?}"))),
        }
    }

    /// The classes that no binding has, and whose objects C++ gives to a program: each is made by a function of its own when the first one is needed.
    fn others(&mut self) {
        let source = self.source;
        for f in source.functions.values().flatten().filter(|f| f.body.is_some() && f.template.is_empty()) {
            let gives = f.ret.as_ref().is_some_and(|t| {
                t.to_string().contains("FunctionTemplate") || t.to_string().ends_with("Local<Function>")
            });
            let cx = source.body_of(f, None, vec![]);
            let env =
                |p: &Param| match source.resolve(&p.ty, &cx).class().map(|c| c.name.to_string()).as_deref() {
                    Some("node::Environment") => Some(ENVIRONMENT),
                    Some("node::IsolateData") => Some(ISOLATE_DATA),
                    Some("node::Realm") => Some(REALM),
                    Some("v8::Isolate") => Some(ISOLATE),
                    _ => None,
                };
            let args: Option<Vec<Val>> = f.params.iter().map(env).collect();
            if gives
                && !self.ran.contains(&f.place)
                && let Some(args) = args
            {
                self.run(f, None, vec![], args);
            }
        }
    }

    fn object(&mut self) -> Id {
        self.out.objects.push(Object::default());
        self.out.objects.len() - 1
    }

    /// The items of a list.
    fn items(&self, v: &Val) -> Option<Vec<Val>> {
        match v {
            Val::List(items) => Some(items.clone()),
            Val::Items(id) => Some(self.out.arrays[*id].values().cloned().collect()),
            _ => None,
        }
    }

    fn array(&mut self) -> Id {
        self.out.arrays.push(BTreeMap::new());
        self.out.arrays.len() - 1
    }

    fn open(&mut self, place: Place, what: String) {
        if !self.out.open.contains(&(place, what.clone())) {
            self.out.open.push((place, what));
        }
    }

    /// Whether a value can be the argument for a parameter of this type.
    fn fits(&self, v: &Val, ty: &Ty) -> bool {
        let class = ty.class().map(|c| &*c.name);
        match v {
            Val::Env(name) => class.is_none_or(|c| {
                c == *name || (*name == "v8::Context" && c == "v8::Local") || c == "v8::FunctionCallbackInfo"
            }),
            Val::Object(_) | Val::Template(_) | Val::Instance(_) | Val::Prototype(_) => {
                class == Some("v8::Local")
            }
            Val::Function(_) => class.is_none(),
            _ => true,
        }
    }

    /// Runs the function that takes these arguments.
    fn call_one(
        &mut self,
        found: &[Rc<Function>],
        inst: Option<&Rc<Inst>>,
        given: Option<Vec<Arg>>,
        args: Vec<Val>,
    ) -> Option<Val> {
        let chosen = found
            .iter()
            .filter(|f| f.body.is_some() && f.params.len() >= args.len())
            .filter(|f| self.is_enough(found, f, inst, args.len()))
            .filter(|f| {
                let cx = self.source.body_of(f, inst, vec![]);
                f.params.iter().zip(&args).all(|(p, v)| self.fits(v, &self.source.resolve(&p.ty, &cx)))
            })
            .min_by_key(|f| f.params.len())?
            .clone();
        Some(self.run(&chosen, inst, given.unwrap_or_default(), args))
    }

    /// Whether a function can be called with so few arguments: a default stands in the definition or in the declaration.
    fn is_enough(
        &self,
        found: &[Rc<Function>],
        f: &Rc<Function>,
        inst: Option<&Rc<Inst>>,
        given: usize,
    ) -> bool {
        let types = |f: &Function| -> Vec<Ty> {
            let cx = self.source.body_of(f, inst, vec![]);
            f.params.iter().map(|p| self.source.resolve(&p.ty, &cx)).collect()
        };
        let has = |f: &Function| f.params.iter().skip(given).all(|p| p.default.is_some());
        has(f) || found.iter().any(|d| d.params.len() == f.params.len() && has(d) && types(d) == types(f))
    }

    /// Runs a function's body with these arguments.
    fn run(&mut self, f: &Rc<Function>, inst: Option<&Rc<Inst>>, given: Vec<Arg>, args: Vec<Val>) -> Val {
        let Some(body) = &f.body else { return Val::Other(f.name.clone()) };
        if OPAQUE.contains(&f.name.as_str()) {
            for v in &args {
                if let Val::Object(o) = v {
                    self.out.objects[*o].made =
                        Some(Callback { name: f.name.clone(), place: Some(f.place), receiver: None });
                }
            }
            return Val::Empty;
        }
        if self.depth > 12 {
            self.open(f.place, format!("{} is called too deep", f.name));
            return Val::Other(f.name.clone());
        }
        self.ran.insert(f.place);
        let types: Vec<Option<Ty>> =
            args.iter().map(|v| callback_name(v).and_then(|n| self.types.get(n).cloned())).collect();
        let cx = self.source.body_for(f, inst, given, &types);
        let mut vars = HashMap::new();
        let mut args = args.into_iter();
        for param in &f.params {
            // What is not given is how something is kept in Node's own snapshot; there is none here.
            let value = args.next().unwrap_or(Val::Empty);
            if let Some(name) = &param.name {
                vars.insert(name.to_string(), value);
            }
        }
        let mut frame = Frame { place: f.place, vars, cx, when: vec![], returned: None };
        self.depth += 1;
        if let Some(inits) = &f.inits {
            match initializers(inits, &self.source.types) {
                Ok(inits) => inits.iter().for_each(|(name, e)| self.initializer(name, e, &mut frame)),
                Err(e) => self.open(f.place, format!("{}: {e:#}", f.name)),
            }
        }
        match statements(body, &self.source.types) {
            Ok(body) => self.block(&body, &mut frame),
            Err(e) => self.open(f.place, format!("{}: {e:#}", f.name)),
        }
        self.depth -= 1;
        frame.returned.unwrap_or(Val::Empty)
    }

    /// What a constructor gives to a base, which can set members too.
    fn initializer(&mut self, name: &Name, e: &Expr, frame: &mut Frame) {
        let ExprKind::Construct(_, given) = &e.kind else { return };
        let given: Vec<Val> = given.iter().map(|a| self.eval(a, frame)).collect();
        if !given.iter().any(is_part) {
            return;
        }
        let Some(Entity::Type(Ty::Class(inst))) = self.source.entity(name, &frame.cx) else { return };
        let constructor = format!("{}::{}", inst.name, last(&inst.name));
        if let Some(found) = self.source.functions.get(&constructor).cloned() {
            self.call_one(&found, Some(&inst), None, given);
        }
    }

    fn block(&mut self, body: &[Stmt], frame: &mut Frame) {
        for s in body {
            if frame.returned.is_some() {
                return;
            }
            self.statement(s, frame);
        }
    }

    fn statement(&mut self, s: &Stmt, frame: &mut Frame) {
        match &s.kind {
            StmtKind::Decl(locals) => {
                for local in locals {
                    let is_vector = matches!(unconst(&local.ty), Type::Named(n) if ["LocalVector", "vector"].contains(&n.last()));
                    let value = match &local.init {
                        Init::None if is_vector => Val::Items(self.array()),
                        Init::Args(args) if is_vector => {
                            let given: Vec<Val> = args.iter().map(|a| self.eval(a, frame)).collect();
                            match given.into_iter().find(|v| matches!(v, Val::List(_))) {
                                Some(list) => list,
                                None => Val::Items(self.array()),
                            }
                        }
                        Init::None => match unconst(&local.ty) {
                            Type::Named(n) if n.last() == "Local" => Val::Empty,
                            _ => Val::Other(local.name.to_string()),
                        },
                        Init::Value(e) | Init::List(e) => self.eval(e, frame),
                        Init::Args(args) => {
                            let args: Vec<Val> = args.iter().map(|a| self.eval(a, frame)).collect();
                            args.into_iter().next().unwrap_or(Val::Empty)
                        }
                    };
                    frame.vars.insert(local.name.to_string(), value);
                }
            }
            StmtKind::Expr(e) => {
                self.eval(e, frame);
            }
            StmtKind::Block(body) => self.block(body, frame),
            StmtKind::Return(e) => {
                let value = e.as_ref().map_or(Val::Empty, |e| self.eval(e, frame));
                frame.returned = Some(value);
            }
            StmtKind::If { init, cond, yes, no, .. } => {
                if let Some(init) = init {
                    self.statement(init, frame);
                }
                match self.eval(cond, frame) {
                    Val::Bool(true) => self.statement(yes, frame),
                    Val::Bool(false) => {
                        if let Some(no) = no {
                            self.statement(no, frame);
                        }
                    }
                    _ => {
                        // A way out when something has failed.
                        if leaves(yes) && no.is_none() {
                            return;
                        }
                        self.under(cond.to_string(), yes, frame);
                        if let Some(no) = no {
                            self.under(format!("!{cond}"), no, frame);
                        }
                    }
                }
            }
            StmtKind::Each { local, range, body } => {
                let items = match self.eval(range, frame) {
                    Val::List(items) => items,
                    _ => vec![Val::Other(local.name.to_string())],
                };
                for item in items {
                    frame.vars.insert(local.name.to_string(), item);
                    self.statement(body, frame);
                }
            }
            StmtKind::For { init, cond, next, body } => {
                if let Some(init) = init {
                    self.statement(init, frame);
                }
                for _ in 0..1000 {
                    let goes_on = cond.as_ref().map_or(Val::Bool(true), |c| self.eval(c, frame));
                    if goes_on == Val::Bool(false) || frame.returned.is_some() {
                        break;
                    }
                    self.statement(body, frame);
                    if !matches!(goes_on, Val::Bool(_)) {
                        break;
                    }
                    if let Some(next) = next {
                        self.eval(next, frame);
                    }
                }
            }
            StmtKind::While { body, .. } | StmtKind::Do { body, .. } | StmtKind::Switch { body, .. } => {
                self.statement(body, frame)
            }
            _ => {}
        }
    }

    /// A statement that runs only when something holds that nothing here knows.
    fn under(&mut self, condition: String, s: &Stmt, frame: &mut Frame) {
        frame.when.push(condition);
        self.statement(s, frame);
        frame.returned = None;
        frame.when.pop();
    }

    fn assign(&mut self, target: &Expr, value: Val, frame: &mut Frame) {
        if let ExprKind::Name(name) = &target.kind
            && name.parts.len() == 1
        {
            frame.vars.insert(name.last().to_string(), value);
        }
    }

    /// The value of a variable of the source.
    fn variable(&mut self, v: &Rc<Variable>, inst: Option<Rc<Inst>>) -> Val {
        let e = match &v.init {
            Init::Value(e) | Init::List(e) => e,
            _ => return Val::Other(v.name.clone()),
        };
        let cx = match inst {
            Some(inst) => self.source.inside(&inst),
            None => Cx { scope: v.scope.clone(), file: v.place.file, ..Cx::default() },
        };
        let ty = self.source.resolve(&v.ty, &cx);
        if let Some(n) = self.source.number(e, &cx) {
            return Val::Number(n);
        }
        let mut frame = Frame { place: v.place, vars: HashMap::new(), cx, when: vec![], returned: None };
        let value = self.eval(e, &mut frame);
        // A list of values of a class, each written as a list.
        let of = match &ty {
            Ty::Array(of, _) => of.class(),
            _ => None,
        };
        let class = of.and_then(|c| self.source.definition(c)).cloned();
        match (value, class) {
            (Val::List(items), Some(class)) => {
                let item = |v: Val| match v {
                    Val::List(fields) => Val::Struct(class.clone(), fields),
                    v => v,
                };
                Val::List(items.into_iter().map(item).collect())
            }
            (v, _) => v,
        }
    }

    fn eval(&mut self, e: &Expr, frame: &mut Frame) -> Val {
        let other = || Val::Other(e.to_string());
        match &e.kind {
            ExprKind::Int(n, _) => Val::Number(*n),
            ExprKind::Char(c) => Val::Number(i128::from(*c)),
            ExprKind::Bool(b) => Val::Bool(*b),
            ExprKind::Str(s) => Val::Text(String::from_utf8_lossy(s).into_owned()),
            ExprKind::Null => Val::Empty,
            ExprKind::Name(name) => {
                if name.parts.len() == 1
                    && let Some(v) = frame.vars.get(name.last())
                {
                    return v.clone();
                }
                match self.source.entity(name, &frame.cx) {
                    Some(Entity::Constant(e, _)) if e.name == "v8::PropertyAttribute" => {
                        Val::Other(name.last().to_string())
                    }
                    Some(Entity::Constant(_, n) | Entity::Argument(Arg::Number(n))) => Val::Number(n),
                    Some(Entity::Argument(Arg::Function(name))) => {
                        Val::Function(Callback { name: name.to_string(), place: None, receiver: None })
                    }
                    Some(Entity::Functions(found, inst)) => {
                        Val::Function(self.callback(&found, inst.as_ref(), name, frame))
                    }
                    Some(Entity::Variable(v, inst)) => self.variable(&v, inst),
                    _ => other(),
                }
            }
            ExprKind::Unary("&", inner) => match &inner.kind {
                ExprKind::Name(name) if name.parts.len() == 1 && frame.vars.contains_key(name.last()) => {
                    Val::Address(name.last().to_string())
                }
                _ => self.eval(inner, frame),
            },
            ExprKind::Unary("*", inner) => self.eval(inner, frame),
            ExprKind::Unary("!", inner) => match self.eval(inner, frame) {
                Val::Bool(b) => Val::Bool(!b),
                Val::Empty => Val::Bool(true),
                v if is_part(&v) => Val::Bool(false),
                _ => other(),
            },
            ExprKind::Unary("++", inner) | ExprKind::After("++", inner) => {
                let before = self.eval(inner, frame);
                if let Val::Number(n) = before {
                    self.assign(inner, Val::Number(n + 1), frame);
                }
                before
            }
            ExprKind::Unary(..) => self.source.number(e, &frame.cx).map_or_else(other, Val::Number),
            ExprKind::Binary(op @ ("==" | "!="), a, b) => {
                let (a, b) = (self.eval(a, frame), self.eval(b, frame));
                let same = match (&a, &b) {
                    (Val::Empty, Val::Empty) => Some(true),
                    (Val::Empty, v) | (v, Val::Empty) if is_part(v) || matches!(v, Val::Env(_)) => {
                        Some(false)
                    }
                    (Val::Number(a), Val::Number(b)) => Some(a == b),
                    (Val::Text(a), Val::Text(b)) => Some(a == b),
                    _ => None,
                };
                same.map_or_else(other, |s| Val::Bool(s == (*op == "==")))
            }
            ExprKind::Binary("<", a, b) => match (self.eval(a, frame), self.eval(b, frame)) {
                (Val::Number(a), Val::Number(b)) => Val::Bool(a < b),
                _ => other(),
            },
            ExprKind::Binary(op @ ("&&" | "||"), a, b) => {
                let decides = *op == "||";
                match self.eval(a, frame) {
                    Val::Bool(x) if x == decides => Val::Bool(x),
                    Val::Bool(_) => self.eval(b, frame),
                    _ => match self.eval(b, frame) {
                        Val::Bool(x) if x == decides => Val::Bool(x),
                        _ => other(),
                    },
                }
            }
            ExprKind::Binary(op, a, b) => match (*op, self.eval(a, frame), self.eval(b, frame)) {
                ("+", Val::Text(a), Val::Text(b)) => Val::Text(a + &b),
                // Attributes are kept as they are written.
                ("|", Val::Other(a), Val::Other(b)) => Val::Other(format!("{a} | {b}")),
                _ => self.source.number(e, &frame.cx).map_or_else(other, Val::Number),
            },
            ExprKind::Assign("=", target, value) => {
                let value = self.eval(value, frame);
                self.assign(target, value.clone(), frame);
                value
            }
            ExprKind::Conditional(c, a, b) => match self.eval(c, frame) {
                Val::Bool(true) => self.eval(a, frame),
                Val::Bool(false) => self.eval(b, frame),
                // A function that is there or not.
                _ => match (self.eval(a, frame), self.eval(b, frame)) {
                    (Val::Function(f), Val::Empty) | (Val::Empty, Val::Function(f)) => Val::Function(f),
                    _ => other(),
                },
            },
            ExprKind::Cast(_, _, e) => self.eval(e, frame),
            ExprKind::Construct(ty, args) => match args.len() {
                1 => self.eval(&args[0], frame),
                0 if ty.to_string().contains("Local<") => Val::Empty,
                _ => other(),
            },
            ExprKind::List(items) => {
                if items.is_empty() {
                    return Val::Empty;
                }
                Val::List(items.iter().map(|(_, e)| self.eval(e, frame)).collect())
            }
            ExprKind::Index(list, i) => match (self.eval(list, frame), self.eval(i, frame)) {
                (Val::List(items), Val::Number(i)) => {
                    usize::try_from(i).ok().and_then(|i| items.get(i).cloned()).unwrap_or_else(other)
                }
                _ => other(),
            },
            ExprKind::Member(base, _, name) => match self.eval(base, frame) {
                Val::Struct(class, values) => {
                    let i = class.fields.iter().position(|f| last(&f.name) == name.last());
                    i.and_then(|i| values.get(i).cloned()).unwrap_or_else(other)
                }
                _ => other(),
            },
            ExprKind::Call(callee, args) => self.call(e, callee, args, frame),
            ExprKind::Lambda(l) => Val::Lambda(l.clone()),
            ExprKind::Sizeof(_) | ExprKind::SizeofType(_) => {
                self.source.number(e, &frame.cx).map_or_else(other, Val::Number)
            }
            _ => other(),
        }
    }

    /// A function as a value, by its whole name.
    fn callback(
        &mut self,
        found: &[Rc<Function>],
        inst: Option<&Rc<Inst>>,
        wanted: &Name,
        frame: &Frame,
    ) -> Callback {
        let args = wanted.args().map_or(String::new(), |args| {
            let shown: Vec<String> =
                args.iter().map(|a| self.source.argument(a, &frame.cx).to_string()).collect();
            format!("<{}>", shown.join(", "))
        });
        let written: Vec<&Rc<Function>> = found.iter().filter(|f| f.body.is_some()).collect();
        // Of several with one name, V8 is given the one that takes what it hands a callback.
        let chosen = written.iter().find(|f| takes_a_call(f)).or(written.first()).copied();
        let name = format!("{}{args}", self.source.function_name(&found[0], inst));
        self.types.insert(name.clone(), self.source.type_of(chosen.unwrap_or(&found[0]), inst));
        Callback { name, place: chosen.map(|f| f.place), receiver: None }
    }

    fn members(&mut self, holder: &Val) -> Option<&mut Vec<Member>> {
        match holder {
            Val::Object(o) => Some(&mut self.out.objects[*o].members),
            Val::Template(t) => Some(&mut self.out.templates[*t].statics),
            Val::Instance(t) => Some(&mut self.out.templates[*t].instance),
            Val::Prototype(t) => Some(&mut self.out.templates[*t].prototype),
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn define(
        &mut self,
        holder: &Val,
        key: Val,
        content: Content,
        attributes: Attributes,
        place: Place,
        frame: &Frame,
    ) {
        let key = match key {
            Val::Text(t) => Key::Text(t),
            Val::Symbol(s) => Key::Symbol(s),
            other => {
                self.open(place, format!("a member whose name is not known: {other:?}"));
                return;
            }
        };
        let when = (!frame.when.is_empty()).then(|| frame.when.join(" && "));
        let Some(members) = self.members(holder) else {
            self.open(place, format!("`{}` is set on something that is not known: {holder:?}", key.show()));
            return;
        };
        let is_named = !matches!(key, Key::Symbol(_));
        let member = Member { key: key.clone(), content, attributes, is_named, when, place, by: frame.place };
        // Set again: the later one is there.
        match members.iter_mut().find(|m| m.key == key && m.when == member.when) {
            Some(before) => *before = member,
            None => members.push(member),
        }
    }

    fn template(
        &mut self,
        constructor: Val,
        signature: Val,
        length: Val,
        behavior: Val,
        place: Place,
    ) -> Val {
        let receiver = if let Val::Signature(class) = signature { Some(class) } else { None };
        let constructor = match constructor {
            Val::Function(f) => Some(Callback { receiver, ..f }),
            _ => None,
        };
        let length = if let Val::Number(n) = length { n } else { 0 };
        // `enum class ConstructorBehavior { kThrow, kAllow }`
        let no_constructor = behavior == Val::Number(0);
        self.out.templates.push(Template {
            constructor,
            length,
            no_constructor,
            place,
            ..Template::default()
        });
        Val::Template(self.out.templates.len() - 1)
    }

    fn call(&mut self, e: &Expr, callee: &Expr, args: &[Expr], frame: &mut Frame) -> Val {
        let other = || Val::Other(e.to_string());
        let place = e.place;
        match &callee.kind {
            ExprKind::Member(base, _, name) => {
                let on = self.eval(base, frame);
                let given: Vec<Val> = args.iter().map(|a| self.eval(a, frame)).collect();
                self.method(e, on, name, given, place, frame)
            }
            ExprKind::Name(name) => {
                let given: Vec<Val> = args.iter().map(|a| self.eval(a, frame)).collect();
                if name.parts.len() == 1
                    && let Some(Val::Lambda(l)) = frame.vars.get(name.last()).cloned()
                {
                    return self.lambda(&l, given, frame);
                }
                self.function(e, name, args, given, place, frame)
            }
            ExprKind::Call(..) | ExprKind::Index(..) => {
                self.eval(callee, frame);
                other()
            }
            _ => other(),
        }
    }

    /// Runs a lambda, which sees the variables of the function around it.
    fn lambda(&mut self, l: &Lambda, given: Vec<Val>, frame: &mut Frame) -> Val {
        let (vars, before) = (frame.vars.clone(), frame.returned.take());
        for (param, value) in l.params.iter().zip(given) {
            if let Some(name) = &param.name {
                frame.vars.insert(name.to_string(), value);
            }
        }
        self.block(&l.body, frame);
        frame.vars = vars;
        std::mem::replace(&mut frame.returned, before).unwrap_or(Val::Empty)
    }

    fn method(
        &mut self,
        e: &Expr,
        on: Val,
        name: &Name,
        given: Vec<Val>,
        place: Place,
        frame: &mut Frame,
    ) -> Val {
        let other = || Val::Other(e.to_string());
        let method = name.last();
        match method {
            "NewInstance" if matches!(on, Val::Template(_)) => {
                let object = self.object();
                self.out.objects[object].of = if let Val::Template(t) = on { Some(t) } else { None };
                return Val::Object(object);
            }
            "ToLocalChecked" | "Check" | "FromJust" | "FromMaybe" | "As" | "GetFunction" | "NewInstance" => {
                return on;
            }
            // `scope.Escape(x)`
            "Escape" => return given.into_iter().next().unwrap_or(on),
            "IsJust" => {
                return match on {
                    Val::Empty => Val::Bool(false),
                    Val::Other(_) => other(),
                    _ => Val::Bool(true),
                };
            }
            "IsEmpty" | "IsNothing" => {
                return match on {
                    Val::Empty => Val::Bool(true),
                    v if is_part(&v) => Val::Bool(false),
                    Val::Other(_) => other(),
                    _ => Val::Bool(false),
                };
            }
            "ToLocal" | "To" => {
                if let Some(Val::Address(x)) = given.first() {
                    frame.vars.insert(x.clone(), on);
                }
                return Val::Bool(true);
            }
            _ => {}
        }
        match &on {
            Val::Object(_) | Val::Template(_) | Val::Instance(_) | Val::Prototype(_) => {
                self.part(e, &on, method, given, place, frame)
            }
            Val::Env(class) => self.environment(e, class, name, given, place, frame),
            Val::Symbol(s) if method == "Description" => Val::Text(s.clone()),
            Val::List(_) if method == "data" => on,
            Val::Items(id) => {
                let items = &mut self.out.arrays[*id];
                let next = items.last_key_value().map_or(0, |(i, _)| i + 1);
                match (method, &given[..]) {
                    ("push_back" | "emplace_back", [value]) => {
                        items.insert(next, value.clone());
                    }
                    // `array->Set(context, 3, value)`
                    ("Set", [_, Val::Number(i), value]) => {
                        items.insert(*i, value.clone());
                    }
                    ("data", _) => return on,
                    ("size", _) => return Val::Number(next),
                    ("reserve", _) => {}
                    _ => self.open(place, format!("`{method}` on an array: {e}")),
                }
                Val::Empty
            }
            _ => {
                if given.iter().any(is_part) && !["Register", "Reset", "Call", "push_back"].contains(&method)
                {
                    self.open(place, format!("a part of a binding is given to `{method}`: {e}"));
                }
                other()
            }
        }
    }

    /// A method of a part of a binding.
    fn part(
        &mut self,
        e: &Expr,
        on: &Val,
        method: &str,
        mut given: Vec<Val>,
        place: Place,
        frame: &mut Frame,
    ) -> Val {
        // The context or the isolate stands first where it is asked for.
        if given.len() > 1 && matches!(given[0], Val::Env(_) | Val::Other(_)) {
            given.remove(0);
        }
        let mut given = given.into_iter();
        let mut next = || given.next().unwrap_or(Val::Empty);
        match (method, on) {
            ("Set" | "DefineOwnProperty" | "CreateDataProperty", _) => {
                let (key, value, more) = (next(), next(), next());
                self.define(on, key, Content::Value(value), attributes(&more), place, frame);
            }
            ("SetAccessorProperty", _) => {
                let (key, get, set, more) = (next(), next(), next(), next());
                let of = |r: &mut Self, v: Val| match v {
                    Val::Template(t) => {
                        r.out.templates[t].is_accessor = true;
                        r.out.templates[t].constructor.clone().map_or(Val::Empty, Val::Function)
                    }
                    v => v,
                };
                let (get, set) = (of(self, get), of(self, set));
                self.define(on, key, Content::Accessor(get, set), attributes(&more), place, frame);
            }
            ("SetNativeDataProperty" | "SetLazyDataProperty", _) => {
                let (key, get) = (next(), next());
                let content = if method == "SetNativeDataProperty" {
                    Content::Native(get, next())
                } else {
                    Content::Lazy(get)
                };
                let more =
                    given.map(|v| attributes(&v)).find(|a| *a != Attributes::default()).unwrap_or_default();
                self.define(on, key, content, more, place, frame);
                // An object gets those of its template before everything else, the last one first (`AccessorInfo::AppendUnique` in V8).
                let has_context = matches!(&e.kind, ExprKind::Call(_, args)
                    if args.first().is_some_and(|a| a.to_string().to_lowercase().contains("context")));
                if !has_context
                    && let Some(members) = self.members(on)
                    && let Some(last) = members.pop()
                {
                    members.insert(0, last);
                }
            }
            ("InstanceTemplate", Val::Template(t)) => return Val::Instance(*t),
            ("PrototypeTemplate", Val::Template(t)) => return Val::Prototype(*t),
            ("Inherit", Val::Template(t)) => match next() {
                Val::Template(parent) => self.out.templates[*t].parent = Some(parent),
                v => self.open(place, format!("a class inherits something that is not known: {v:?}")),
            },
            ("SetClassName" | "SetName", Val::Template(t)) => match next() {
                Val::Text(name) => self.out.templates[*t].name = Some(name),
                v => self.open(place, format!("a class has a name that is not known: {v:?}")),
            },
            ("SetLength", Val::Template(t)) => match next() {
                Val::Number(n) => self.out.templates[*t].length = n,
                v => self.open(place, format!("a class has a length that is not known: {v:?}")),
            },
            ("ReadOnlyPrototype", Val::Template(t)) => self.out.templates[*t].read_only_prototype = true,
            ("SetPrototypeV2", Val::Object(o)) => self.out.objects[*o].bare = true,
            // A property that no program sees.
            ("SetPrivate", _) => {}
            ("SetIntegrityLevel", Val::Object(o)) => {
                // `kFrozen`, or `kSealed`
                let is_frozen = e.to_string().contains("kFrozen");
                self.out.objects[*o].is_closed = true;
                for member in &mut self.out.objects[*o].members {
                    member.attributes.dont_delete = true;
                    member.attributes.read_only |= is_frozen;
                }
            }
            ("SetHandler", Val::Instance(t)) => {
                let configuration = match &e.kind {
                    ExprKind::Call(_, args) => args.first(),
                    _ => None,
                };
                let of = match configuration.map(|c| &c.kind) {
                    Some(ExprKind::Call(callee, args)) => match &callee.kind {
                        ExprKind::Name(n) if n.last() == "NamedPropertyHandlerConfiguration" => {
                            Some(("named", args))
                        }
                        ExprKind::Name(n) if n.last() == "IndexedPropertyHandlerConfiguration" => {
                            Some(("indexed", args))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let Some((which, args)) = of else {
                    return {
                        self.open(place, format!("a class asks something that is not known: {e}"));
                        Val::Empty
                    };
                };
                let kinds = ["getter", "setter", "query", "deleter", "enumerator", "definer", "descriptor"];
                for (kind, arg) in kinds.iter().zip(args) {
                    if let Val::Function(f) = self.eval(arg, frame) {
                        self.out.templates[*t].handlers.push((format!("{which} {kind}"), f));
                    }
                }
            }
            ("SetInternalFieldCount" | "Reset", _) => {}
            ("IsObject" | "IsFunction", _) => {}
            // What C++ keeps behind an object is nothing that a program sees.
            ("InternalFieldCount" | "SetAlignedPointerInInternalField", _) => {
                return Val::Other(e.to_string());
            }
            _ => self.open(place, format!("`{method}` on a part of a binding: {e}")),
        }
        // It went well.
        Val::Bool(true)
    }

    /// A method of the environment, or of a part of it.
    fn environment(
        &mut self,
        e: &Expr,
        class: &str,
        name: &Name,
        mut given: Vec<Val>,
        place: Place,
        frame: &mut Frame,
    ) -> Val {
        let method = name.last();
        if let Some(what) = method.strip_prefix("set_") {
            if let Some(value) = given.into_iter().next() {
                self.kept.insert(what.to_string(), value);
            }
            return Val::Empty;
        }
        if let Some(text) = self.names.strings.get(method) {
            return Val::Text(text.clone());
        }
        if let Some(symbol) = self.names.symbols.get(method) {
            return Val::Symbol(symbol.clone());
        }
        match method {
            "AddBindingData" => {
                let ty = name.args().and_then(|a| a.first()).map(|a| self.source.argument(a, &frame.cx));
                let Some(Arg::Type(Ty::Class(inst))) = ty else {
                    self.open(place, format!("no such class: {e}"));
                    return Val::Empty;
                };
                let constructor = format!("{}::{}", inst.name, last(&inst.name));
                let found = self.source.functions.get(&constructor).cloned().unwrap_or_default();
                given.insert(0, REALM);
                if self.call_one(&found, Some(&inst), None, given).is_none() {
                    self.open(place, format!("{constructor} has no body"));
                }
                return Val::Other(inst.name.to_string());
            }
            "isolate" => return ISOLATE,
            "isolate_data" => return ISOLATE_DATA,
            "env" => return ENVIRONMENT,
            "context" | "GetCurrentContext" => return CONTEXT,
            "principal_realm" => return REALM,
            _ => {}
        }
        if let Some(kept) = self.kept.get(method) {
            return kept.clone();
        }
        // What nobody has made yet is empty.
        if class == "node::IsolateData" || method.ends_with("_template") || method.ends_with("_function") {
            return Val::Empty;
        }
        Val::Other(e.to_string())
    }

    fn function(
        &mut self,
        e: &Expr,
        name: &Name,
        args: &[Expr],
        given: Vec<Val>,
        place: Place,
        frame: &mut Frame,
    ) -> Val {
        let other = || Val::Other(e.to_string());
        let of = name.parts.len().checked_sub(2).map_or("", |i| &*name.parts[i].ident);
        let nth = |i: usize| given.get(i).cloned().unwrap_or(Val::Empty);
        let plain = Attributes::default();
        match (of, name.last()) {
            (
                _,
                m @ ("SetMethod"
                | "SetMethodNoSideEffect"
                | "SetFastMethod"
                | "SetFastMethodNoSideEffect"
                | "NODE_SET_METHOD"),
            ) if given.len() >= 3 => {
                let skip = usize::from(m != "NODE_SET_METHOD");
                self.define(&nth(skip), nth(skip + 1), Content::Value(nth(skip + 2)), plain, place, frame);
                // On an object, `SetFastMethod` has no line `function->SetName(name_string)`.
                if m.starts_with("SetFast")
                    && let (Val::Object(o), Val::Env("v8::Context"), Val::Text(name)) =
                        (nth(skip), nth(0), nth(skip + 1))
                    && let Some(member) =
                        self.out.objects[o].members.iter_mut().find(|m| m.key.show() == name)
                {
                    member.is_named = false;
                }
            }
            (_, m @ ("SetProtoMethod" | "SetProtoMethodNoSideEffect" | "SetInstanceMethod"))
                if given.len() == 4 =>
            {
                let holder = match (nth(1), m) {
                    (Val::Template(t), "SetInstanceMethod") => Val::Instance(t),
                    (Val::Template(t), _) => Val::Prototype(t),
                    (v, _) => v,
                };
                let method = method_of(&nth(1), nth(3));
                self.define(&holder, nth(2), Content::Value(method), plain, place, frame);
            }
            (_, m @ ("SetProtoDispose" | "SetProtoAsyncDispose")) if given.len() == 3 => {
                let symbol = if m == "SetProtoDispose" { "Symbol.dispose" } else { "Symbol.asyncDispose" };
                if let Val::Template(t) = nth(1) {
                    self.define(
                        &Val::Prototype(t),
                        Val::Symbol(symbol.into()),
                        Content::Value(method_of(&nth(1), nth(2))),
                        plain,
                        place,
                        frame,
                    );
                }
            }
            (_, "SetConstructorFunction") if given.len() >= 4 => {
                let (key, class) = (nth(2), nth(3));
                let is_named = !args.get(4).is_some_and(|a| a.to_string().ends_with("NONE"));
                if let (Val::Template(t), Val::Text(name), true) = (&class, &key, is_named) {
                    self.out.templates[*t].name = Some(name.clone());
                }
                self.define(&nth(1), key, Content::Value(class), plain, place, frame);
            }
            (
                _,
                m
                @ ("NODE_DEFINE_CONSTANT_" | "NODE_DEFINE_HIDDEN_CONSTANT_" | "NODE_DEFINE_STRING_CONSTANT"),
            ) => {
                let attributes = Attributes {
                    read_only: true,
                    dont_delete: true,
                    dont_enum: m == "NODE_DEFINE_HIDDEN_CONSTANT_",
                };
                self.define(&nth(0), nth(1), Content::Value(nth(2)), attributes, place, frame);
            }
            // `(isolate, callback, data, signature, length, behavior, …)`
            ("FunctionTemplate", "New" | "NewWithCFunctionOverloads") => {
                return self.template(nth(1), nth(3), nth(4), nth(5), place);
            }
            // `(isolate, callback, signature, behavior, …)`
            (_, "NewFunctionTemplate") => return self.template(nth(1), nth(2), Val::Empty, nth(3), place),
            // `(context, callback, data, length, behavior, …)`
            ("Function", "New") => return self.template(nth(1), Val::Empty, nth(3), nth(4), place),
            ("Object" | "ObjectTemplate", "New") => {
                let object = self.object();
                // `Object::New(isolate, prototype, names, values, count)`
                self.out.objects[object].bare = nth(1) == Val::Other("null".to_string());
                if let (Some(names), Some(values)) = (self.items(&nth(2)), self.items(&nth(3))) {
                    for (name, value) in names.into_iter().zip(values) {
                        self.define(&Val::Object(object), name, Content::Value(value), plain, place, frame);
                    }
                }
                return Val::Object(object);
            }
            ("Integer" | "Number" | "Boolean" | "Int32" | "Uint32", m) if m.starts_with("New") => {
                return nth(1);
            }
            ("BigInt", m) if m.starts_with("New") => {
                return match nth(1) {
                    Val::Number(n) => Val::BigInt(n),
                    _ => other(),
                };
            }
            ("Array", "New") => {
                // `Array::New(context, 3)` has no items yet.
                return match nth(1) {
                    items @ (Val::List(_) | Val::Items(_)) => items,
                    _ => Val::Items(self.array()),
                };
            }
            // The machine is little-endian.
            (_, "IsBigEndian") => return Val::Bool(false),
            ("Symbol", "New") => {
                return match nth(1) {
                    Val::Text(t) => Val::Symbol(t),
                    _ => other(),
                };
            }
            // `Symbol::GetToStringTag(isolate)`
            ("Symbol", m) if m.starts_with("Get") => {
                let name = m.trim_start_matches("Get");
                return Val::Symbol(format!("Symbol.{}{}", name[..1].to_lowercase(), &name[1..]));
            }
            ("String", m) if m.starts_with("New") => return nth(1),
            (_, "FIXED_ONE_BYTE_STRING" | "OneByteString" | "ToV8Value") => return nth(1),
            ("" | "v8", m @ ("Undefined" | "Null" | "True" | "False")) => {
                return match m {
                    "True" => Val::Bool(true),
                    "False" => Val::Bool(false),
                    _ => Val::Other(m.to_lowercase()),
                };
            }
            ("Environment", "GetCurrent") => return ENVIRONMENT,
            ("Realm", "GetCurrent") => return REALM,
            ("Isolate", "GetCurrent") => return ISOLATE,
            (_, "arraysize") => {
                return match nth(0) {
                    Val::List(items) => Val::Number(items.len() as i128),
                    _ => other(),
                };
            }
            // One without a class takes any object.
            ("Signature", "New") => {
                return match nth(1) {
                    Val::Template(t) => Val::Signature(t),
                    Val::Empty => Val::Empty,
                    v => {
                        self.open(place, format!("the objects of a class that is not known: {v:?}"));
                        Val::Empty
                    }
                };
            }
            (_, m) if m.starts_with("CHECK") || m.starts_with("DCHECK") || m == "USE" => {}
            _ => {
                if let Some(n) = self.source.number(e, &frame.cx) {
                    return Val::Number(n);
                }
                let has_part = given.iter().any(is_part);
                if let Some(Entity::Functions(found, inst)) = self.source.entity(name, &frame.cx) {
                    let returned = found
                        .iter()
                        .find_map(|f| f.ret.as_ref())
                        .map(ToString::to_string)
                        .unwrap_or_default();
                    let gives = [
                        "FunctionTemplate",
                        "Local<Function>",
                        "Local<v8::Function>",
                        "Local<String>",
                        "Local<v8::String>",
                    ]
                    .iter()
                    .any(|t| returned.contains(t));
                    if has_part || gives {
                        let explicit = name
                            .args()
                            .map(|args| args.iter().map(|a| self.source.argument(a, &frame.cx)).collect());
                        if let Some(value) = self.call_one(&found, inst.as_ref(), explicit, given) {
                            return value;
                        }
                        if has_part {
                            self.open(place, format!("no `{name}` takes a part of a binding: {e}"));
                        }
                    }
                } else if has_part {
                    self.open(
                        place,
                        format!("a part of a binding is given to `{name}`, which is not known: {e}"),
                    );
                }
                return other();
            }
        }
        Val::Empty
    }
}

/// A function that takes only objects of a class as its `this`: the helpers for methods begin with `Signature::New(isolate, that)`.
fn method_of(class: &Val, method: Val) -> Val {
    match (class, method) {
        (Val::Template(t), Val::Function(f)) => Val::Function(Callback { receiver: Some(*t), ..f }),
        (_, method) => method,
    }
}

fn callback_name(v: &Val) -> Option<&str> {
    if let Val::Function(f) = v { Some(&f.name) } else { None }
}

/// Whether a function takes a call from JavaScript: the frame of a function, or that of a property.
fn takes_a_call(f: &Function) -> bool {
    let is_frame = |p: &Param| {
        let ty = p.ty.to_string();
        ty.contains("FunctionCallbackInfo") || ty.contains("PropertyCallbackInfo")
    };
    f.params.iter().any(is_frame)
}

/// Whether a value is a part of a binding.
fn is_part(v: &Val) -> bool {
    match v {
        Val::Object(_) | Val::Template(_) | Val::Instance(_) | Val::Prototype(_) => true,
        Val::List(items) => items.iter().any(is_part),
        _ => false,
    }
}

/// `ReadOnly | DontDelete` as it is written.
fn attributes(v: &Val) -> Attributes {
    let text = match v {
        Val::Other(text) => text.as_str(),
        _ => "",
    };
    let has = |word: &str| text.contains(word);
    Attributes { read_only: has("ReadOnly"), dont_enum: has("DontEnum"), dont_delete: has("DontDelete") }
}

/// Whether a statement only leaves the function.
fn leaves(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Return(_) => true,
        StmtKind::Block(body) => body.last().is_some_and(leaves) && body.len() <= 2,
        _ => false,
    }
}
