//! What the steps of all texts together can give each other: the contexts in which algorithms run, and what is in the Lists, Records and slots.
//!
//! An algorithm is followed once for each combination of values that its callers give it, so that `MapGet` says for each map what is in that one. The
//! rounds end when nothing comes to anything any more.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Arc;

use super::tree::{Closure, Mode, Step, Ty};
use super::value::*;
use super::walk::known::Path;

/// A quick hash for small keys that nobody chooses to be slow: each word is folded in.
#[derive(Clone, Copy, Default)]
pub struct Quick(u64);

impl Hasher for Quick {
    fn write(&mut self, bytes: &[u8]) {
        for part in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..part.len()].copy_from_slice(part);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u8(&mut self, word: u8) {
        self.write_u64(word.into());
    }

    fn write_u32(&mut self, word: u32) {
        self.write_u64(word.into());
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517C_C1B7_2722_0A95);
    }

    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }

    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Quick>>;
pub type Set<K> = HashSet<K, BuildHasherDefault<Quick>>;

/// What is known of the texts.
#[derive(Default, Debug)]
pub struct World {
    pub algorithms: BTreeMap<Name, Algorithm>,
    /// What the operations give whose steps are not here: those of ECMA-262, and of the host where a text says it.
    pub results: BTreeMap<Name, Ty>,
    /// The slots that the texts give an interface, or the fields of a struct: each with its type, if one is said, and whether it has a first value.
    pub fields: BTreeMap<Name, BTreeMap<Name, (Option<Ty>, bool)>>,
    /// Each interface with all that it implements: itself, those above it, and their mixins.
    pub above: BTreeMap<Name, BTreeSet<Name>>,
    /// The interfaces that include each mixin.
    pub hosts: BTreeMap<Name, Vec<Name>>,
    /// The names of all fields and slots that something gives a value.
    pub names: BTreeSet<Name>,
    /// The names of those that a text defines, each with the texts that do.
    pub defined: BTreeMap<Name, BTreeSet<Name>>,
    /// The texts that declare each interface.
    pub declared: BTreeMap<Name, BTreeSet<Name>>,
    /// The texts that have steps here.
    pub written: BTreeSet<Name>,
    /// The schema that another one extends.
    pub parents: BTreeMap<Name, Name>,
    /// What the machine takes.
    pub taken: super::prims::Taken,
}

#[derive(Debug)]
pub struct Algorithm {
    pub text: Name,
    pub params: Vec<(Name, Mode)>,
    /// What a caller that is no step gives it: a program, by the IDL of a member.
    pub given: Vec<Option<Ty>>,
    /// What a program gets of it, by the IDL of the member that it is; none where that is nothing, or anything.
    pub wanted: Option<Ty>,
    /// Whether it returns Completion Records.
    pub wraps: bool,
    pub steps: Vec<Step>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Key {
    Return(u32),
    Elements(u32),
    Item(u32, u32),
    /// Whether the items of a List can have moved.
    Moved(u32),
    Field(u32, Name),
    Of(Name, Name),
    Captured(u32, Name),
    /// What a field of a Record gets through something of which only the schema is known.
    Through(Name, Name),
    /// What the callers beyond the most give together.
    Rest(Name, u32),
    /// Whether a field is set of something that nobody knows.
    Loose(Name),
}

#[derive(Clone)]
pub enum Body {
    Algorithm(Name),
    Closure(u32),
}

pub struct Context {
    pub body: Body,
    pub args: Vec<Value>,
    /// Whether somebody else than a step runs it.
    pub is_first: bool,
    /// The contexts that its steps run, as it was followed last, with the least doubt.
    pub called: BTreeMap<u32, Doubt>,
    pub findings: BTreeSet<Finding>,
    /// The expressions that it comes to.
    pub visited: Set<usize>,
    /// Where it stopped, as it was followed last, and nothing has gone on yet (`Engine::open`); and whether only a text that nobody has written is missing there.
    pub stopped: BTreeMap<usize, bool>,
    /// What a step compares with a constant, and whether it can be it.
    pub compared: BTreeMap<(Name, Value), (bool, Value)>,
    /// The assertions that it comes to, and whether each can hold.
    pub asserted: BTreeMap<Name, bool>,
    /// The slots and fields that nothing gives: whose, if that is known, the name, and where a step reads it.
    pub lacking: BTreeSet<(String, Name, Finding)>,
    depth: u32,
}

/// Something that stops a run whenever it comes there.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    pub at: Name,
    pub rule: &'static str,
    /// What the run can't get past, in a word or two that stay whatever else the texts give it: `[[field]]`, `#primitive`, an alias.
    pub about: String,
    pub what: String,
    /// The expression.
    pub here: usize,
    pub doubt: Doubt,
}

/// What the steps go on behind, once nothing comes to anything any more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Past {
    /// A slot that a text has to give which nobody has written yet.
    WhatWaits,
    /// Whatever stops a run.
    Everything,
}

/// Whether a run comes to a step at all.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Doubt {
    #[default]
    None,
    /// A condition stands in front of it that is about something known, and can be so or not.
    Condition,
    /// Such a condition is about something of which nothing is known: perhaps no run gets past it with these values.
    Unknown,
}

pub struct Place {
    depth: u32,
    /// The context that made it.
    pub maker: u32,
    /// How many items a List is made with, or which fields a Record.
    pub items: u32,
    pub fields: Vec<Name>,
    pub schema: Name,
    pub closure: Option<(Arc<Closure>, Name, bool)>,
}

pub struct Engine<'w> {
    pub world: &'w World,
    pub contexts: Vec<Context>,
    known: Map<(Name, Vec<Value>), u32>,
    known_closures: Map<(u32, Vec<Value>), u32>,
    known_from: Map<(u32, u32, Vec<Value>), u32>,
    of_each: Map<Name, u32>,
    pub places: Vec<Place>,
    by_site: Map<(u32, u32), u32>,
    by_type: BTreeMap<Ty, u32>,
    cells: Map<Key, Value>,
    readers: Map<Key, Set<u32>>,
    waiting: VecDeque<u32>,
    is_waiting: Set<u32>,
    /// The contexts that go on behind an expression that stops, each with that one.
    pub opened: Set<(u32, usize)>,
    pub running: u32,
    pub applied: BTreeSet<u32>,
    /// The closures that no step runs, each by the context that made it, and the contexts in which somebody else does.
    pub let_go: BTreeMap<u32, BTreeSet<u32>>,
    /// What a condition can say something of, for each expression that somebody has asked it of (`Walk::path`).
    pub paths: Map<usize, Option<Path>>,
}

/// How many combinations of arguments an algorithm is followed for; those beyond are followed together.
const MOST_CONTEXTS: u32 = 4000;
/// How many callers get a thing of their own from an algorithm that makes one.
const MOST_FROM: u32 = 8000;
/// The schema of maps (Infra §5.2).
pub const MAP: Name = "ordered map";
/// How deep what is made in one algorithm for another one is told apart.
const MOST_DEPTH: u32 = 3;

impl<'w> Engine<'w> {
    pub fn new(world: &'w World) -> Engine<'w> {
        Engine {
            world,
            contexts: vec![],
            known: Map::default(),
            known_closures: Map::default(),
            known_from: Map::default(),
            of_each: Map::default(),
            places: vec![],
            by_site: Map::default(),
            by_type: BTreeMap::new(),
            cells: Map::default(),
            readers: Map::default(),
            waiting: VecDeque::new(),
            is_waiting: Set::default(),
            opened: Set::default(),
            running: 0,
            applied: BTreeSet::new(),
            let_go: BTreeMap::new(),
            paths: Map::default(),
        }
    }

    pub fn read(&mut self, key: Key) -> Value {
        self.readers.entry(key).or_default().insert(self.running);
        self.cells.get(&key).cloned().unwrap_or_default()
    }

    pub fn is_there(&mut self, key: Key) -> bool {
        self.readers.entry(key).or_default().insert(self.running);
        self.cells.contains_key(&key)
    }

    pub fn write(&mut self, key: Key, value: &Value) {
        let is_new = !self.cells.contains_key(&key);
        if self.cells.entry(key).or_default().join(value) || is_new {
            for reader in self.readers.get(&key).into_iter().flatten().copied().collect::<Vec<_>>() {
                self.wait(reader);
            }
        }
    }

    fn wait(&mut self, context: u32) {
        if self.is_waiting.insert(context) {
            self.waiting.push_back(context);
        }
    }

    /// The next context to follow.
    pub fn next(&mut self) -> Option<u32> {
        let next = self.waiting.pop_front()?;
        self.is_waiting.remove(&next);
        Some(next)
    }

    /// Let what stops go on behind it, now that nothing comes to anything any more: what stands there has mistakes of its own. Before that a field that a later step sets would look as if nothing gave it, and
    /// what is said would hang on the order. Says whether there was something.
    pub fn open(&mut self, past: Past) -> bool {
        let mut is_new = false;
        for id in self.ids_reached() {
            let mut stopped = std::mem::take(&mut self.contexts[id as usize].stopped);
            stopped.retain(|_, waits| *waits || past == Past::Everything);
            for here in stopped.keys() {
                is_new |= self.opened.insert((id, *here));
            }
            if !stopped.is_empty() {
                self.wait(id);
            }
        }
        is_new
    }

    fn depth_of(&self, args: &[Value]) -> u32 {
        let places = args.iter().flat_map(|arg| &arg.refs).filter_map(|one| match one {
            Ref::List(place) | Ref::Record(place) | Ref::Closure(place) => {
                Some(self.places[*place as usize].depth)
            }
            _ => None,
        });
        places.max().unwrap_or(0)
    }

    fn context(&mut self, body: Body, args: Vec<Value>) -> u32 {
        let id = self.contexts.len() as u32;
        let depth = self.depth_of(&args);
        self.contexts.push(Context {
            body,
            args,
            is_first: false,
            called: BTreeMap::new(),
            findings: BTreeSet::new(),
            visited: Set::default(),
            stopped: BTreeMap::new(),
            compared: BTreeMap::new(),
            asserted: BTreeMap::new(),
            lacking: BTreeSet::new(),
            depth,
        });
        self.wait(id);
        id
    }

    /// The context of an algorithm with these arguments.
    pub fn of_algorithm(&mut self, name: Name, args: Vec<Value>) -> u32 {
        if let Some(known) = self.known.get(&(name, args.clone())) {
            return *known;
        }
        let count = self.of_each.entry(name).or_default();
        *count += 1;
        if *count > MOST_CONTEXTS {
            for (at, arg) in args.iter().enumerate() {
                self.write(Key::Rest(name, at as u32), arg);
            }
            let all: Vec<Value> = (0..args.len()).map(|at| self.read(Key::Rest(name, at as u32))).collect();
            if let Some(known) = self.known.get(&(name, all.clone())) {
                return *known;
            }
            let id = self.context(Body::Algorithm(name), all.clone());
            self.known.insert((name, all), id);
            return id;
        }
        let id = self.context(Body::Algorithm(name), args.clone());
        self.known.insert((name, args), id);
        id
    }

    /// The context of an algorithm that makes something, for one of its callers.
    pub fn of_algorithm_from(&mut self, name: Name, site: u32, args: Vec<Value>) -> u32 {
        let own = &self.contexts[self.running as usize];
        let from = if own.depth >= MOST_DEPTH { u32::MAX } else { self.running };
        let key = (site, from, args);
        if let Some(known) = self.known_from.get(&key) {
            return *known;
        }
        let count = self.of_each.entry(name).or_default();
        *count += 1;
        if *count > MOST_FROM {
            return self.of_algorithm(name, key.2);
        }
        let depth = self.contexts[self.running as usize].depth;
        let id = self.context(Body::Algorithm(name), key.2.clone());
        self.contexts[id as usize].depth = depth.max(self.contexts[id as usize].depth);
        self.known_from.insert(key, id);
        id
    }

    pub fn of_closure(&mut self, place: u32, args: Vec<Value>) -> u32 {
        self.applied.insert(place);
        if let Some(known) = self.known_closures.get(&(place, args.clone())) {
            return *known;
        }
        let id = self.context(Body::Closure(place), args.clone());
        self.known_closures.insert((place, args), id);
        id
    }

    /// What is made at a place of the steps, in the context that is followed.
    pub fn place(&mut self, site: u32, make: impl FnOnce() -> Place) -> u32 {
        let own = &self.contexts[self.running as usize];
        let context = if own.depth >= MOST_DEPTH { u32::MAX } else { self.running };
        let depth = own.depth.min(MOST_DEPTH) + 1;
        if let Some(known) = self.by_site.get(&(site, context)) {
            return *known;
        }
        let id = self.places.len() as u32;
        self.places.push(Place { depth, maker: self.running, ..make() });
        self.by_site.insert((site, context), id);
        id
    }

    /// The value of a type that a text says.
    pub fn of_type(&mut self, ty: &Ty) -> Value {
        match ty {
            Ty::Any => Value::any(),
            Ty::All(kinds) | Ty::Some(kinds) => {
                let mut out = Value::of(kinds & !COMPLETION);
                if kinds & COMPLETION != 0 {
                    out.join(&Value::any().completed());
                }
                out
            }
            Ty::Lit(value) => value.clone(),
            // A dictionary of IDL is a map with Strings as keys.
            Ty::Record(MAP) => {
                if let Some(known) = self.by_type.get(ty) {
                    return Value::one(Ref::Record(*known));
                }
                let entries = self.of_type(&Ty::List(Box::new(Ty::Any)));
                let id = self.places.len() as u32;
                self.places.push(Place::record(MAP, vec!["entries"]));
                self.by_type.insert(ty.clone(), id);
                self.write(Key::Field(id, "entries"), &entries);
                Value::one(Ref::Record(id))
            }
            Ty::Record(name) if self.world.fields.contains_key(name) => Value::one(Ref::Struct(name)),
            Ty::Record("Completion Record") => Value::any().completed(),
            Ty::Record(_) | Ty::RecordWith(..) => Value::of(RECORD),
            Ty::Object(name) if self.world.above.contains_key(name) => Value::one(Ref::Object(name)),
            Ty::Object(_) => Value::of(OBJECT),
            Ty::List(inner) => {
                if let Some(known) = self.by_type.get(ty) {
                    return Value::one(Ref::List(*known));
                }
                let id = self.places.len() as u32;
                self.places.push(Place::list(u32::MAX));
                self.by_type.insert(ty.clone(), id);
                let inner = self.of_type(inner);
                self.write(Key::Elements(id), &inner);
                Value::one(Ref::List(id))
            }
            Ty::Completion(is_normal, is_abrupt, inner) => {
                let mut out = if *is_abrupt { Value::of(ABRUPT) } else { Value::default() };
                if *is_normal {
                    let inner = self.of_type(inner);
                    out.join(&inner.completed());
                }
                out
            }
            Ty::Either(all) => all.iter().fold(Value::default(), |out, one| {
                let one = self.of_type(one);
                out.with(&one)
            }),
            Ty::ButNot(of, _) => self.of_type(of),
        }
    }

    /// The interface or the struct that says a slot of what implements an interface.
    pub fn slot_of(&self, interface: Name, slot: Name) -> Option<Name> {
        let of = |name: &&Name| self.world.fields.get(*name).is_some_and(|all| all.contains_key(slot));
        self.world.above.get(interface)?.iter().find(of).copied()
    }

    /// The contexts that a run can come to, in their order. One that a step ran with less than is known now is none any more.
    pub fn ids_reached(&self) -> Vec<u32> {
        let mut is_reached: Vec<bool> = self.contexts.iter().map(|own| own.is_first).collect();
        let mut open: Vec<u32> =
            (0..).zip(&is_reached).filter(|(_, is_first)| **is_first).map(|(id, _)| id).collect();
        while let Some(id) = open.pop() {
            let let_go = self.let_go.get(&id).into_iter().flatten();
            for one in self.contexts[id as usize].called.keys().chain(let_go) {
                if !std::mem::replace(&mut is_reached[*one as usize], true) {
                    open.push(*one);
                }
            }
        }
        (0..).zip(is_reached).filter(|(_, is_reached)| *is_reached).map(|(id, _)| id).collect()
    }

    /// The same, each with those that run it. That takes much longer, and only what is said of them asks for it.
    pub fn reached(&self) -> BTreeMap<u32, BTreeSet<u32>> {
        let mut out: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
        let mut open: Vec<u32> =
            (0..self.contexts.len() as u32).filter(|id| self.contexts[*id as usize].is_first).collect();
        open.iter().for_each(|id| drop(out.insert(*id, BTreeSet::new())));
        while let Some(id) = open.pop() {
            let let_go = self.let_go.get(&id).into_iter().flatten();
            for one in self.contexts[id as usize].called.keys().chain(let_go) {
                let by = out.entry(*one).or_insert_with(|| {
                    open.push(*one);
                    BTreeSet::new()
                });
                by.insert(id);
            }
        }
        out
    }

    /// With which doubt a run comes to each context.
    pub fn doubts(&self) -> HashMap<u32, Doubt> {
        let mut out: HashMap<u32, Doubt> = HashMap::new();
        for most in [Doubt::None, Doubt::Condition, Doubt::Unknown] {
            let first = (0..self.contexts.len() as u32).filter(|id| self.contexts[*id as usize].is_first);
            let mut open: Vec<u32> =
                if most == Doubt::None { first.collect() } else { out.keys().copied().collect() };
            for id in &open {
                out.entry(*id).or_insert(most);
            }
            while let Some(id) = open.pop() {
                let let_go = self.let_go.get(&id).into_iter().flatten().map(|one| (one, &Doubt::None));
                for (one, doubt) in self.contexts[id as usize].called.iter().chain(let_go) {
                    if *doubt <= most && !out.contains_key(one) {
                        out.insert(*one, most);
                        open.push(*one);
                    }
                }
            }
        }
        out
    }

    /// Whether some interface has a slot with this name.
    pub fn is_of_an_interface(&self, slot: Name) -> bool {
        let of = |(name, all): (&Name, &BTreeMap<Name, (Option<Ty>, bool)>)| {
            self.world.above.contains_key(name) && all.contains_key(slot)
        };
        self.world.fields.iter().any(of)
    }

    /// The algorithm that a context is in.
    pub fn owner(&self, context: u32) -> Name {
        match &self.contexts[context as usize].body {
            Body::Algorithm(name) => name,
            Body::Closure(place) => {
                self.places[*place as usize].closure.as_ref().map_or("", |(_, owner, _)| *owner)
            }
        }
    }

    /// A value in words, with what is in it.
    pub fn show(&self, value: &Value, depth: usize) -> String {
        let mut parts = Vec::new();
        for one in &value.refs {
            let cell = |key: Key| self.cells.get(&key).cloned().unwrap_or_default();
            match one {
                Ref::List(place) if depth < 2 => {
                    parts.push(format!("« {} »", self.show(&cell(Key::Elements(*place)), depth + 1)));
                }
                Ref::Record(place) if depth < 2 => {
                    let own = &self.places[*place as usize];
                    let field = |name: &Name| {
                        format!("[[{name}]]: {}", self.show(&cell(Key::Field(*place, name)), depth + 1))
                    };
                    let fields: Vec<String> = own.fields.iter().map(field).collect();
                    parts.push(format!("{} {{ {} }}", own.schema, fields.join(", ")));
                }
                _ => {}
            }
        }
        let rest = Value {
            refs: value
                .refs
                .iter()
                .filter(|one| depth >= 2 || !matches!(one, Ref::List(_) | Ref::Record(_)))
                .copied()
                .collect(),
            inner: None,
            bits: value.bits,
        };
        if value.is_any() {
            parts.push("anything".to_string());
        } else if !rest.is_none() {
            parts.push(in_words(&rest));
        }
        if let Some(inner) = &value.inner {
            parts.push(format!("normal({})", self.show(inner, depth + 1)));
        }
        if parts.is_empty() { "nothing".to_string() } else { parts.join(" or ") }
    }

    /// Whether a schema is another one, or extends it.
    pub fn is_a(&self, schema: Name, other: Name) -> bool {
        other == "Record"
            || std::iter::successors(Some(schema), |one| self.world.parents.get(one).copied())
                .any(|one| one == other)
    }

    /// Whether something implements both of two interfaces.
    pub fn have_an_heir(&self, one: Name, other: Name) -> bool {
        self.world.above.values().any(|all| all.contains(one) && all.contains(other))
    }

    /// The interfaces that inherit from one, or include it.
    pub fn heirs<'a>(&'a self, interface: Name) -> impl Iterator<Item = Name> + 'a {
        self.world.above.iter().filter(move |(_, all)| all.contains(interface)).map(|(name, _)| *name)
    }
}

impl Place {
    pub fn list(items: u32) -> Place {
        Place { depth: 0, maker: 0, items, fields: vec![], schema: "", closure: None }
    }

    pub fn record(schema: Name, fields: Vec<Name>) -> Place {
        Place { fields, schema, ..Place::list(0) }
    }

    pub fn closure(closure: Arc<Closure>, owner: Name, wraps: bool) -> Place {
        Place { closure: Some((closure, owner, wraps)), ..Place::list(0) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR1: the contexts that a run comes to are those that a first one runs, or that somebody else does for it, however far behind: with or without those that run them, and in their order.
    #[test]
    fn a_run_comes_to_what_is_called() {
        let world = World::default();
        let mut number = 11u64;
        let mut next = |most: u32| {
            number = number.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (number >> 33) as u32 % most
        };
        let mut sizes = BTreeSet::new();
        for _ in 0..300 {
            let mut engine = Engine::new(&world);
            let count = 1 + next(40);
            for _ in 0..count {
                engine.context(Body::Algorithm("A"), vec![]);
            }
            let mut steps = BTreeSet::new();
            for _ in 0..next(60) {
                let (from, to) = (next(count), next(count));
                steps.insert((from, to));
                match next(4) {
                    0 => drop(engine.let_go.entry(from).or_default().insert(to)),
                    _ => drop(engine.contexts[from as usize].called.insert(to, Doubt::None)),
                }
            }
            for _ in 0..=next(3) {
                engine.contexts[next(count) as usize].is_first = true;
            }
            // As the words say it: nothing more comes to it.
            let mut expected: BTreeSet<u32> =
                (0..count).filter(|id| engine.contexts[*id as usize].is_first).collect();
            while let Some((_, to)) =
                steps.iter().find(|(from, to)| expected.contains(from) && !expected.contains(to))
            {
                expected.insert(*to);
            }
            let found = engine.ids_reached();
            assert_eq!(found, expected.iter().copied().collect::<Vec<_>>());
            assert_eq!(found, engine.reached().into_keys().collect::<Vec<_>>());
            sizes.insert(found.len());
        }
        assert!(sizes.len() > 20, "{sizes:?}");
    }
}
