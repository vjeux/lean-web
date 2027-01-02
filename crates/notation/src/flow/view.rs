//! What a walk sees of all that is known so far, and what it does to that.
//!
//! A walk changes nothing by itself: what it does is written down in its order, and `Engine::take` does it. So many contexts can be followed at once, each as if all others stood still, and what each of them did is taken in the order in
//! which they waited. A walk is a function of what it reads. If nothing of that is another one by then, what it did is what it would have done at its own place in that order; and if something is, it is followed again at that place. So
//! the end is the same, to the last byte, as if one context had been followed after the other, however many are followed at once. That counts, since the order does: of an algorithm that is called with more than `Limits::contexts`
//! combinations of values, the first ones have contexts of their own.

use std::collections::{BTreeMap, BTreeSet};

use super::engine::{
    Body, Call, Context, Doubt, Engine, Finding, Key, MAP, MOST_DEPTH, Made, Map, Place, Set, Site, World,
};
use super::tree::Ty;
use super::value::*;
use super::walk::known::Path;

/// What a walk does, in its order.
#[derive(Debug)]
pub enum Deed {
    /// It reads something that this context has never read before.
    Reads(Key),
    Writes(Key, Value),
    /// It runs the next one of its own contexts, which nobody has run before; and whether there are so many of this algorithm already that it is one for all others together.
    Runs(Call, bool),
    /// It makes the next one of its own places.
    Makes(Made, Place),
    /// It runs a closure that nobody has run before.
    Applies(u32),
}

/// What came of following a context: what it has read, what it did, and what is to be said of it. Contexts and places that it has made have numbers behind those that were there.
pub struct Done {
    pub reads: Vec<Key>,
    pub deeds: Vec<Deed>,
    pub said: Said,
    /// How many contexts and places there were.
    pub before: (u32, u32),
    /// How many walks had been taken since `Engine::begin`.
    pub taken: u32,
}

/// What a walk says of its context.
#[derive(Default, Debug)]
pub struct Said {
    /// The contexts that its steps run, with the least doubt.
    pub called: BTreeMap<u32, Doubt>,
    pub findings: BTreeSet<Finding>,
    /// The expressions that it comes to.
    pub visited: Set<usize>,
    /// Where it stopped, and nothing has gone on yet (`Engine::open`); and whether only a text that nobody has written is missing there.
    pub stopped: BTreeMap<usize, bool>,
    /// What a step compares with a constant, and whether it can be it.
    pub compared: BTreeMap<(Name, Value), (bool, Value)>,
    /// The assertions that it comes to, and whether each can hold.
    pub asserted: BTreeMap<Name, bool>,
    /// The slots and fields that nothing gives: whose, if that is known, the name, and where a step reads it.
    pub lacking: BTreeSet<(String, Name, Finding)>,
}

/// What a thread needs again for each walk, so that nobody has to make it anew.
#[derive(Default)]
pub struct Own {
    /// What a condition can say something of, for each expression that somebody has asked it of (`Walk::path`).
    pub paths: Map<usize, Option<Path>>,
    is_read: Set<Key>,
    /// The cells that the walk has written, as they are for it.
    cells: Map<Key, Value>,
    known: Map<Call, u32>,
    made: Map<Made, u32>,
    of_each: Map<Name, u32>,
    applied: Set<u32>,
}

impl Own {
    fn clear(&mut self) {
        self.is_read.clear();
        self.cells.clear();
        self.known.clear();
        self.made.clear();
        self.of_each.clear();
        self.applied.clear();
    }
}

pub struct View<'e, 'w> {
    pub world: &'w World,
    engine: &'e Engine<'w>,
    /// The context that is followed.
    running: u32,
    pub own: &'e mut Own,
    reads: Vec<Key>,
    deeds: Vec<Deed>,
    contexts: u32,
    places: Vec<Place>,
}

impl<'e, 'w> View<'e, 'w> {
    pub fn new(engine: &'e Engine<'w>, running: u32, own: &'e mut Own) -> View<'e, 'w> {
        own.clear();
        let world = engine.world;
        View { world, engine, running, own, reads: vec![], deeds: vec![], contexts: 0, places: vec![] }
    }

    /// What was done, when the walk is over.
    pub fn done(self, said: Said) -> Done {
        let before = (self.engine.contexts.len() as u32, self.engine.places.len() as u32);
        Done { reads: self.reads, deeds: self.deeds, said, before, taken: self.engine.taken() }
    }

    /// The context that is followed.
    pub fn context(&self) -> &'e Context {
        &self.engine.contexts[self.running as usize]
    }

    /// The algorithm that it is in.
    pub fn owner(&self) -> Name {
        self.engine.owner(self.running)
    }

    /// What was made at a place.
    pub fn made(&self, place: u32) -> &Place {
        let before = self.engine.places.len();
        match (place as usize).checked_sub(before) {
            Some(own) => &self.places[own],
            None => &self.engine.places[place as usize],
        }
    }

    /// Whether a step goes on behind an expression that stops.
    pub fn is_open(&self, here: usize) -> bool {
        self.engine.opened.contains(&(self.running, here))
    }

    fn note(&mut self, key: Key) {
        if self.own.is_read.insert(key) {
            // Nobody else can change what this walk has just made.
            if !self.is_new(&key) {
                self.reads.push(key);
            }
            if !self.engine.is_read_by(&key, self.running) {
                self.deeds.push(Deed::Reads(key));
            }
        }
    }

    /// Whether a cell is of something that this walk has made.
    fn is_new(&self, key: &Key) -> bool {
        match key {
            Key::Return(context) => *context as usize >= self.engine.contexts.len(),
            Key::Elements(place) | Key::Moved(place) => *place as usize >= self.engine.places.len(),
            Key::Item(place, _) | Key::Field(place, _) | Key::Captured(place, _) => {
                *place as usize >= self.engine.places.len()
            }
            Key::Of(..) | Key::Through(..) | Key::Rest(..) | Key::Loose(_) => false,
        }
    }

    pub fn read(&mut self, key: Key) -> Value {
        self.note(key);
        self.own.cells.get(&key).or_else(|| self.engine.cell(&key)).cloned().unwrap_or_default()
    }

    pub fn is_there(&mut self, key: Key) -> bool {
        self.note(key);
        self.own.cells.contains_key(&key) || self.engine.cell(&key).is_some()
    }

    /// What is there already needs no word: whatever comes to a cell later, it has that, too (`Value::join`).
    pub fn write(&mut self, key: Key, value: &Value) {
        if let Some(own) = self.own.cells.get_mut(&key) {
            if own.join(value) {
                self.deeds.push(Deed::Writes(key, value.clone()));
            }
            return;
        }
        let mut new = match self.engine.cell(&key) {
            Some(known) if known.has(value) => return,
            Some(known) => known.clone(),
            None => Value::default(),
        };
        new.join(value);
        self.own.cells.insert(key, new);
        self.deeds.push(Deed::Writes(key, value.clone()));
    }

    fn known(&self, call: &Call) -> Option<u32> {
        self.engine.known(call).or_else(|| self.own.known.get(call).copied())
    }

    fn runs(&mut self, call: Call, is_beyond: bool) -> u32 {
        let id = self.engine.contexts.len() as u32 + self.contexts;
        self.contexts += 1;
        if let Some(name) = call.algorithm() {
            *self.own.of_each.entry(name).or_default() += 1;
        }
        self.own.known.insert(call.clone(), id);
        self.deeds.push(Deed::Runs(call, is_beyond));
        id
    }

    /// How many contexts an algorithm has.
    fn count(&self, name: Name) -> u32 {
        self.engine.count(name) + self.own.of_each.get(name).copied().unwrap_or_default()
    }

    /// The context of an algorithm with these arguments.
    pub fn of_algorithm(&mut self, name: Name, args: Vec<Value>) -> u32 {
        let call = Call::Algorithm(name, args);
        if let Some(known) = self.known(&call) {
            return known;
        }
        if self.count(name) < self.engine.limits.contexts {
            return self.runs(call, false);
        }
        let Call::Algorithm(_, args) = call else { unreachable!("it was made above") };
        for (at, arg) in args.iter().enumerate() {
            self.write(Key::Rest(name, at as u32), arg);
        }
        let all = (0..args.len()).map(|at| self.read(Key::Rest(name, at as u32))).collect();
        let call = Call::Algorithm(name, all);
        self.known(&call).unwrap_or_else(|| self.runs(call, true))
    }

    /// The context of an algorithm that makes something, for one of its callers.
    pub fn of_algorithm_from(&mut self, name: Name, site: Site, args: Vec<Value>) -> u32 {
        let from = if self.context().depth >= MOST_DEPTH { u32::MAX } else { self.running };
        let call = Call::From(name, site, from, args);
        if let Some(known) = self.known(&call) {
            return known;
        }
        if self.count(name) < self.engine.limits.from {
            return self.runs(call, false);
        }
        let Call::From(.., args) = call else { unreachable!("it was made above") };
        self.of_algorithm(name, args)
    }

    pub fn of_closure(&mut self, place: u32, args: Vec<Value>) -> u32 {
        if !self.engine.applied.contains(&place) && self.own.applied.insert(place) {
            self.deeds.push(Deed::Applies(place));
        }
        let call = Call::Closure(place, args);
        self.known(&call).unwrap_or_else(|| self.runs(call, false))
    }

    fn known_place(&self, made: &Made) -> Option<u32> {
        self.engine.known_place(made).or_else(|| self.own.made.get(made).copied())
    }

    fn makes(&mut self, made: Made, place: Place) -> u32 {
        let id = (self.engine.places.len() + self.places.len()) as u32;
        self.own.made.insert(made.clone(), id);
        self.places.push(place.clone());
        self.deeds.push(Deed::Makes(made, place));
        id
    }

    /// What is made at a place of the steps, in the context that is followed.
    pub fn place(&mut self, site: Site, make: impl FnOnce() -> Place) -> u32 {
        let depth = self.context().depth;
        let made = Made::At(site, if depth >= MOST_DEPTH { u32::MAX } else { self.running });
        if let Some(known) = self.known_place(&made) {
            return known;
        }
        let place = Place { depth: depth.min(MOST_DEPTH) + 1, maker: self.running, ..make() };
        self.makes(made, place)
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
                if let Some(known) = self.known_place(&Made::Of(ty.clone())) {
                    return Value::one(Ref::Record(known));
                }
                let entries = self.of_type(&Ty::List(Box::new(Ty::Any)));
                let id = self.makes(Made::Of(ty.clone()), Place::record(MAP, vec!["entries"]));
                self.write(Key::Field(id, "entries"), &entries);
                Value::one(Ref::Record(id))
            }
            Ty::Record(name) if self.world.fields.contains_key(name) => Value::one(Ref::Struct(name)),
            Ty::Record("Completion Record") => Value::any().completed(),
            Ty::Record(_) | Ty::RecordWith(..) => Value::of(RECORD),
            Ty::Object(name) if self.world.above.contains_key(name) => Value::one(Ref::Object(name)),
            Ty::Object(_) => Value::of(OBJECT),
            Ty::List(inner) => {
                if let Some(known) = self.known_place(&Made::Of(ty.clone())) {
                    return Value::one(Ref::List(known));
                }
                let id = self.makes(Made::Of(ty.clone()), Place::list(u32::MAX));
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

/// The numbers that what a walk has made got when it was taken: contexts and places.
pub struct Numbers {
    pub before: (u32, u32),
    pub contexts: Vec<u32>,
    pub places: Vec<u32>,
    /// Whether these are the numbers that the walk has given them itself.
    pub are_the_same: bool,
}

impl Numbers {
    fn of(before: u32, all: &[u32], own: u32) -> u32 {
        own.checked_sub(before).map_or(own, |at| all[at as usize])
    }

    pub fn context(&self, own: u32) -> u32 {
        Numbers::of(self.before.0, &self.contexts, own)
    }

    pub fn place(&self, own: u32) -> u32 {
        Numbers::of(self.before.1, &self.places, own)
    }

    pub fn site(&self, site: Site) -> Site {
        match site {
            Site::Step(_) => site,
            Site::Of(place) => Site::Of(self.place(place)),
        }
    }

    /// New places have numbers behind all that were there, in the order in which they were made, so that what is in order stays so.
    pub fn value(&self, value: Value) -> Value {
        if self.are_the_same {
            return value;
        }
        let is_new = |one: &Ref| matches!(one, Ref::List(at) | Ref::Record(at) | Ref::Closure(at) if *at >= self.before.1);
        let Value { bits, mut refs, inner } = value;
        for one in refs.iter_mut().filter(|one| is_new(one)) {
            *one = match *one {
                Ref::List(at) => Ref::List(self.place(at)),
                Ref::Record(at) => Ref::Record(self.place(at)),
                Ref::Closure(at) => Ref::Closure(self.place(at)),
                other => other,
            };
        }
        let inner = inner.map(|inner| match inner.refs.is_empty() && inner.inner.is_none() {
            true => inner,
            false => std::sync::Arc::new(self.value((*inner).clone())),
        });
        Value { bits, refs, inner }
    }

    pub fn call(&self, call: Call) -> Call {
        if self.are_the_same {
            return call;
        }
        let all = |args: Vec<Value>| args.into_iter().map(|arg| self.value(arg)).collect();
        match call {
            Call::Algorithm(name, args) => Call::Algorithm(name, all(args)),
            Call::From(name, site, from, args) => Call::From(name, self.site(site), from, all(args)),
            Call::Closure(place, args) => Call::Closure(self.place(place), all(args)),
        }
    }

    pub fn key(&self, key: Key) -> Key {
        if self.are_the_same {
            return key;
        }
        match key {
            Key::Return(context) => Key::Return(self.context(context)),
            Key::Elements(place) => Key::Elements(self.place(place)),
            Key::Item(place, at) => Key::Item(self.place(place), at),
            Key::Moved(place) => Key::Moved(self.place(place)),
            Key::Field(place, name) => Key::Field(self.place(place), name),
            Key::Captured(place, name) => Key::Captured(self.place(place), name),
            Key::Of(..) | Key::Through(..) | Key::Rest(..) | Key::Loose(_) => key,
        }
    }

    pub fn said(&self, said: Said) -> Said {
        if self.are_the_same {
            return said;
        }
        let called = said.called.into_iter().map(|(id, doubt)| (self.context(id), doubt)).collect();
        let compared = said.compared.into_iter();
        let compared = compared.map(|((at, constant), (can_be, value))| {
            ((at, self.value(constant)), (can_be, self.value(value)))
        });
        Said { called, compared: compared.collect(), ..said }
    }
}

impl Body {
    /// What a call runs.
    pub fn of(call: &Call) -> Body {
        match call {
            Call::Algorithm(name, _) | Call::From(name, ..) => Body::Algorithm(name),
            Call::Closure(place, _) => Body::Closure(*place),
        }
    }
}
