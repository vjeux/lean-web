//! What the steps of all texts together can give each other: the contexts in which algorithms run, and what is in the Lists, Records and slots.
//!
//! An algorithm is followed once for each combination of values that its callers give it, so that `MapGet` says for each map what is in that one. The
//! rounds end when nothing comes to anything any more.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;

use super::tree::{Closure, Mode, Step, Ty};
use super::value::*;
use super::view::{Deed, Done, Numbers, Own, Said, View};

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

#[derive(Clone, Copy, Debug, Eq, PartialOrd, Ord)]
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

/// Names are interned (`crate::term::head`) or written in this program, so that one can stand at two places: where they are the same place, nobody has to look at their letters.
fn is_one_name(one: Name, other: Name) -> bool {
    std::ptr::eq(one, other) || one == other
}

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        match (self, other) {
            (Key::Return(one), Key::Return(other))
            | (Key::Elements(one), Key::Elements(other))
            | (Key::Moved(one), Key::Moved(other)) => one == other,
            (Key::Item(one, at), Key::Item(other, place)) => one == other && at == place,
            (Key::Field(one, name), Key::Field(other, own))
            | (Key::Captured(one, name), Key::Captured(other, own)) => one == other && is_one_name(name, own),
            (Key::Of(one, name), Key::Of(other, own))
            | (Key::Through(one, name), Key::Through(other, own)) => {
                is_one_name(name, own) && is_one_name(one, other)
            }
            (Key::Rest(one, at), Key::Rest(other, place)) => at == place && is_one_name(one, other),
            (Key::Loose(one), Key::Loose(other)) => is_one_name(one, other),
            _ => false,
        }
    }
}

/// Of a name its length and its ends are enough: cells are asked for more often than anything else, and the names of one place are few.
impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let name = |name: &str| -> u64 {
            let all = name.as_bytes();
            let word = |from: usize| -> u64 {
                let mut word = [0; 8];
                let part = &all[from..all.len().min(from + 8)];
                word[..part.len()].copy_from_slice(part);
                u64::from_le_bytes(word)
            };
            word(0).rotate_left(7)
                ^ word(all.len().saturating_sub(8))
                ^ word(all.len() / 2).rotate_left(31)
                ^ (all.len() as u64) << 56
        };
        let (kind, one, other) = match self {
            Key::Return(context) => (1, u64::from(*context), 0),
            Key::Elements(place) => (2, u64::from(*place), 0),
            Key::Item(place, at) => (3, u64::from(*place), u64::from(*at)),
            Key::Moved(place) => (4, u64::from(*place), 0),
            Key::Field(place, field) => (5, u64::from(*place), name(field)),
            Key::Of(of, field) => (6, name(of), name(field)),
            Key::Captured(place, alias) => (7, u64::from(*place), name(alias)),
            Key::Through(of, field) => (8, name(of), name(field)),
            Key::Rest(of, at) => (9, name(of), u64::from(*at)),
            Key::Loose(field) => (10, name(field), 0),
        };
        state.write_u64(one ^ kind << 60);
        state.write_u64(other);
    }
}

#[derive(Clone, Debug)]
pub enum Body {
    Algorithm(Name),
    Closure(u32),
}

pub struct Context {
    pub body: Body,
    pub args: Vec<Value>,
    /// Whether somebody else than a step runs it.
    pub is_first: bool,
    /// What its walk has said, as it was followed last.
    pub said: Said,
    pub depth: u32,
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

#[derive(Clone, Debug)]
pub struct Place {
    pub depth: u32,
    /// The context that made it.
    pub maker: u32,
    /// How many items a List is made with, or which fields a Record.
    pub items: u32,
    pub fields: Vec<Name>,
    pub schema: Name,
    pub closure: Option<(Arc<Closure>, Name, bool)>,
}

/// Where something is made or called: a step, by its number, or the closure that is run there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Site {
    Step(u32),
    Of(u32),
}

/// What a context is known by.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Call {
    Algorithm(Name, Vec<Value>),
    /// One that makes something, for one of its callers: where, and in which context, if that is told apart.
    From(Name, Site, u32, Vec<Value>),
    Closure(u32, Vec<Value>),
}

impl Call {
    pub fn algorithm(&self) -> Option<Name> {
        match self {
            Call::Algorithm(name, _) | Call::From(name, ..) => Some(name),
            Call::Closure(..) => None,
        }
    }
}

/// What a place is known by: where it was made, and in which context, if that is told apart; or the type that it is for.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Made {
    At(Site, u32),
    Of(Ty),
}

pub struct Engine<'w> {
    pub world: &'w World,
    pub limits: Limits,
    pub contexts: Vec<Context>,
    known: Map<Call, u32>,
    of_each: Map<Name, u32>,
    pub places: Vec<Place>,
    made: Map<Made, u32>,
    cells: Map<Key, Value>,
    readers: Map<Key, Set<u32>>,
    waiting: VecDeque<u32>,
    is_waiting: Set<u32>,
    /// The contexts that go on behind an expression that stops, each with that one.
    pub opened: Set<(u32, usize)>,
    pub applied: BTreeSet<u32>,
    /// The closures that no step runs, each by the context that made it, and the contexts in which somebody else does.
    pub let_go: BTreeMap<u32, BTreeSet<u32>>,
    /// The cells that are other ones since `begin`, each with how many walks had been taken when it became that.
    changed: Map<Key, u32>,
    taken: u32,
    /// How often some that were followed beside each other were followed again.
    #[cfg(test)]
    pub again: usize,
}

/// How much is told apart.
#[derive(Clone, Copy)]
pub struct Limits {
    /// How many combinations of arguments an algorithm is followed for; those beyond are followed together.
    pub contexts: u32,
    /// How many callers get a thing of their own from an algorithm that makes one.
    pub from: u32,
}

pub const LIMITS: Limits = Limits { contexts: 4000, from: 8000 };
/// The schema of maps (Infra §5.2).
pub const MAP: Name = "ordered map";
/// How deep what is made in one algorithm for another one is told apart.
pub const MOST_DEPTH: u32 = 3;

impl<'w> Engine<'w> {
    pub fn new(world: &'w World, limits: Limits) -> Engine<'w> {
        Engine {
            world,
            limits,
            contexts: vec![],
            known: Map::default(),
            of_each: Map::default(),
            places: vec![],
            made: Map::default(),
            cells: Map::default(),
            readers: Map::default(),
            waiting: VecDeque::new(),
            is_waiting: Set::default(),
            opened: Set::default(),
            applied: BTreeSet::new(),
            let_go: BTreeMap::new(),
            changed: Map::default(),
            taken: 0,
            #[cfg(test)]
            again: 0,
        }
    }

    pub fn cell(&self, key: &Key) -> Option<&Value> {
        self.cells.get(key)
    }

    /// What a context gives.
    pub fn returned(&self, context: u32) -> Value {
        self.cell(&Key::Return(context)).cloned().unwrap_or_default()
    }

    pub fn is_read_by(&self, key: &Key, context: u32) -> bool {
        self.readers.get(key).is_some_and(|all| all.contains(&context))
    }

    pub fn known(&self, call: &Call) -> Option<u32> {
        self.known.get(call).copied()
    }

    pub fn known_place(&self, made: &Made) -> Option<u32> {
        self.made.get(made).copied()
    }

    /// How many contexts an algorithm has.
    pub fn count(&self, name: Name) -> u32 {
        self.of_each.get(name).copied().unwrap_or_default()
    }

    fn write(&mut self, key: Key, value: &Value) {
        let is_new = !self.cells.contains_key(&key);
        if self.cells.entry(key).or_default().join(value) || is_new {
            self.changed.insert(key, self.taken);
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

    /// The contexts that wait, the next ones first, no more than so many.
    pub fn first(&self, most: usize) -> Vec<u32> {
        self.waiting.iter().take(most).copied().collect()
    }

    /// Some contexts are followed beside each other from here on, so that it counts what becomes another one.
    pub fn begin(&mut self) {
        self.changed.clear();
        self.taken = 0;
    }

    /// How many walks have been taken since `begin`.
    pub fn taken(&self) -> u32 {
        self.taken
    }

    /// The next one waits no more: it is followed, or what came of that is taken.
    pub fn leaves(&mut self) -> Option<u32> {
        let next = self.waiting.pop_front()?;
        self.is_waiting.remove(&next);
        Some(next)
    }

    /// Whether a walk would do the same now: nothing that it has read has become another one since, nobody else has made what it makes, and no algorithm of which it runs a new context has come to where all others are one.
    pub fn is_as_it_was(&self, done: &Done) -> bool {
        if done.reads.iter().any(|key| self.changed.get(key).is_some_and(|when| *when >= done.taken)) {
            return false;
        }
        let mut of_each: Map<Name, u32> = Map::default();
        done.deeds.iter().all(|deed| match deed {
            // What is made at a place that this walk has made itself is its own.
            Deed::Makes(Made::At(Site::Of(place), _), _) if *place >= done.before.1 => true,
            Deed::Makes(made, _) => self.known_place(made).is_none(),
            Deed::Runs(call, false) => call.algorithm().is_none_or(|name| {
                let own = of_each.entry(name).or_default();
                *own += 1;
                let Limits { contexts, from } = self.limits;
                let most = if matches!(call, Call::From(..)) { from } else { contexts };
                self.count(name) + *own <= most
            }),
            _ => true,
        })
    }

    /// Do what a walk of a context did.
    pub fn take(&mut self, context: u32, done: Done) {
        let Done { deeds, said, before, .. } = done;
        let are_the_same = before == (self.contexts.len() as u32, self.places.len() as u32);
        let mut numbers = Numbers { before, contexts: vec![], places: vec![], are_the_same };
        for deed in deeds {
            match deed {
                Deed::Reads(key) => {
                    self.readers.entry(numbers.key(key)).or_default().insert(context);
                }
                Deed::Writes(key, value) => self.write(numbers.key(key), &numbers.value(value)),
                Deed::Applies(place) => {
                    self.applied.insert(numbers.place(place));
                }
                Deed::Runs(call, _) => {
                    let call = numbers.call(call);
                    let id = match self.known(&call) {
                        Some(known) => known,
                        None => self.context(context, call),
                    };
                    numbers.contexts.push(id);
                }
                Deed::Makes(made, place) => {
                    let id = self.places.len() as u32;
                    self.places.push(place);
                    let made = match made {
                        Made::At(site, from) => Made::At(numbers.site(site), from),
                        made => made,
                    };
                    self.made.insert(made, id);
                    numbers.places.push(id);
                }
            }
        }
        if let Some(own) = self.contexts.get_mut(context as usize) {
            own.said = numbers.said(said);
        }
        self.taken += 1;
    }

    /// Let somebody else than a step do something: run an algorithm, or make a value of a type.
    pub fn outside<R>(&mut self, does: impl FnOnce(&mut View<'_, 'w>) -> R) -> R {
        let mut own = Own::default();
        let mut view = View::new(self, 0, &mut own);
        let out = does(&mut view);
        let Done { deeds, before, .. } = view.done(Said::default());
        let said = self.contexts.first_mut().map(|first| std::mem::take(&mut first.said)).unwrap_or_default();
        self.take(0, Done { reads: vec![], deeds, said, before, taken: 0 });
        out
    }

    /// Let what stops go on behind it, now that nothing comes to anything any more: what stands there has mistakes of its own. Before that a field that a later step sets would look as if nothing gave it, and
    /// what is said would hang on the order. Says whether there was something.
    pub fn open(&mut self, past: Past) -> bool {
        let mut is_new = false;
        for id in self.ids_reached() {
            let mut stopped = std::mem::take(&mut self.contexts[id as usize].said.stopped);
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

    /// A new context, which a walk of another one runs.
    fn context(&mut self, by: u32, call: Call) -> u32 {
        let id = self.contexts.len() as u32;
        if let Some(name) = call.algorithm() {
            *self.of_each.entry(name).or_default() += 1;
        }
        let args = match &call {
            Call::Algorithm(_, args) | Call::From(.., args) | Call::Closure(_, args) => args.clone(),
        };
        let own = self.depth_of(&args);
        let depth = match &call {
            Call::From(..) => own.max(self.contexts[by as usize].depth),
            _ => own,
        };
        let body = Body::of(&call);
        self.contexts.push(Context { body, args, is_first: false, said: Said::default(), depth });
        self.known.insert(call, id);
        self.wait(id);
        id
    }

    /// The contexts that a run can come to, in their order. One that a step ran with less than is known now is none any more.
    pub fn ids_reached(&self) -> Vec<u32> {
        let mut is_reached: Vec<bool> = self.contexts.iter().map(|own| own.is_first).collect();
        let mut open: Vec<u32> =
            (0..).zip(&is_reached).filter(|(_, is_first)| **is_first).map(|(id, _)| id).collect();
        while let Some(id) = open.pop() {
            let let_go = self.let_go.get(&id).into_iter().flatten();
            for one in self.contexts[id as usize].said.called.keys().chain(let_go) {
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
            for one in self.contexts[id as usize].said.called.keys().chain(let_go) {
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
                for (one, doubt) in self.contexts[id as usize].said.called.iter().chain(let_go) {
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

    /// All that is known, in one order.
    #[cfg(test)]
    pub fn shown(&self) -> String {
        let in_order = |mut all: Vec<String>| {
            all.sort();
            all.join("\n")
        };
        let of_contexts = self.contexts.iter().enumerate().map(|(id, one)| {
            let Context { body, args, is_first, said, depth } = one;
            let mut visited: Vec<&usize> = said.visited.iter().collect();
            visited.sort();
            let Said { called, findings, stopped, compared, asserted, lacking, .. } = said;
            format!("{id}: {body:?} {args:?} {is_first} {depth} {called:?} {findings:?} {visited:?} {stopped:?} {compared:?} {asserted:?} {lacking:?}")
        });
        [
            of_contexts.collect::<Vec<_>>().join("\n"),
            format!("{:?}", self.places),
            in_order(self.cells.iter().map(|one| format!("{one:?}")).collect()),
            in_order(
                self.readers
                    .iter()
                    .map(|(key, all)| format!("{key:?} {:?}", all.iter().collect::<BTreeSet<_>>()))
                    .collect(),
            ),
            in_order(self.known.iter().map(|one| format!("{one:?}")).collect()),
            in_order(self.made.iter().map(|one| format!("{one:?}")).collect()),
            in_order(self.opened.iter().map(|one| format!("{one:?}")).collect()),
            format!("{:?} {:?}", self.applied, self.let_go),
        ]
        .join("\n\n")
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
            let mut engine = Engine::new(&world, LIMITS);
            let count = 1 + next(40);
            for _ in 0..count {
                engine.context(
                    0,
                    Call::Closure(count, vec![Value::one(Ref::Int(engine.contexts.len() as u32))]),
                );
            }
            let mut steps = BTreeSet::new();
            for _ in 0..next(60) {
                let (from, to) = (next(count), next(count));
                steps.insert((from, to));
                match next(4) {
                    0 => drop(engine.let_go.entry(from).or_default().insert(to)),
                    _ => drop(engine.contexts[from as usize].said.called.insert(to, Doubt::None)),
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
