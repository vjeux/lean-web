//! Follows the steps of one context: what each alias can be on the way, and where a run surely stops.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::engine::{Body, Doubt, Engine, Finding, Key, MAP, Place, Set};
use super::prims::{self, Of};
use super::tree::{Cond, Exp, Kind, Mode, Step, Ty};
use super::value::*;
use crate::term::head;

/// An alias, or a field of one: `x`, `x.[[a]].[[b]]`.
type Path = Vec<Name>;
/// What each alias can be, and what conditions say of its fields.
type Known = BTreeMap<Path, Value>;
/// None where no run comes.
type Way = Option<Known>;

pub struct Walk<'e, 'w> {
    engine: &'e mut Engine<'w>,
    context: u32,
    /// The place of the closure that runs, for what it captured.
    closure: Option<u32>,
    wraps: bool,
    at: Name,
    findings: Vec<Finding>,
    called: BTreeMap<u32, Doubt>,
    visited: Set<usize>,
    stopped: BTreeMap<usize, bool>,
    /// The step or the expression that is evaluated, and what stands in front of it.
    here: usize,
    doubt: Doubt,
    /// The doubt of the conditions behind which some runs have ended already: “if _x_ is a map, return …” leaves what is no map for the steps after it.
    past: Doubt,
    /// Whether the condition that is asked is about something unknown.
    is_of_something_unknown: bool,
    compared: BTreeMap<(Name, Value), (bool, Value)>,
    asserted: BTreeMap<Name, bool>,
    lacking: BTreeSet<(String, Name, Finding)>,
    breaks: Vec<Way>,
    continues: Vec<Way>,
}

fn join(a: Way, b: Way) -> Way {
    match (a, b) {
        (None, other) | (other, None) => other,
        (Some(mut a), Some(b)) => {
            // What only one of the ways says of a field is not known afterwards; an alias that only one has is absent on the other.
            a.retain(|path, _| path.len() == 1 || b.contains_key(path));
            for (path, value) in a.iter_mut() {
                match b.get(path) {
                    Some(other) => drop(value.join(other)),
                    None => drop(value.join(&Value::of(ABSENT))),
                }
            }
            for (path, value) in b {
                if path.len() == 1 && !a.contains_key(&path) {
                    a.insert(path, value.with(&Value::of(ABSENT)));
                }
            }
            Some(a)
        }
    }
}

/// Follow a context to its end.
pub fn follow(engine: &mut Engine, context: u32) {
    engine.running = context;
    let args = engine.contexts[context as usize].args.clone();
    match engine.contexts[context as usize].body.clone() {
        Body::Algorithm(name) => {
            let world = engine.world;
            let Some(algorithm) = world.algorithms.get(name) else { return };
            let known =
                algorithm.params.iter().zip(args).map(|((name, _), arg)| (vec![*name], arg)).collect();
            Walk::new(engine, context, None, algorithm.wraps).run(&algorithm.steps, known);
        }
        Body::Closure(place) => {
            let Some((closure, _, wraps)) = engine.places[place as usize].closure.clone() else { return };
            let known = closure.params.iter().zip(args).map(|((name, _), arg)| (vec![*name], arg)).collect();
            Walk::new(engine, context, Some(place), wraps).run(&closure.steps, known);
        }
    }
}

impl<'e, 'w> Walk<'e, 'w> {
    fn new(engine: &'e mut Engine<'w>, context: u32, closure: Option<u32>, wraps: bool) -> Self {
        Walk {
            engine,
            context,
            closure,
            wraps,
            at: "",
            findings: vec![],
            called: BTreeMap::new(),
            visited: Set::default(),
            stopped: BTreeMap::new(),
            here: 0,
            doubt: Doubt::None,
            past: Doubt::None,
            is_of_something_unknown: false,
            compared: BTreeMap::new(),
            asserted: BTreeMap::new(),
            lacking: BTreeSet::new(),
            breaks: vec![],
            continues: vec![],
        }
    }

    fn run(mut self, steps: &[Step], known: Known) {
        self.steps(steps, Some(known));
        let own = &mut self.engine.contexts[self.context as usize];
        own.findings = self.findings.into_iter().collect();
        own.called = self.called;
        own.visited = self.visited;
        own.stopped = self.stopped;
        own.compared = self.compared;
        own.asserted = self.asserted;
        own.lacking = self.lacking;
    }

    /// Something stops a run here. Nothing goes on, until nothing comes to anything any more (`Engine::open`).
    fn stops(&mut self, rule: &'static str, about: impl Into<String>, what: String) -> Option<()> {
        let one = self.finding(rule, about.into(), what);
        self.findings.push(one);
        self.goes_on(false)
    }

    fn goes_on(&mut self, waits: bool) -> Option<()> {
        if self.engine.opened.contains(&(self.context, self.here)) {
            return Some(());
        }
        self.stopped.insert(self.here, waits);
        None
    }

    fn finding(&self, rule: &'static str, about: String, what: String) -> Finding {
        Finding { at: self.at, rule, about, what, here: self.here, doubt: self.doubt.max(self.past) }
    }

    /// Note that the steps run a context.
    fn runs(&mut self, context: u32) {
        let doubt = self.doubt.max(self.past);
        let least = self.called.entry(context).or_insert(doubt);
        *least = doubt.min(*least);
    }

    /// A condition that has been asked can be so or not.
    fn doubts(&mut self, yes: &Way, no: &Way) {
        if yes.is_some() && no.is_some() {
            let new = if self.is_of_something_unknown { Doubt::Unknown } else { Doubt::Condition };
            self.doubt = self.doubt.max(new);
        }
        self.is_of_something_unknown = false;
    }

    fn steps(&mut self, steps: &[Step], mut way: Way) -> Way {
        for step in steps {
            let known = way?;
            self.at = step.at;
            self.here = std::ptr::from_ref(step) as usize;
            self.visited.insert(self.here);
            way = self.step(step, known);
        }
        way
    }

    /// Whether what the steps of a member give can be a value of the type that its IDL says. A program gets what they give: “return” without a value is ~unused~, which is right only for `undefined`, and so is
    /// the end of steps that have no “return” there. Behind a list of cases, “if _node_ is an element, … if _node_ is a document, …”, nobody comes to that end, and nothing says so but the text: nothing is
    /// said of it as long as another way gives something right.
    fn gives_what_its_idl_says(&mut self, step: &Step, value: &Value) -> Option<()> {
        let world = self.engine.world;
        let Body::Algorithm(name) = self.engine.contexts[self.context as usize].body else { return Some(()) };
        let Some(algorithm) = world.algorithms.get(name) else { return Some(()) };
        let Some(wanted) = &algorithm.wanted else { return Some(()) };
        if self.fits(value, wanted) {
            return Some(());
        }
        let is_the_end = algorithm.steps.last().is_some_and(|last| std::ptr::eq(last, step));
        let others = self.engine.read(Key::Return(self.context));
        if is_the_end && !others.is_none() && self.fits(&others, wanted) {
            return Some(());
        }
        let own = value.completed();
        let own = own.inner.as_deref().map(in_words).unwrap_or_default();
        let wanted = in_words(&self.engine.of_type(wanted));
        self.stops("another result", "the result", format!("a program gets {own}, and the IDL says {wanted}"))
    }

    fn fits(&mut self, value: &Value, wanted: &Ty) -> bool {
        // An abrupt completion throws, whatever the type is.
        let own = value.completed();
        let own = own.inner.as_deref().filter(|own| !own.is_waiting());
        own.is_none_or(|own| !self.of_type(own, wanted).0.is_none())
    }

    fn returns(&mut self, value: &Value) {
        let value = if self.wraps { value.completed() } else { value.clone() };
        self.engine.write(Key::Return(self.context), &value);
    }

    fn assign(&self, known: &mut Known, name: Name, value: Value) {
        known.retain(|path, _| path[0] != name && path.last() != Some(&CALLED));
        known.insert(vec![name], value);
    }

    fn step(&mut self, step: &Step, mut known: Known) -> Way {
        match &step.kind {
            Kind::Let(name, of) => {
                let value = self.exp(of, &mut known)?;
                self.assign(&mut known, name, value);
            }
            Kind::Lets(names, of) => {
                let value = self.exp(of, &mut known)?;
                // A Data Block has items too.
                if !value.can_be(LIST | RECORD) {
                    self.stops(
                        "no List",
                        "several aliases",
                        format!("{} aliases for {}", names.len(), in_words(&value)),
                    )?;
                }
                for (i, name) in names.iter().enumerate() {
                    let item = self.item(&value, Some(i as u32));
                    self.assign(&mut known, name, item);
                }
            }
            Kind::Set(target, of) => {
                let value = match target {
                    Exp::Var(name) => {
                        let value = self.exp(of, &mut known)?;
                        self.assign(&mut known, name, value);
                        return Some(known);
                    }
                    _ => of,
                };
                match target {
                    Exp::Field(object, field) => {
                        let object = self.exp(object, &mut known)?;
                        let value = self.exp(value, &mut known)?;
                        self.set_field(&object, field, &value)?;
                        known.retain(|path, _| !path[1..].contains(field));
                    }
                    Exp::Index(list, at) => {
                        let list = self.exp(list, &mut known)?;
                        self.exp(at, &mut known)?;
                        let value = self.exp(value, &mut known)?;
                        self.add(&list, &value, true);
                    }
                    Exp::Prim(_, "fieldNamed", args) => {
                        let object = self.exp(&args[0], &mut known)?;
                        let field = self.exp(&args[1], &mut known)?;
                        let value = self.exp(value, &mut known)?;
                        self.set_named(&object, &field, &value)?;
                        known.retain(|path, _| path.len() == 1);
                    }
                    _ => drop(self.exp(value, &mut known)?),
                }
            }
            Kind::If(cond, yes, no) => {
                let before = self.doubt;
                let (if_yes, if_no) = self.cond(cond, known);
                self.doubts(&if_yes, &if_no);
                let (own, past, is_split) = (self.doubt, self.past, if_yes.is_some() && if_no.is_some());
                let yes = self.steps(yes, if_yes);
                self.at = step.at;
                let past_yes = std::mem::replace(&mut self.past, past);
                let no = self.steps(no, if_no);
                self.past = self.past.max(past_yes);
                if is_split && yes.is_some() != no.is_some() {
                    self.past = self.past.max(own);
                }
                self.doubt = before;
                return join(yes, no);
            }
            Kind::While(cond, body) => return self.repeat(cond.as_ref(), true, body, known),
            Kind::Until(cond, body) => return self.repeat(Some(cond), false, body, known),
            Kind::ForEach(name, all, body) => {
                let all = self.exp(all, &mut known)?;
                if !all.can_be(LIST) {
                    self.stops("no List", "for each", format!("“for each” goes over {}", in_words(&all)))?;
                }
                let element = self.item(&all, None);
                let mut start = known;
                let mut end = Some(start.clone());
                if element.is_none() {
                    return end;
                }
                for _ in 0..MOST_ROUNDS {
                    let mut within = start.clone();
                    self.assign(&mut within, name, element.clone());
                    let after = self.body(body, within, &mut end);
                    let next = join(Some(start.clone()), after)?;
                    end = join(end, Some(next.clone()));
                    if next == start {
                        break;
                    }
                    start = next;
                }
                return end;
            }
            Kind::Return(of) => {
                let value = self.exp(of, &mut known)?;
                self.gives_what_its_idl_says(step, &value)?;
                self.returns(&value);
                return None;
            }
            Kind::Throw => {
                self.engine.write(Key::Return(self.context), &Value::of(ABRUPT));
                return None;
            }
            Kind::Assert(cond) => {
                // “Assert: this is never reached” is one of constants.
                let is_of_constants = matches!(cond, Cond::Is(Exp::Lit(_), Exp::Lit(_)));
                let (yes, no) = self.cond(cond, known);
                if !is_of_constants && (yes.is_some() || no.is_some()) {
                    *self.asserted.entry(self.at).or_default() |= yes.is_some();
                }
                return yes;
            }
            Kind::Perform(of) => drop(self.exp(of, &mut known)?),
            Kind::Act(name, args) => {
                let args = self.args(Of::Act, name, args, &mut known)?;
                match (*name, args.as_slice()) {
                    ("append", [value, list]) => self.add(list, value, false),
                    ("prepend", [value, list]) | ("insertAt", [value, list, _]) => {
                        self.add(list, value, true)
                    }
                    ("replace", [_, list, value, ..]) => self.add(list, value, true),
                    ("appendAll", [from, list]) => {
                        let value = self.item(from, None);
                        self.add(list, &value, false);
                    }
                    ("remove", [_, list, ..]) | ("removeFirst" | "removeLast", [list]) => {
                        self.add(list, &Value::default(), true);
                    }
                    ("setFieldNamed", [object, field, value]) => self.set_named(object, field, value)?,
                    _ => args.iter().for_each(|arg| self.hand_over(arg)),
                }
            }
            Kind::Break => {
                if let Some(end) = self.breaks.last_mut() {
                    *end = join(end.take(), Some(known));
                }
                return None;
            }
            Kind::Continue => {
                if let Some(end) = self.continues.last_mut() {
                    *end = join(end.take(), Some(known));
                }
                return None;
            }
            Kind::Nothing => {}
        }
        Some(known)
    }

    /// One round of a loop: what is known when it goes on. What a “break” knows comes to `end`.
    fn body(&mut self, body: &[Step], known: Known, end: &mut Way) -> Way {
        self.breaks.push(None);
        self.continues.push(None);
        let after = self.steps(body, Some(known));
        let broken = self.breaks.pop().flatten();
        *end = join(end.take(), broken);
        join(after, self.continues.pop().flatten())
    }

    fn repeat(&mut self, cond: Option<&Cond>, goes_on: bool, body: &[Step], known: Known) -> Way {
        let before = self.doubt;
        let mut start = known;
        let mut end: Way = None;
        for _ in 0..MOST_ROUNDS {
            let within = match cond {
                Some(cond) => {
                    let (yes, no) = self.cond(cond, start.clone());
                    self.doubts(&yes, &no);
                    let (within, out) = if goes_on { (yes, no) } else { (no, yes) };
                    end = join(end, out);
                    within
                }
                None => Some(start.clone()),
            };
            let after = within.and_then(|within| self.body(body, within, &mut end));
            self.doubt = before;
            let next = join(Some(start.clone()), after)?;
            if next == start {
                break;
            }
            start = next;
        }
        end
    }

    /// What an element of some Lists can be, or the one at a place.
    fn item(&mut self, lists: &Value, at: Option<u32>) -> Value {
        if lists.bits & (ANY | LIST) != 0 || !lists.can_be(LIST) {
            return Value::any();
        }
        let mut out = Value::default();
        for one in &lists.refs {
            let Ref::List(place) = one else { continue };
            let items = self.engine.places[*place as usize].items;
            match at {
                Some(at) if at < items && items != u32::MAX && !self.engine.is_there(Key::Moved(*place)) => {
                    let item = self.engine.read(Key::Item(*place, at));
                    out.join(&item);
                }
                _ => {
                    let all = self.engine.read(Key::Elements(*place));
                    out.join(&all);
                }
            }
        }
        out
    }

    /// Something comes into some Lists. `moves` says whether the items that are there can have other places then.
    fn add(&mut self, lists: &Value, value: &Value, moves: bool) {
        if lists.is_any() || lists.bits & LIST != 0 {
            self.hand_over(value);
        }
        for one in &lists.refs {
            if let Ref::List(place) = one {
                self.engine.write(Key::Elements(*place), value);
                if moves {
                    self.engine.write(Key::Moved(*place), &Value::of(TRUE));
                }
            }
        }
    }

    /// Something unknown gets a value: it can call the algorithms in it with anything.
    fn hand_over(&mut self, value: &Value) {
        for one in &value.refs {
            if let Ref::Closure(place) = one
                && let Some((closure, ..)) = self.engine.places[*place as usize].closure.clone()
            {
                let args = closure.params.iter().map(|_| Value::any()).collect();
                let context = self.engine.of_closure(*place, args);
                self.runs(context);
            }
        }
    }

    fn set_named(&mut self, object: &Value, field: &Value, value: &Value) -> Option<()> {
        let names: Vec<Name> = field
            .refs
            .iter()
            .filter_map(|one| match one {
                Ref::Enum(name) | Ref::Text(name) => Some(*name),
                _ => None,
            })
            .collect();
        if field.bits == 0 && !names.is_empty() {
            return names.into_iter().try_for_each(|name| self.set_field(object, name, value));
        }
        for one in &object.refs {
            if let Ref::Record(place) = one {
                self.engine.write(Key::Field(*place, ANY_FIELD), value);
            }
        }
        self.hand_over(value);
        Some(())
    }

    fn set_field(&mut self, object: &Value, field: Name, value: &Value) -> Option<()> {
        if !object.can_be(RECORD | OBJECT) {
            let what = format!("set [[{field}]] of {}", in_words(object));
            return self.stops("a field of something that has none", format!("[[{field}]]"), what);
        }
        if object.is_any() || object.bits & (RECORD | OBJECT) != 0 {
            self.engine.write(Key::Loose(field), value);
        }
        let mut is_set = object.is_any() || object.bits & (RECORD | OBJECT) != 0;
        let mut without = Vec::new();
        for one in &object.refs {
            match one {
                Ref::Record(place) => {
                    self.engine.write(Key::Field(*place, field), value);
                    let schema = self.engine.places[*place as usize].schema;
                    self.engine.write(Key::Of(schema, field), value);
                    is_set = true;
                }
                Ref::Struct(name) => {
                    self.engine.write(Key::Of(name, field), value);
                    self.engine.write(Key::Through(name, field), value);
                    is_set = true;
                }
                Ref::Interface(_) => is_set = true,
                Ref::Object(interface) => match self.owners(interface, field) {
                    owners if owners.is_empty() => without.push(interface.to_string()),
                    owners => {
                        owners.iter().for_each(|owner| self.engine.write(Key::Of(owner, field), value));
                        is_set = true;
                    }
                },
                _ => {}
            }
        }
        if !is_set && !without.is_empty() {
            self.lacks(without, field)?;
        }
        Some(())
    }

    /// Who says that an object of an interface has a slot: the interface, one that it inherits from or includes, or an heir of it.
    fn owners(&self, interface: Name, slot: Name) -> Vec<Name> {
        if GIVEN.contains(&slot) || self.engine.world.above.contains_key(slot) {
            return vec!["every object"];
        }
        if let Some(owner) = self.engine.slot_of(interface, slot) {
            return vec![owner];
        }
        let mut out: Vec<Name> =
            self.engine.heirs(interface).filter_map(|heir| self.engine.slot_of(heir, slot)).collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    fn field(&mut self, object: &Value, field: Name) -> Option<Value> {
        let mut out = Value::default();
        let mut is_read = false;
        if object.is_any() || object.bits & (RECORD | OBJECT | SYMBOL | OTHER) != 0 {
            if !self.is_a_name(field) && !object.is_waiting() {
                return self.lacks(vec![], field);
            }
            return Some(if object.is_waiting() { Value::waits() } else { Value::any() });
        }
        if object.can_be(COMPLETION) && matches!(field, "Type" | "Value" | "Target") {
            is_read = true;
            if let ("Value", Some(inner)) = (field, &object.inner) {
                out.join(inner);
            }
            if field != "Value" || object.bits & ABRUPT != 0 {
                out.join(&Value::any());
            }
        }
        let mut without = Vec::new();
        for one in object.refs.clone() {
            match one {
                Ref::Record(place) => {
                    let has = self.engine.places[place as usize].fields.contains(&field);
                    let is_open = self.engine.is_there(Key::Field(place, ANY_FIELD));
                    let schema = self.engine.places[place as usize].schema;
                    let through = self.engine.read(Key::Through(schema, field));
                    if has || is_open || !through.is_none() || self.engine.is_there(Key::Field(place, field))
                    {
                        let own = self.engine.read(Key::Field(place, field));
                        out.join(&own);
                        out.join(&through);
                        if is_open {
                            out.join(&Value::any());
                        }
                        is_read = true;
                    } else {
                        without.push(match self.engine.places[place as usize].schema {
                            "" | "Record" => "a Record".to_string(),
                            schema => format!("a Record of {schema:?}"),
                        });
                    }
                }
                Ref::Struct(name) => {
                    let own = self.engine.read(Key::Of(name, field));
                    let both = own.with(&self.said(name, field));
                    match both.is_none() {
                        true => without.push(format!("a Record of {name:?}")),
                        false => {
                            is_read = true;
                            out.join(&both);
                        }
                    }
                }
                Ref::Interface(_) => {
                    is_read = true;
                    out.join(&Value::any());
                }
                Ref::Object(interface) => match self.owners(interface, field) {
                    owners if owners.is_empty() => without.push(interface.to_string()),
                    owners if owners == ["every object"] => {
                        is_read = true;
                        out.join(&Value::any());
                    }
                    owners => {
                        is_read = true;
                        for owner in owners {
                            let own = self.engine.read(Key::Of(owner, field));
                            let said = self.said(owner, field);
                            let both = own.with(&said);
                            out.join(&if both.is_none() { UNSET } else { both });
                        }
                    }
                },
                _ => {}
            }
        }
        let loose = self.engine.read(Key::Loose(field));
        out.join(&loose);
        // A Record can have got it from a step that sets it of something unknown. A map has entries and no other fields.
        let is_a_map = |one: &Ref| match one {
            Ref::Record(place) => self.engine.places[*place as usize].schema == MAP,
            _ => false,
        };
        let are_maps =
            object.bits & RECORD == 0 && object.refs.iter().filter(|one| one.is_a_record()).all(is_a_map);
        is_read |= !loose.is_none() && object.can_be(RECORD) && !are_maps;
        if !is_read {
            if object.is_waiting() {
                return Some(Value::waits());
            }
            let about = format!("[[{field}]]");
            if without.is_empty() {
                let what = format!("[[{field}]] of {}", in_words(object));
                self.stops("a field of something that has none", about, what)?;
                return Some(Value::any());
            }
            without.sort();
            without.dedup();
            if object.can_be(OBJECT) {
                return self.lacks(without, field);
            }
            self.stops("a field that it hasn't", about, format!("[[{field}]] of {}", without.join(", ")))?;
            return Some(Value::any());
        }
        (!out.is_none()).then_some(out)
    }

    /// What a text says that a field is.
    fn said(&mut self, of: Name, field: Name) -> Value {
        let world = self.engine.world;
        let Some((ty, _)) = world.fields.get(of).and_then(|all| all.get(field)) else {
            return Value::default();
        };
        ty.as_ref().map_or_else(Value::any, |ty| self.engine.of_type(ty))
    }

    /// Something has no such slot or field: an entry has to say it, or a step to give it, and what is read waits for that.
    fn lacks(&mut self, whose: Vec<String>, field: Name) -> Option<Value> {
        let one = self.finding(super::NOTHING, format!("[[{field}]]"), String::new());
        let (world, reader) = (self.engine.world, self.engine.owner(self.context));
        let waits = |whose: &str| !world.written.contains(super::text_of(world, whose, field, reader));
        let waits = if whose.is_empty() { waits("") } else { whose.iter().any(|one| waits(one)) };
        match whose.is_empty() {
            true => drop(self.lacking.insert((String::new(), field, one))),
            false => self.lacking.extend(whose.into_iter().map(|whose| (whose, field, one.clone()))),
        }
        self.goes_on(waits).map(|()| Value::waits())
    }

    /// Whether something somewhere has a field or a slot with this name.
    fn is_a_name(&self, field: Name) -> bool {
        self.engine.world.names.contains(field)
    }

    fn path(of: &Exp) -> Option<Path> {
        match of {
            Exp::Var(name) => Some(vec![*name]),
            Exp::Field(of, field) => {
                let mut path = Walk::path(of)?;
                path.push(*field);
                Some(path)
            }
            // “If _x_'s document element is null, then return null. Return … _x_'s document element”: what a condition says of a call holds for the next one.
            Exp::Call(_, name, args) => {
                let args: Option<Vec<String>> =
                    args.iter().map(|arg| Some(Walk::path(arg)?.join("."))).collect();
                Some(vec![head(&format!("{name}({})", args?.join(", "))), CALLED])
            }
            _ => None,
        }
    }

    fn alias(&mut self, name: Name, known: &Known) -> Value {
        match (known.get(&vec![name]), self.closure) {
            (Some(value), _) => value.clone(),
            (None, Some(place)) => match self.engine.is_there(Key::Captured(place, name)) {
                true => self.engine.read(Key::Captured(place, name)),
                false => Value::of(ABSENT),
            },
            (None, None) => Value::of(ABSENT),
        }
    }

    /// Arguments, where an alias without a value can stand.
    fn passed(&mut self, args: &[Exp], known: &mut Known) -> Option<Vec<Value>> {
        let one = |arg: &Exp| match arg {
            Exp::Var(name) => Some(self.alias(name, known)).filter(|value| !value.is_none()),
            _ => self.exp(arg, known),
        };
        args.iter().map(one).collect()
    }

    fn args(&mut self, of: Of, name: Name, args: &[Exp], known: &mut Known) -> Option<Vec<Value>> {
        let mut values = self.passed(args, known)?;
        for (at, value) in values.iter_mut().enumerate() {
            let wanted = self.engine.world.taken.at(of, name, at);
            if !value.can_be(wanted) && !value.is_waiting() {
                let wanted = in_words(&Value::of(wanted & !(COMPLETION | ANY)));
                let what = format!("#{name} takes {wanted}, and gets {}", in_words(value));
                self.stops("another kind", format!("#{name}"), what)?;
                *value = Value::any();
            }
        }
        Some(values)
    }

    fn call(&mut self, site: u32, name: Name, args: Vec<Value>) -> Value {
        let world = self.engine.world;
        // “the interface identified by” a name (`lean/Web/Idl/Bindings.lean`).
        if name == "TheInterface" && args.len() == 1 && args[0].bits == 0 && args[0].inner.is_none() {
            let mut out = Value::default();
            for one in &args[0].refs {
                let Ref::Text(name) = one else { continue };
                out.join(&if world.above.contains_key(name) {
                    Value::one(Ref::Interface(name))
                } else {
                    Value::any()
                });
            }
            return out;
        }
        let Some(algorithm) = world.algorithms.get(name) else {
            args.iter().for_each(|arg| self.hand_over(arg));
            return world.results.get(name).map_or_else(Value::waits, |ty| self.engine.of_type(ty));
        };
        let interfaces = args.first().cloned().unwrap_or_default();
        let bound = self.bind(site, &algorithm.params, args);
        // What makes a thing without arguments makes another one for each caller.
        let context = match name == "MapOf" || name.starts_with("a new ") {
            true => self.engine.of_algorithm_from(name, site, bound),
            false => self.engine.of_algorithm(name, bound),
        };
        self.runs(context);
        let returned = self.engine.read(Key::Return(context));
        // “instance”: an object that implements the interface that is given.
        if name == "MakeAnObjectThatImplements"
            && !returned.is_none()
            && !interfaces.is_none()
            && interfaces.bits == 0
        {
            let mut out = Value::default();
            for one in &interfaces.refs {
                out.join(&match one {
                    Ref::Interface(name) => Value::one(Ref::Object(name)),
                    _ => Value::of(OBJECT),
                });
            }
            return out;
        }
        returned
    }

    /// The values of the parameters.
    fn bind(&mut self, site: u32, params: &[(Name, Mode)], args: Vec<Value>) -> Vec<Value> {
        let mut args = args.into_iter();
        let mut out = Vec::new();
        for (at, (_, mode)) in params.iter().enumerate() {
            if *mode == Mode::Rest {
                let more = args.len().saturating_sub(params.len() - at - 1);
                let items: Vec<Value> = args.by_ref().take(more).collect();
                out.push(self.list(site, items));
                continue;
            }
            out.push(args.next().unwrap_or_else(|| Value::of(ABSENT)));
        }
        out
    }

    fn list(&mut self, site: u32, items: Vec<Value>) -> Value {
        let place = self.engine.place(site, || Place::list(items.len() as u32));
        self.engine.write(Key::Elements(place), &Value::default());
        for (at, item) in items.iter().enumerate() {
            self.engine.write(Key::Item(place, at as u32), item);
            self.engine.write(Key::Elements(place), item);
        }
        Value::one(Ref::List(place))
    }

    fn apply(&mut self, of: &Value, args: Vec<Value>) -> Option<Value> {
        if !of.can_be(CLOSURE) && !of.is_waiting() {
            self.stops("a call of something that is no algorithm", "a call", in_words(of))?;
            return Some(Value::any());
        }
        let mut out = Value::default();
        if of.is_any() || of.bits & CLOSURE != 0 {
            args.iter().for_each(|arg| self.hand_over(arg));
            out = Value::any();
        }
        for one in of.refs.clone() {
            let value = match one {
                Ref::Closure(place) => {
                    let Some((closure, ..)) = self.engine.places[place as usize].closure.clone() else {
                        continue;
                    };
                    let bound = self.bind(u32::MAX - place, &closure.params, args.clone());
                    let context = self.engine.of_closure(place, bound);
                    self.runs(context);
                    self.engine.read(Key::Return(context))
                }
                Ref::Algorithm(name) => self.call(u32::MAX, name, args.clone()),
                _ => continue,
            };
            out.join(&value);
        }
        Some(out).filter(|value| !value.is_none())
    }

    /// What an expression can give; none when no run gets that far.
    fn exp(&mut self, of: &Exp, known: &mut Known) -> Option<Value> {
        let outside = self.here;
        self.here = std::ptr::from_ref(of) as usize;
        self.visited.insert(self.here);
        let value = self.exp_of(of, known);
        self.here = outside;
        value.filter(|value| !value.is_none())
    }

    fn exp_of(&mut self, of: &Exp, known: &mut Known) -> Option<Value> {
        match of {
            Exp::Var(name) => {
                let value = self.alias(name, known);
                let there = value.without(ABSENT);
                if there.is_none() && !value.is_none() && !value.is_any() {
                    self.stops("an alias without a value", *name, name.to_string())?;
                    return Some(Value::any());
                }
                Some(there)
            }
            Exp::Lit(value) => Some(value.clone()),
            Exp::Unknown(args) => {
                for arg in args {
                    let value = self.exp(arg, known)?;
                    self.hand_over(&value);
                }
                Some(Value::any())
            }
            Exp::List(site, items) => {
                let items = items.iter().map(|item| self.exp(item, known)).collect::<Option<Vec<_>>>()?;
                Some(self.list(*site, items))
            }
            Exp::Record(site, "Completion Record", fields) => {
                for (_, value) in fields {
                    self.exp(value, known)?;
                }
                let _ = site;
                Some(Value::any().completed())
            }
            Exp::Record(site, schema, fields) => {
                let mut values = Vec::new();
                for (name, value) in fields {
                    values.push((*name, self.exp(value, known)?));
                }
                let names = fields.iter().map(|(name, _)| *name).collect();
                let place = self.engine.place(*site, || Place::record(schema, names));
                for (name, value) in &values {
                    self.engine.write(Key::Field(place, name), value);
                    self.engine.write(Key::Of(schema, name), value);
                }
                Some(Value::one(Ref::Record(place)))
            }
            Exp::Field(object, field) => {
                if let Some(value) = Walk::path(of).and_then(|path| known.get(&path).cloned()) {
                    let there = value.without(ABSENT);
                    if there.is_none() && !value.is_none() {
                        let what = format!("[[{field}]], as a condition says");
                        self.stops("a field that it hasn't", format!("[[{field}]]"), what)?;
                        return Some(Value::any());
                    }
                    return Some(there);
                }
                let is_an_intrinsic = matches!(object.as_ref(), Exp::Field(_, "Intrinsics"));
                let object = self.exp(object, known)?;
                if is_an_intrinsic {
                    return Some(Value::any());
                }
                self.field(&object, field)
            }
            Exp::Index(list, at) => {
                let list = self.exp(list, known)?;
                let at = self.exp(at, known)?;
                if !list.can_be(LIST | RECORD) {
                    self.stops("no List", "an item", format!("an item of {}", in_words(&list)))?;
                    return Some(Value::any());
                }
                // Of a map it is the entry with a key, and nobody knows that something unknown is none.
                if !at.can_be(MATH) && !list.can_be(RECORD) {
                    self.stops("another kind", "an item", format!("an item at {}", in_words(&at)))?;
                }
                if list.can_be(RECORD) {
                    return Some(Value::any());
                }
                let at = match (at.bits, at.refs.as_slice()) {
                    (0, [Ref::Int(at)]) => Some(*at),
                    _ => None,
                };
                Some(self.item(&list, at))
            }
            Exp::Call(site, name, args) => {
                if let Some(value) = Walk::path(of).and_then(|path| known.get(&path).cloned()) {
                    return Some(value);
                }
                let args = self.passed(args, known)?;
                let value = self.call(*site, name, args);
                known.retain(|path, _| path.len() == 1);
                Some(value)
            }
            Exp::Apply(of, args) => {
                let of = self.exp(of, known)?;
                let args = self.passed(args, known)?;
                let value = self.apply(&of, args);
                known.retain(|path, _| path.len() == 1);
                value
            }
            Exp::Prim(site, name, args) => {
                let args = self.args(Of::Prim, name, args, known)?;
                self.prim(*site, name, &args)
            }
            Exp::Find(name, all, cond) => {
                let all = self.exp(all, known)?;
                let (_, found) = self.found(name, &all, cond, known)?;
                found
            }
            Exp::Try(inner) | Exp::Bang(inner) => {
                let is_asked = matches!(of, Exp::Try(_));
                let value = self.exp(inner, known)?;
                if !value.can_be(COMPLETION) {
                    let mark = if is_asked { '?' } else { '!' };
                    let what = format!("`{mark}` in front of {}", in_words(&value));
                    self.stops("no Completion Record", mark, what)?;
                    return Some(value);
                }
                if value.is_any() {
                    if is_asked && matches!(inner.as_ref(), Exp::Call(..) | Exp::Apply(..)) {
                        self.engine.write(Key::Return(self.context), &Value::of(ABRUPT));
                    }
                    return Some(Value::any());
                }
                if is_asked && value.bits & ABRUPT != 0 {
                    self.engine.write(Key::Return(self.context), &Value::of(ABRUPT));
                }
                value.inner.map(|inner| (*inner).clone())
            }
            Exp::Closure(site, closure) => {
                let owner = match &self.engine.contexts[self.context as usize].body {
                    Body::Algorithm(name) => *name,
                    Body::Closure(place) => self.engine.places[*place as usize]
                        .closure
                        .as_ref()
                        .map_or("", |(_, owner, _)| *owner),
                };
                let wraps = self.wraps || closure.is_job || closure.is_function;
                let place = self.engine.place(*site, || Place::closure(Arc::clone(closure), owner, wraps));
                for name in &closure.uses {
                    let value = self.alias(name, known);
                    self.engine.write(Key::Captured(place, name), &value);
                }
                Some(Value::one(Ref::Closure(place)))
            }
        }
    }

    fn prim(&mut self, site: u32, name: Name, args: &[Value]) -> Option<Value> {
        if let Some(value) = prims::gives(name, args) {
            return Some(value);
        }
        match (name, args) {
            ("first" | "last", [list]) => Some(self.item(list, if name == "first" { Some(0) } else { None })),
            ("copy", [of]) => Some(of.clone()),
            (
                "take"
                | "listPrefix"
                | "drop"
                | "listFrom"
                | "reverse"
                | "allButLast"
                | "listConcat"
                | "integersFromTo"
                | "codeUnits"
                | "codePoints"
                | "codeUnitsAsCodePoints"
                | "toLowercase"
                | "toUppercase"
                | "listOf"
                | "floatToBytes"
                | "integerToBytes"
                | "bytesOfBase64"
                | "entries",
                _,
            ) => {
                let all: Vec<Value> = match name {
                    "listConcat" => args.iter().map(|list| self.item(list, None)).collect(),
                    "take" | "listPrefix" | "drop" | "listFrom" | "reverse" | "allButLast" => {
                        vec![self.item(&args[0], None)]
                    }
                    "listOf" => vec![args[1].clone()],
                    "entries" => vec![Value::any()],
                    _ => vec![Value::of(MATH)],
                };
                let place = self.engine.place(site, || Place::list(u32::MAX));
                self.engine.write(Key::Elements(place), &Value::default());
                all.iter().for_each(|one| self.engine.write(Key::Elements(place), one));
                Some(Value::one(Ref::List(place)))
            }
            ("fieldNamed", [object, field]) => match (field.bits, field.refs.as_slice()) {
                (0, [Ref::Enum(name) | Ref::Text(name)]) => self.field(object, name),
                _ => Some(Value::any()),
            },
            _ => {
                args.iter().for_each(|arg| self.hand_over(arg));
                Some(Value::any())
            }
        }
    }

    /// The elements of a List for which a condition holds: whether there can be some, and what they can be.
    fn found(&mut self, name: Name, all: &Value, cond: &Cond, known: &Known) -> Option<(Way, Option<Value>)> {
        if !all.can_be(LIST) {
            self.stops("no List", "a search", format!("something is looked for in {}", in_words(all)))?;
        }
        let element = self.item(all, None);
        if element.is_none() {
            return Some((None, None));
        }
        let mut within = known.clone();
        self.assign(&mut within, name, element);
        let (yes, _) = self.cond(cond, within);
        let found = yes.as_ref().and_then(|yes| yes.get(&vec![name]).cloned());
        Some((yes, found))
    }
}

/// How often a loop is gone through at most.
const MOST_ROUNDS: usize = 24;
/// How the path of a call ends.
const CALLED: Name = "()";
/// What stands for a field that a step names by a value.
const ANY_FIELD: Name = "any field";
/// The slots that Web IDL gives every platform object, and those that its declarations bring (§2.5.11, §2.5.12, §3.2.28, §3.7.5).
const GIVEN: &[&str] = &[
    "Realm",
    "PrimaryInterface",
    "Prototype",
    "Extensible",
    "PrivateElements",
    "map entries",
    "set entries",
    "backing observable arrays",
    "Stack",
    "ErrorData",
];

/// “the initial value of each such internal slot is *undefined* unless specified otherwise” (ECMA-262 §10.1.12).
const UNSET: Value = Value { bits: UNDEFINED, refs: Vec::new(), inner: None };

mod conditions;
