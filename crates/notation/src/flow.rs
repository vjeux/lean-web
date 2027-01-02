//! Which steps of the texts no run gets past, as far as the steps show it by themselves (spec 020 FR1).
//!
//! Every value is followed through the steps of all texts: what a caller gives, what an operation returns, what a step puts into a List, a Record or a slot
//! of an object. A value is known by the kinds that it can be of, and for enums, Strings, Records and objects by which ones; where two ways meet, it can be what
//! it is on either. A step that no such value fits stops a run that gets there: a field that a Record hasn't, a slot that no text gives an object, a String where
//! a List is wanted. The machine is the measure (`lean/Ecma/Machine/`), and what is followed is what the generated Lean has.
//!
//! Nothing is known of what comes from the host or from a text that nobody has written, and a step that gets that is let through. So a text without a find can
//! still stop, and a find is about its step: a run can go another way in the same algorithm.

pub mod engine;
pub mod prims;
pub mod tree;
pub mod value;
pub mod view;
pub mod walk;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, RwLock, mpsc};

pub use engine::Doubt;
pub use engine::{Algorithm, World};
use engine::{Body, Engine, Finding, LIMITS, Limits, Past};
use tree::{Mode, Ty};
use value::{ABSENT, Name, Ref, Value};
use view::{Done, Own};

/// Something that stops, with the algorithm that it is in, and the algorithms that come there.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Found {
    pub text: Name,
    pub algorithm: Name,
    pub at: Name,
    pub rule: &'static str,
    /// What it is about, by a name that stays (`Finding::about`).
    pub about: String,
    pub what: String,
    pub by: BTreeSet<Name>,
    pub doubt: Doubt,
    /// Whether every run stops that comes to the step. Otherwise it hangs on what the callers give, and some get past.
    pub is_always: bool,
    /// The algorithms that give it what does not fit, where others give it what does.
    pub to_blame: BTreeSet<Name>,
    /// The text that has to give the slot, when nothing does.
    pub of: Option<Name>,
}

/// What a condition asks for and no value ever is. That stops nothing.
pub const NEVER: &str = "never the same";

/// What a caller that nobody knows gives a parameter.
fn anything(mode: Mode) -> Value {
    match mode {
        Mode::Optional => Value::of(value::ANY | ABSENT),
        _ => Value::any(),
    }
}

/// The rule about a slot or a field that nothing gives.
pub const NOTHING: &str = "nothing gives";

/// The text that has to say that something has a slot or a field. Of an object whose interface is known it is the one that declares this, as long as nobody has written that; then the one that
/// defines something with the name for the interface or one above it; and else the one whose steps ask for it, for it can say more of the interfaces of others (`initial DOMPoint of svg2`).
fn text_of(world: &World, whose: &str, field: Name, reader: Name) -> Name {
    let none = BTreeSet::new();
    let defined = world.defined.get(field).unwrap_or(&none);
    let own = world.algorithms.get(reader).map_or("", |algorithm| algorithm.text);
    let declaring = |interface: &Name| world.declared.get(interface).unwrap_or(&none);
    if let Some((name, above)) = world.above.get_key_value(whose) {
        // “`PaintRenderingContext2D` includes `CanvasState`” (CSS Painting API §5) makes no work for HTML, whose steps are right for the contexts that it makes. A partial interface is one of several
        // that declare it.
        let texts = declaring(name);
        if let Some(text) = texts.first().filter(|_| texts.is_disjoint(&world.written)) {
            return text;
        }
        let defines = |interface: &Name| declaring(interface).intersection(defined).next().copied();
        return defines(name).or_else(|| above.iter().find_map(defines)).unwrap_or(own);
    }
    // Where the object is not known, it is one of the text itself, or of those that all others build on. A name that no text defines is a word of the text's own.
    let most = [own, "dom", "html", "fetch", "cssom-1"];
    most.into_iter().find(|text| defined.contains(text)).unwrap_or(own)
}

/// Follow the steps of all texts, and say where they stop.
pub fn found(world: &World) -> Vec<Found> {
    report(&followed(world, Past::Everything))
}

/// The algorithms that no run gets through, for a step that stops it or one in what they call. A slot of a text that nobody has written holds none up.
pub fn never_through(world: &World) -> BTreeSet<Name> {
    let engine = followed(world, Past::WhatWaits);
    let (mut all, mut through) = (BTreeSet::new(), BTreeSet::new());
    for id in engine.ids_reached() {
        if let Body::Algorithm(name) = engine.contexts[id as usize].body {
            all.insert(name);
            if !engine.returned(id).is_none() {
                through.insert(name);
            }
        }
    }
    &all - &through
}

/// What an algorithm gets and gives, in each of its contexts: a line for each.
pub fn values(world: &World, algorithm: &str) -> Vec<String> {
    let engine = followed(world, Past::Everything);
    let mut out = Vec::new();
    for (id, by) in engine.reached() {
        if engine.owner(id) != algorithm {
            continue;
        }
        let of =
            if matches!(engine.contexts[id as usize].body, Body::Closure(_)) { "a closure in " } else { "" };
        let args: Vec<String> =
            engine.contexts[id as usize].args.iter().map(|arg| engine.show(arg, 0)).collect();
        let returned = engine.returned(id);
        let by: BTreeSet<Name> = by.iter().map(|caller| engine.owner(*caller)).collect();
        let by: Vec<Name> = by.into_iter().take(4).collect();
        out.push(format!(
            "{of}{algorithm}({}) gives {}  (from {})",
            args.join(", "),
            engine.show(&returned, 0),
            by.join(", ")
        ));
    }
    out
}

fn followed(world: &World, past: Past) -> Engine<'_> {
    followed_by(world, past, LIMITS, Beside::all())
}

/// The same with other limits, and beside each other in another way.
fn followed_by(world: &World, past: Past, limits: Limits, how: Beside) -> Engine<'_> {
    let mut engine = Engine::new(world, limits);
    for (name, algorithm) in &world.algorithms {
        if !algorithm.given.iter().any(Option::is_some) {
            continue;
        }
        let modes = algorithm.params.iter().map(|(_, mode)| *mode);
        let args: Vec<Value> = modes
            .zip(&algorithm.given)
            .map(|(mode, ty)| match ty {
                Some(ty) => engine.outside(|view| view.of_type(ty)),
                None => anything(mode),
            })
            .collect();
        // No object is of a mixin alone: the steps of its members run for one of each interface that includes it, and each of these has to have the slots.
        let includes = |one: &Ref| match one {
            Ref::Object(mixin) => world.hosts.get(mixin).cloned().unwrap_or_default(),
            _ => vec![],
        };
        let hosts: Vec<Name> =
            args.first().into_iter().flat_map(|own| &own.refs).flat_map(includes).collect();
        let mut all = vec![args];
        if !hosts.is_empty() {
            let own = all.remove(0);
            let of = |host: &Name| [&[Value::one(Ref::Object(host))], &own[1..]].concat();
            all.extend(hosts.iter().map(of));
        }
        for args in all {
            runs_first(&mut engine, name, args);
        }
    }
    // What no step calls is called by somebody else, with whatever it is; first what nothing of the rest calls either.
    let asks: BTreeMap<Name, BTreeSet<Name>> =
        world.algorithms.iter().map(|(name, algorithm)| (*name, tree::asks(&algorithm.steps))).collect();
    let given = world.algorithms.iter().filter(|(_, algorithm)| algorithm.given.iter().any(Option::is_some));
    let mut seen: BTreeSet<Name> = given.map(|(name, _)| *name).collect();
    let mut open: Vec<Name> = seen.iter().copied().collect();
    loop {
        while let Some(name) = open.pop() {
            open.extend(asks.get(name).into_iter().flatten().filter(|other| seen.insert(other)));
        }
        let left: BTreeSet<Name> =
            world.algorithms.keys().copied().filter(|name| !seen.contains(name)).collect();
        open = first_of(&left, &asks);
        if open.is_empty() {
            break;
        }
        for name in &open {
            seen.insert(name);
            call_with_anything(&mut engine, name);
        }
    }
    settle(&mut engine, past, how);
    // And what only stands behind a condition that is never so.
    loop {
        let known: BTreeSet<Name> = engine
            .ids_reached()
            .iter()
            .filter_map(|id| match &engine.contexts[*id as usize].body {
                Body::Algorithm(name) => Some(*name),
                Body::Closure(_) => None,
            })
            .collect();
        let left: BTreeSet<Name> =
            world.algorithms.keys().copied().filter(|name| !known.contains(name)).collect();
        let next = first_of(&left, &asks);
        if next.is_empty() {
            break;
        }
        next.iter().for_each(|name| call_with_anything(&mut engine, name));
        settle(&mut engine, past, how);
    }
    // And a closure that no step runs is run by somebody else as well.
    loop {
        let reached: HashSet<u32> = engine.ids_reached().into_iter().collect();
        let left: Vec<u32> = (0..engine.places.len() as u32)
            .filter(|place| {
                let own = &engine.places[*place as usize];
                own.closure.is_some() && !engine.applied.contains(place) && reached.contains(&own.maker)
            })
            .collect();
        if left.is_empty() {
            break;
        }
        for place in left {
            let Some((closure, ..)) = engine.places[place as usize].closure.clone() else { continue };
            let args = closure.params.iter().map(|(_, mode)| anything(*mode)).collect();
            let context = engine.outside(|view| view.of_closure(place, args));
            let maker = engine.places[place as usize].maker;
            engine.let_go.entry(maker).or_default().insert(context);
        }
        settle(&mut engine, past, how);
    }
    engine
}

/// Those of some algorithms that none of the others asks for; the first one, when they all ask for each other.
fn first_of(left: &BTreeSet<Name>, asks: &BTreeMap<Name, BTreeSet<Name>>) -> Vec<Name> {
    let asked = |name: &Name| asks[name].iter().copied().filter(|other| other != name).collect::<Vec<_>>();
    let of_the_rest: BTreeSet<Name> = left.iter().flat_map(asked).collect();
    let first: Vec<Name> = left.iter().copied().filter(|name| !of_the_rest.contains(name)).collect();
    if first.is_empty() { left.first().copied().into_iter().collect() } else { first }
}

fn call_with_anything(engine: &mut Engine, name: Name) {
    let args = engine.world.algorithms[name].params.iter().map(|(_, mode)| anything(*mode)).collect();
    runs_first(engine, name, args);
}

/// Somebody else than a step runs an algorithm.
fn runs_first(engine: &mut Engine, name: Name, args: Vec<Value>) {
    let first = engine.outside(|view| view.of_algorithm(name, args));
    engine.contexts[first as usize].is_first = true;
}

/// How contexts are followed beside each other.
#[derive(Clone, Copy, Debug)]
pub struct Beside {
    /// By so many threads. With more than 24 the time goes to waiting for each other.
    pub threads: usize,
    /// So many contexts: with more, more of them read what one in front of them changes (4 of 100 with 256, and 7 with 1,024).
    pub most: usize,
    /// Fewer than these are followed one after the other, for they are not worth a thread each.
    pub few: usize,
}

impl Beside {
    fn all() -> Beside {
        Beside { threads: processors::share().min(24), most: 512, few: 32 }
    }
}

/// So many threads look for those that have to be followed again, and follow them: on average they are three, and the first one is taken next.
const AGAIN: usize = 6;

/// Follow what waits until nothing comes to anything any more.
fn settle(engine: &mut Engine, past: Past, how: Beside) {
    let mut own = Own::default();
    loop {
        loop {
            if how.threads > 1 && engine.first(how.few).len() == how.few {
                many(engine, how);
            }
            let Some(context) = engine.leaves() else { break };
            let done = walk::follow(engine, context, &mut own);
            engine.take(context, done);
        }
        if !engine.open(past) {
            break;
        }
    }
}

/// Says that a thread is through with what it was woken for, also when it panics: whoever waits for it would wait for ever.
struct Busy<'a>(&'a AtomicUsize);

impl Drop for Busy<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Release);
    }
}

/// Follow what waits beside each other, until there are few. The first ones are followed as if all others stood still, and what came of it is taken one after the other, in the order in which they waited. Where one has
/// read something that one in front of it has changed, it is followed again, beside all others behind it that have; then it goes on from there. So each is taken as it is at its own place, and the end is the same as if one had been
/// followed after the other (`view`).
fn many(engine: &mut Engine, Beside { threads, most, few }: Beside) {
    const FINE: &str = "no thread panicked";
    let (next, busy) = (AtomicUsize::new(0), AtomicUsize::new(0));
    // The engine, and the contexts that are followed.
    let shared = RwLock::new((engine, Vec::<u32>::new()));
    let done: Vec<Mutex<Option<Done>>> = (0..most).map(|_| Mutex::new(None)).collect();
    let work = |own: &mut Own| {
        let shared = shared.read().expect(FINE);
        let (engine, batch) = &*shared;
        while let at = next.fetch_add(1, Ordering::Relaxed)
            && let Some(context) = batch.get(at)
        {
            let mut done = done[at].lock().expect(FINE);
            if !done.as_ref().is_some_and(|one| engine.is_as_it_was(one)) {
                *done = Some(walk::follow(engine, *context, own));
            }
        }
    };
    std::thread::scope(|scope| {
        let spawn = |_| {
            let (wakes, woken) = mpsc::channel::<()>();
            scope.spawn(|| {
                let mut own = Own::default();
                for () in woken {
                    let _busy = Busy(&busy);
                    work(&mut own);
                }
            });
            wakes
        };
        let crew: Vec<mpsc::Sender<()>> = (1..threads).map(spawn).collect();
        let mut own = Own::default();
        loop {
            let len = {
                let mut shared = shared.write().expect(FINE);
                shared.1 = shared.0.first(most);
                shared.0.begin();
                shared.1.len()
            };
            if len < few {
                break;
            }
            let mut from = 0;
            while from < len {
                next.store(from, Ordering::Relaxed);
                let most = if from == 0 { threads } else { AGAIN };
                for one in crew.iter().take((len - from).min(most) - 1) {
                    busy.fetch_add(1, Ordering::Relaxed);
                    if one.send(()).is_err() {
                        busy.fetch_sub(1, Ordering::Relaxed);
                    }
                }
                work(&mut own);
                // It takes less than sleeping does, if nobody else needs the processor.
                let mut spins = 0;
                while busy.load(Ordering::Acquire) > 0 {
                    spins += 1;
                    if spins < 1000 { std::hint::spin_loop() } else { std::thread::yield_now() }
                }
                let mut shared = shared.write().expect(FINE);
                let (engine, batch) = &mut *shared;
                #[cfg(test)]
                {
                    engine.again += usize::from(from > 0);
                }
                while from < len
                    && let Some(one) = done[from].lock().expect(FINE).take_if(|one| engine.is_as_it_was(one))
                {
                    engine.leaves();
                    engine.take(batch[from], one);
                    from += 1;
                }
            }
        }
    });
}

/// What tells a step that surely stops from one that only looks so: “if _A_ is a doctype, then return whether _A_'s and _B_'s names are equal” with a _B_ that is known to be no doctype stops only
/// when _A_ is one all the same, and the steps in front of it see to that.
struct Sure {
    contexts: HashMap<u32, Doubt>,
    /// The expressions where every context stops that comes there.
    always: HashSet<usize>,
}

impl Sure {
    fn of(engine: &Engine, reached: &BTreeMap<u32, BTreeSet<u32>>) -> Sure {
        let mut stops: HashMap<usize, usize> = HashMap::new();
        for id in reached.keys() {
            let own = &engine.contexts[*id as usize].said;
            let all: BTreeSet<usize> = own
                .findings
                .iter()
                .chain(own.lacking.iter().map(|(.., one)| one))
                .map(|one| one.here)
                .collect();
            all.into_iter().for_each(|here| *stops.entry(here).or_default() += 1);
        }
        let mut comes: HashMap<usize, usize> = HashMap::new();
        for id in reached.keys() {
            for here in
                engine.contexts[*id as usize].said.visited.iter().filter(|here| stops.contains_key(here))
            {
                *comes.entry(*here).or_default() += 1;
            }
        }
        let always =
            stops.iter().filter(|(here, count)| comes.get(here) == Some(count)).map(|(here, _)| *here);
        Sure { contexts: engine.doubts(), always: always.collect() }
    }

    fn doubt(&self, context: u32, one: &Finding) -> Doubt {
        match self.always.contains(&one.here) {
            true => Doubt::None,
            false => one.doubt.max(self.contexts.get(&context).copied().unwrap_or(Doubt::Unknown)),
        }
    }
}

/// The algorithm, the step, the rule, what it is about, and in full.
type One = (Name, Name, &'static str, String, String);

fn report(engine: &Engine) -> Vec<Found> {
    let mut out: BTreeMap<One, BTreeSet<Name>> = BTreeMap::new();
    let mut doubts: BTreeMap<One, Doubt> = BTreeMap::new();
    let mut always: BTreeSet<One> = BTreeSet::new();
    let mut wrong: BTreeMap<(Name, Name, &'static str), BTreeSet<u32>> = BTreeMap::new();
    let reached = engine.reached();
    let sure = Sure::of(engine, &reached);
    let mut compared: BTreeMap<(Name, Name, Value), (bool, Value)> = BTreeMap::new();
    let mut asserted: BTreeMap<(Name, Name), bool> = BTreeMap::new();
    for (id, by) in &reached {
        let own = engine.owner(*id);
        let by: Vec<Name> = by.iter().map(|caller| engine.owner(*caller)).collect();
        for one in &engine.contexts[*id as usize].said.findings {
            let key = (own, one.at, one.rule, one.about.clone(), one.what.clone());
            // One of the contexts is enough.
            let doubt = sure.doubt(*id, one);
            let least = doubts.entry(key.clone()).or_insert(doubt);
            *least = doubt.min(*least);
            if sure.always.contains(&one.here) {
                always.insert(key.clone());
            }
            out.entry(key).or_default().extend(by.iter().copied());
            wrong.entry((own, one.at, one.rule)).or_default().insert(*id);
        }
        for ((at, constant), (can_be, value)) in &engine.contexts[*id as usize].said.compared {
            let all = compared.entry((own, at, constant.clone())).or_default();
            all.0 |= can_be;
            all.1.join(value);
        }
        for (at, holds) in &engine.contexts[*id as usize].said.asserted {
            *asserted.entry((own, at)).or_default() |= holds;
        }
    }
    for ((algorithm, at), _) in asserted.iter().filter(|(_, holds)| !**holds) {
        let one: One =
            (algorithm, at, "an assertion that never holds", "an assertion".to_string(), String::new());
        always.insert(one.clone());
        out.entry(one).or_default();
    }
    for ((algorithm, at, constant), (can_be, value)) in &compared {
        let has = value.kinds();
        let is_of_its_kind = has & constant.kinds() != 0;
        let is_an_enum = constant.kinds() == value::ENUM;
        // A String of an enumeration that a text asks for and no caller gives is no mistake.
        if *can_be
            || value.is_any()
            || is_of_its_kind && !is_an_enum
            || has & (value::UNDEFINED | value::NULL) != 0
        {
            continue;
        }
        let what = format!("{} and {}", value::in_words(value), value::in_words(constant));
        out.entry((algorithm, at, NEVER, value::in_words(constant), what)).or_default();
    }
    // What gives nothing goes on for ever, when it isn't something that it calls that does.
    let silent: BTreeSet<u32> = reached.keys().copied().filter(|id| engine.returned(*id).is_none()).collect();
    let below = |from: u32| {
        let (mut seen, mut open) = (BTreeSet::new(), vec![from]);
        while let Some(next) = open.pop() {
            let called = engine.contexts[next as usize].said.called.keys().filter(|one| silent.contains(one));
            open.extend(called.filter(|one| seen.insert(**one)));
        }
        seen
    };
    for id in &silent {
        let below = below(*id);
        if !below.contains(id) {
            continue;
        }
        let names: BTreeSet<Name> = below.iter().map(|one| engine.owner(*one)).collect();
        let what = names.into_iter().collect::<Vec<_>>().join(", ");
        let what = format!("it asks for itself again: {what}");
        let owner = engine.owner(*id);
        let one: One = (owner, "", "no end", "no end".to_string(), what);
        if reached.keys().all(|id| silent.contains(id) || engine.owner(*id) != owner) {
            always.insert(one.clone());
        }
        out.entry(one).or_default();
    }
    let world = engine.world;
    let text = |name: Name| world.algorithms.get(name).map_or("", |algorithm| algorithm.text);
    let mut of_each: BTreeMap<Name, BTreeSet<u32>> = BTreeMap::new();
    for id in reached.keys() {
        of_each.entry(engine.owner(*id)).or_default().insert(*id);
    }
    let blamed = |algorithm: Name, contexts: Option<&BTreeSet<u32>>| {
        let mut out = BTreeSet::new();
        if let Some(contexts) = contexts {
            to_blame(engine, &reached, &of_each, algorithm, contexts, &mut BTreeSet::new(), &mut out);
        }
        out.remove(algorithm);
        out
    };
    let mut found = Vec::new();
    for (one, by) in out {
        let doubt = doubts.get(&one).copied().unwrap_or_default();
        let is_always = always.contains(&one);
        let (algorithm, at, rule, about, what) = one;
        let to_blame = blamed(algorithm, wrong.get(&(algorithm, at, rule)));
        found.push(Found {
            text: text(algorithm),
            algorithm,
            at,
            rule,
            about,
            what,
            by,
            doubt,
            is_always,
            to_blame,
            of: None,
        });
    }
    for ((of, field, algorithm, at), own) in lacking(engine, &reached, &sure) {
        let whose: Vec<&str> = own.whose.iter().map(String::as_str).filter(|name| !name.is_empty()).collect();
        let whose = if whose.is_empty() { String::new() } else { format!(" of {}", whose.join(", ")) };
        let by = own.contexts.iter().filter_map(|id| reached.get(id)).flatten();
        found.push(Found {
            text: text(algorithm),
            algorithm,
            at,
            rule: NOTHING,
            about: format!("[[{field}]]"),
            what: format!("[[{field}]]{whose}"),
            by: by.map(|caller| engine.owner(*caller)).collect(),
            doubt: own.doubt,
            is_always: own.is_always,
            to_blame: blamed(algorithm, Some(&own.contexts)),
            of: Some(of),
        });
    }
    found.sort();
    found
}

/// A slot or a field that a step asks for and that nothing gives: whose, in which contexts of the algorithm, and with the least doubt.
struct Lack {
    whose: BTreeSet<String>,
    contexts: BTreeSet<u32>,
    doubt: Doubt,
    is_always: bool,
}

/// By the text that has to give it, its name, the algorithm and the step.
type Lacking = BTreeMap<(Name, Name, Name, Name), Lack>;

fn lacking(engine: &Engine, reached: &BTreeMap<u32, BTreeSet<u32>>, sure: &Sure) -> Lacking {
    let mut out = Lacking::new();
    for id in reached.keys() {
        let reader = engine.owner(*id);
        for (whose, field, one) in &engine.contexts[*id as usize].said.lacking {
            // A name that no interface has is one that no run finds.
            let doubt = if engine.is_of_an_interface(field) { sure.doubt(*id, one) } else { Doubt::None };
            let is_always = sure.always.contains(&one.here);
            let new = || Lack { whose: BTreeSet::new(), contexts: BTreeSet::new(), doubt, is_always };
            let text = text_of(engine.world, whose, field, reader);
            let own = out.entry((text, *field, reader, one.at)).or_insert_with(new);
            own.whose.insert(whose.clone());
            own.contexts.insert(*id);
            own.doubt = own.doubt.min(doubt);
            own.is_always |= is_always;
        }
    }
    out
}

/// Whose mistake it is that some contexts of an algorithm stop: its own when all do, or when somebody else than a step runs one of them. Otherwise that of those that give it something else
/// than the others do.
fn to_blame(
    engine: &Engine,
    reached: &BTreeMap<u32, BTreeSet<u32>>,
    of_each: &BTreeMap<Name, BTreeSet<u32>>,
    algorithm: Name,
    wrong: &BTreeSet<u32>,
    seen: &mut BTreeSet<Name>,
    out: &mut BTreeSet<Name>,
) {
    if !seen.insert(algorithm) {
        return;
    }
    let is_first = |id: &u32| engine.contexts[*id as usize].is_first;
    if of_each.get(algorithm).is_none_or(|all| all.is_subset(wrong)) || wrong.iter().any(is_first) {
        out.insert(algorithm);
        return;
    }
    let mut callers: BTreeMap<Name, BTreeSet<u32>> = BTreeMap::new();
    for caller in wrong.iter().filter_map(|id| reached.get(id)).flatten() {
        callers.entry(engine.owner(*caller)).or_default().insert(*caller);
    }
    for (caller, own) in &callers {
        to_blame(engine, reached, of_each, caller, own, seen, out);
    }
}

/// The type of either of two.
pub fn either(one: Option<Ty>, other: Ty) -> Ty {
    match one {
        None => other,
        Some(one) if one == other => one,
        Some(Ty::Either(mut all)) => {
            if !all.contains(&other) {
                all.push(other);
            }
            Ty::Either(all)
        }
        Some(one) => Ty::Either(vec![one, other]),
    }
}

/// All that is known when nothing comes to anything any more, as a text, and how often some were followed again: for whoever compares two ways of following.
#[cfg(test)]
pub fn known_of(world: &World, limits: Limits, how: Beside) -> (String, usize) {
    let engine = followed_by(world, Past::Everything, limits, how);
    (format!("{:#?}\n{}", report(&engine), engine.shown()), engine.again)
}
