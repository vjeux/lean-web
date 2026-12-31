//! Modules that nobody wrote, valid by construction: every instruction is written where the typing rules allow it (spec 016 FR8).
//!
//! What a function gives is turned into integers before JavaScript sees it, and a NaN of which the specification leaves the bits open is replaced by the
//! canonical one, so that two machines have to agree on everything. Each loop and each call takes from a counter, and a module ends in a trap when that is
//! empty.

mod atomics;
mod code;
mod constants;
mod legacy;
mod linking;
mod statements;
mod writing;

use crate::binary::{Def, Field, Heap, Op, Random, Shape, Storage, Ty, operators, u};
use linking::{Imports, Made};
use writing::Parts;

/// What modules may have beyond release 3.0.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Features {
    pub threads: bool,
    pub legacy: bool,
    pub wide: bool,
    pub compact: bool,
}

impl Features {
    /// As the runner reads them.
    pub fn words(self) -> String {
        let words = [
            (self.threads, "threads"),
            (self.legacy, "legacy-exceptions"),
            (self.wide, "wide-arithmetic"),
            (self.compact, "compact-imports"),
        ];
        words.iter().filter(|(is_on, _)| *is_on).map(|(_, word)| *word).collect::<Vec<_>>().join(" ")
    }
}

/// A call of an export, with integers of 32 or 64 bits.
#[derive(Clone, Debug, PartialEq)]
pub struct Call {
    pub name: String,
    pub args: Vec<(Ty, u64)>,
}

impl Call {
    /// The arguments with their types, as both sides read them.
    pub fn arguments(&self) -> Vec<String> {
        self.args.iter().map(|(t, n)| format!("{}:{n}", if *t == Ty::I64 { "i64" } else { "i32" })).collect()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Generated {
    /// Each of them has what the one before it exports for its imports.
    pub modules: Vec<Vec<u8>>,
    /// Calls of what the last one exports.
    pub calls: Vec<Call>,
}

/// A memory or a table: whether its addresses have 64 bits, whether threads can share it, and its size.
#[derive(Clone, Copy)]
struct Room {
    is_64: bool,
    is_shared: bool,
    min: u64,
    max: Option<u64>,
}

impl Room {
    fn address(self) -> Ty {
        if self.is_64 { Ty::I64 } else { Ty::I32 }
    }

    fn write(self, out: &mut Vec<u8>) {
        out.push(u8::from(self.max.is_some()) | u8::from(self.is_shared) << 1 | u8::from(self.is_64) << 2);
        u(self.min, out);
        if let Some(max) = self.max {
            u(max, out);
        }
    }
}

/// What a module has while it is written.
pub struct Gen<'r> {
    random: &'r mut Random,
    features: Features,
    operators: Vec<Op>,
    defs: Vec<Def>,
    /// How many types each group has.
    groups: Vec<usize>,
    /// The type of each function; those from `inner` on are exported and call the ones before.
    funcs: Vec<u32>,
    /// The type of each global, and whether it can change. The first one is the counter.
    globals: Vec<(Ty, bool)>,
    memories: Vec<Room>,
    tables: Vec<(Room, Ty)>,
    tags: Vec<u32>,
    datas: Vec<Vec<u8>>,
    elems: Vec<(Ty, usize)>,
    /// How many functions are not for JavaScript.
    inner: usize,
    /// What comes from the module before, which is the first of each kind.
    imports: Imports,
    /// Which locals had a value where each open block begins.
    set_before: Vec<Vec<bool>>,
    /// How many more instructions there may be.
    budget: usize,
}

/// How often a call may go into a loop or a function.
const FUEL: i32 = 150;

const NUMBERS: &[Ty] = &[Ty::I32, Ty::I64, Ty::F32, Ty::F64, Ty::V128];

/// The type of the entries in a segment of functions.
const FUNC: Ty = Ty::Ref { null: true, heap: Heap::Func };

impl Gen<'_> {
    /// A type of a value, more often a number than a reference.
    fn value_type(&mut self) -> Ty {
        if self.random.percent(30) { self.reference_type() } else { *self.random.pick(NUMBERS) }
    }

    fn reference_type(&mut self) -> Ty {
        let defined = self.defs.len();
        let heap = match self.random.below(12) {
            0 => Heap::I31,
            1 => Heap::Any,
            2 => Heap::Eq,
            3 => Heap::Struct,
            4 => Heap::Array,
            5 => Heap::Func,
            6 => Heap::Extern,
            // A module with a legacy instruction has no reference to an exception.
            7 if !self.features.legacy => Heap::Exn,
            8 => match *self.random.pick(&[Heap::None, Heap::NoFunc, Heap::NoExtern, Heap::NoExn]) {
                Heap::NoExn if self.features.legacy => Heap::None,
                heap => heap,
            },
            _ if defined > 0 => Heap::Type(self.random.below(defined) as u32),
            _ => Heap::Any,
        };
        let is_bottom = matches!(heap, Heap::None | Heap::NoFunc | Heap::NoExtern | Heap::NoExn | Heap::Exn);
        Ty::Ref { null: is_bottom || !self.random.percent(25), heap }
    }

    /// The type of a field: one that has a default value, but for a few.
    fn field(&mut self, last: usize) -> Field {
        let storage = match self.random.below(9) {
            0 => Storage::Val(Ty::I32),
            1 => Storage::I8,
            2 => Storage::I16,
            3 | 4 => {
                // A type of the same group can come later than this one.
                let heap = if last > 0 { Heap::Type(self.random.below(last) as u32) } else { Heap::Eq };
                Storage::Val(Ty::Ref { null: true, heap })
            }
            5 => Storage::Val(Ty::Ref { null: self.random.percent(80), heap: Heap::I31 }),
            _ => Storage::Val(*self.random.pick(NUMBERS)),
        };
        Field { mutable: !self.random.percent(25), storage }
    }

    /// Groups of structures and arrays, some of which are below others.
    fn types(&mut self) {
        for _ in 0..self.random.below(5) {
            let first = self.defs.len();
            let count = 1 + self.random.below(3);
            let last = first + count;
            for i in first..last {
                let is_above = |def: &Def| !def.is_final && !matches!(def.shape, Shape::Func(..));
                let above: Vec<usize> = (0..i).filter(|x| is_above(&self.defs[*x])).collect();
                let supertype =
                    (!above.is_empty() && self.random.percent(50)).then(|| *self.random.pick(&above));
                let shape = match supertype.map(|x| self.defs[x].shape.clone()) {
                    // A structure can have more fields than the one above it.
                    Some(Shape::Struct(mut fields)) => {
                        fields.extend((0..self.random.below(3)).map(|_| self.field(last)));
                        Shape::Struct(fields)
                    }
                    Some(shape) => shape,
                    None if self.random.percent(40) => Shape::Array(self.field(last)),
                    None => Shape::Struct((0..self.random.below(5)).map(|_| self.field(last)).collect()),
                };
                let is_final = self.random.percent(40);
                self.defs.push(Def { supertype: supertype.map(|x| x as u32), is_final, shape });
            }
            self.groups.push(count);
        }
    }

    /// The index of a function type, which is added if it is not there.
    fn function_type(&mut self, params: Vec<Ty>, results: Vec<Ty>) -> u32 {
        let def = Def { supertype: None, is_final: true, shape: Shape::Func(params, results) };
        let mut first = 0;
        for count in &self.groups {
            if *count == 1 && self.defs[first] == def {
                return first as u32;
            }
            first += count;
        }
        self.defs.push(def);
        self.groups.push(1);
        (self.defs.len() - 1) as u32
    }

    fn signature(&self, x: u32) -> (Vec<Ty>, Vec<Ty>) {
        match &self.defs[x as usize].shape {
            Shape::Func(params, results) => (params.clone(), results.clone()),
            _ => (vec![], vec![]),
        }
    }

    /// Whether everything of the first type is of the second one, too.
    fn is_below(&self, a: Ty, b: Ty) -> bool {
        match (a, b) {
            (Ty::Ref { null: n, heap: a }, Ty::Ref { null: m, heap: b }) => {
                (m || !n) && self.is_heap_below(a, b)
            }
            _ => a == b,
        }
    }

    fn is_heap_below(&self, a: Heap, b: Heap) -> bool {
        let shape = |x: u32| &self.defs[x as usize].shape;
        let is_any = |heap: Heap| match heap {
            Heap::Any | Heap::Eq | Heap::I31 | Heap::Struct | Heap::Array | Heap::None => true,
            Heap::Type(x) => !matches!(shape(x), Shape::Func(..)),
            _ => false,
        };
        match (a, b) {
            _ if a == b => true,
            (Heap::None, _) => is_any(b),
            (Heap::NoFunc, Heap::Func) => true,
            (Heap::NoFunc, Heap::Type(_)) => !is_any(b),
            (Heap::NoExtern, Heap::Extern) | (Heap::NoExn, Heap::Exn) => true,
            (Heap::Type(x), Heap::Type(_)) => {
                self.defs[x as usize].supertype.is_some_and(|y| self.is_heap_below(Heap::Type(y), b))
            }
            (Heap::Type(x), Heap::Struct) => matches!(shape(x), Shape::Struct(_)),
            (Heap::Type(x), Heap::Array) => matches!(shape(x), Shape::Array(_)),
            (Heap::Type(x), Heap::Func) => matches!(shape(x), Shape::Func(..)),
            (Heap::Type(_) | Heap::I31 | Heap::Struct | Heap::Array, Heap::Eq) => is_any(a),
            (Heap::Type(_) | Heap::Eq | Heap::I31 | Heap::Struct | Heap::Array, Heap::Any) => is_any(a),
            _ => false,
        }
    }

    fn some_types(&mut self, most: usize) -> Vec<Ty> {
        (0..self.random.below(most + 1)).map(|_| self.value_type()).collect()
    }

    /// Some functions that can be called, and entries that are null.
    fn entries(&mut self, most: usize) -> Vec<Option<usize>> {
        let inner = self.inner;
        let count = self.random.below(most);
        (0..count).map(|_| (!self.random.percent(20)).then(|| self.random.below(inner))).collect()
    }
}

/// A module, or two of which the second imports what the first one has, and calls of what the last one exports.
pub fn modules(random: &mut Random, engine: Features) -> Generated {
    let features = match random.below(10) {
        5 | 6 if engine.threads => Features { threads: true, ..Features::default() },
        7 | 8 if engine.legacy => Features { legacy: true, ..Features::default() },
        9 if engine.wide => Features { wide: true, ..Features::default() },
        _ => Features::default(),
    };
    let is_alone = random.below(10) < 7;
    let (first, calls, made) = module(random, features, None);
    if is_alone {
        return Generated { modules: vec![first], calls };
    }
    let compact = engine.compact && random.below(2) == 1;
    let (second, calls, _) = module(random, Features { compact, ..features }, Some(&made));
    Generated { modules: vec![first, second], calls }
}

fn module(random: &mut Random, features: Features, before: Option<&Made>) -> (Vec<u8>, Vec<Call>, Made) {
    let budget = 40 + random.below(400);
    let own = 1 + random.below(5);
    let mut g = Gen {
        random,
        features,
        operators: operators(),
        defs: vec![],
        groups: vec![],
        funcs: vec![],
        globals: vec![],
        memories: vec![],
        tables: vec![],
        tags: vec![],
        datas: vec![],
        elems: vec![],
        inner: 0,
        imports: Imports::default(),
        set_before: vec![],
        budget,
    };
    if let Some(before) = before {
        g.import(before);
    }
    g.types();
    for _ in 0..g.random.below(3) {
        let min = 1 + g.random.below(2) as u64;
        let is_shared = g.features.threads && g.random.percent(60);
        let (is_64, max) = (g.random.percent(25), Some(min + g.random.below(3) as u64));
        g.memories.push(Room { is_64, is_shared, min, max });
    }
    for _ in 0..own {
        let (params, results) = (g.some_types(3), g.some_types(2));
        let x = g.function_type(params, results);
        g.funcs.push(x);
    }
    g.inner = g.funcs.len();
    for _ in 0..g.random.below(3) {
        let params = g.some_types(2);
        let x = g.function_type(params, vec![]);
        g.tags.push(x);
    }
    let mut parts = Parts::default();
    g.beginnings(&mut parts);
    for _ in 0..g.random.below(3) {
        let bytes = (0..g.random.below(24)).map(|_| g.random.next() as u8).collect();
        g.datas.push(bytes);
    }
    for _ in 0..g.random.below(3) {
        let entries = g.entries(8);
        g.elems.push((FUNC, entries.len()));
        parts.elems.push(entries);
    }
    g.active(&mut parts);
    for f in g.imports.funcs..g.inner {
        let body = g.function(g.funcs[f]);
        parts.bodies.push(body);
    }
    let calls = g.for_javascript(&mut parts);
    let bytes = g.write(&parts);
    (bytes, calls, g.made(&parts))
}

impl Gen<'_> {
    /// The functions that JavaScript calls, with the calls, and one that runs before all of them now and then.
    fn for_javascript(&mut self, parts: &mut Parts) -> Vec<Call> {
        let mut calls = vec![];
        for f in 0..self.inner {
            let (x, body, params) = self.exported(f);
            let name = format!("c{f}");
            parts.names.push((name.clone(), self.funcs.len()));
            self.funcs.push(x);
            parts.bodies.push(body);
            for _ in 0..1 + self.random.below(3) {
                let args = params.iter().map(|t| match t {
                    Ty::I32 => (*t, self.random.bits() & 0xFFFF_FFFF),
                    _ => (*t, self.random.bits()),
                });
                calls.push(Call { name: name.clone(), args: args.collect() });
            }
        }
        if self.random.below(10) == 9 {
            let x = self.function_type(vec![], vec![]);
            let body = self.function(x);
            parts.start = Some(self.funcs.len());
            self.funcs.push(x);
            parts.bodies.push(body);
        }
        let (x, body) = self.state();
        parts.names.push(("state".into(), self.funcs.len()));
        calls.push(Call { name: "state".into(), args: vec![] });
        self.funcs.push(x);
        parts.bodies.push(body);
        calls
    }
}
