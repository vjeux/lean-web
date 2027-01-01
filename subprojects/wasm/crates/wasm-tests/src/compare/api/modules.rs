//! Modules for the programs of `programs.rs`: small ones, with imports and exports of every kind, and values of every type on their way between JavaScript and WebAssembly.

use crate::binary::{Def, Field, Heap, Random, Shape, Storage, Ty, s, section, u, whole};

/// The size of a memory or a table, and how its places are counted.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Size {
    pub is_64: bool,
    pub is_shared: bool,
    pub min: u64,
    pub max: Option<u64>,
}

impl Size {
    fn write(self, out: &mut Vec<u8>) {
        out.push(u8::from(self.max.is_some()) | u8::from(self.is_shared) << 1 | u8::from(self.is_64) << 2);
        u(self.min, out);
        if let Some(max) = self.max {
            u(max, out);
        }
    }

    /// The instruction for a small place in it.
    fn place(self, at: i64, out: &mut Vec<u8>) {
        out.push(if self.is_64 { 0x42 } else { 0x41 });
        s(at, out);
    }
}

/// What is imported or exported.
#[derive(Clone, Debug, PartialEq)]
pub enum Extern {
    Func(Vec<Ty>, Vec<Ty>),
    Global(Ty, bool),
    Memory(Size),
    Table(Size, Ty),
    Tag(Vec<Ty>),
}

/// A type as the text format has it.
fn shown(t: Ty) -> String {
    match t {
        Ty::I32 => "i32".into(),
        Ty::I64 => "i64".into(),
        Ty::F32 => "f32".into(),
        Ty::F64 => "f64".into(),
        Ty::V128 => "v128".into(),
        Ty::Ref { null, heap } => {
            let heap = match heap {
                Heap::Type(x) => x.to_string(),
                _ => format!("{heap:?}").to_lowercase(),
            };
            format!("(ref {}{heap})", if null { "null " } else { "" })
        }
    }
}

impl std::fmt::Display for Extern {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let list = |all: &[Ty]| all.iter().map(|t| shown(*t)).collect::<Vec<_>>().join(" ");
        let size = |size: &Size| {
            let max = size.max.map(|max| format!(" {max}")).unwrap_or_default();
            format!("{}{}{max}", if size.is_64 { "i64 " } else { "" }, size.min)
        };
        match self {
            Extern::Func(params, results) => write!(f, "func [{}] [{}]", list(params), list(results)),
            Extern::Global(t, is_mutable) => {
                write!(f, "global {}{}", if *is_mutable { "mut " } else { "" }, shown(*t))
            }
            Extern::Memory(own) => write!(f, "memory {}", size(own)),
            Extern::Table(own, t) => write!(f, "table {} {}", size(own), shown(*t)),
            Extern::Tag(params) => write!(f, "tag [{}]", list(params)),
        }
    }
}

impl Made {
    /// What it imports and exports, for whoever reads a program.
    pub fn says(&self) -> String {
        let imports: Vec<String> = self
            .imports
            .iter()
            .map(|(module, name, of)| format!("{}.{}: {of}", module.escape_default(), name.escape_default()))
            .collect();
        let exports: Vec<String> = self.exports.iter().map(|(name, of)| format!("{name}: {of}")).collect();
        let twice = if self.has_a_builtin_twice() { "; a builtin twice" } else { "" };
        format!("imports {}; exports {}{twice}", imports.join(", "), exports.join(", "))
    }

    fn has_a_builtin_twice(&self) -> bool {
        let builtins: Vec<&String> =
            self.imports.iter().filter(|(module, ..)| module == BUILTINS).map(|(_, name, _)| name).collect();
        (1..builtins.len()).any(|i| builtins[..i].contains(&builtins[i]))
    }
}

/// A module with what its programs have to know of it.
#[derive(Clone, Debug)]
pub struct Made {
    pub bytes: Vec<u8>,
    pub imports: Vec<(String, String, Extern)>,
    pub exports: Vec<(String, Extern)>,
    /// The names of its custom sections.
    pub sections: Vec<String>,
    /// Whether it asks for functions on strings and for strings, which an option of the compiler gives.
    pub has_strings: bool,
}

/// The module of the functions on strings, by the name that every engine knows, and that of the strings, which the programs give in their options.
pub const BUILTINS: &str = "wasm:js-string";
pub const STRINGS: &str = "'";

const NULL_EXTERN: Ty = Ty::Ref { null: true, heap: Heap::Extern };
const EXTERN: Ty = Ty::Ref { null: false, heap: Heap::Extern };

/// Some of the functions on strings.
const ON_STRINGS: &[(&str, &[Ty], Ty)] = &[
    ("length", &[NULL_EXTERN], Ty::I32),
    ("test", &[NULL_EXTERN], Ty::I32),
    ("cast", &[NULL_EXTERN], EXTERN),
    ("charCodeAt", &[NULL_EXTERN, Ty::I32], Ty::I32),
    ("codePointAt", &[NULL_EXTERN, Ty::I32], Ty::I32),
    ("fromCharCode", &[Ty::I32], EXTERN),
    ("fromCodePoint", &[Ty::I32], EXTERN),
    ("concat", &[NULL_EXTERN, NULL_EXTERN], EXTERN),
    ("substring", &[NULL_EXTERN, Ty::I32, Ty::I32], EXTERN),
    ("equals", &[NULL_EXTERN, NULL_EXTERN], Ty::I32),
    ("compare", &[NULL_EXTERN, NULL_EXTERN], Ty::I32),
];

const END: u8 = 0x0B;
const DROP: u8 = 0x1A;
const CALL: u8 = 0x10;

struct Maker<'a> {
    random: &'a mut Random,
    /// The first is a structure and the second an array.
    defs: Vec<Def>,
    /// The type of each function, those that are imported first. So it is for all others.
    funcs: Vec<u32>,
    globals: Vec<(Ty, bool)>,
    memories: Vec<Size>,
    tables: Vec<(Size, Ty)>,
    tags: Vec<u32>,
    imports: Vec<(String, String, Extern)>,
}

fn part(write: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let mut out = vec![];
    write(&mut out);
    out
}

fn sized(bytes: &[u8]) -> Vec<u8> {
    part(|out| {
        u(bytes.len() as u64, out);
        out.extend(bytes);
    })
}

/// Whether a value of this type is there without asking JavaScript for one.
fn is_made_here(t: Ty) -> bool {
    !matches!(
        t,
        Ty::Ref { null: false, heap: Heap::None | Heap::NoFunc | Heap::NoExtern | Heap::NoExn | Heap::Exn }
    )
}

impl Maker<'_> {
    fn heap(&mut self) -> Heap {
        match self.random.below(24) {
            0..=6 => Heap::Extern,
            7..=9 => Heap::Any,
            10..=12 => Heap::Func,
            13 => Heap::Eq,
            14 => Heap::I31,
            15 => Heap::Struct,
            16 => Heap::Array,
            17 => Heap::Exn,
            18 => Heap::None,
            19 => Heap::NoExtern,
            20 => Heap::NoFunc,
            x => Heap::Type(u32::from(x == 21)),
        }
    }

    fn ty(&mut self) -> Ty {
        match self.random.below(20) {
            0..=3 => Ty::I32,
            4..=6 => Ty::I64,
            7 => Ty::F32,
            8 | 9 => Ty::F64,
            10 => Ty::V128,
            x => Ty::Ref { null: x < 17, heap: self.heap() },
        }
    }

    fn types(&mut self, most: usize) -> Vec<Ty> {
        (0..self.random.below(most + 1)).map(|_| self.ty()).collect()
    }

    /// The index of a type of functions.
    fn func(&mut self, params: Vec<Ty>, results: Vec<Ty>) -> u32 {
        let shape = Shape::Func(params, results);
        let at = self.defs.iter().position(|def| def.shape == shape).unwrap_or_else(|| {
            self.defs.push(Def { supertype: None, is_final: true, shape });
            self.defs.len() - 1
        });
        at as u32
    }

    fn signature(&self, x: u32) -> (Vec<Ty>, Vec<Ty>) {
        match &self.defs[x as usize].shape {
            Shape::Func(params, results) => (params.clone(), results.clone()),
            _ => (vec![], vec![]),
        }
    }

    fn size(&mut self, most: u64) -> Size {
        let min = self.random.below(3) as u64;
        let max = self.random.percent(50).then(|| min + self.random.below(most as usize) as u64);
        Size { is_64: self.random.percent(15), is_shared: false, min, max }
    }

    fn import(&mut self) {
        let module = (*self.random.pick(&["m", "n", ""])).to_string();
        let name = format!("{}{}", self.random.pick(&["a", "b", "é", ""]), self.random.below(3));
        let of = match self.random.below(10) {
            0..=3 => {
                let (params, results) = (self.types(3), self.types(2));
                let x = self.func(params.clone(), results.clone());
                self.funcs.push(x);
                Extern::Func(params, results)
            }
            4..=6 => {
                let (t, is_mutable) = (self.ty(), self.random.percent(40));
                self.globals.push((t, is_mutable));
                Extern::Global(t, is_mutable)
            }
            7 => {
                let size = self.size(3);
                self.memories.push(size);
                Extern::Memory(size)
            }
            8 => {
                let (size, t) = (self.size(4), Ty::Ref { null: true, heap: self.heap() });
                self.tables.push((size, t));
                Extern::Table(size, t)
            }
            _ => {
                let params = self.types(2);
                let x = self.func(params.clone(), vec![]);
                self.tags.push(x);
                Extern::Tag(params)
            }
        };
        self.imports.push((module, name, of));
    }

    /// Functions on strings, and a string.
    fn strings(&mut self) {
        for _ in 0..1 + self.random.below(3) {
            let (name, params, result) = *self.random.pick(ON_STRINGS);
            let x = self.func(params.to_vec(), vec![result]);
            self.funcs.push(x);
            self.imports.push((
                BUILTINS.to_string(),
                name.to_string(),
                Extern::Func(params.to_vec(), vec![result]),
            ));
        }
        self.globals.push((EXTERN, false));
        let text = (*self.random.pick(&["a string", "", "é😀"])).to_string();
        self.imports.push((STRINGS.to_string(), text, Extern::Global(EXTERN, false)));
    }

    /// A constant expression of a type that has a value here.
    fn constant(&mut self, t: Ty, out: &mut Vec<u8>) {
        match t {
            Ty::I32 => {
                out.push(0x41);
                s(i64::from(self.random.bits() as i32), out);
            }
            Ty::I64 => {
                out.push(0x42);
                s(self.random.bits() as i64, out);
            }
            Ty::F32 => {
                out.push(0x43);
                let x = *self.random.pick(&[0.0f32, -0.0, 1.5, -1.0, f32::INFINITY, 16_777_216.0, 1e-45]);
                out.extend(x.to_le_bytes());
            }
            Ty::F64 => {
                out.push(0x44);
                let x =
                    *self.random.pick(&[0.0f64, -0.0, 1.5, -1.0, f64::NEG_INFINITY, 4_294_967_296.0, 5e-324]);
                out.extend(x.to_le_bytes());
            }
            Ty::V128 => {
                out.extend([0xFD, 0x0C]);
                out.extend([7; 16]);
            }
            Ty::Ref { null, heap } => {
                let is_here = is_made_here(Ty::Ref { null: false, heap });
                if null && (!is_here || self.random.percent(40)) {
                    out.push(0xD0);
                    return heap.write(out);
                }
                match heap {
                    Heap::Func => {
                        out.push(0xD2);
                        u(self.random.below(self.funcs.len()) as u64, out);
                    }
                    Heap::Struct | Heap::Type(0) => out.extend([0xFB, 0x01, 0]),
                    Heap::Array | Heap::Type(1) => out.extend([0x41, 2, 0xFB, 0x07, 1]),
                    _ => {
                        self.constant(Ty::I32, out);
                        out.extend([0xFB, 0x1C]);
                        if heap == Heap::Extern {
                            out.extend([0xFB, 0x1B]);
                        }
                    }
                }
            }
        }
    }

    /// The functions with a lower index than `own` that give one value of a type.
    fn that_give(&self, t: Ty, own: usize) -> Vec<usize> {
        (0..own).filter(|f| self.signature(self.funcs[*f]).1 == [t]).collect()
    }

    fn call(&mut self, f: usize, params: &[Ty], depth: usize, out: &mut Vec<u8>) {
        for t in self.signature(self.funcs[f]).0 {
            self.value(t, f, params, depth + 1, out);
        }
        out.push(CALL);
        u(f as u64, out);
    }

    /// An expression of a type, in the function `own` with these parameters.
    fn value(&mut self, t: Ty, own: usize, params: &[Ty], depth: usize, out: &mut Vec<u8>) {
        let with = |all: &[Ty]| -> Vec<usize> { (0..all.len()).filter(|i| all[*i] == t).collect() };
        let locals = with(params);
        if !locals.is_empty() && self.random.percent(70) {
            out.push(0x20);
            return u(*self.random.pick(&locals) as u64, out);
        }
        let globals = with(&self.globals.iter().map(|(t, _)| *t).collect::<Vec<_>>());
        if !globals.is_empty() && self.random.percent(40) {
            out.push(0x23);
            return u(*self.random.pick(&globals) as u64, out);
        }
        let funcs = self.that_give(t, own);
        if !funcs.is_empty() && depth < 3 && self.random.percent(60) {
            let f = *self.random.pick(&funcs);
            return self.call(f, params, depth, out);
        }
        let tables = with(&self.tables.iter().map(|(_, t)| *t).collect::<Vec<_>>());
        if !tables.is_empty() && self.random.percent(40) {
            let x = *self.random.pick(&tables);
            self.tables[x].0.place(self.random.below(3) as i64, out);
            out.push(0x25);
            return u(x as u64, out);
        }
        // What one type has of another: an object of JavaScript inside and outside, and a value of a wider type by a cast that may fail.
        if let Ty::Ref { null, heap } = t
            && depth < 3
            && self.random.percent(30)
        {
            match heap {
                Heap::Extern => {
                    self.value(Ty::Ref { null, heap: Heap::Any }, own, params, depth + 1, out);
                    return out.extend([0xFB, 0x1B]);
                }
                Heap::Any => {
                    self.value(Ty::Ref { null, heap: Heap::Extern }, own, params, depth + 1, out);
                    return out.extend([0xFB, 0x1A]);
                }
                Heap::Eq | Heap::I31 | Heap::Struct | Heap::Array | Heap::None | Heap::Type(_) => {
                    self.value(Ty::Ref { null: true, heap: Heap::Any }, own, params, depth + 1, out);
                    out.extend([0xFB, if null { 0x17 } else { 0x16 }]);
                    return heap.write(out);
                }
                _ => {}
            }
        }
        match is_made_here(t) {
            true => self.constant(t, out),
            false => out.push(0x00),
        }
    }

    /// Something that a function does besides.
    fn statement(&mut self, own: usize, params: &[Ty], out: &mut Vec<u8>) {
        match self.random.below(8) {
            0..=2 if own > 0 => {
                let f = self.random.below(own);
                self.call(f, params, 0, out);
                let results = self.signature(self.funcs[f]).1.len();
                out.extend(std::iter::repeat_n(DROP, results));
            }
            3 => {
                let mutable: Vec<usize> = (0..self.globals.len()).filter(|i| self.globals[*i].1).collect();
                if !mutable.is_empty() {
                    let x = *self.random.pick(&mutable);
                    self.value(self.globals[x].0, own, params, 0, out);
                    out.push(0x24);
                    u(x as u64, out);
                }
            }
            4 if !self.tables.is_empty() => {
                let x = self.random.below(self.tables.len());
                let (size, t) = self.tables[x];
                if self.random.percent(50) {
                    size.place(self.random.below(3) as i64, out);
                    self.value(t, own, params, 0, out);
                    out.push(0x26);
                    u(x as u64, out);
                } else {
                    self.value(t, own, params, 0, out);
                    size.place(self.random.below(3) as i64, out);
                    out.extend([0xFC, 0x0F]);
                    u(x as u64, out);
                    out.push(DROP);
                }
            }
            5 if !self.memories.is_empty() => {
                let x = self.random.below(self.memories.len());
                let size = self.memories[x];
                size.place(self.random.below(8) as i64, out);
                self.value(Ty::I32, own, params, 0, out);
                // The bit says that the index of the memory is there.
                out.extend([0x3A, 0x40, x as u8, 0]);
            }
            6 if !self.memories.is_empty() => {
                let x = self.random.below(self.memories.len());
                self.memories[x].place(self.random.below(2) as i64, out);
                out.extend([0x40, x as u8, DROP]);
            }
            7 if !self.tags.is_empty() && self.random.percent(40) => {
                let x = self.random.below(self.tags.len());
                for t in self.signature(self.tags[x]).0 {
                    self.value(t, own, params, 0, out);
                }
                out.extend([0x08, x as u8]);
            }
            _ => {}
        }
    }

    /// The body of a function. Some catch what a call throws, by a tag with at most one value.
    fn body(&mut self, own: usize) -> Vec<u8> {
        let (params, results) = self.signature(self.funcs[own]);
        let mut out = vec![0];
        let caught: Vec<usize> =
            (0..self.tags.len()).filter(|x| self.signature(self.tags[*x]).0 == results).collect();
        if own > 0 && results.len() < 2 && !caught.is_empty() && self.random.percent(60) {
            let tag = *self.random.pick(&caught);
            let block = |out: &mut Vec<u8>| match results.first() {
                Some(t) => t.write(out),
                None => out.push(0x40),
            };
            // (block (result …) (try_table (result …) (catch $tag 0) … ))
            out.push(0x02);
            block(&mut out);
            out.push(0x1F);
            block(&mut out);
            out.extend([1, 0x00, tag as u8, 0]);
            self.statement(own, &params, &mut out);
            results.iter().for_each(|t| self.value(*t, own, &params, 0, &mut out));
            out.extend([END, END, END]);
            return sized(&out);
        }
        for _ in 0..self.random.below(3) {
            self.statement(own, &params, &mut out);
        }
        for t in &results {
            self.value(*t, own, &params, 0, &mut out);
        }
        out.push(END);
        sized(&out)
    }
}

/// The first types of every module here: a structure of a number and an object of JavaScript, and an array of bytes.
fn first() -> Vec<Def> {
    let of = |storage| Field { storage, mutable: true };
    let structure = Shape::Struct(vec![of(Storage::Val(Ty::I32)), of(Storage::Val(NULL_EXTERN))]);
    [structure, Shape::Array(of(Storage::I8))]
        .map(|shape| Def { supertype: None, is_final: true, shape })
        .to_vec()
}

/// A module whose functions `s` and `a` give a structure and an array: `(type (struct (field (mut i32) (mut externref))))`, `(type (array (mut i8)))`,
/// `(func (export "s") (result anyref) (struct.new_default 0))` and `(func (export "a") (result anyref) (array.new_default 1 (i32.const 3)))`.
pub fn objects() -> Vec<u8> {
    let any = Ty::Ref { null: true, heap: Heap::Any };
    let mut defs = first();
    defs.push(Def { supertype: None, is_final: true, shape: Shape::Func(vec![], vec![any]) });
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    section(1, &defs.iter().map(|def| part(|out| def.write(out))).collect::<Vec<_>>(), &mut out);
    section(3, &[vec![2], vec![2]], &mut out);
    section(7, &[vec![1, b's', 0, 0], vec![1, b'a', 0, 1]], &mut out);
    section(10, &[sized(&[0, 0xFB, 0x01, 0, END]), sized(&[0, 0x41, 3, 0xFB, 0x07, 1, END])], &mut out);
    out
}

/// A module that is valid.
pub fn module(random: &mut Random) -> Made {
    let mut maker = Maker {
        random,
        defs: first(),
        funcs: vec![],
        globals: vec![],
        memories: vec![],
        tables: vec![],
        tags: vec![],
        imports: vec![],
    };
    for _ in 0..maker.random.below(4) {
        maker.import();
    }
    let has_strings = maker.random.percent(20);
    if has_strings {
        maker.strings();
    }
    let imported =
        [maker.funcs.len(), maker.tables.len(), maker.memories.len(), maker.globals.len(), maker.tags.len()];
    for _ in 0..1 + maker.random.below(3) {
        let (params, results) = (maker.types(3), maker.types(2));
        let x = maker.func(params, results);
        maker.funcs.push(x);
    }
    if maker.random.percent(35) {
        let size = maker.size(3);
        maker.memories.push(size);
    }
    if maker.random.percent(35) {
        let (size, heap) = (maker.size(4), maker.heap());
        maker.tables.push((size, Ty::Ref { null: true, heap }));
    }
    if maker.random.percent(30) {
        let params = maker.types(2);
        let x = maker.func(params, vec![]);
        maker.tags.push(x);
    }
    // The first value of a global may be that of one in front of it.
    let mut globals = vec![];
    for _ in 0..maker.random.below(3) {
        let t = maker.ty();
        let t = match (is_made_here(t), t) {
            (false, Ty::Ref { heap, .. }) => Ty::Ref { null: true, heap },
            _ => t,
        };
        let is_mutable = maker.random.percent(50);
        globals.push(part(|out| {
            t.write(out);
            out.push(u8::from(is_mutable));
            let fixed: Vec<usize> =
                (0..maker.globals.len()).filter(|i| maker.globals[*i] == (t, false)).collect();
            if !fixed.is_empty() && maker.random.percent(50) {
                out.push(0x23);
                u(*maker.random.pick(&fixed) as u64, out);
            } else {
                maker.constant(t, out);
            }
            out.push(END);
        }));
        maker.globals.push((t, is_mutable));
    }
    let own = imported[0];
    let bodies: Vec<Vec<u8>> = (own..maker.funcs.len()).map(|f| maker.body(f)).collect();
    let starts: Vec<usize> =
        (0..maker.funcs.len()).filter(|f| maker.signature(maker.funcs[*f]) == (vec![], vec![])).collect();
    let start = (!starts.is_empty() && maker.random.percent(40)).then(|| *maker.random.pick(&starts));
    let sections: Vec<String> = (0..maker.random.below(5) / 3)
        .map(|_| (*maker.random.pick(&["one", "", "é", "one"])).to_string())
        .collect();
    write(maker, imported, globals, bodies, start, sections, has_strings)
}

fn write(
    mut maker: Maker<'_>,
    imported: [usize; 5],
    globals: Vec<Vec<u8>>,
    bodies: Vec<Vec<u8>>,
    start: Option<usize>,
    sections: Vec<String>,
    has_strings: bool,
) -> Made {
    let [funcs, tables, memories, _, tags] = imported;
    let mut exports: Vec<(String, Extern)> = vec![];
    let mut exported: Vec<Vec<u8>> = vec![];
    let mut all: Vec<(u8, usize, String, Extern)> = vec![];
    for (i, x) in maker.funcs.iter().enumerate() {
        let (params, results) = maker.signature(*x);
        all.push((0, i, format!("f{i}"), Extern::Func(params, results)));
    }
    for (i, (size, t)) in maker.tables.iter().enumerate() {
        all.push((1, i, format!("t{i}"), Extern::Table(*size, *t)));
    }
    for (i, size) in maker.memories.iter().enumerate() {
        all.push((2, i, format!("m{i}"), Extern::Memory(*size)));
    }
    for (i, (t, is_mutable)) in maker.globals.iter().enumerate() {
        all.push((3, i, format!("g{i}"), Extern::Global(*t, *is_mutable)));
    }
    for (i, x) in maker.tags.iter().enumerate() {
        all.push((4, i, format!("e{i}"), Extern::Tag(maker.signature(*x).0)));
    }
    for (kind, i, name, of) in all {
        if maker.random.percent(85) {
            exported.push(part(|out| {
                out.extend(sized(name.as_bytes()));
                out.push(kind);
                u(i as u64, out);
            }));
            exports.push((name, of));
        }
    }
    let imports: Vec<Vec<u8>> = maker
        .imports
        .clone()
        .iter()
        .map(|(module, name, of)| {
            part(|out| {
                out.extend(sized(module.as_bytes()));
                out.extend(sized(name.as_bytes()));
                match of {
                    Extern::Func(params, results) => {
                        out.push(0);
                        u(u64::from(maker.func(params.clone(), results.clone())), out);
                    }
                    Extern::Table(size, t) => {
                        out.push(1);
                        t.write(out);
                        size.write(out);
                    }
                    Extern::Memory(size) => {
                        out.push(2);
                        size.write(out);
                    }
                    Extern::Global(t, is_mutable) => {
                        out.push(3);
                        t.write(out);
                        out.push(u8::from(*is_mutable));
                    }
                    Extern::Tag(params) => {
                        out.extend([4, 0]);
                        u(u64::from(maker.func(params.clone(), vec![])), out);
                    }
                }
            })
        })
        .collect();
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    section(1, &maker.defs.iter().map(|def| part(|out| def.write(out))).collect::<Vec<_>>(), &mut out);
    section(2, &imports, &mut out);
    let indices = |all: &[u32], before: &[u8]| -> Vec<Vec<u8>> {
        all.iter()
            .map(|x| {
                part(|out| {
                    out.extend(before);
                    u(u64::from(*x), out);
                })
            })
            .collect()
    };
    section(3, &indices(&maker.funcs[funcs..], &[]), &mut out);
    let own: Vec<Vec<u8>> = maker.tables[tables..]
        .iter()
        .map(|(size, t)| {
            part(|out| {
                t.write(out);
                size.write(out);
            })
        })
        .collect();
    section(4, &own, &mut out);
    section(
        5,
        &maker.memories[memories..].iter().map(|size| part(|out| size.write(out))).collect::<Vec<_>>(),
        &mut out,
    );
    section(13, &indices(&maker.tags[tags..], &[0]), &mut out);
    section(6, &globals, &mut out);
    section(7, &exported, &mut out);
    if let Some(start) = start {
        whole(8, &part(|out| u(start as u64, out)), &mut out);
    }
    // A segment that only says which functions `ref.func` can name.
    let declared = part(|out| {
        out.extend([3, 0]);
        u(maker.funcs.len() as u64, out);
        (0..maker.funcs.len()).for_each(|f| u(f as u64, out));
    });
    section(9, &[declared], &mut out);
    section(10, &bodies, &mut out);
    for name in &sections {
        whole(0, &[sized(name.as_bytes()), vec![1, 2, 3]].concat(), &mut out);
    }
    Made { bytes: out, imports: maker.imports, exports, sections, has_strings }
}
