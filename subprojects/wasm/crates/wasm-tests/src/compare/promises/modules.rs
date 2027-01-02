//! Modules for the programs of `programs.rs`: their functions call imports that may wait, each other, and through a table, in loops and under handlers, and keep what they know in locals, globals and a memory across each call. So whatever a
//! call that waits has to keep is there to be lost.

use crate::binary::{Def, Heap, Random, Shape, Ty, s, section, u, whole};

pub const X: Ty = Ty::Ref { null: true, heap: Heap::Extern };

/// The types of functions, by the index that they have in every module. The last two are those of the tags.
pub const TYPES: &[(&[Ty], &[Ty])] = &[
    (&[Ty::I32], &[Ty::I32]),
    (&[X], &[X]),
    (&[Ty::I32, X], &[X, Ty::I32]),
    (&[], &[]),
    (&[Ty::I64], &[Ty::F64]),
    (&[X], &[Ty::I32]),
    (&[Ty::I32], &[X]),
    (&[Ty::I32], &[]),
    (&[X], &[]),
];

/// How many of them a function can have that the program knows.
const FREE: usize = 7;
const NOTE: u32 = 7;
const OWN_TAG: u8 = 0;
const JS_TAG: u8 = 1;

pub struct Made {
    pub bytes: Vec<u8>,
    /// The types of the functions `f0`, `f1`, … that it imports from `m`, beside `note` and the two tags, and those of `g0`, `g1`, … that it exports.
    pub imports: Vec<usize>,
    pub exports: Vec<usize>,
    pub has_start: bool,
}

const END: u8 = 0x0B;
const DROP: u8 = 0x1A;
const EMPTY: u8 = 0x40;

struct Body<'a> {
    random: &'a mut Random,
    /// The types of all functions, the imported ones first, and the index of this one.
    funcs: &'a [usize],
    own: usize,
    /// Its parameters and then its locals. Those behind the first `free` count what loops do, and nothing else may set them.
    locals: Vec<Ty>,
    free: usize,
    out: Vec<u8>,
}

impl Body<'_> {
    fn local(&mut self, t: Ty) -> u64 {
        let all: Vec<usize> = (0..self.free).filter(|i| self.locals[*i] == t).collect();
        *self.random.pick(&all) as u64
    }

    fn op(&mut self, code: u8, index: u64) {
        self.out.push(code);
        u(index, &mut self.out);
    }

    fn i32(&mut self, n: i64) {
        self.out.push(0x41);
        s(n, &mut self.out);
    }

    /// The functions that it can call, which are not itself and none behind it: by what they give, if that is asked for.
    fn callable(&self, results: Option<&[Ty]>) -> Vec<usize> {
        let fits = |f: &usize| results.is_none_or(|results| TYPES[self.funcs[*f]].1 == results);
        (1..self.own).filter(fits).collect()
    }

    /// A call, in one of the ways that there are.
    fn call(&mut self, f: usize, depth: usize) {
        let x = self.funcs[f];
        for t in TYPES[x].0 {
            self.value(*t, depth + 1);
        }
        match self.random.below(6) {
            0 => {
                self.i32(f as i64);
                self.op(0x11, x as u64);
                self.out.push(0);
            }
            1 => {
                self.op(0xD2, f as u64);
                self.op(0x14, x as u64);
            }
            _ => self.op(0x10, f as u64),
        }
    }

    fn value(&mut self, t: Ty, depth: usize) {
        let calls = self.callable(Some(&[t]));
        if depth < 3 && !calls.is_empty() && self.random.percent(35) {
            let f = *self.random.pick(&calls);
            return self.call(f, depth);
        }
        if depth > 2 || self.random.percent(45) {
            let x = self.local(t);
            return self.op(0x20, x);
        }
        match t {
            Ty::I32 => match self.random.below(6) {
                0 => {
                    self.value(X, depth + 1);
                    self.out.push(0xD1);
                }
                1 => self.op(0x23, 0),
                2 => {
                    self.i32(8);
                    self.out.extend([0x2D, 0, 0]);
                }
                3 | 4 => {
                    self.value(Ty::I32, depth + 1);
                    self.value(Ty::I32, depth + 1);
                    let code = *self.random.pick(&[0x6A, 0x6B, 0x6C, 0x73]);
                    self.out.push(code);
                }
                _ => {
                    let n = self.random.below(5) as i64 - 1;
                    self.i32(n);
                }
            },
            Ty::I64 => {
                self.value(Ty::I32, depth + 1);
                self.out.push(0xAC);
            }
            Ty::F64 => {
                self.value(Ty::I32, depth + 1);
                self.out.push(0xB7);
            }
            _ => match self.random.below(3) {
                0 => self.out.extend([0xD0, 0x6F]),
                1 => self.op(0x23, 1),
                _ => {
                    self.value(Ty::I32, depth + 1);
                    self.out.extend([0xFB, 0x1C, 0xFB, 0x1B]);
                }
            },
        }
    }

    /// Says a number to the program.
    fn note(&mut self) {
        self.value(Ty::I32, 1);
        self.op(0x10, 0);
    }

    fn statements(&mut self, most: usize, depth: usize) {
        for _ in 0..1 + self.random.below(most) {
            self.statement(depth);
        }
    }

    fn statement(&mut self, depth: usize) {
        match self.random.below(if depth < 2 { 14 } else { 7 }) {
            0 => self.note(),
            1 => {
                let t = *self.random.pick(&[Ty::I32, X]);
                self.value(t, 0);
                let x = self.local(t);
                self.op(0x21, x);
            }
            2 => {
                let (t, x) = *self.random.pick(&[(Ty::I32, 0), (X, 1)]);
                self.value(t, 0);
                self.op(0x24, x);
            }
            3 => {
                self.i32(8);
                self.value(Ty::I32, 0);
                self.out.extend([0x3A, 0, 0]);
            }
            4..=6 => {
                let all = self.callable(None);
                let f = *self.random.pick(&all);
                self.call(f, 0);
                for t in TYPES[self.funcs[f]].1.iter().rev() {
                    if self.random.percent(70) && self.locals.contains(t) {
                        let x = self.local(*t);
                        self.op(0x21, x);
                    } else {
                        self.out.push(DROP);
                    }
                }
            }
            7 | 8 => {
                self.value(Ty::I32, 0);
                self.out.extend([0x04, EMPTY]);
                match self.random.below(6) {
                    0 => {
                        self.value(Ty::I32, 1);
                        self.out.extend([0x08, OWN_TAG]);
                    }
                    1 => self.out.push(0x00),
                    _ => self.statements(2, depth + 1),
                }
                if self.random.percent(40) {
                    self.out.push(0x05);
                    self.statements(2, depth + 1);
                }
                self.out.push(END);
            }
            9 | 10 => {
                // A local of its own counts: the loop ends whatever happens in it.
                let counter = self.locals.len() as u64;
                self.locals.push(Ty::I32);
                self.i32(0);
                self.op(0x21, counter);
                self.out.extend([0x03, EMPTY]);
                self.statements(2, depth + 1);
                self.op(0x20, counter);
                self.i32(1);
                self.out.push(0x6A);
                self.op(0x22, counter);
                let n = 1 + self.random.below(3) as i64;
                self.i32(n);
                self.out.extend([0x49, 0x0D, 0, END]);
            }
            _ => self.handler(depth),
        }
    }

    /// Statements under a handler, and what the handler does with what it gets.
    fn handler(&mut self, depth: usize) {
        let kind = self.random.below(4);
        // (block $out (block $caught (result …) (try_table (catch … $caught) …) (br $out)) …)
        self.out.extend([0x02, EMPTY, 0x02]);
        let (given, clause): (u8, &[u8]) = match kind {
            0 => (EMPTY, &[0x02, 0]),
            1 => (0x7F, &[0x00, OWN_TAG, 0]),
            2 => (0x6F, &[0x00, JS_TAG, 0]),
            _ => (0x69, &[0x03, 0]),
        };
        self.out.push(given);
        self.out.extend([0x1F, EMPTY, 1]);
        self.out.extend(clause);
        self.statements(2, depth + 1);
        self.out.extend([END, 0x0C, 1, END]);
        match kind {
            0 => {}
            1 => self.op(0x10, 0),
            2 => {
                let x = self.local(X);
                self.op(0x21, x);
            }
            _ => {
                // It goes on to whoever handles it next.
                self.note();
                self.out.push(0x0A);
                self.out.push(END);
                return;
            }
        }
        if self.random.percent(50) {
            self.statements(2, depth + 1);
        }
        self.out.push(END);
    }
}

/// The code of a function, whose index is `own`.
fn function(random: &mut Random, funcs: &[usize], own: usize) -> Vec<u8> {
    let (params, results) = TYPES[funcs[own]];
    let fixed = [Ty::I32, Ty::I32, X, Ty::I64, Ty::F64];
    let mut body = Body {
        random,
        funcs,
        own,
        locals: [params, &fixed].concat(),
        free: params.len() + fixed.len(),
        out: vec![],
    };
    body.statements(4, 0);
    let same = body.callable(Some(results));
    if !same.is_empty() && body.random.percent(25) {
        // A call in the place of the function itself.
        let f = *body.random.pick(&same);
        for t in TYPES[funcs[f]].0 {
            body.value(*t, 1);
        }
        body.op(0x12, f as u64);
    } else {
        for t in results {
            body.value(*t, 0);
        }
    }
    body.out.push(END);
    let locals = &body.locals[params.len()..];
    let mut out = vec![];
    u(locals.len() as u64, &mut out);
    for t in locals {
        out.push(1);
        t.write(&mut out);
    }
    out.extend(&body.out);
    sized(&out)
}

fn sized(bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![];
    u(bytes.len() as u64, &mut out);
    out.extend(bytes);
    out
}

pub fn module(random: &mut Random) -> Made {
    let imports: Vec<usize> = (0..1 + random.below(4)).map(|_| random.below(FREE)).collect();
    let exports: Vec<usize> = (0..1 + random.below(4)).map(|_| random.below(FREE)).collect();
    let funcs: Vec<usize> = [&[NOTE as usize], &imports[..], &exports[..]].concat();
    let first = 1 + imports.len();
    let bodies: Vec<Vec<u8>> = (first..funcs.len()).map(|f| function(random, &funcs, f)).collect();
    let starts: Vec<usize> = (first..funcs.len()).filter(|f| TYPES[funcs[*f]].0.is_empty()).collect();
    let start = (!starts.is_empty() && random.percent(20)).then(|| *random.pick(&starts));
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    let write = |(params, results): &(&[Ty], &[Ty])| {
        let mut out = vec![];
        let shape = Shape::Func(params.to_vec(), results.to_vec());
        Def { supertype: None, is_final: true, shape }.write(&mut out);
        out
    };
    section(1, &TYPES.iter().map(write).collect::<Vec<_>>(), &mut out);
    let import = |name: &str, what: &[u8]| [&[1, b'm'], &sized(name.as_bytes())[..], what].concat();
    let mut all = vec![import("note", &[0, NOTE as u8])];
    all.extend(imports.iter().enumerate().map(|(i, x)| import(&format!("f{i}"), &[0, *x as u8])));
    all.extend([import("own", &[4, 0, 7]), import("js", &[4, 0, 8])]);
    section(2, &all, &mut out);
    section(3, &exports.iter().map(|x| vec![*x as u8]).collect::<Vec<_>>(), &mut out);
    section(4, &[vec![0x70, 0, funcs.len() as u8]], &mut out);
    section(5, &[vec![0, 1]], &mut out);
    section(6, &[vec![0x7F, 1, 0x41, 0, END], vec![0x6F, 1, 0xD0, 0x6F, END]], &mut out);
    let export = |i: usize| [&sized(format!("g{i}").as_bytes())[..], &[0, (first + i) as u8]].concat();
    section(7, &(0..exports.len()).map(export).collect::<Vec<_>>(), &mut out);
    if let Some(start) = start {
        whole(8, &[start as u8], &mut out);
    }
    // Each function has its place in the table.
    let mut places = vec![0, 0x41, 0, END, funcs.len() as u8];
    places.extend(0..funcs.len() as u8);
    section(9, &[places], &mut out);
    section(10, &bodies, &mut out);
    Made { bytes: out, imports, exports, has_start: start.is_some() }
}

impl Made {
    /// The types of what it imports and exports, for whoever reads a program.
    pub fn says(&self) -> String {
        let list = |all: &[Ty]| -> String {
            let name = |t: &Ty| match t {
                Ty::I32 => "i32",
                Ty::I64 => "i64",
                Ty::F64 => "f64",
                _ => "externref",
            };
            all.iter().map(name).collect::<Vec<_>>().join(" ")
        };
        let of = |letter: char, all: &[usize]| -> String {
            let one = |(i, x): (usize, &usize)| {
                format!("{letter}{i} [{}] [{}]", list(TYPES[*x].0), list(TYPES[*x].1))
            };
            all.iter().enumerate().map(one).collect::<Vec<_>>().join(", ")
        };
        format!("{}; {}", of('f', &self.imports), of('g', &self.exports))
    }
}
