//! Expressions: code that leaves one value of a type on the stack, whatever is below it.

use super::Gen;
use crate::binary::{Heap, Nans, Op, Shape, Storage, Ty, s, u};

/// The function that is written.
pub struct Body {
    pub locals: Vec<Ty>,
    pub params: usize,
    /// Which locals have a value here.
    pub is_set: Vec<bool>,
    /// What a branch to each label takes along, the innermost one last.
    pub labels: Vec<Vec<Ty>>,
    pub out: Vec<u8>,
}

impl Body {
    pub fn new(params: Vec<Ty>, results: Vec<Ty>) -> Body {
        Body {
            params: params.len(),
            is_set: vec![true; params.len()],
            locals: params,
            labels: vec![results],
            out: vec![],
        }
    }

    /// One more local.
    pub fn local(&mut self, t: Ty) -> usize {
        self.locals.push(t);
        self.is_set.push(t.has_default());
        self.locals.len() - 1
    }

    pub fn op(&mut self, code: u8, operand: usize) {
        self.out.push(code);
        u(operand as u64, &mut self.out);
    }

    /// An instruction behind a prefix, with these operands.
    pub fn long(&mut self, prefix: u8, code: u16, operands: &[usize]) {
        self.out.push(prefix);
        u(u64::from(code), &mut self.out);
        operands.iter().for_each(|n| u(*n as u64, &mut self.out));
    }

    pub fn i32(&mut self, n: i32) {
        self.out.push(0x41);
        s(i64::from(n), &mut self.out);
    }

    /// An address or a length.
    pub fn number(&mut self, t: Ty, n: u64) {
        self.out.push(if t == Ty::I64 { 0x42 } else { 0x41 });
        s(n as i64, &mut self.out);
    }

    /// The function with its locals, as the section of codes has it.
    pub fn end(mut self) -> Vec<u8> {
        self.out.push(0x0B);
        let mut all = Vec::new();
        u((self.locals.len() - self.params) as u64, &mut all);
        for t in &self.locals[self.params..] {
            all.push(1);
            t.write(&mut all);
        }
        all.extend(self.out);
        all
    }
}

/// The simplest value of a type that has a default one.
pub fn zero(t: Ty, out: &mut Vec<u8>) {
    match t {
        Ty::I32 => out.extend([0x41, 0]),
        Ty::I64 => out.extend([0x42, 0]),
        Ty::F32 => out.extend([0x43, 0, 0, 0, 0]),
        Ty::F64 => out.extend([0x44, 0, 0, 0, 0, 0, 0, 0, 0]),
        Ty::V128 => {
            out.extend([0xFD, 12]);
            out.extend([0; 16]);
        }
        Ty::Ref { heap, .. } => {
            out.push(0xD0);
            heap.write(out);
        }
    }
}

/// The loads that give a number of a type: the code, whether it is behind 0xFD, and how many bytes each reads.
fn loads(t: Ty) -> &'static [(bool, u8, u8)] {
    match t {
        Ty::I32 => {
            &[(false, 0x28, 2), (false, 0x2C, 0), (false, 0x2D, 0), (false, 0x2E, 1), (false, 0x2F, 1)]
        }
        Ty::I64 => &[
            (false, 0x29, 3),
            (false, 0x30, 0),
            (false, 0x31, 0),
            (false, 0x32, 1),
            (false, 0x33, 1),
            (false, 0x34, 2),
            (false, 0x35, 2),
        ],
        Ty::F32 => &[(false, 0x2A, 2)],
        Ty::F64 => &[(false, 0x2B, 3)],
        Ty::V128 => &[
            (true, 0, 4),
            (true, 1, 3),
            (true, 2, 3),
            (true, 3, 3),
            (true, 4, 3),
            (true, 5, 3),
            (true, 6, 3),
            (true, 7, 0),
            (true, 8, 1),
            (true, 9, 2),
            (true, 10, 3),
            (true, 92, 2),
            (true, 93, 3),
        ],
        Ty::Ref { .. } => &[],
    }
}

impl Gen<'_> {
    /// A value of the type `t`, of at most so many instructions in each other.
    pub fn expr(&mut self, b: &mut Body, t: Ty, depth: usize) {
        if depth == 0 || self.budget == 0 {
            return self.leaf(b, t);
        }
        self.budget -= 1;
        let depth = depth - 1;
        match self.random.below(16) {
            0 | 1 => self.leaf(b, t),
            2 => {
                // `select` with its type, and without it for numbers.
                self.expr(b, t, depth);
                self.expr(b, t, depth);
                self.expr(b, Ty::I32, depth);
                if t.is_ref() || self.random.percent(30) {
                    b.out.extend([0x1C, 1]);
                    t.write(&mut b.out);
                } else {
                    b.out.push(0x1B);
                }
            }
            3 => {
                self.expr(b, Ty::I32, depth);
                self.open(b, 0x04, &[], vec![t]);
                self.expr(b, t, depth);
                self.again(b, 0x05);
                self.expr(b, t, depth);
                self.close(b);
            }
            4 => {
                self.open(b, 0x02, &[], vec![t]);
                self.statements(b, 2);
                self.expr(b, t, depth);
                if self.random.percent(50) {
                    self.expr(b, Ty::I32, depth);
                    b.op(0x0D, 0);
                }
                self.close(b);
            }
            5 => self.call_for(b, t, depth),
            6 => {
                // A local that has the type keeps the value, too.
                let own: Vec<usize> = (0..b.locals.len()).filter(|x| b.locals[*x] == t).collect();
                self.expr(b, t, depth);
                if !own.is_empty() {
                    let x = *self.random.pick(&own);
                    b.op(0x22, x);
                    b.is_set[x] = true;
                }
            }
            7 | 8 if !t.is_ref() && !self.memories.is_empty() => self.load(b, t, depth),
            9 if self.field_read(b, t, depth) => {}
            10 if self.table_read(b, t, depth) => {}
            _ => match t {
                Ty::Ref { null, heap } => self.reference(b, null, heap, depth),
                Ty::I32 if self.random.percent(35) => self.question(b, depth),
                _ => self.operator(b, t, depth),
            },
        }
    }

    /// A value that needs no other: a constant, a local or a global.
    pub fn leaf(&mut self, b: &mut Body, t: Ty) {
        let locals: Vec<usize> =
            (0..b.locals.len()).filter(|x| b.is_set[*x] && self.is_below(b.locals[*x], t)).collect();
        if !locals.is_empty() && self.random.percent(55) {
            return b.op(0x20, *self.random.pick(&locals));
        }
        let globals: Vec<usize> =
            (1..self.globals.len()).filter(|x| self.is_below(self.globals[*x].0, t)).collect();
        if !globals.is_empty() && self.random.percent(30) {
            return b.op(0x23, *self.random.pick(&globals));
        }
        match t {
            Ty::I32 => b.i32(self.random.bits() as i32),
            Ty::I64 => b.number(Ty::I64, self.random.bits()),
            Ty::F32 => {
                b.out.push(0x43);
                b.out.extend((self.random.bits() as u32).to_le_bytes());
            }
            Ty::F64 => {
                b.out.push(0x44);
                b.out.extend(self.random.bits().to_le_bytes());
            }
            Ty::V128 => {
                b.out.extend([0xFD, 12]);
                b.out.extend(self.random.bits().to_le_bytes());
                b.out.extend(self.random.bits().to_le_bytes());
            }
            Ty::Ref { null: true, heap } if self.budget == 0 || self.random.percent(40) => {
                zero(Ty::Ref { null: true, heap }, &mut b.out);
            }
            Ty::Ref { null, heap } => {
                // A structure can have fields of its own type, so this has to end.
                self.budget = self.budget.saturating_sub(1);
                self.new_value(b, null, heap, 0);
            }
        }
    }

    /// Something new that a reference of the kind can refer to, or null where there is nothing.
    pub fn new_value(&mut self, b: &mut Body, null: bool, heap: Heap, depth: usize) {
        let is_struct = |def: &crate::binary::Def| matches!(def.shape, Shape::Struct(_));
        let is_array = |def: &crate::binary::Def| matches!(def.shape, Shape::Array(_));
        let of = |defs: &[crate::binary::Def], what: &dyn Fn(&crate::binary::Def) -> bool| -> Vec<u32> {
            (0..defs.len()).filter(|x| what(&defs[*x])).map(|x| x as u32).collect()
        };
        match heap {
            Heap::I31 => {
                self.expr(b, Ty::I32, depth);
                b.long(0xFB, 28, &[]);
            }
            Heap::Any | Heap::Eq => {
                let all = of(&self.defs, &|def| is_struct(def) || is_array(def));
                match !all.is_empty() && self.random.percent(60) {
                    true => {
                        let x = *self.random.pick(&all);
                        self.new_defined(b, x, depth);
                    }
                    false => self.new_value(b, null, Heap::I31, depth),
                }
            }
            Heap::Struct | Heap::Array => {
                let all =
                    if heap == Heap::Struct { of(&self.defs, &is_struct) } else { of(&self.defs, &is_array) };
                match all.is_empty() {
                    true => nothing(b, null, heap),
                    false => {
                        let x = *self.random.pick(&all);
                        self.new_defined(b, x, depth);
                    }
                }
            }
            Heap::Func => {
                let x = self.random.below(self.inner());
                b.op(0xD2, x);
            }
            Heap::Extern => {
                self.expr(b, Ty::Ref { null, heap: Heap::Any }, depth);
                b.long(0xFB, 27, &[]);
            }
            Heap::Type(x) => match self.defs[x as usize].shape {
                Shape::Func(..) => {
                    let all: Vec<usize> = (0..self.inner()).filter(|f| self.funcs[*f] == x).collect();
                    match all.is_empty() {
                        true => nothing(b, null, heap),
                        false => b.op(0xD2, *self.random.pick(&all)),
                    }
                }
                _ => {
                    // One of a type below this one is as good.
                    let below = (0..self.defs.len() as u32)
                        .filter(|y| self.is_heap_below(Heap::Type(*y), heap))
                        .collect::<Vec<_>>();
                    let y = *self.random.pick(&below);
                    self.new_defined(b, y, depth);
                }
            },
            _ => nothing(b, null, heap),
        }
    }

    /// A structure or an array of a type.
    fn new_defined(&mut self, b: &mut Body, x: u32, depth: usize) {
        let i = x as usize;
        match self.defs[i].shape.clone() {
            Shape::Struct(fields) => {
                if fields.iter().all(|f| f.storage.unpacked().has_default()) && self.random.percent(40) {
                    return b.long(0xFB, 1, &[i]);
                }
                fields.iter().for_each(|f| self.expr(b, f.storage.unpacked(), depth));
                b.long(0xFB, 0, &[i]);
            }
            Shape::Array(field) => {
                let t = field.storage.unpacked();
                match self.random.below(5) {
                    0 if t.has_default() => {
                        self.bounded(b, Ty::I32, 15, depth);
                        b.long(0xFB, 7, &[i]);
                    }
                    1 => {
                        self.expr(b, t, depth);
                        self.bounded(b, Ty::I32, 15, depth);
                        b.long(0xFB, 6, &[i]);
                    }
                    2 if !t.is_ref() && !self.datas.is_empty() => {
                        let y = self.random.below(self.datas.len());
                        self.small(b, Ty::I32, 7, depth);
                        self.small(b, Ty::I32, 1, depth);
                        b.long(0xFB, 9, &[i, y]);
                    }
                    3 if !self.elems.is_empty() && self.is_below(self.elems[0].0, t) => {
                        let y = self.random.below(self.elems.len());
                        self.small(b, Ty::I32, 1, depth);
                        self.small(b, Ty::I32, 3, depth);
                        b.long(0xFB, 10, &[i, y]);
                    }
                    _ => {
                        let count = 2 + self.random.below(5);
                        (0..count).for_each(|_| self.expr(b, t, depth.min(1)));
                        b.long(0xFB, 8, &[i, count]);
                    }
                }
            }
            Shape::Func(..) => {}
        }
    }

    /// A number that is at most `mask`, which has only ones: the length of something new, for which both sides need room. The text has no limit for it.
    pub fn bounded(&mut self, b: &mut Body, t: Ty, mask: u64, depth: usize) {
        self.expr(b, t, depth);
        b.number(t, mask);
        b.out.push(if t == Ty::I64 { 0x83 } else { 0x71 });
    }

    /// The same, but for a few that are larger.
    pub fn small(&mut self, b: &mut Body, t: Ty, mask: u64, depth: usize) {
        if self.random.percent(6) { self.expr(b, t, depth) } else { self.bounded(b, t, mask, depth) }
    }

    /// What an instruction on a memory says of its place: the alignment, the memory and the offset.
    pub fn place(&mut self, b: &mut Body, memory: usize, natural: u8) {
        let align = self.random.below(usize::from(natural) + 1) as u8;
        b.out.push(if memory == 0 { align } else { align | 0x40 });
        if memory != 0 {
            u(memory as u64, &mut b.out);
        }
        let offset =
            if self.random.percent(3) { 65_530 + self.random.below(12) } else { self.random.below(20) };
        u(offset as u64, &mut b.out);
    }

    fn load(&mut self, b: &mut Body, t: Ty, depth: usize) {
        if self.features.threads && matches!(t, Ty::I32 | Ty::I64) && self.random.percent(60) {
            return self.atomic(b, t, depth);
        }
        let memory = self.random.below(self.memories.len());
        let address = self.memories[memory].address();
        if t == Ty::V128 && self.random.percent(20) {
            // One lane of a vector.
            let size = self.random.below(4);
            self.small(b, address, 0xFFFF, depth);
            self.expr(b, Ty::V128, depth);
            b.long(0xFD, 84 + size as u16, &[]);
            self.place(b, memory, size as u8);
            let lane = self.random.below(16 >> size);
            return b.out.push(lane as u8);
        }
        let (is_long, code, natural) = *self.random.pick(loads(t));
        self.small(b, address, 0xFFFF, depth);
        if is_long {
            b.long(0xFD, u16::from(code), &[])
        } else {
            b.out.push(code)
        }
        self.place(b, memory, natural);
    }

    /// An operator that gives a number, a vector, or one of its lanes.
    fn operator(&mut self, b: &mut Body, t: Ty, depth: usize) {
        if t == Ty::I64 && self.features.wide && self.random.percent(40) {
            // Wide arithmetic: two numbers for one, of which the upper one goes, or is taken from the lower one.
            let code = 19 + self.random.below(4) as u16;
            (0..if code < 21 { 4 } else { 2 }).for_each(|_| self.expr(b, t, depth));
            b.long(0xFC, code, &[]);
            return b.out.push(if self.random.percent(30) { 0x1A } else { 0x7D });
        }
        let all: Vec<usize> = (0..self.operators.len()).filter(|i| self.operators[*i].result == t).collect();
        let mut op: Op = self.operators[*self.random.pick(&all)].clone();
        // Those that can trap end most runs too early.
        let traps = |code: &[u8]| matches!(code, [0xA8..=0xAB | 0xAE..=0xB1]);
        for _ in 0..4 {
            if traps(&op.code) {
                op = self.operators[*self.random.pick(&all)].clone();
            }
        }
        if t == Ty::V128 && self.random.percent(6) {
            self.expr(b, t, depth);
            self.expr(b, t, depth);
            b.long(0xFD, 13, &[]);
            let lanes: Vec<u8> = (0..16).map(|_| self.random.below(32) as u8).collect();
            return b.out.extend(lanes);
        }
        op.params.iter().for_each(|p| self.expr(b, *p, depth));
        // Most divisors are odd.
        if matches!(op.code[..], [0x6D..=0x70 | 0x7F..=0x82]) && self.random.percent(85) {
            b.number(t, 1);
            b.out.push(if t == Ty::I64 { 0x84 } else { 0x72 });
        }
        b.out.extend(&op.code);
        if op.lanes > 0 {
            b.out.push(self.random.below(usize::from(op.lanes)) as u8);
        }
        self.canonical(b, op.nans);
    }

    /// The canonical NaN in the place of any other one, where the specification leaves open which one there is.
    fn canonical(&mut self, b: &mut Body, nans: Nans) {
        let t = match nans {
            Nans::None => return,
            Nans::F32 => Ty::F32,
            Nans::F64 => Ty::F64,
            _ => Ty::V128,
        };
        let (value, differs) = canonical_nan(nans);
        let x = b.local(t);
        b.op(0x21, x);
        b.out.extend(value);
        (0..3).for_each(|_| b.op(0x20, x));
        b.out.extend(differs);
        if t == Ty::V128 {
            b.long(0xFD, 82, &[])
        } else {
            b.out.push(0x1B)
        }
        // Nobody sees the other one, whichever branch the code takes from here.
        b.op(0x22, x);
        b.is_set[x] = true;
    }
}

/// The constant with the canonical NaN, in each lane of a vector, and the comparison that tells a NaN: it is not equal to itself.
fn canonical_nan(nans: Nans) -> (Vec<u8>, &'static [u8]) {
    let (single, double) = (0x7FC0_0000_u32.to_le_bytes(), 0x7FF8_0000_0000_0000_u64.to_le_bytes());
    match nans {
        Nans::None => (vec![], &[]),
        Nans::F32 => ([&[0x43][..], &single].concat(), &[0x5C]),
        Nans::F64 => ([&[0x44][..], &double].concat(), &[0x62]),
        Nans::F32x4 => ([&[0xFD, 12][..], &single.repeat(4)].concat(), &[0xFD, 66]),
        Nans::F64x2 => ([&[0xFD, 12][..], &double.repeat(2)].concat(), &[0xFD, 72]),
    }
}

/// Null, or for a reference that cannot be null a trap, where nothing can be made that it could refer to.
fn nothing(b: &mut Body, null: bool, heap: Heap) {
    zero(Ty::Ref { null: true, heap }, &mut b.out);
    if !null {
        b.out.push(0xD4);
    }
}

/// Whether a type is one of the hierarchy of `any`, whose values can be cast to each other's types.
pub fn is_of_any(g: &Gen<'_>, heap: Heap) -> bool {
    g.is_heap_below(heap, Heap::Any)
}

/// The type of what a field holds, once it is read, and the instruction's number for how it is extended.
pub fn read_of(storage: Storage, signed: bool) -> (Ty, u16) {
    let how = match storage {
        Storage::Val(_) => 0,
        _ if signed => 1,
        _ => 2,
    };
    (storage.unpacked(), how)
}
