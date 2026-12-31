//! References, calls and statements: code that leaves the stack as it was.

use super::code::{Body, is_of_any, read_of};
use super::{FUEL, FUNC, Gen};
use crate::binary::{Heap, Shape, Ty, s};

impl Gen<'_> {
    /// How many functions there are that others can call: the ones that are not exported.
    pub fn inner(&self) -> usize {
        self.inner
    }

    /// The beginning of a block with parameters that are on the stack already. A branch to it takes its results along, or its parameters if it is a loop.
    pub fn open(&mut self, b: &mut Body, code: u8, params: &[Ty], results: Vec<Ty>) {
        b.out.push(code);
        match (params, &results[..]) {
            ([], []) => b.out.push(0x40),
            ([], [t]) => t.write(&mut b.out),
            _ => {
                let x = self.function_type(params.to_vec(), results.clone());
                s(i64::from(x), &mut b.out);
            }
        }
        b.labels.push(if code == 0x03 { params.to_vec() } else { results });
        self.set_before.push(b.is_set.clone());
    }

    /// Its end. A local that got its value in the block has none behind it.
    pub fn close(&mut self, b: &mut Body) {
        b.out.push(0x0B);
        self.leave(b);
    }

    /// What is known behind a block.
    pub fn leave(&mut self, b: &mut Body) {
        b.labels.pop();
        let mut before = self.set_before.pop().unwrap_or_default();
        before.resize_with(b.is_set.len(), || false);
        for (i, is_set) in before.iter_mut().enumerate() {
            *is_set |= i < b.locals.len() && b.locals[i].has_default() && b.is_set[i];
        }
        b.is_set = before;
    }

    /// The second half of an `if`, or a clause, begins as the first part did.
    pub fn again(&mut self, b: &mut Body, code: u8) {
        b.out.push(code);
        if let Some(before) = self.set_before.last() {
            let mut before = before.clone();
            before.resize_with(b.is_set.len(), || false);
            b.is_set = before;
        }
    }

    /// Take from the counter, and end in a trap when it is empty.
    fn fuel(&mut self, b: &mut Body) {
        b.out.extend([0x23, 0, 0x45, 0x04, 0x40, 0x00, 0x0B, 0x23, 0, 0x41, 1, 0x6B, 0x24, 0]);
    }

    /// A reference by one of the instructions that make one from another.
    pub fn reference(&mut self, b: &mut Body, null: bool, heap: Heap, depth: usize) {
        let t = Ty::Ref { null, heap };
        let any = Ty::Ref { null: true, heap: Heap::Any };
        match self.random.below(8) {
            0 if is_of_any(self, heap) => {
                // What is of the type leaves the block, and something else is made of the rest.
                let fails = self.random.percent(40);
                self.open(b, 0x02, &[], vec![if fails { any } else { t }]);
                self.expr(b, any, depth);
                b.long(0xFB, if fails { 25 } else { 24 }, &[1 | usize::from(null) << 1, 0]);
                Heap::Any.write(&mut b.out);
                heap.write(&mut b.out);
                if fails {
                    // Here it is of the type, and outside of the block it need not be.
                    self.close(b);
                    b.out.push(0x1A);
                    return self.expr(b, t, depth);
                }
                b.out.push(0x1A);
                self.expr(b, t, depth);
                self.close(b);
            }
            1 if is_of_any(self, heap) && self.random.percent(25) => {
                self.expr(b, Ty::Ref { null: true, heap }, depth);
                b.long(0xFB, if null { 23 } else { 22 }, &[]);
                heap.write(&mut b.out);
            }
            2 if heap == Heap::Any => {
                self.expr(b, Ty::Ref { null, heap: Heap::Extern }, depth);
                b.long(0xFB, 26, &[]);
            }
            3 if !null => {
                // `br_on_non_null` leaves the block with a reference that is not null.
                self.open(b, 0x02, &[], vec![t]);
                self.expr(b, Ty::Ref { null: true, heap }, depth);
                b.op(0xD6, 0);
                self.expr(b, t, depth);
                self.close(b);
            }
            4 if !null && self.random.percent(30) => {
                self.expr(b, Ty::Ref { null: true, heap }, depth);
                b.out.push(0xD4);
            }
            _ => self.new_value(b, null, heap, depth),
        }
    }

    /// A number of 32 bits that says something of a reference or of a size.
    pub fn question(&mut self, b: &mut Body, depth: usize) {
        let eq = Ty::Ref { null: true, heap: Heap::Eq };
        match self.random.below(8) {
            0 => {
                let t = self.reference_type();
                self.expr(b, t, depth);
                b.out.push(0xD1);
            }
            1 => {
                self.expr(b, eq, depth);
                self.expr(b, eq, depth);
                b.out.push(0xD3);
            }
            2 | 3 => {
                let Ty::Ref { null, heap } = self.reference_type() else { return b.i32(0) };
                let top = [Heap::Any, Heap::Func, Heap::Extern, Heap::Exn]
                    .into_iter()
                    .find(|top| self.is_heap_below(heap, *top));
                self.expr(b, Ty::Ref { null: true, heap: top.unwrap_or(heap) }, depth);
                b.long(0xFB, if null { 21 } else { 20 }, &[]);
                heap.write(&mut b.out);
            }
            4 => {
                let null = self.random_null();
                self.expr(b, Ty::Ref { null, heap: Heap::Array }, depth);
                b.long(0xFB, 15, &[]);
            }
            5 => {
                let null = self.random_null();
                self.expr(b, Ty::Ref { null, heap: Heap::I31 }, depth);
                let code = 29 + self.random.below(2) as u16;
                b.long(0xFB, code, &[]);
            }
            6 if !self.memories.is_empty() => {
                let x = self.random.below(self.memories.len());
                b.op(0x3F, x);
                if self.memories[x].is_64 {
                    b.out.push(0xA7);
                }
            }
            _ if !self.tables.is_empty() => {
                let x = self.random.below(self.tables.len());
                b.long(0xFC, 16, &[x]);
                if self.tables[x].0.is_64 {
                    b.out.push(0xA7);
                }
            }
            _ => self.leaf(b, Ty::I32),
        }
    }

    /// Mostly a type without null, since null ends a run in a trap.
    fn random_null(&mut self) -> bool {
        self.random.percent(6)
    }

    /// The fields that have a type, each with its structure or array.
    fn fields(&self, what: impl Fn(crate::binary::Field) -> bool) -> Vec<(u32, Option<usize>)> {
        let mut all = vec![];
        for (x, def) in self.defs.iter().enumerate() {
            match &def.shape {
                Shape::Struct(fields) => all.extend(
                    fields.iter().enumerate().filter(|(_, f)| what(**f)).map(|(i, _)| (x as u32, Some(i))),
                ),
                Shape::Array(field) if what(*field) => all.push((x as u32, None)),
                _ => {}
            }
        }
        all
    }

    fn field_of(&self, x: u32, i: Option<usize>) -> crate::binary::Field {
        match (&self.defs[x as usize].shape, i) {
            (Shape::Struct(fields), Some(i)) => fields[i],
            (Shape::Array(field), _) => *field,
            _ => crate::binary::Field { mutable: false, storage: crate::binary::Storage::I8 },
        }
    }

    /// The value of a field, if there is one of the type.
    pub fn field_read(&mut self, b: &mut Body, t: Ty, depth: usize) -> bool {
        let all = self.fields(|f| self.is_below(f.storage.unpacked(), t));
        if all.is_empty() {
            return false;
        }
        let (x, i) = *self.random.pick(&all);
        let null = self.random_null();
        self.expr(b, Ty::Ref { null, heap: Heap::Type(x) }, depth);
        let (_, how) = read_of(self.field_of(x, i).storage, self.random.percent(50));
        match i {
            Some(i) => b.long(0xFB, 2 + how, &[x as usize, i]),
            None => {
                self.small(b, Ty::I32, 3, depth);
                b.long(0xFB, 11 + how, &[x as usize]);
            }
        }
        true
    }

    pub fn table_read(&mut self, b: &mut Body, t: Ty, depth: usize) -> bool {
        let all: Vec<usize> =
            (0..self.tables.len()).filter(|x| self.is_below(self.tables[*x].1, t)).collect();
        if all.is_empty() {
            return false;
        }
        let x = *self.random.pick(&all);
        self.small(b, self.tables[x].0.address(), 3, depth);
        b.op(0x25, x);
        true
    }

    /// A call of a function that gives a value of the type among others.
    pub fn call_for(&mut self, b: &mut Body, t: Ty, depth: usize) {
        let all: Vec<usize> =
            (0..self.inner()).filter(|f| self.signature(self.funcs[*f]).1.last() == Some(&t)).collect();
        if all.is_empty() {
            return self.leaf(b, t);
        }
        let f = *self.random.pick(&all);
        let results = self.call(b, f, depth, false);
        // The value is on top, and those below it have to go.
        if results.len() > 1 {
            let x = b.local(t);
            b.is_set[x] = false;
            b.op(0x21, x);
            (1..results.len()).for_each(|_| b.out.push(0x1A));
            b.op(0x20, x);
        }
    }

    /// A call of a function in one of the three ways, and what it leaves on the stack. Or one that takes the place of the function that makes it.
    fn call(&mut self, b: &mut Body, f: usize, depth: usize, is_tail: bool) -> Vec<Ty> {
        let x = self.funcs[f];
        let (params, results) = self.signature(x);
        params.iter().for_each(|t| self.expr(b, *t, depth));
        let tables: Vec<usize> = (0..self.tables.len()).filter(|t| self.tables[*t].1 == FUNC).collect();
        // The code of each tail call is one behind.
        let tail = u8::from(is_tail);
        match self.random.below(4) {
            0 if !tables.is_empty() => {
                // The function is put into the table first, but for a few.
                let table = *self.random.pick(&tables);
                let address = self.tables[table].0.address();
                if self.random.percent(85) {
                    b.number(address, 0);
                    b.op(0xD2, f);
                    b.op(0x26, table);
                    b.number(address, 0);
                } else {
                    self.small(b, address, 3, depth);
                }
                b.op(0x11 + 2 * tail, x as usize);
                crate::binary::u(table as u64, &mut b.out);
            }
            1 => {
                b.op(0xD2, f);
                b.op(0x14 + tail, x as usize);
            }
            _ => b.op(0x10 + 2 * tail, f),
        }
        results
    }

    /// The code of a function of this type.
    pub fn function(&mut self, x: u32) -> Vec<u8> {
        let (params, results) = self.signature(x);
        let mut b = Body::new(params, results.clone());
        for _ in 0..self.random.below(5) {
            let t = self.value_type();
            b.local(t);
        }
        self.fuel(&mut b);
        let count = 1 + self.random.below(5);
        self.statements(&mut b, count);
        results.iter().for_each(|t| self.expr(&mut b, *t, 4));
        b.end()
    }

    pub fn statements(&mut self, b: &mut Body, most: usize) {
        for _ in 0..self.random.below(most + 1) {
            if self.budget > 0 {
                self.budget -= 1;
                self.statement(b);
            }
        }
    }

    fn statement(&mut self, b: &mut Body) {
        match self.random.below(20) {
            0..=2 if !b.locals.is_empty() => {
                let x = self.random.below(b.locals.len());
                self.expr(b, b.locals[x], 3);
                b.op(0x21, x);
                b.is_set[x] = true;
            }
            3 | 4 => {
                let all: Vec<usize> = (1..self.globals.len()).filter(|x| self.globals[*x].1).collect();
                if !all.is_empty() {
                    let x = *self.random.pick(&all);
                    self.expr(b, self.globals[x].0, 3);
                    b.op(0x24, x);
                }
            }
            5..=8 if !self.memories.is_empty() => self.on_memory(b),
            9 | 10 if !self.tables.is_empty() => self.on_table(b),
            11 | 12 => self.on_field(b),
            13 => {
                self.expr(b, Ty::I32, 2);
                self.open(b, 0x04, &[], vec![]);
                self.statements(b, 3);
                if self.random.percent(50) {
                    self.again(b, 0x05);
                    self.statements(b, 3);
                }
                self.close(b);
            }
            14 => {
                // A loop that goes on for as long as a value says so, or the counter.
                let params = self.some_types(2);
                params.iter().for_each(|t| self.expr(b, *t, 2));
                self.open(b, 0x03, &params, params.clone());
                self.fuel(b);
                self.statements(b, 3);
                self.expr(b, Ty::I32, 2);
                b.op(0x0D, 0);
                self.close(b);
                params.iter().for_each(|_| b.out.push(0x1A));
            }
            15 => self.branch(b),
            16 => {
                let f = self.random.below(self.inner());
                self.call(b, f, 2, false).iter().for_each(|_| b.out.push(0x1A));
            }
            17 if !self.tags.is_empty() && self.features.legacy => self.legacy_exception(b),
            17 if !self.tags.is_empty() => self.exception(b),
            18 => self.choice(b),
            _ => {
                let t = self.value_type();
                self.expr(b, t, 4);
                b.out.push(0x1A);
            }
        }
    }

    /// What chooses where a block goes on: a number, whether a reference is null, or nothing, with code behind it that nobody reaches.
    fn choice(&mut self, b: &mut Body) {
        self.open(b, 0x02, &[], vec![]);
        match self.random.below(4) {
            0 | 1 => {
                self.open(b, 0x02, &[], vec![]);
                self.expr(b, Ty::I32, 2);
                b.out.extend([0x0E, 2, 0, 1, 0]);
                self.close(b);
            }
            2 => {
                let Ty::Ref { heap, .. } = self.reference_type() else { return };
                self.expr(b, Ty::Ref { null: true, heap }, 2);
                b.op(0xD5, 0);
                b.out.push(0x1A);
            }
            _ => {
                // An operator without its operands is valid there.
                b.op(0x0C, 0);
                let op = self.random.pick(&self.operators).clone();
                b.out.extend(&op.code);
                if op.lanes > 0 {
                    b.out.push(0);
                }
                b.out.push(0x1A);
            }
        }
        self.statements(b, 2);
        self.close(b);
    }

    /// A branch under a condition, or now and then one without. It can leave the function, too, and so can a call in the place of the function.
    fn branch(&mut self, b: &mut Body) {
        let results = b.labels[0].clone();
        let same: Vec<usize> =
            (0..self.inner()).filter(|f| self.signature(self.funcs[*f]).1 == results).collect();
        match self.random.below(8) {
            6 => {
                self.expr(b, Ty::I32, 2);
                self.open(b, 0x04, &[], vec![]);
                results.iter().for_each(|t| self.expr(b, *t, 2));
                b.out.push(0x0F);
                return self.close(b);
            }
            7 if !same.is_empty() => {
                let f = *self.random.pick(&same);
                self.expr(b, Ty::I32, 2);
                self.open(b, 0x04, &[], vec![]);
                self.call(b, f, 2, true);
                return self.close(b);
            }
            _ => {}
        }
        let l = self.random.below(b.labels.len());
        let types = b.labels[b.labels.len() - 1 - l].clone();
        types.iter().for_each(|t| self.expr(b, *t, 2));
        match self.random.percent(88) {
            true => {
                self.expr(b, Ty::I32, 2);
                b.op(0x0D, l);
                types.iter().for_each(|_| b.out.push(0x1A));
            }
            false => b.op(0x0C, l),
        }
    }

    fn on_memory(&mut self, b: &mut Body) {
        const STORES: &[(Ty, u8, u8)] = &[
            (Ty::I32, 0x36, 2),
            (Ty::I32, 0x3A, 0),
            (Ty::I32, 0x3B, 1),
            (Ty::I64, 0x37, 3),
            (Ty::I64, 0x3C, 0),
            (Ty::I64, 0x3D, 1),
            (Ty::I64, 0x3E, 2),
            (Ty::F32, 0x38, 2),
            (Ty::F64, 0x39, 3),
        ];
        let x = self.random.below(self.memories.len());
        if self.features.threads && self.random.percent(40) {
            return self.atomic_statement(b);
        }
        let address = self.memories[x].address();
        match self.random.below(12) {
            0 => {
                self.small(b, address, 0xFFFF, 1);
                self.expr(b, Ty::I32, 1);
                self.small(b, address, 0x1F, 1);
                b.long(0xFC, 11, &[x]);
            }
            1 | 2 => {
                let y = self.random.below(self.memories.len());
                let other = self.memories[y].address();
                self.small(b, address, 0xFF, 1);
                self.small(b, other, 0xFF, 1);
                self.small(
                    b,
                    if address == Ty::I64 && other == Ty::I64 { Ty::I64 } else { Ty::I32 },
                    0x3F,
                    1,
                );
                b.long(0xFC, 10, &[x, y]);
            }
            3 if !self.datas.is_empty() => {
                let y = self.random.below(self.datas.len());
                self.small(b, address, 0xFFFF, 1);
                self.small(b, Ty::I32, 7, 1);
                self.small(b, Ty::I32, 7, 1);
                b.long(0xFC, 8, &[y, x]);
                if self.random.percent(10) {
                    b.long(0xFC, 9, &[y]);
                }
            }
            4 => {
                self.small(b, address, 3, 1);
                b.op(0x40, x);
                b.out.push(0x1A);
            }
            5 => {
                self.small(b, address, 0xFFFF, 1);
                self.expr(b, Ty::V128, 3);
                match self.random.percent(50) {
                    true => {
                        b.long(0xFD, 11, &[]);
                        self.place(b, x, 4);
                    }
                    false => {
                        let size = self.random.below(4);
                        b.long(0xFD, 88 + size as u16, &[]);
                        self.place(b, x, size as u8);
                        let lane = self.random.below(16 >> size);
                        b.out.push(lane as u8);
                    }
                }
            }
            _ => {
                let (t, code, natural) = *self.random.pick(STORES);
                self.small(b, address, 0xFFFF, 1);
                self.expr(b, t, 3);
                b.out.push(code);
                self.place(b, x, natural);
            }
        }
    }

    fn on_table(&mut self, b: &mut Body) {
        let x = self.random.below(self.tables.len());
        let (room, t) = self.tables[x];
        let address = room.address();
        match self.random.below(8) {
            0 => {
                self.small(b, address, 7, 1);
                self.expr(b, t, 1);
                self.small(b, address, 3, 1);
                b.long(0xFC, 17, &[x]);
            }
            1 => {
                let others: Vec<usize> =
                    (0..self.tables.len()).filter(|y| self.is_below(self.tables[*y].1, t)).collect();
                let y = *self.random.pick(&others);
                let other = self.tables[y].0.address();
                self.small(b, address, 3, 1);
                self.small(b, other, 3, 1);
                self.small(b, if address == Ty::I64 && other == Ty::I64 { Ty::I64 } else { Ty::I32 }, 3, 1);
                b.long(0xFC, 14, &[x, y]);
            }
            2 if !self.elems.is_empty() && self.is_below(self.elems[0].0, t) => {
                let y = self.random.below(self.elems.len());
                self.small(b, address, 3, 1);
                self.small(b, Ty::I32, 3, 1);
                self.small(b, Ty::I32, 3, 1);
                b.long(0xFC, 12, &[y, x]);
                if self.random.percent(10) {
                    b.long(0xFC, 13, &[y]);
                }
            }
            3 => {
                self.expr(b, t, 1);
                self.small(b, address, 7, 1);
                b.long(0xFC, 15, &[x]);
                b.out.push(0x1A);
            }
            _ => {
                self.small(b, address, 7, 1);
                self.expr(b, t, 3);
                b.op(0x26, x);
            }
        }
    }

    /// A change of a structure or an array.
    fn on_field(&mut self, b: &mut Body) {
        let all = self.fields(|f| f.mutable);
        if all.is_empty() {
            return;
        }
        let (x, i) = *self.random.pick(&all);
        let i_ = x as usize;
        let storage = self.field_of(x, i).storage;
        let null = self.random_null();
        self.expr(b, Ty::Ref { null, heap: Heap::Type(x) }, 2);
        if let Some(i) = i {
            self.expr(b, storage.unpacked(), 2);
            return b.long(0xFB, 5, &[i_, i]);
        }
        self.small(b, Ty::I32, 3, 1);
        match self.random.below(6) {
            0 => {
                self.expr(b, storage.unpacked(), 1);
                self.small(b, Ty::I32, 3, 1);
                b.long(0xFB, 16, &[i_]);
            }
            1 => {
                self.expr(b, Ty::Ref { null, heap: Heap::Type(x) }, 2);
                self.small(b, Ty::I32, 3, 1);
                self.small(b, Ty::I32, 1, 1);
                b.long(0xFB, 17, &[i_, i_]);
            }
            2 if !storage.unpacked().is_ref() && !self.datas.is_empty() => {
                let y = self.random.below(self.datas.len());
                self.small(b, Ty::I32, 3, 1);
                self.small(b, Ty::I32, 1, 1);
                b.long(0xFB, 18, &[i_, y]);
            }
            _ => {
                self.expr(b, storage.unpacked(), 2);
                b.long(0xFB, 14, &[i_]);
            }
        }
    }

    /// Statements in which something may be thrown, and a clause that catches it, or not.
    fn exception(&mut self, b: &mut Body) {
        let caught = self.random.below(self.tags.len());
        let thrown = if self.random.percent(75) { caught } else { self.random.below(self.tags.len()) };
        let kind = self.random.below(4);
        let exn = Ty::Ref { null: false, heap: Heap::Exn };
        let mut types = if kind < 2 { self.signature(self.tags[caught]).0 } else { vec![] };
        if kind % 2 == 1 {
            types.push(exn);
        }
        // Around the block that a clause leads to is one that is left when nothing was thrown.
        self.open(b, 0x02, &[], vec![]);
        self.open(b, 0x02, &[], types.clone());
        self.open(b, 0x1F, &[], vec![]);
        // The clauses come behind the type of the block, and their labels are outside of it.
        b.out.extend([1, kind as u8]);
        if kind < 2 {
            crate::binary::u(caught as u64, &mut b.out);
        }
        b.out.push(0);
        self.statements(b, 2);
        self.throw_if(b, thrown);
        self.close(b);
        b.op(0x0C, 1);
        self.close(b);
        if kind % 2 == 1 && self.random.percent(15) {
            b.out.push(0x0A);
        } else {
            types.iter().for_each(|_| b.out.push(0x1A));
        }
        self.close(b);
    }

    /// An exception with this tag, under a condition.
    pub fn throw_if(&mut self, b: &mut Body, tag: usize) {
        self.expr(b, Ty::I32, 2);
        self.open(b, 0x04, &[], vec![]);
        self.signature(self.tags[tag]).0.iter().for_each(|t| self.expr(b, *t, 2));
        b.op(0x08, tag);
        self.close(b);
    }

    /// A function for JavaScript in front of another one: it takes and gives integers, and fills the counter.
    pub fn exported(&mut self, f: usize) -> (u32, Vec<u8>, Vec<Ty>) {
        let (params, results) = self.signature(self.funcs[f]);
        let own: Vec<Ty> = params
            .iter()
            .filter(|t| !t.is_ref())
            .map(|t| if matches!(t, Ty::I32 | Ty::F32) { Ty::I32 } else { Ty::I64 })
            .collect();
        let mut b = Body::new(own.clone(), vec![]);
        b.i32(FUEL);
        b.op(0x24, 0);
        let mut x = 0;
        for t in &params {
            if t.is_ref() {
                self.leaf(&mut b, *t);
                continue;
            }
            b.op(0x20, x);
            x += 1;
            match t {
                Ty::F32 => b.out.push(0xBE),
                Ty::F64 => b.out.push(0xBF),
                Ty::V128 => b.long(0xFD, 18, &[]),
                _ => {}
            }
        }
        b.op(0x10, f);
        let kept: Vec<usize> = results.iter().map(|t| b.local(*t)).collect();
        kept.iter().rev().for_each(|x| b.op(0x21, *x));
        let mut given = vec![];
        results.iter().zip(kept).for_each(|(t, x)| self.shown(&mut b, *t, &|b| b.op(0x20, x), &mut given));
        (self.function_type(own.clone(), given), b.end(), own)
    }

    /// A value as integers that JavaScript can look at.
    fn shown(&mut self, b: &mut Body, t: Ty, get: &dyn Fn(&mut Body), given: &mut Vec<Ty>) {
        get(b);
        match t {
            Ty::I32 | Ty::I64 => given.push(t),
            Ty::F32 => {
                b.out.push(0xBC);
                given.push(Ty::I32);
            }
            Ty::F64 => {
                b.out.push(0xBD);
                given.push(Ty::I64);
            }
            Ty::V128 => {
                b.long(0xFD, 29, &[0]);
                get(b);
                b.long(0xFD, 29, &[1]);
                given.extend([Ty::I64, Ty::I64]);
            }
            Ty::Ref { heap, .. } => {
                b.out.push(0xD1);
                given.push(Ty::I32);
                if is_of_any(self, heap) {
                    for kind in [Heap::I31, Heap::Struct, Heap::Array] {
                        get(b);
                        b.long(0xFB, 20, &[]);
                        kind.write(&mut b.out);
                        given.push(Ty::I32);
                    }
                }
            }
        }
    }

    /// The function that gives what the globals have.
    pub fn state(&mut self) -> (u32, Vec<u8>) {
        let mut b = Body::new(vec![], vec![]);
        let mut given = vec![];
        for x in 1..self.globals.len() {
            let t = self.globals[x].0;
            self.shown(&mut b, t, &|b| b.op(0x23, x), &mut given);
        }
        (self.function_type(vec![], given), b.end())
    }
}
