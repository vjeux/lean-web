//! Constant expressions, and what a module has before anything runs: the values that its globals and tables begin with, and the segments that are written
//! when it is instantiated.

use super::code::zero;
use super::writing::Parts;
use super::{FUEL, FUNC, Gen, Room};
use crate::binary::{Heap, Shape, Ty, s, u};

impl Gen<'_> {
    /// Globals and tables of its own, each with what it begins with.
    pub fn beginnings(&mut self, parts: &mut Parts) {
        let imported = self.globals.len();
        if imported == 0 {
            let mut fuel = vec![0x41];
            s(i64::from(FUEL), &mut fuel);
            self.globals.push((Ty::I32, true));
            parts.globals.push(fuel);
        }
        for _ in 0..self.random.below(5) {
            let mut t = self.value_type();
            let mut value = vec![];
            if !self.constant(t, self.globals.len(), 2, &mut value) {
                t = Ty::I64;
                self.constant(t, 0, 0, &mut value);
            }
            self.globals.push((t, !self.random.percent(20)));
            parts.globals.push(value);
        }
        for _ in 0..self.random.below(4) {
            let min = 1 + self.random.below(12) as u64;
            let (is_64, max) = (self.random.percent(25), Some(min + self.random.below(8) as u64));
            let mut t = if self.random.percent(60) { FUNC } else { self.reference_type() };
            // A table only knows the globals that are imported.
            let mut value = vec![];
            let says_so = !t.has_default() || self.random.below(4) == 3;
            let is_there = says_so && self.constant(t, imported, 1, &mut value);
            if !is_there && !t.has_default() {
                t = FUNC;
            }
            self.tables.push((Room { is_64, is_shared: false, min, max }, t));
            parts.tables.push(is_there.then_some(value));
        }
    }

    /// Segments that are written into a memory or a table before anything else. No code knows them, since they are gone when it runs.
    pub fn active(&mut self, parts: &mut Parts) {
        for x in 0..self.memories.len() {
            if self.random.below(4) == 3 {
                let bytes = (0..self.random.below(24)).map(|_| self.random.next() as u8).collect();
                let offset = self.offset(self.memories[x].address(), 60_000);
                parts.active_datas.push((x, offset, bytes));
            }
        }
        for x in 0..self.tables.len() {
            let (room, t) = self.tables[x];
            if self.is_below(FUNC, t) && self.random.below(4) == 3 {
                let offset = self.offset(room.address(), 6);
                let entries = self.entries(6);
                parts.active_elems.push((x, offset, entries));
            }
        }
    }

    /// Where a segment goes: mostly below this place, and now and then anywhere.
    fn offset(&mut self, address: Ty, end: usize) -> Vec<u8> {
        let mut out = vec![];
        if self.random.below(20) == 19 {
            self.constant(address, self.globals.len(), 1, &mut out);
        } else {
            out.push(if address == Ty::I64 { 0x42 } else { 0x41 });
            s(self.random.below(end) as i64, &mut out);
        }
        out
    }

    /// A constant expression without its end, which may use the first so many globals. It is false, and nothing is written, where the type has no constant.
    fn constant(&mut self, t: Ty, globals: usize, depth: usize, out: &mut Vec<u8>) -> bool {
        let is_known = |x: &usize| !self.globals[*x].1 && self.is_below(self.globals[*x].0, t);
        let known: Vec<usize> = (0..globals).filter(is_known).collect();
        if !known.is_empty() && self.random.below(4) == 3 {
            out.push(0x23);
            u(*self.random.pick(&known) as u64, out);
            return true;
        }
        let is_sum = depth > 0 && matches!(t, Ty::I32 | Ty::I64) && self.random.below(4) == 3;
        match t {
            Ty::I32 | Ty::I64 if is_sum => {
                self.constant(t, globals, depth - 1, out);
                self.constant(t, globals, depth - 1, out);
                out.push(if t == Ty::I32 { 0x6A } else { 0x7C } + self.random.below(3) as u8);
            }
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
                out.extend((self.random.bits() as u32).to_le_bytes());
            }
            Ty::F64 => {
                out.push(0x44);
                out.extend(self.random.bits().to_le_bytes());
            }
            Ty::V128 => {
                out.extend([0xFD, 12]);
                out.extend(self.random.bits().to_le_bytes());
                out.extend(self.random.bits().to_le_bytes());
            }
            Ty::Ref { null, heap } => {
                if null && (depth == 0 || self.random.below(3) == 0) {
                    zero(t, out);
                    return true;
                }
                let before = out.len();
                if !self.constant_new(heap, globals, depth.saturating_sub(1), out) {
                    out.truncate(before);
                    if null {
                        zero(t, out);
                    }
                    return null;
                }
            }
        }
        true
    }

    /// Something new that a constant can be: it is never null. Where it is false, a part of it may be written.
    fn constant_new(&mut self, heap: Heap, globals: usize, depth: usize, out: &mut Vec<u8>) -> bool {
        match heap {
            Heap::I31 => {
                self.constant(Ty::I32, globals, 0, out);
                out.extend([0xFB, 28]);
                true
            }
            Heap::Any | Heap::Eq | Heap::Struct | Heap::Array => {
                let is_kind = |x: &u32| self.is_heap_below(Heap::Type(*x), heap);
                let all: Vec<u32> = (0..self.defs.len() as u32).filter(is_kind).collect();
                let can_be_i31 = matches!(heap, Heap::Any | Heap::Eq);
                if can_be_i31 && (all.is_empty() || self.random.percent(40)) {
                    return self.constant_new(Heap::I31, globals, depth, out);
                }
                !all.is_empty() && {
                    let x = *self.random.pick(&all);
                    self.constant_new(Heap::Type(x), globals, depth, out)
                }
            }
            Heap::Func => {
                out.push(0xD2);
                u(self.random.below(self.inner) as u64, out);
                true
            }
            Heap::Extern => {
                // What is converted is null where its type says that it can be.
                let is_whole = self.constant(Ty::Ref { null: false, heap: Heap::Any }, globals, depth, out);
                out.extend([0xFB, 27]);
                is_whole
            }
            Heap::Type(x) => self.constant_defined(x, globals, depth, out),
            _ => false,
        }
    }

    fn constant_defined(&mut self, x: u32, globals: usize, depth: usize, out: &mut Vec<u8>) -> bool {
        let gc = |code: u8, out: &mut Vec<u8>| {
            out.extend([0xFB, code]);
            u(u64::from(x), out);
        };
        match self.defs[x as usize].shape.clone() {
            Shape::Struct(fields) => {
                let types: Vec<Ty> = fields.iter().map(|f| f.storage.unpacked()).collect();
                if types.iter().all(|t| t.has_default()) && self.random.percent(50) {
                    gc(1, out);
                    return true;
                }
                let is_whole = types.iter().all(|t| self.constant(*t, globals, depth, out));
                gc(0, out);
                is_whole
            }
            Shape::Array(field) => {
                let t = field.storage.unpacked();
                let length = self.random.below(6);
                match self.random.below(3) {
                    0 if t.has_default() => {
                        out.extend([0x41, length as u8]);
                        gc(7, out);
                        true
                    }
                    1 => {
                        let is_whole = self.constant(t, globals, depth, out);
                        out.extend([0x41, length as u8]);
                        gc(6, out);
                        is_whole
                    }
                    _ => {
                        let is_whole = (0..length).all(|_| self.constant(t, globals, depth, out));
                        gc(8, out);
                        u(length as u64, out);
                        is_whole
                    }
                }
            }
            Shape::Func(..) => {
                let all: Vec<usize> = (0..self.inner).filter(|f| self.funcs[*f] == x).collect();
                if !all.is_empty() {
                    out.push(0xD2);
                    u(*self.random.pick(&all) as u64, out);
                }
                !all.is_empty()
            }
        }
    }
}
