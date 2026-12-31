//! Atomic instructions, of the threads proposal. One thread runs them, so what others would see of them is not compared.

use super::Gen;
use super::code::Body;
use crate::binary::{Ty, u};

/// The types and widths that each kind of access has, in the order of the codes: how often one byte is doubled.
const WIDTHS: [(Ty, u8); 7] =
    [(Ty::I32, 2), (Ty::I64, 3), (Ty::I32, 0), (Ty::I32, 1), (Ty::I64, 0), (Ty::I64, 1), (Ty::I64, 2)];

/// The first code of the loads, and of the stores behind them. Six operators that change a number follow, and a comparison with an exchange.
const FIRST: usize = 16;
const STORE: usize = 1;
const CHANGE: usize = 2;
const EXCHANGE: usize = 8;

impl Gen<'_> {
    /// An address that is a multiple of eight, but for a few.
    fn aligned(&mut self, b: &mut Body, memory: usize, depth: usize) {
        let address = self.memories[memory].address();
        if self.random.percent(5) {
            self.expr(b, address, depth)
        } else {
            self.bounded(b, address, 0xFFF8, depth)
        }
    }

    /// The code, and what it says of its place: the alignment is always the width.
    fn atomic_code(&mut self, b: &mut Body, code: usize, memory: usize, width: u8) {
        b.out.extend([0xFE, code as u8]);
        b.out.push(if memory == 0 { width } else { width | 0x40 });
        if memory != 0 {
            u(memory as u64, &mut b.out);
        }
        let offset = match self.random.below(30) {
            0..=25 => self.random.below(4) * 8,
            26 | 27 => self.random.below(8),
            _ => 65_528 + self.random.below(2) * 8,
        };
        u(offset as u64, &mut b.out);
    }

    /// An access that gives a number: what was there before, or what a wait or a wake-up says.
    pub fn atomic(&mut self, b: &mut Body, t: Ty, depth: usize) {
        let memory = self.random.below(self.memories.len());
        self.aligned(b, memory, depth);
        if t == Ty::I32 && self.random.below(12) == 11 {
            return self.wait_or_notify(b, memory, depth);
        }
        let all: Vec<usize> = (0..WIDTHS.len()).filter(|i| WIDTHS[*i].0 == t).collect();
        let i = *self.random.pick(&all);
        let kind = match self.random.below(9) {
            0 | 1 => 0,
            n @ 2..=7 => n - 2 + CHANGE,
            _ => EXCHANGE,
        };
        if kind != 0 {
            self.expr(b, t, depth);
        }
        if kind == EXCHANGE {
            // What is there is mostly zero, or what somebody has written.
            self.expr(b, t, depth);
        }
        self.atomic_code(b, FIRST + 7 * kind + i, memory, WIDTHS[i].1);
    }

    /// Nobody else is there, so nobody is woken, and a wait ends when its time is over. It has an end, and a short time.
    fn wait_or_notify(&mut self, b: &mut Body, memory: usize, depth: usize) {
        match self.random.below(3) {
            0 => {
                self.expr(b, Ty::I32, depth);
                self.atomic_code(b, 0, memory, 2);
            }
            n => {
                let (t, width) = if n == 1 { (Ty::I32, 2) } else { (Ty::I64, 3) };
                self.expr(b, t, depth);
                b.number(Ty::I64, self.random.below(2_000) as u64);
                self.atomic_code(b, n, memory, width);
            }
        }
    }

    /// A store, or a fence.
    pub fn atomic_statement(&mut self, b: &mut Body) {
        if self.random.below(10) == 9 {
            return b.out.extend([0xFE, 3, 0]);
        }
        let memory = self.random.below(self.memories.len());
        let i = self.random.below(WIDTHS.len());
        let (t, width) = WIDTHS[i];
        self.aligned(b, memory, 1);
        self.expr(b, t, 2);
        self.atomic_code(b, FIRST + 7 * STORE + i, memory, width);
    }
}
