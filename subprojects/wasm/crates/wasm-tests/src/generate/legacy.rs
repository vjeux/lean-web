//! The legacy instructions for exceptions: `try` with its clauses, `delegate` and `rethrow`.

use super::Gen;
use super::code::Body;
use crate::binary::Ty;

const TRY: u8 = 0x06;
const CATCH: u8 = 0x07;
const RETHROW: u8 = 0x09;
const DELEGATE: u8 = 0x18;
const CATCH_ALL: u8 = 0x19;

impl Gen<'_> {
    /// Statements in which something may be thrown, and clauses that catch it, or a block further out that has them.
    pub fn legacy_exception(&mut self, b: &mut Body) {
        let caught = self.random.below(self.tags.len());
        let thrown = if self.random.percent(75) { caught } else { self.random.below(self.tags.len()) };
        self.open(b, TRY, &[], vec![]);
        self.statements(b, 2);
        self.throw_if(b, thrown);
        let kind = self.random.below(6);
        if kind == 5 {
            // Its label is counted from outside of the block. The last one is the function, so that the exception goes to who called it.
            self.leave(b);
            b.op(DELEGATE, self.random.below(b.labels.len()));
            return;
        }
        if kind != 4 {
            self.again(b, CATCH);
            crate::binary::u(caught as u64, &mut b.out);
            let params = self.signature(self.tags[caught]).0;
            params.iter().for_each(|_| b.out.push(0x1A));
            self.clause(b);
        }
        if kind % 2 == 0 {
            self.again(b, CATCH_ALL);
            self.clause(b);
        }
        self.close(b);
    }

    /// What a clause does, which can throw its exception again.
    fn clause(&mut self, b: &mut Body) {
        self.statements(b, 2);
        if self.random.percent(30) {
            self.expr(b, Ty::I32, 2);
            self.open(b, 0x04, &[], vec![]);
            b.op(RETHROW, 1);
            self.close(b);
        }
    }
}
