# `break` in the condition of a loop

**Clause**: the Rust Reference 1.101.0, expr.loop.break.value, expr.loop.break.label, expr.loop.continue.in-loop-only, and the example of names.scopes.loop-label.scope.

**What the text says.** “A `break` expression is only permitted in the body of a loop”, and it “is normally associated with the innermost `loop`, `for` or `while` loop enclosing the `break` expression”. The condition of a `while` loop is not its body, so by the first sentence `while break {} {}` is no program, and in `loop { while { break; } {} }` the innermost loop whose body it is in is the outer one. But `'a: while break 'a {}` is an example of the text, which says that it’s a loop that doesn’t run.

**What `rustc` 1.101.0 does.** In the condition of a `while` loop a `break` or a `continue` needs a label.

| Program | Answer |
|---|---|
| `while break {}`, `while let Some(_) = { break; None::<u8> } {}` | E0590: no label in the condition of a `while` loop |
| `loop { while { break; } {} }`, `loop { while { continue; } {} }` | E0590 too, and not the outer loop |
| `'a: while break 'a {}`, `'a: while { continue 'a; } {}`, `'a: loop { while { break 'a; } {} }` | taken |
| `while loop { break true; } {}` | taken: the inner loop |
| `loop { for _ in { break; 0..1 } {} }` | taken: the outer loop |
| `loop { if { break; true } {} }` | taken |

**What the transcription does.** The same, and it refuses by the name expr.loop.break.label (`Rib.condition` and `loop?` in `Rust/Written/Scope.lean`).

**Known elsewhere.** Not searched yet.
