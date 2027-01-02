# Fragments that end in the middle

**Clause**: the Rust Reference 1.101.0, macro.decl.transcription.intro and macro.decl.transcription.lookahead; the FLS of Dec 18 2026, fls_3qzes4lr8yuv.

**What the texts say.** The Reference tries each rule in turn and takes the first that matches. The FLS says: “It is a static error if matching a candidate macro matcher fails while parsing into a metavariable and having consumed at least one token while parsing the metavariable.” So whether a later rule is tried depends on how far the reading of a fragment goes before it fails, and neither text says when a reading fails and when it only ends.

**What `rustc` 1.101.0 does.** It goes on as long as a token can go on, and what begins there has to come to its end:

| Program, with `$x:expr` in the first rule | Answer |
|---|---|
| `m!(a +)`, and a rule `(a +)` behind | refused: “expected expression, found end of macro arguments” |
| `m!(a ! b)`, `m!(a .)`, `m!(if a {} else)`, `m!(x < y > z)` | refused, with such a rule behind, too |
| `m!(a ? b)`, `m!(a => b)`, `m!(a .. b .. c)`, `m!(return ;)` | the later rule is taken: the expression ends in front of what can’t go on |
| `m!(& raw x)` | the later rule is taken |

| Program, with another kind | Answer |
|---|---|
| `$x:ty` on `A(1)`, `fn() ->`; `$x:path` on `a::`; `$x:pat` on `a \|`; `$x:meta` on `a =`; `$x:stmt` on `union x` | refused |
| `$x:ty` on `A +`; `$x:pat_param` on `a \|`; `$x:meta` on `a b` | the later rule is taken |
| `$x:vis` on `pub(a)` | `pub` is matched, and the later rule is tried for the rest |
| `$x:vis` on `pub(in)` | refused |

**What the transcription does.** The same by one rule: a fragment is refused if a way went on behind the longest one that matches and broke off there (`Fragment.take` in `Rust/Macro/Match.lean`, with `Memo.furthest` of `Rust/Syntax/Parse.lean`). Two places have a line of their own. Ranges and comparisons “require parentheses” to stand in one another by expr.precedence; `rustc` ends a fragment in front of a second `..`, and refuses one in front of a second comparison. And `pub` is a visibility whatever stands in the parentheses behind it, but for `in`.

**Known elsewhere.** Not searched yet.
