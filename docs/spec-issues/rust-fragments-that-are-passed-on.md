# What a macro may do with what another one has matched

**Clause**: the Rust Reference 1.101.0, macro.decl.transcription.fragment; the FLS of Dec 18 2026, its section on macro matching.

**What the text says.** “When forwarding a matched fragment to another macro-by-example, matchers in the second macro will see an opaque AST of the fragment type. The second macro can’t use literal tokens to match the fragments in the matcher, only a fragment specifier of the same type. The `ident`, `lifetime`, and `tt` fragment types are an exception, and can be matched by literal tokens.”

**What `rustc` 1.101.0 does.** More than that: a fragment of one kind is taken by several others. Asked with `macro_rules! a { ($x:<one>) => { b!{$x} } } macro_rules! b { ($y:<other>) => {} }` for every pair:

| Matched as | Taken by |
|---|---|
| `block` | `block`, `expr`, `expr_2021`, `stmt`, `tt` |
| `expr`, `expr_2021`, `literal` | `expr`, `expr_2021`, `stmt`, `tt`; `pat` and `pat_param`, and there whatever the expression is; `literal`, where it is a literal or one with a minus in front |
| `item` | `item`, `stmt`, `tt` |
| `meta` | `meta`, `tt` |
| `pat`, `pat_param` | `pat`, `pat_param`, `tt` |
| `path` | `path`, `expr`, `expr_2021`, `pat`, `pat_param`, `stmt`, `tt`, `ty`; `meta`, where it has no generic arguments |
| `stmt` | `stmt`, `tt` |
| `ty` | `ty`, `tt`; `path`, where the type is one; `meta`, where it is one without generic arguments |
| `vis` with something in it | `vis`, `tt` |
| `vis` with nothing in it | nothing, like no token at all |
| `ident`, `lifetime`, `tt` | whatever takes their tokens |

Where a specifier is tried on a fragment and doesn’t fit it, the invocation is refused, and no later rule is tried: so it is for `item` and `stmt` on all that they don’t take, for `block` on an expression, for `path` and `meta` on an expression, a pattern, a statement or a type that is no path, and for `pat` on a type and a `meta`. Everywhere else the next rule comes.

What is passed on is not done with either: `$x + 1` is matched by `$y:expr` as a whole. Attributes read some fragments again:

| Where | What is read again |
|---|---|
| the predicate of `cfg`, `cfg_attr`, `cfg!` and `cfg_select!` | a `meta`, a `path`, a `ty` that is a path, and an `expr` or a `literal` |
| `#[$x]`, and the lists of other attributes | a `meta`, a `path`, a `ty` that is a path, and an `expr` or a `literal` that is a literal |
| `extern $x fn`, `extern $x {}` | a `literal` or an `expr` that is a string |

A path with generic arguments is none there. In a pattern an expression has to be a literal, `a * b` with `$a` for `1 + 2` is `(1 + 2) * b`, and `struct` in front of a `ty` fragment is refused, for a type is no name.

**What the transcription does.** The table, asked again for all 225 pairs on Jan 2 2027 (`pairs-<kind>-as-<kind>` in `tests/programs/macros.txt`), as `Fragment.isTriedOn` and `Fragment.keeps` in `Rust/Macro/Match.lean`, and `mayTake` and `takes` in `Rust/Syntax/Words.lean` for the productions.

**Known elsewhere.** Not searched yet.
