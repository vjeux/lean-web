# Ranges that are open on one side, in slice patterns

**Clause**: the Rust Reference 1.101.0, patterns.slice.restriction beside patterns.range.constraint-slice.

**What the text says.** “Within a slice, a range pattern without both lower and upper bound must be enclosed in parentheses, as in `(a..)`, to clarify it is intended to match against a single slice element.” Of the other rule’s words only the range that has no upper bound is forbidden: “RangeFromPattern cannot be used as a top-level pattern for subpatterns in slice patterns.”

**What `rustc` 1.101.0 does.** It refuses what the second rule forbids, and more where a name stands in front.

| Program | Answer |
|---|---|
| `[1.., _]` | E0658: “`X..` patterns in slices are experimental” |
| `[a @ 1.., _]` | E0658 |
| `[..1, _]`, `[..=1, _]`, `[a @ ..1, _]` | taken |
| `[(1..), _]`, `[1.. \| 0, _]`, `[(1.., 2), _]` | taken |
| `[1..3, _]` | taken |

**What the transcription does.** The same (`itemsIn` in `Rust/Written/Patterns.lean`): `[a @ 1.., _]` breaks patterns.slice.restriction, and a range without a lower bound is taken.

**Known elsewhere.** Not searched yet.
