# The `where` clause behind the type of an alias

**Clause**: the Rust Reference 1.101.0, items.type.deprecated and the grammar of `TypeAlias`.

**What the text says.** The grammar has two places for the clause: `type A<T> where T: Copy = Vec<T>;` and `type A<T> = Vec<T> where T: Copy;`. “Where clauses before the equals sign on a type alias in a trait impl … are deprecated. Where clauses after the equals sign … are preferred.” Of an alias that is no associated type it says nothing.

**What `rustc` 1.101.0 does.** There it is the other way round.

| Program | Answer |
|---|---|
| `type A<T> where T: Copy = Vec<T>;` | taken |
| `type A<T> = Vec<T> where T: Copy;` | refused: “where clauses are not allowed after the type for type aliases” |
| `impl T for S { type A<U> = U where U: Copy; }`, and with the clause in front of `=`, or with one in each place | taken |

**What the transcription does.** The same, and it refuses by the name items.type.deprecated (`wrongForm` in `Rust/Written/Forms.lean`).

**Known elsewhere.** Not searched yet.
