# Plan: Rust

Lane: rust. Each piece names the requirements that it serves, and is handed over with the counts of `cargo xtask coverage Rust`. What a text has as a form is read by a program, printed back and generated; then its sentences are written, chapter by chapter in the order of the Reference, each from its own words and with its mark in the same commit (spec 073 DEC-9); the suites come when no unit is left.

## Order of work

| | Piece | Serves | State |
|---|---|---|---|
| 1 | **The two readers**, with the count of everything by its form; both grammars, the lists of undefined behavior and the tables as Lean | FR1, FR2, FR5 | done, but for the tables that nothing reads yet |
| 2 | **Lexical structure**: the grammar of the lexer as it stands, with identifiers, literals and their escapes | FR6, FR7 | done: every sentence of the introduction, the notation and the chapters from `input-format` to `tokens` has its mark, and what an edition or a weak keyword changes is in the Lean; the grammar of the FLS is to run on the same files |
| 3 | **Syntax**: the grammar over tokens, precedence, and trees with types | FR7 | the grammar of the Reference runs over tokens, with the forms of the features that only the library has; it reads 1,044 of the 1,045 files of `core`, `alloc` and `std` |
| 4 | **Macros, `cfg` and attributes** | FR8 | macros by example are written from their sentences, with an example on either side of each (`suite rust/examples`); `cfg`, `cfg_select!` and the built-in derives are written, and so is what each built-in attribute may have and where it may stand; every macro of the library is expanded, those in bodies and types too; a crate of procedural macros is held to what its attributes ask for, and its macros run where the machine has what they call: for those that format and parse strings it lacks the types and values of the library. To come are the rules that need types |
| 5 | **Names**: namespaces, scopes, preludes, paths, `use`, visibility | FR9 | modules, imports, preludes and visibility are written, and so are the names, lifetimes and labels in signatures and bodies: all 6,830 imports of the library lead somewhere, and so does every name in its 75,730 items; what only types can tell is to come, such as the fields, methods and associated items |
| 6 | **Types and traits**: items, generics, implementations, bounds, coercions, methods, closures, layout | FR10, FR15 | |
| 7 | **Patterns, statements and expressions** on the machine: memory, places, values, temporaries | FR3, FR12 | |
| 8 | **Borrows, moves and what must be initialized** | FR4, FR11 | |
| 9 | **Destructors and panics**: scopes, temporaries, unwinding | FR12, FR13 | |
| 10 | **Constants**, with what a const context refuses | FR14 | |
| 11 | **Unsafe code**: provenance, validity, unions, foreign functions, `asm!`, threads and atomics | FR4, FR5, FR16, FR19 | |
| 12 | **The library**: the intrinsics and what the compiler knows by name, then `core`, `alloc` and `std` from their source | FR17, FR18 | |
| 13 | **Suites and comparisons** | FR21 | |

Theorems (FR20) come with the definitions that they are about, and the one about safe programs begins with piece 7: it is stated for what there is then, and grows with it.

## The libraries

- `Rust`: everything that the texts say. `Rust.Gen` is generated. `Rust.Run` has the program that answers the suites.
- `Atomics`, which the lane of C and C++ has in its folder: the order of events (DEC-6).
- `Unicode`, for identifiers.

## How the texts are read

- **The Reference** is Markdown with a rule's name on a line of its own in front of what it says. `rust-texts` (`crates/rust-texts`) reads a page into blocks, each with the marks that it was written with, and prints it again. What stands between a name and the next one is the rule's; pages and sections without names are called by their headings.
- **The grammar** of the Reference has a notation that the guide for its authors gives in its own terms. The same program reads that.
- **The FLS** is reStructuredText with directives of its own: `:dp:` names a paragraph, `:t:` a term, `:s:` a syntactic category, and a rubric says what kind of statements follow.
- **A unit** is a rule or a statement, by its sentences, productions, tables and examples. Each is done by the Lean that quotes it or by a mark (spec 004 FR25).

## Decisions

- **Results before values.** What a run or a check can come to is the first type that is written, and everything else gives it (DEC-4).
- **Choices are asked, never taken.** A definition that needs something unspecified asks a question, whose type has the allowed answers. A run takes them from outside, and a default that nobody asked for doesn't exist.
- **The tree of a parse is untyped, what is read from it is typed.** Macros take any production from any token on, and the productions are the text's; a type for each of them would be 340 types that say the same again.
