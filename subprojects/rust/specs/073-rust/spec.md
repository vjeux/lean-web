**ID**: `073-rust` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: rust · **Builds on**: spec 010, spec 060

# Rust

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Rust in Lean, the whole language: a program's text goes in, and out comes either the rule by which a compiler has to refuse it, or what the program does, step by step, down to the bytes of its memory. Everything that a program may do is there, and so is everything about which the texts of Rust say nothing, each by its name. With that one can prove of a program, for every layout and every address that a compiler may choose, what it prints, that it drops each value once, and above all that it has no undefined behavior.

Rust's library is not written again here. `core`, `alloc` and `std` run from their pinned source on this semantics, and by hand comes only what their Rust can't say.

Much of what a browser and Node are made of is written in Rust, so the parts of other specs that are compared with such programs can be held to their source. A standalone sub-project (spec 060).

## Scope

- The Rust Reference (`rust-reference`), as the release 1.101.0 has it: every chapter, its grammar, and the page of its guide for authors that says what the notation of the grammar means. Its rules have names, `items.fn.params.varargs`, and this spec and the Lean cite them so.
- The FLS (`fls`), the specification that the Rust project has from Ferrous Systems, at its commit of Dec 18 2026: every chapter and its glossary. Its statements have names too, `fls_h5o6tgul4yor`, and each stands under a rubric: syntax, legality rules, dynamic semantics, undefined behavior, implementation requirements.
- The source of Rust's library (`rust-src`), as the release 1.101.0 has it, with the crates of others that it is made of: a text only for what the two others leave to it (DEC-3).
- The Unstable Book and the RFCs of Rust, for the features that the library turns on and that are not stable, and for nothing else (DEC-8).

The suites are of the same release: `tests/ui` of the compiler, the tests of Miri, and those of the library.

Nothing about the language comes from anywhere else: not from a compiler's code, and not from models of Rust that others have written (DEC-5).

## Terms

- **Rule**: a passage of the Reference with a name. **Statement**: a paragraph of the FLS with one.
- **Profile**: what a target and a compiler fix. There is one, `rustc` 1.101.0 for x86-64 Linux.
- **Choice**: an answer from outside to a question that the texts leave unspecified. Each question has the type of the answers that they allow.
- **Undefined**: what the texts call undefined behavior. It has a rule, and no value.
- **Undecided**: what no text decides. It has the place where the texts say so, or where they say nothing.
- **Refused**: of a program, that a compiler has to refuse it, with the rule that it breaks.
- **Unsupported**: what the texts say and this library doesn't have yet.
- **Safe program**: one whose own text has no `unsafe`.

## Requirements

### The texts

- **FR1 — Two texts, and which one holds.** Both texts MUST be done whole. Where they say different things, the Reference holds: the FLS says of itself that it "is not intended to be used as *the* normative specification of the Rust language" and names the Reference for that (README.rst). Each such place MUST have a page in `docs/spec-issues/` with both sentences, a program, and what the pinned `rustc` does with it. What only one of them says holds. Where the pinned `rustc` does otherwise than both, it is followed, and the entry in DIFFERENCES.md says what the text says, what `rustc` does, and the program that shows it (spec 002 FR1).
- **FR2 — Read by programs, and printed back.** A reader for each text MUST read every file of it into what it is made of: headings, rules and statements with their names and rubrics, sentences, lists, tables, productions, examples with their marks (`compile_fail`, `should_panic`, `no_run`, `ignore`, the edition, the error's code), notes and links. What it has read MUST print as the pinned file, byte by byte. What it doesn't know MUST stop it. Both grammars, the lists of undefined behavior and the tables MUST be generated from what was read (spec 003 FR8), and every change of one of them in a text MUST be noticed.

### What a text leaves open

- **FR3 — Five kinds, apart from the first type on.** What a run or a check comes to MUST say which of these it is, by its type, and none MUST ever stand for another:
  1. *The target's and the implementation's* are fields of the profile (FR17).
  2. *Unspecified* is a choice. A program's run is a function of its input and of its choices, and every theorem about a program MUST be about all of them. Whoever gives the choices can't give one that the texts exclude, because its type has none.
  3. *Undefined* is a result of its own, with the rule that says so and the place in the program. It MUST NOT have a value, and nothing MAY go on behind it.
  4. *Undecided* is another one, with its name in the list of FR4. It MUST NOT be called allowed, and MUST NOT be called undefined.
  5. *Refused* is what a check gives, with the rule's name and the place. It comes before a program runs, so a run never has it.

  What isn't written yet stops as `unsupported` with its rule (spec 002 FR17). A panic is none of these: it is defined (FR13).
- **FR4 — What is left open is found in the texts, and is a list for each kind.** Every sentence of both texts that says that something is undefined, undecided, unspecified or the target's MUST have a line in `spec-data/<text>/<version>/open.txt` with the kind and a name, or with why it leaves nothing open, and the reader MUST stop at one without. From these lines come four types, `Undefined`, `Undecided`, `Unspecified` and `ByTarget`, whose names have the sentences of both texts beside them, and no name MAY be in two. What is undecided MUST have a row in `docs/open-points.md`: where it stands, what is open, and what is decided of it. Among these are which pointers may alias in unsafe code, as far as the outline of `undefined.alias` doesn't say it; how long a reference is live; which values a union may have; whether a reference has to point to a valid value; what a pointer's bytes are as an integer; and how a compiler finds out which borrows conflict. A model of these that others have made MUST NOT be used (DEC-5).
- **FR5 — Undefined behavior is a list too.** Every rule of the Reference's chapter and every statement that the FLS has under its rubric MUST be a name of one type, generated from the texts, with those of both that are about the same side by side. Each MUST have the place of the machine that asks about it, or its line in `spec-data/callers.txt`. So MUST each name of `Unspecified` have the question that a run asks about it, and each of `ByTarget` its field of the profile. The Reference says that its list "is not exhaustive; it may grow or shrink", so a theorem that a program has none means: none of these.

### From text to program

- **FR6 — Tokens.** A file MUST be read as `input-format` and the chapters after it say: bytes, CRLF, byte order mark, shebang, whitespace, comments and documentation, identifiers by Unicode's data (NFC, `XID_Start`, `XID_Continue`, spec 061), keywords by edition, literals with their suffixes and escapes, lifetimes, punctuation, and the reserved forms. The productions of the lexer MUST run as they stand, as ordered choices with the hard cut (`notation.grammar.cut`).
- **FR7 — Syntax.** Every production of the Reference MUST run as it stands too, over tokens, from any of them, since a macro's fragment asks for one. What a production says in words MUST have its meaning in a phrasebook, and one without MUST stop the generator. Precedence and associativity are the table's of `expr.precedence`. The FLS's grammar MUST run as well, and both take the same texts, but where a page of `docs/spec-issues/` says how they differ.
- **FR8 — Macros, attributes and `cfg`.** Macros by example MUST be expanded with their fragments, repetitions, scoping, hygiene and follow-sets, and the ambiguity rules of the appendix; configuration predicates, `cfg_attr`, `cfg_select!` and every built-in attribute as their rules say; `derive` and the macros that a compiler has inside as what the library documents of them. A procedural macro is a Rust program, and MUST run on this semantics.
- **FR9 — Names.** Namespaces, scopes, preludes, paths, `use` declarations with globs and their ambiguities, and visibility MUST be resolved in the three stages of `names.resolution`.
- **FR10 — Types and traits.** Every type and item, generics, implementations with coherence, bounds, associated items, dyn compatibility, subtyping with variance, coercions, method calls, closures with what they capture, `impl Trait` and lifetime elision MUST be as their rules say. Whether a program has its types is a relation that the rules define. The types that nobody wrote down are found as the FLS says it, which has rules for that (types-and-traits, "Type Inference") where the Reference has none; where these leave several types possible and no rule says which, it is undecided.
- **FR11 — What has to be refused.** A program that breaks a rule of either text MUST be refused with the name of the rule, and one that breaks none MUST NOT be. Patterns with their exhaustiveness, uses of what isn't initialized or was moved, `unsafe` and what needs it, `const` contexts and borrows are among them. Which borrows conflict is refused as far as a text says it, and is undecided beyond that (FR4). A lint is the compiler's, and refuses nothing.

### What a program does

- **FR12 — The machine.** A program that was not refused MUST run on a machine whose state is there to look at: memory, threads with their frames, places and values, and the scopes whose values have to be dropped. A step MUST be a total function of the state and the choices. Memory MUST be allocations of bytes, and a byte is what `memory.bytes` says: a `u8` with optional provenance, or uninitialized. Evaluation order, temporaries and their scopes, lifetime extension, moves, overflow, casts, matches, calls with their ABIs, and destructors in their order are as their rules say. What the texts define by other Rust (`for`, `while`, `?`, `async`) MUST be that Rust.
- **FR13 — Panics.** A panic MUST unwind as `panic.unwind` says, with the drops of each frame in their order, until something catches it or its thread ends; a second one while the first drops, and one that reaches an ABI that doesn't unwind, end the process as their rules say.
- **FR14 — Constants.** What a const context asks for MUST be computed by the same machine, with what `const-eval` adds: what may be used there, what it refuses, and its stricter rules on provenance. Promotion is `destructors.scope.const-promotion`.
- **FR15 — Layout.** Sizes, alignments and offsets MUST be those of `layout`: computed for the primitives, arrays, `repr(C)`, the primitive representations and `transparent`, and a choice for Rust's own representation, whose type has exactly what the text guarantees.
- **FR16 — Threads and atomics.** Threads, data races and the orderings MUST be as the library documents them, which are C++20's rules for races without `consume`. What C++'s text says about the order of events is one library, over locations and values that are its parameters, which C and C++ use as well (DEC-6).

### The library

- **FR17 — The profile.** One profile, `rustc` 1.101.0 for `x86_64-unknown-linux-gnu`, MUST fix what a target and a compiler do: the width of `usize`, the byte order, the alignments of primitives, C's types, the configuration options that are set, whether overflow panics, and how a panic ends. Each of its values MUST be one that was seen in the pinned `rustc`. Nothing else in the library MAY name a target.
- **FR18 — The library runs from its source.** `core`, `alloc` and `std` of the pinned release MUST run unchanged, and nobody writes them in Lean. By hand come only what their Rust can't say, each with its documentation quoted: the intrinsics, the items that the compiler knows by name (`lang`), the macros that it has inside, and what reaches the system. What their documentation promises MUST be tested or proved of their code. A feature that the library uses and that the Reference doesn't describe, since it "only serves as a reference to what is available in stable Rust", MUST have a row of its own in `docs/open-points.md` with what of it the library needs and where that is said (DEC-8). Only the source of the library is read with them: a program that turns one on by itself stops as unsupported.
- **FR19 — The system is asked.** What a program does outside of its memory MUST be a question to whoever runs it, with the call, its arguments and the bytes that it reaches, and the answer is data: files, time, memory from the system, threads, and every foreign function. A block of `asm!` is checked by the chapter's rules, and its instructions are such a question too, for the text calls them "opaque to the compiler".

### What is proved and how it is measured

- **FR20 — Theorems.** These MUST be proved of the definitions that run:
  1. what was read prints back: the tokens of a file are the file, and the leaves of a tree are its tokens;
  2. every layout that a choice can give keeps the guarantees of `layout`, and that of `repr(C)` is the text's algorithm;
  3. a value that was stored is the one that is loaded, for each type and each choice, with its provenance, and a store changes no other byte;
  4. a run is a function of its input, its choices and the answers of the system;
  5. a value is dropped at most once, and once if nothing forgets it;
  6. **a safe program has no undefined behavior**, for all its choices: first for programs without references and without the library, then with them, and with what the library owes for it as named hypotheses (spec 005 FR4).
- **FR21 — Suites and comparisons.** When every unit is written (spec 006 FR14), these MUST run, and every difference is repaired or has its place (spec 004 FR26): `rust/examples`, programs on either side of what the sentences of the Reference ask (spec 006 FR17) and all examples of both texts, each by its marks; `rust/ui`, the tests of the compiler, by what each says at its top and by the codes of its errors; `rust/miri`, the tests of Miri, which say of a program that it is undefined, and where this semantics says undecided they say why; and `cargo xtask differential rust/rustc`, which makes programs by chance and compares what the pinned `rustc` and this semantics print, which they refuse, and by which code.
- **FR22 — One interface.** Everything MUST be reached by three functions: one from files and a profile to the crates that they are or to what refuses them, one from a crate to its program, and one from a program, its input and its choices to what it does. `lean-web-rust` MUST offer all three to the suites.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `both_texts_are_counted`; `TODO pages_have_both_sentences`; `review: each page against the two texts` | unit, review |
| FR2 | `pages_of_the_reference_print_back`, `pages_of_the_fls_print_back`, `productions_print_back`, `blocks_print_back`, `changes_of_the_texts_are_noticed`; `xtask gen --check` | unit, integration |
| FR3 | `TODO five_kinds_are_apart` (a function out of each result has to say which of them it means); `TODO theorem Rust.choices_are_allowed` | unit, proof |
| FR4 | `undecided_points_have_rows` | unit |
| FR5 | `undefined_behavior_is_the_texts`; `xtask callers` | unit, integration |
| FR6 | `theorem Rust.Lexer.tokens_are_the_file`, `theorem Rust.Lexer.whitespace_is_the_property`; `suite rust/programs/lexical`; `TODO suite rust/examples` | proof, conformance |
| FR7 | `theorem Rust.Syntax.read_sound`; `productions_have_their_meaning`, `signs_of_the_fls_have_their_meaning`; `TODO both_grammars_take_the_same`; `TODO suite rust/examples` | proof, unit, conformance |
| FR8 | `suite rust/examples`, `suite rust/programs/macros`, `suite rust/programs/cfg`; `suite rust/source`; `TODO suite rust/ui/macros`; `TODO suite rust/examples` | conformance |
| FR9 | `suite rust/programs/names`; `suite rust/source`; `TODO suite rust/ui/resolve`; `TODO suite rust/examples` | conformance |
| FR10 | `TODO suite rust/ui/traits`; `TODO suite rust/examples` | conformance |
| FR11 | `TODO suite rust/examples` (each `compile_fail` with its code); `TODO refusals_name_rules` | conformance, unit |
| FR12 | `TODO suite rust/examples`; `TODO xtask differential rust/rustc` | conformance, differential |
| FR13 | `TODO suite rust/ui/panics`; `TODO drops_while_unwinding` | conformance, unit |
| FR14 | `TODO suite rust/ui/consts` | conformance |
| FR15 | `TODO theorem Rust.Layout.c_is_the_algorithm`; `TODO xtask differential rust/rustc` | proof, differential |
| FR16 | `TODO suite rust/miri/data_race` | conformance |
| FR17 | `TODO profile_is_what_rustc_says` | differential |
| FR18 | `TODO the_library_is_as_pinned`; `TODO suite rust/library` | unit, conformance |
| FR19 | `TODO questions_have_their_bytes` | unit |
| FR20 | `theorem Rust.Lexer.tokens_are_the_file`, `theorem Rust.Syntax.read_sound`, `TODO theorem Rust.Memory.load_store`, `TODO theorem Rust.Machine.drops_once`, `TODO theorem Rust.safe_programs_have_no_undefined_behavior` | proof |
| FR21 | `TODO suite rust/examples`, `TODO suite rust/ui`, `TODO suite rust/miri`, `TODO xtask differential rust/rustc` | conformance, differential |
| FR22 | `TODO the_runner_offers_all_three` | unit |

## Decision log

### DEC-1 — Rust is a part of the project

On Jan 1 2027 vjeux asked for C and C++, "It seems that most of the code is written in this language so we should have support for it too", and, on hearing what there is of a specification for Rust: "Yeah do rust too with another lane". So it is a sub-project of its own, with an agent of its own, and imports nothing of JavaScript. Decided by vjeux, Jan 1 2027.

### DEC-2 — The Reference holds, and the FLS is the second text

The FLS says in its README that it is not meant as the normative specification, and names the Reference. It is often the more exact one: it has a name for every statement, and says for each whether it is about syntax, legality or what happens. So both are written whole, and where they differ the Reference holds, with a page that says so. Coordinator's decision, Jan 1 2027.

That is about the two texts. Rust has one compiler, so what it does otherwise than both is followed like what all browsers do (spec 002 FR1), once the example and the Lean have been written from the sentence. `rustc` takes `$( $i )+` for what a `*` has repeated, which the Reference calls illegal, and macros whose repetitions are not nested as the sentence has it are common in the library itself.

### DEC-3 — The library runs from its source

The Reference "does not serve as a reference to the standard library included in the language distribution": "Those libraries are documented separately by extracting documentation attributes from their source code". No standard describes it, so its source is its text (spec 006 DEC-22), as Node's own JavaScript is for Node (spec 021 FR1), and it runs instead of being written again. Coordinator's decision, Jan 1 2027.

### DEC-4 — Five kinds that never run into each other

vjeux asked on Jan 1 2027 how the languages' undefined behavior and what they leave open are to be handled. Rust has five kinds (FR3), and the easy mistakes are to take one for another: a layout that was guessed for one that is guaranteed, a pointer that nobody has decided about for one that is allowed, a program that is refused for one that is undefined. So each has a type from the beginning, and a function that gives a result has to say which one it means. For programs without `unsafe` the theorem that matters most is that they have no undefined behavior (FR20). Coordinator's decision, Jan 1 2027.

### DEC-5 — No model of others for what is undecided

The Reference says: "The memory model of Rust is incomplete and not fully decided", and of its list of undefined behavior that it is "not exhaustive". Stacked Borrows, Tree Borrows and MiniRust are proposals for what is missing. None of them is used here: what no text decides is undecided (FR4). Whether one of them may become a profile of its own later is for vjeux. Coordinator's decision, Jan 1 2027.

### DEC-6 — C++'s order of atomics once, bytes apart

The library says that its atomics "follow the same rules as C++20 atomics, specifically the rules from the `intro.races` section, without the "consume" memory ordering", and that C++'s value of an object is to be read as "the resulting bytes obtained when doing a read". So the relations between events, sequenced before, modification order, synchronizes with, happens before, are C++'s sentences, and stand once for both, with the types of locations and values as parameters. Bytes stay apart: Rust's have an optional provenance and its memory is accessed by address and size, while C and C++ have objects with lifetimes and effective types and no word of provenance. One type for both would say something that one of the texts doesn't. Agreed with the lane of C and C++, Jan 1 2027: the library stands in their folder, whoever needs it first writes it, and a data race is a definition over these relations and is in nothing else, for Rust has its own, for accesses of other sizes and for reads that are not atomic.

### DEC-7 — A parser that runs the grammar

The Reference says what its productions mean when more than one fits: "the parser tries alternatives left to right and takes the first that matches", with a cut behind which nothing is tried again. That is a program already. So the productions are data, generated from the text, and one interpreter runs them, for tokens and for syntax. It gives a tree of names of productions, and typed trees are read from that. A production that refers to itself at its beginning, as those of binary operators do, is read with the table of precedence, which the text has beside it. The alternative, an LALR table as for WGSL (spec 067 DEC-5), has no cut and no order. Decided by the lane, Jan 1 2027.

"If an alternative fails partway through a sequence, the parser normally backtracks and tries the next alternative." Over tokens that matters: `MatchArms` has its last arm behind any number of others, and a field of a struct expression can be a name alone. So there a part of a production gives all places that it can end at, in the order of the parser, and what it gives at a place is kept, which makes the time grow with the file. The parser doesn't have to be trusted: before anybody gets a tree, `isValid` goes over it, whose meaning is stated without a parser (`Matches`, `Valid`), and `read_sound` is about what that takes. Where the text leaves it open how something is read, the pinned `rustc` was asked, and the answers are in `docs/spec-issues/rust-*.md`.

### DEC-8 — The Unstable Book and the RFCs, for what the library alone uses

`core`, `alloc` and `std` turn on 250 features that are not stable, specialization, constant traits and `macro` among them, and the Reference "only serves as a reference to what is available in stable Rust". What such a feature is stands in the Unstable Book, which is a part of the compiler's repository at the same commit, and in the RFC by which it was accepted. Both are texts for what the library needs of it, and for nothing else: a unit is counted only for a feature that a file of the library turns on, and a program that turns one on by itself stays unsupported. An RFC says what was proposed, and a feature often works otherwise today. So where an RFC and the pinned `rustc` differ, `rustc` holds, and where both texts are silent its answer does, each with a row in `docs/open-points.md` that has the RFC's number, its sentence and a program that shows it. It is the same order as for browsers: what is live, and the difference written down. The forms that the grammar has for these features are in one file, `Rust/Syntax/Library.lean`, and can be taken out there. Coordinator's decision, Jan 1 2027.

### DEC-9 — From the sentence to the Lean, chapter by chapter

On Jan 1 2027 the types of Rust had been written as code first and compared with `rustc`, and only then held to the text. vjeux: "Isn't that what we said we should NOT do? We should go from spec to code?" So the chapters are taken in the order of the Reference. What a sentence asks is written from the sentence, and its mark comes in the same commit, beside Lean that quotes it. Lean that no sentence asks for isn't written, however well it agrees with `rustc`. Where the Reference says nothing, the FLS is asked, then the RFC, and only then `rustc`, and each such place has its row in `docs/open-points.md` with the program that asked. Programs and the compiler's own tests are the comparison behind a chapter, never its source. Nothing of the types that were written before is taken over. Decided by vjeux, Jan 1 2027.

## Open questions

- **OQ2 — Which lints count?** The attributes that set the level of a lint are in the Reference, and which lints there are is in the documentation of `rustc`. A test of the compiler that is refused by `#![deny(…)]` says nothing about the language.
