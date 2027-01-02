**ID**: `072-c-and-cpp` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: c-cpp · **Builds on**: spec 001, spec 002, spec 003, spec 004, spec 005, spec 021, spec 060, spec 061

# C and C++

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

What a program in C or C++ means, in Lean, from the two standards: both languages with both libraries, whole. Most of a browser and of Node is written in them, so whoever wants to say something about that code needs a meaning for it that no compiler decides. A program goes in as text. Out comes what it does on every run that the standard allows, the paragraph by which it does something that the standard gives no meaning, or the paragraph by which a compiler has to refuse it. Where a standard leaves something open, one sees which of four kinds that is and who chooses. A sub-project of its own (spec 060), which knows nothing of JavaScript.

## Scope

- **C**: ISO/IEC 9899:2024 (`iso9899`), which is C23: clauses 3 to 7 and the annexes F, G, H, K and L, which ask for something; A to E, I, J and M for what they list of what the clauses say.
- **C++**: ISO/IEC 14882:2024 (`iso14882`), which is C++23: clauses 3 to 33 and the annexes A to E.
- **Pointers and where they come from**: TS 6010, by its newest free draft (WG 14 N3231), for what C leaves unsaid (DEC-5).

Beside them, to compare and never to decide (DEC-2), stand the drafts next to the two editions, `n3220` and `n4950`, and that next to C17, WG 14 N2310, whose library C++23 refers to. C++26 is no standard yet, and it is left out with every other technical specification.

## Terms

- **Place**: a paragraph of one of the texts by its clause and its number, `C23 6.5.3.3p5` and `C++23 [expr.call]p5`, or what else has a number there: a footnote, a row of a table, an item of a list (DEC-3).
- **Profile**: one value for everything that a text calls implementation-defined, as one compiler on one system has it.
- **Choice**: an answer to a question that a text leaves unspecified. It comes from outside of the program and of the semantics.
- **Undefined**: that a run, or a translation, has come to something for which a text asks for nothing. It names its place.
- **Refused**: that a program breaks a rule which a compiler has to diagnose. It names its place.
- **Unsupported**: that we have not written something yet. It names its place too, and says nothing about the program.
- **The core**: a program after translation: every name resolved, every conversion written out, each expression with its type and its value category.

## Requirements

### The texts

- **FR1 — Both texts whole.** *(review)* Every unit of the two texts MUST be written, in bulk and by its form (spec 002 FR18): first C, whole, then the language of C++, then its library, since C++ takes its preprocessor and a part of its library from C. Nothing MAY come from another source: from no compiler's code, and from no page about the languages. A profile comes from its compiler's own documentation and from running it (FR5).
- **FR2 — One reader for both texts.** `crates/c-cpp-texts` MUST read the whole of both pinned editions: clauses with their labels, paragraphs, lists, notes, examples and footnotes, grammar, tables, formulas, the declarations of both libraries with what stands below each of them, and the annexes. It MUST print back what it has read, and every word has to be one of the page, in the same order, and each word of the page there once. It MUST read the drafts on its own as well, those of C++ from their source, where each paragraph, rule and declaration has its mark, and hold the two readings against each other. Each place where the final edition has other words MUST be in a list by its place, with what was done there, and the final edition counts. What it cannot read stops it, with the page and the place.
- **FR3 — Counted by the unit.** `cargo xtask coverage "C and C++"` MUST count the units of both texts by their form (spec 004 FR25): each sentence of a paragraph, each rule of the grammar, each declaration, each row of a table, each formula. A unit has the name of its place. A note, an example, a footnote and a reference forward is no unit, and is counted beside them: C's Introduction and ISO/IEC Directives, Part 2, say what these are, and it is never left out because nobody has looked. A sentence has its mark only from a comment or a stop with its own number, `C23 6.5.7p9/1`, or with that of its paragraph where it stands there alone; the number of a clause says where the Lean for it is, and marks nothing. The annexes that both texts call informative are left out in the same way, but for the lists of FR5.

### What a text leaves open

- **FR4 — Four kinds, four types.** The Lean MUST keep apart, from the first type on, what the texts keep apart (DEC-4):
  1. **Implementation-defined**: a field of the profile. The semantics is a function of the profile, and asks nobody.
  2. **Unspecified**: a question with its place and with all its answers. The answer is a choice, and comes from outside. What is proved about a program MUST hold for every choice, and no definition MAY take one silently.
  3. **Undefined**: a result of its own that names the place. It MUST NOT be a value, and no run goes on behind it. That a program has none, for a profile and for every choice, MUST be a proposition (`NoUndefined`) that one can state and prove about any program.
  4. **Refused**: a program that breaks a constraint, a rule of syntax or any other rule whose violation has to be diagnosed is not translated, and the answer names the place. C++'s rules for which no diagnostic is required are of the third kind, for the text asks for nothing then, and what is conditionally supported is a field of the profile that says whether it is.

  What depends on the locale is part of the state that `setlocale` changes, with the profile's data.
- **FR5 — Every point of the lists has its field or its question.** The lists that the texts have of these kinds (Annex J.1 to J.4 of C, the index of implementation-defined behavior and Annex B of C++) MUST be generated as Lean by the reader, each entry with its number and the places that it names, and each MUST be joined to the definition that has it: a field of `Profile`, a question, or the definitions that stop with that place. An entry without one is open, and is counted. What a paragraph calls undefined, unspecified or implementation-defined and no list has is found by the reader, and joined in the same way.
- **FR6 — Two profiles.** There MUST be a profile for GCC and one for Clang, each at the version that `external.toml` pins, on x86-64 Linux with the C library of that system. Each value MUST have its source beside it: the section of the compiler's documentation, and a program whose run shows it, which `cargo xtask differential c-cpp/gcc` and `c-cpp/clang` ask again. Where the documentation says nothing, the run alone is the source, and the comment says so.

### C

- **FR7 — Translation.** The eight phases of translation MUST be there as the text has them: characters, line splicing, tokens with the longest match, the preprocessor whole (conditional and source inclusion, `#embed`, macro replacement with `#`, `##`, `__VA_ARGS__` and `__VA_OPT__`, `#line`, `#pragma` and its operator, predefined macros, `#error` and `#warning`), strings next to each other, and the linking of several translation units. What a header or a resource has comes from outside, as a file does.
- **FR8 — The grammar is the text's.** The productions MUST be generated from the text, and the parser MUST be made of these and of the rules by which the text tells two readings apart (a name that is a `typedef`; C++'s `<` behind the name of a template, a declaration that could be an expression, `>>` at the end of a list of arguments). A parse MUST be proved to be a derivation in these productions. A program with no derivation is refused.
- **FR9 — Constraints.** Every sentence under `Constraints`, and every other `shall` whose violation has to be diagnosed, MUST be a check with its place. Types, compatible and composite types, conversions, constant expressions, scopes, linkage, storage duration and initialization are worked out here, and the result is a core program.
- **FR10 — The abstract machine.** The core MUST be run in small steps: a state, and a step that gives the next one, asks a question, or stops. Where the text does not say which of several evaluations comes first, which one goes next is a question, so that every order that the text allows is one of the runs. Two side effects on a scalar object, or one and a use of its value, that are unsequenced relative to each other are undefined (`C23 6.5.1p2`, `C++23 [intro.execution]`), whatever order a run has taken. What an object that is `volatile`, a file and a signal do is observable, and a run gives these observations in their order.
- **FR11 — Memory.** An object MUST be bytes, each of which has a value, is a part of a pointer, or is indeterminate, with its storage duration, its effective type or dynamic type, its alignment and its lifetime. A pointer has an address and where it comes from (DEC-5). Where an object is, is a question at its creation. The object representation of each type, with padding, bit-fields, non-value representations and the order of bytes, is as the text leaves it to the profile. Reading outside of an object, after its lifetime, by an lvalue of another type than allowed, or an indeterminate value where the text forbids it, is undefined with its place.
- **FR12 — Threads.** An execution of several threads MUST be what the text says it is: evaluations, with the relations sequenced before, synchronizes with, happens before, and the modification orders and the order of `memory_order_seq_cst` (`C23 5.2.2.5`, `C++23 [intro.races]`, `[atomics.order]`), in the library `Atomics` (DEC-8). Which side effect an atomic operation reads is a question whose answers are exactly those that the text allows, also those that no order of whole steps gives. A data race is undefined. For a program with one thread this MUST be proved to be the last value written.
- **FR13 — C's library.** Every function, macro, type and object of clause 7 MUST be there, with its declaration from the text and its meaning from its paragraphs, over the memory and the observations of the machine: what it does with an argument outside of its domain, how it ends, what it writes to `errno`, and what several threads see. Where the text leaves the accuracy of a result to the implementation, the results that the profile allows are the answers of a question. Files, the clock, the environment and signals come from outside.
- **FR14 — The annexes that are requirements.** Floating-point arithmetic by ISO/IEC 60559 (F), complex arithmetic (G), the interchange and extended types (H), the bounds-checking interfaces (K) and analyzability (L) MUST be there. Whether an implementation has one is a field of its profile, by the macro that the text names for it.

### C++

- **FR15 — The language.** Every rule of clauses 5 to 15 MUST be there: modules and the reachability of declarations, name lookup of every kind, overload resolution with its conversion sequences and rankings, classes with their layout, special member functions, construction and destruction, virtual functions and bases, templates with deduction, partial ordering, specialization and instantiation, constraints with their normal form and subsumption, constant evaluation as a run of the same machine, lambdas, coroutines, exceptions, and the program's start and end. A program that is ill-formed is refused with its place.
- **FR16 — The library is declared by the text.** The declarations of clauses 16 to 33 MUST be read from the text as programs of C++ and translated as any other header (DEC-6). What a function does comes from its elements: where its effects are code, that code is its body, and where they are words, its body is written in Lean from them; its constraints and mandates are part of its declaration, its preconditions undefined where they do not hold, and its complexity is a bound on the calls that it makes, which a program can count. What the text only shows for exposition has its own names, which no program can use.
- **FR17 — What C++ takes from C.** Where C++ refers to C's library, the function of FR13 MUST answer, with the differences that C++ names. C++23 refers to C17. Each place in which C23's text says something else than C17's for a function that C++ has MUST be in a list, with what was done (OQ1).

### What holds for both

- **FR18 — What is not there stops.** What nobody has written MUST stop as `unsupported` with its place, in a translation and in a run.
- **FR19 — What is proved.** There MUST be theorems, each about every program or every value, for:
  - values: that the representation of each type of the profile gives back what was written; that the usual arithmetic conversions and the ranks are what 6.3.2 says, for every pair of types;
  - syntax: that tokens, printed, are read as the same tokens, and that the parser finds a derivation where there is one;
  - runs: that a well-typed core program never gets stuck but for the three ways to stop; that a run is decided by the profile, the program, what comes from outside and the choices; that where no order of evaluation can be seen, all choices give the same result;
  - `NoUndefined`: that the search through all choices of a program that ends decides it, and rules by which one proves it for a program that doesn't end;
  - memory: that a write changes nothing outside of its bytes, and that what was allocated is apart from everything else;
  - threads: that a program without a data race and with `memory_order_seq_cst` alone has only the results of some order of its steps;
  - functions of the library that programs rest on: copying and comparing memory, strings, sorting, conversion of numbers to text and back.
- **FR20 — Measured by others.** What runs MUST have small programs of our own, each with every way in which it can end (the suite `c-cpp/programs`), so that whoever changes something sees what it was. They show what we take the text to say, and measure nothing else. As soon as programs of a language run, beside the writing and not only when no unit is left, these MUST run, each suite with how many of its programs pass, fail and were not run: LLVM's `SingleSource/UnitTests`, Clang's tests and libc++'s, GCC's from a pinned copy and with nothing of them in the repository (their license is the GPL), the examples of both texts from the pinned copy, and programs made by chance, run by both compilers beside ours (`cargo xtask differential c-cpp/gcc`, `c-cpp/clang`). A difference is ours until a paragraph shows that it is not.

### What uses it

- **FR21 — Node's C++ means what this says.** In the end Node's own C and C++ (spec 021 FR25) MUST get their meaning from this library and not from a second one (DEC-7). Each form of `crates/node-source`'s tree MUST have its place in the core, and for each of its functions there has to be what says that the Lean function does what the core program does.
- **FR22 — Used from Lean.** The README of `subprojects/c-cpp/` MUST show how one translates a program, runs it with a profile and with choices, asks whether it is refused or undefined and where, and states that it has nothing undefined (spec 003 FR19).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask coverage "C and C++"` has no open unit; `review: no file cites another source` | integration, review |
| FR2 | `words_are_read_back` (every page of both editions); `drafts_and_editions_agree` (the list of differences is exactly what there is); `what_cannot_be_read_stops`; `a_file_that_is_cut_off_is_read` | unit, integration |
| FR3 | `units_by_their_forms` (the count of each form in both texts); `a_clause_marks_nothing` | unit |
| FR4 | `TODO theorem IsoC.noUndefined_iff`; `review: no definition takes a choice without asking` | proof, review |
| FR5 | `every_entry_has_its_paragraph` (each entry of Annex J); `every_entry_is_joined` (each has its field, its question or what stops there, or a line in `joined.txt` that says how it holds) | unit |
| FR6 | `TODO xtask differential c-cpp/gcc`; `TODO xtask differential c-cpp/clang` | differential |
| FR7 | `suite c-cpp/programs` (its chapter on the preprocessor); `TODO theorem IsoC.Translate.tokens_print`; `TODO suite c-cpp/clang-preprocessor` | conformance, proof |
| FR8 | `suite c-cpp/programs` (its chapter on the grammar); `TODO theorem IsoC.Parse.derives` | conformance, proof |
| FR9 | `suite c-cpp/programs` (its chapter on constraints); `every_constraint_has_its_check` (a program for each paragraph of constraints, or a line in `joined.txt` that says by which other one it is broken) | conformance, unit |
| FR10 | `suite c-cpp/programs` (its chapters on the language and on what is undefined); `TODO theorem IsoC.Machine.orders_agree` | conformance, proof |
| FR11 | `suite c-cpp/programs` (its chapter on memory); `TODO theorem IsoC.Memory.read_write` | conformance, proof |
| FR12 | `suite c-cpp/programs` (litmus programs, with exactly the results that the text allows); `TODO theorem IsoC.Threads.one_thread` | conformance, proof |
| FR13 | `suite c-cpp/programs` (its chapter on the library, and the larger programs); `TODO every_function_of_clause_7_is_there` | conformance, unit |
| FR14 | `suite c-cpp/programs` (the larger programs); `TODO annexes_are_there_by_their_macros` | conformance, unit |
| FR15 | `TODO suite c-cpp/clang-cxx` | conformance |
| FR16 | `TODO the_declarations_translate` (each synopsis of clauses 16 to 33); `TODO suite c-cpp/libcxx` | unit, conformance |
| FR17 | `TODO differences_from_c17_are_listed` | unit |
| FR18 | `suite c-cpp/programs` (a program that stops for what nobody has written counts as skipped); `TODO what_is_open_stops_with_its_place` | conformance, unit |
| FR19 | `TODO` the theorems of its list, each by its name here when it is there | proof |
| FR20 | `suite c-cpp/programs`; `suite c-cpp/examples`; `TODO suite c-cpp/llvm`; `TODO suite c-cpp/clang`; `TODO suite c-cpp/libcxx`; `TODO suite c-cpp/gcc`; `TODO xtask differential c-cpp/gcc`; `TODO xtask differential c-cpp/clang` | conformance, differential |
| FR21 | `TODO forms_have_their_place_in_the_core` | unit |
| FR22 | `xtask readmes` | integration |

## Decision log

### DEC-1 — A lane for C and C++, by vjeux's decision

vjeux, Jan 1 2027: "Can you create a new lane (with additional agent) for the C/C++ specification. It seems that most of the code is written in this language so we should have support for it too". Both languages with both libraries are one sub-project, `subprojects/c-cpp/`, and its agent takes all of it. Decided by vjeux, Jan 1 2027.

### DEC-2 — The final editions count, and the drafts are a second reading

vjeux bought both final editions on Jan 1 2027. They are ISO's, so their words are in no file of ours (spec 003 FR14): they are cited by their places, and what is generated has names, numbers and places. The drafts next to them are free to read and name no license, so the same holds for their words. They are worth reading for two reasons. The source of C++'s draft says of every paragraph, rule and declaration what it is, where the pages of the edition only show it; and two readings of nearly the same words, one from a page and one from a source, find each other's mistakes. Where the edition says something else, it wins, and the place goes into a list. Decided by the c-cpp agent, Jan 1 2027, as the coordinator asked.

### DEC-3 — Paragraphs have the numbers of the drafts

Both languages are cited by clause and paragraph everywhere, in the texts themselves, in the compilers' messages and by everybody who writes about them. The final editions show no numbers at their paragraphs, for ISO's editors took them out. So a paragraph has the number that the draft beside the edition gives it, and the reader finds it by its words. One that the draft has not gets the number of the one before it with a letter. C++'s clauses are called by their labels, which both editions of the text print, for the numbers of its clauses move with every edition. C's have only numbers, and those of the final edition are others than in its drafts: where a text stood below a heading and in front of other headings, ISO's editors put a `General` of its own, and everything behind it moved. So `C23 5.2.2.4p2` is what every draft up to N3220 calls 5.1.2.4p2, and the reader finds a clause by its title. What counts is the number that a reader of the standard finds. Decided by the c-cpp agent, Jan 1 2027.

### DEC-4 — Four kinds that never run into each other

vjeux asked on Jan 1 2027 how the semantics says what the standards leave open. They have four kinds, with a definition for each (`C23 3.5`, `C++23 [defns.undefined]` and those around them), and programs are wrong in different ways when one is taken for another: a program may count on a value that is implementation-defined, must be right for each one that is unspecified, and has no meaning at all once it has come to what is undefined. So each is a type of its own, and a run has no way to turn one into another. A single relation from programs to results, with “anything” for what is undefined, was the other way: it says less, for nobody could ask of it where a program went wrong. Decided by the c-cpp agent, Jan 1 2027, as the coordinator asked.

### DEC-5 — TS 6010 says what a pointer is

C23 says that two pointers can compare equal, and have the same bytes, and that one of them must not be used where the other one may; it doesn't say how one tells them apart. Compilers rest on it all the same. TS 6010 is WG 14's own answer, written as changes of C's text: a pointer has the storage instance that it comes from, an integer has none, and a pointer that is made from an integer gets that of an object whose address was exposed. So the memory of FR11 follows TS 6010, and what is undefined by it alone names a place of TS 6010 and none of C23, so that whoever wants C23 alone sees the difference. The model before it, where a pointer is its address, gives a meaning to programs that both compilers break. Decided by the c-cpp agent, Jan 1 2027.

### DEC-6 — The library of C++ is a program of C++

The library's clauses declare some thousand classes and functions as programs write them, with their templates, constraints and overloads, and say for a good part of the functions that they are equivalent to a piece of code. To write all of that again as Lean functions would be a second library, in which nobody could look up a name, deduce an argument or choose between overloads as the language does, and all of that can be seen by a program. So the declarations are read from the text and translated by the same front end as a program, bodies that are code are their code, and the others are Lean functions behind a declaration. C's library has no such bodies, and is Lean behind its declarations. Decided by the c-cpp agent, Jan 1 2027.

### DEC-7 — One meaning for Node's C++

`crates/node-source` makes Lean functions of Node's C++ from clang's tree, with a memory of bytes in which a pointer is an object and a place in it (spec 021 DEC-11). That memory is FR11's without what it doesn't need: types of objects, exposed addresses, unspecified places and threads. The two become one in three steps, and none of them stops what runs today. First, every form that its tree has gets its place in the core of this library, and a program translates clang's tree into the core; that is at the same time the best comparison for our own front end, since clang says of each expression in 7,000 functions its type, its conversions and the function that it calls. Then `Node.Cpp`'s functions are shown to do what the core does: each form once, and not each function. Last, our own front end reads Node's files, and clang's tree is only what it is compared with. Until then nothing of `lean/Node/Cpp/` changes for this. Decided by the c-cpp agent, Jan 1 2027, for the node agent to read before the first step.

### DEC-8 — Three libraries, `IsoC`, `IsoCpp` and `Atomics`

C is used alone by whoever has a program in C, so it is a library of its own, which C++ builds on: `IsoC`, and `IsoCpp`, which imports it. Both import `Unicode` (spec 061), for the characters that an identifier can have and for its normal form. A name like `C` was no choice, for half of the project's theorems have a variable of that name. What an atomic operation can read is the same in C, in C++ and in Rust, whose own documentation takes it from C++. So it is a third library, `Atomics`, over places and values that are parameters, without a byte, an object or a pointer in it: `IsoC`, `IsoCpp` and Rust's library import it. Decided by the c-cpp agent, Jan 1 2027, and for `Atomics` with the agent of Rust.

## Open questions

- **OQ1 — Whether C17 itself is needed.** C++23 refers to ISO/IEC 9899:2018. The reader compares C's library in the draft next to C17 with C23's, for what C++ takes from it; if a sentence that differs cannot be settled by the draft, C17 has to be bought.
