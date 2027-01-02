# Plan: C and C++ (spec 072)

Lane: c-cpp. Everything is in `subprojects/c-cpp/`. The text first, whole, by form (spec 002 FR18, spec 060 FR12); suites and comparisons last.

## The texts and their units

What asks for something, by the reader (`cargo run -p c-cpp-texts -- count <text>`):

| | C23 | C++23 |
|---|---|---|
| Clauses | 1,275 | 2,961 |
| Paragraphs | 3,698 | 14,420 |
| Sentences in them | 7,736 | 23,184 |
| Syntactic categories, with their productions | 189, 696 | 412, 1,239 |
| Declarations | 2,094 | 6,262 |
| Rows of tables, and the tables | 403, 41 | 1,501, 150 |
| Formulas | 15 | 51 |
| Other pieces of code | 331 | 1,659 |

Beside them stand 112 notes, 261 examples and 528 footnotes in C, and 1,763, 1,035 and 307 in C++, which are no units (FR3).

## Steps, in the order of the units that each unlocks

1. **The reader of both texts** (FR2, FR3, FR5, FR8): done. `crates/c-cpp-texts` reads the editions from their pages, where what a line is comes from its letters and its place. C++'s draft gives the structure from its source, C's draft the numbers of the paragraphs from its pages. Generated from it: both grammars, and the lists of what is implementation-defined, unspecified and undefined.
2. **C's language** (FR4, FR7 to FR12): programs run, and its sentences are read one by one, each against its Lean. Types and values, then tokens and the preprocessor, then declarations and expressions with their constraints, then the machine with memory, then threads. All units of clauses 5 and 6 first.
3. **C's library** (FR13, FR14): the same. Clause 7 and the annexes that are requirements, header by header, from the declarations that the reader has.
4. **C++'s language** (FR15): clauses 4 to 15.
5. **C++'s library** (FR16, FR17): clauses 16 to 33 and Annex D.
6. **What measures** (FR6, FR20): the suites of others beside the writing, from the first programs on; both compilers pinned and their profiles asked again by runs, and programs made by chance.

Theorems (FR19) come with the step that has what they are about.

## What this needs from others

- **compression-unicode**: `XID_Start`, `XID_Continue` and NFC for identifiers, the names of characters for `\N{…}`, grapheme clusters and widths for C++'s formatting.
- **node**: to read FR21 and DEC-7 before the first step of them.
- **rust**: `Atomics` (DEC-8), written by whichever of the two comes to it first, and read by the other.
- **tooling**: nothing yet.
