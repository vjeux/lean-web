# C and C++

What a program in C or C++ means, from the two standards: C23 (ISO/IEC 9899:2024) and C++23 (ISO/IEC 14882:2024), both languages with both libraries.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md), [spec 072](specs/072-c-and-cpp/spec.md)).

**What is there:** C23's preprocessor, language and library, and the annexes that ask for something: floating-point and complex arithmetic by ISO/IEC 60559, the types `_FloatN` and `_DecimalN`, and the bounds-checking interfaces. A program goes in as text, and is translated and run in small steps, with threads, atomic operations and signals. For C++ there are the grammar and the lists of what its text leaves open. Both texts are ISO's and not here. **What is not there yet:** everything that runs a program in C++; anything proved about a program; what only GCC and Clang have beside C23, such as `__attribute__` and `__int128`; files of the machine that it runs on, and commands.

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build these libraries with `lake build IsoC IsoCpp`. Each block below is a whole file, and `-- …` has what a command prints.

**A program runs by a profile and by answers.** What the standard leaves to an implementation, such as the size of `int`, is in a `Profile`: `.gcc` for GCC on x86-64 Linux, `.whole` for one that has every annex. What it leaves unspecified, such as which operand of `+` comes first, is a question at run time, and the answers come from outside:

```lean
import IsoC.Whole
open IsoC

def program := Program.ofText .gcc "#include <stdio.h>
int a(void) { putchar('a'); return 1; }
int b(void) { putchar('b'); return 2; }
int main(void) { return a() + b(); }
"

#eval (program >>= (·.outcome .gcc)).toOption.join
-- some { status := 3, output := "ab" }

#eval (program >>= (·.outcome .gcc (answer := fun _ => 1))).toOption.join
-- some { status := 3, output := "ba" }
```

**What means nothing stops with its place.** `undefined` is a run, or a translation, that the standard says nothing about, and `refused` is a rule whose violation a compiler has to report. Each has the clause and the paragraph. What nobody has written yet stops as `unsupported`:

```lean
import IsoC.Whole
open IsoC

def stop (text : String) : Option Stop :=
  match Program.ofText .gcc (text ++ "\n") >>= (·.outcome .gcc) with
  | .error why => some why
  | .ok _ => none

#eval (stop "int main(void) { int x = 2147483647; return x + 1; }").map toString
-- some "undefined: 6.5.1p5"

#eval (stop "int main(void) { int i = 0; i = i++; }").map toString
-- some "undefined: 6.5.1p2"

#eval (stop "int main(void) { int x; x = \"a\"; }").map toString
-- some "refused: 6.5.17.2p1"
```

**That nothing of a program is undefined** is the proposition `Program.isDefined`, for all arguments, every input and every answer. Nothing is proved with it yet.

**A grammar is data.** `Rule` has the syntactic categories of a language, and `ways` has the productions of each:

```lean
import IsoC.Gen.Grammar
open IsoC.Grammar

#eval Rule.name .shiftExpression
-- "shift-expression"

-- the paragraph that defines it
#eval toString (Rule.place .shiftExpression)
-- "6.5.8p1"

#eval (Rule.ways .shiftExpression).length
-- 3

-- C23 has 54 keywords
#eval (Rule.ways .keyword).length
-- 54
```

**So is what a text leaves open.** An entry of a list has its number there, and the paragraphs that it is about:

```lean
import IsoC.Gen.Lists
open IsoC

-- Annex J.2 has so many entries of what is undefined
#eval Lists.undefined.length
-- 221

-- in which order the arguments of a call are evaluated is unspecified
#eval Lists.unspecified.filter (·.places.contains ⟨"6.5.3.3", 8⟩) |>.map (·.number)
-- [16]
```

## From the command line

`lake exe lean-web-c file.c` translates a file and runs it: what it writes comes out, and its status is that of the command. `--unit other.c` adds a translation unit, `--whole` takes the profile with every annex, `--choices 7` answers all questions in another way, `--input file` is the standard input, and `--signal 2 1000` sends signal 2 after 1,000 steps. A program that stops says why, and ends with 124.

## Where it comes from

`crates/c-cpp-texts` reads both editions whole and prints them back to compare them with their pages; from what it has read it writes `lean/IsoC/Gen/` and `lean/IsoCpp/Gen/`. The rest is written by hand, each rule beside the paragraph that it comes from, `C23 6.5.7p9`. `cargo xtask coverage "C and C++"` counts the sentences: one counts when a comment or a stop has its own number, `C23 6.5.7p9/1`, and not when only its clause is named.

`crates/c-cpp-tests` has the suite `c-cpp/programs`: 1,324 small programs and 11 larger ones, each with every way in which it can end. 298 of them break one rule each, so that every paragraph of constraints has one, and 344 show something that is undefined. They are ours, and show what we take the text to say. `c-cpp/examples` has 1,041 examples that were written from single sentences before any program was asked; `first-runs.txt` beside them says how each answered the first time. `cargo run -p c-cpp-tests -- write <folder>` writes them into files, for who wants to give them to a compiler.
