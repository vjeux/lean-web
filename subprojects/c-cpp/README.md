# C and C++

What a program in C or C++ means, from the two standards: C23 (ISO/IEC 9899:2024) and C++23 (ISO/IEC 14882:2024), both languages with both libraries.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md), [spec 072](specs/072-c-and-cpp/spec.md)).

**What is there:** both grammars, and the lists of what the two texts leave open: what is undefined, unspecified or implementation-defined, by its place. Both are generated from the texts, which are ISO's and not here. **What is not there yet:** everything that runs a program. C comes first, and whole.

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build these libraries with `lake build IsoC IsoCpp`. Each block below is a whole file, and `-- …` has what a command prints.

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
