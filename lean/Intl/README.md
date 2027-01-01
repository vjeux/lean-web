# Intl

ECMA-402, the internationalization of JavaScript: `Intl` and what it changes of `toLocaleString`, `localeCompare` and the like. Spec [017](../../specs/017-ecma402-intl/spec.md), and its [plan](../../specs/017-ecma402-intl/plan.md).

`Gen/` is generated from the text of the standard, all of its steps and tables: a program that is ES2026 with ECMA-402 in it. `Gen/Next/Later/` is the one that has Temporal as well, and what Temporal changes in ECMA-402. The text leaves to implementations what depends on a language, and says what each answer has to be like: `Laws.lean` has all of that. The answers come from Unicode's data for more than nine hundred locales, which a program reads when it starts (`Implementation.lean`, `Answers/`, `Model.lean`). The order of strings is still missing: a run stops where a step asks for it, and says so.

## Use it from the command line

Write the data of the locales as one file, and give it to the program that runs JavaScript:

```sh
cargo run -p cldr -- data 49-1 target/cldr/49-1.txt
echo 'print(new Intl.DateTimeFormat("fr", { dateStyle: "full", timeZone: "UTC" }).format(0));' > /tmp/date.js
lake exe lean-web-run --host test262 --locales target/cldr/49-1.txt /tmp/date.js
# {"completion":"normal","in":null,"error":null,"printed":["jeudi 1 janvier 1970"],…}
```

## Use it from Lean

**Check what you have for a locale.** The requirements for data are functions, so whoever writes a pattern or reads one from a file can ask whether it is one that the standard allows:

```lean
import Intl.LawsTest

open Intl Intl.LawsTest

-- the pattern of a list has each of its two places once, the first one first
#eval ["{0} and {1}", "{1}, {0}", "{0}, {0}"].map fun s => isTemplate (.text s)
-- [true, false, false]

-- a format for the day and the month, and the same without a value for the month
#eval isFormat (format ["day", "month"])
-- true
#eval isFormat (with' (format ["day", "month"]) "month" none)
-- false

-- units that a program can ask for
#eval ["liter", "kilometer-per-hour", "light-year"].map isUnit
-- [true, true, false]
```

**Prove that an implementation is right.** `Lawful` is what the text asks of the data of one and of its answers about names, weeks, plural categories and letters, and `LawfulCollator` what it asks of the comparison of strings. `Intl.LawsTest` has a very small one, English alone, with the proof that it fulfils all of it, so you can begin with that. For the one with Unicode's data, `Implementation.is_lawful` says that it does when its data pass, and `cargo xtask conformance locales` looks at every locale. `Implementation.compares_consistently` says that strings can be sorted by it in every locale, whatever the data are. Of the texts that a run writes for numbers and ranges nothing is proved here. What follows from the requirements holds for each implementation that has such a proof:

```lean
import Intl.LawsTest

open Intl Intl.LawsTest

/-- Whoever sorts by it gets the same order for two strings whichever comes first. -/
example (o : CollatorOptions) (x y : List Nat) : byUnits.compare o x y < 0 ↔ 0 < byUnits.compare o y x :=
  (english_compares_lawfully.compares_consistently o x y x).2.1
```

**Ask what a clock shows somewhere.** The lines of the time zone database are here as they are published, and `Zones/` works out from them when a zone changes its clocks:

```lean
import Intl.Zones.Database
import Intl.Zones.Gen.V2026f

open Intl.Zones

/-- The zones of version 2026f. Which country a name is in matters for the primary names alone. -/
def zones : Database := .of Gen.V2026f.source { countryOf := fun _ => none }

-- at an instant, in seconds from the epoch: how far a zone is ahead of universal time, and its letters
#eval (zones.at? "Europe/Paris" 1782864000).map fun t => (t.offset, t.name)
-- some (7200, "CEST")

-- the instants at which a clock shows 2:30: none on the day it jumps ahead, and two on the day it goes back
#eval (zones.find "Europe/Paris").map fun all =>
  [(3, 29), (10, 25)].map fun (month, day) => instantsOf all (daysFromCivil 2026 month day * 86400 + 9000)
-- some [[], [1792888200, 1792891800]]

-- the next change of the clocks and the last one, seen from the same instant
#eval (zones.find "Europe/Paris").map fun all => (all.next? 1782864000, all.last? 1782864000)
-- some (some 1792890000, some 1774746000)
```

**Read a step of the standard as data.** Each algorithm has its name in the text:

```lean
import Intl.Gen.Program

open Ecma Ecma.Notation

#eval (Gen.Es2026.AnnexB.Intl.program.algs.find? n%"CanonicalizeLocaleList").map (·.params.length)
-- some 1
```

## What is in this folder

- `Laws.lean`: what an implementation answers (`Behaviour`), and what the text asks of these answers (`Lawful`), each with its section.
- `Behaviour.lean`: the answers of `Implementation` as the text speaks of them, a function that names the laws which the data of a locale break, and the theorem that what passes keeps to these laws.
- `LawsTest.lean`: the small implementation, and data that the requirements refuse. `BehaviourTest.lean`: what the checks of the locale data notice in a small release. `NumeralsTest.lean`: which patterns of dates ask for other numerals than their locale has, and how these are written.
- `Text.lean`: reading and changing short texts by total functions, with theorems about what each does for every text.
- `Implementation.lean`: what one brings, the data of the locales, the time zones and what a profile chooses, as one value.
- `Locales.lean` and `Available.lean`: which locales there are and where the data of each are. The engines have those that ICU takes from the data, by its own lists (`Data/Gen/Icu.lean`), and V8 other ones for each service. `AvailableTest.lean` has a small release with such lists.
- `Answers/`: what it answers to each operation that ECMA-402 leaves to it, by the parts of the text, as functions of the arguments and the store of a run; `Model.lean` is the model of ECMA-262 with these.
- `RealmTest.lean`: the 23 objects of a new realm are what the text says of them.
- `CorrectionsTest.lean`: what a profile does otherwise than the text, by the names of its corrections.
- `TextTest.lean`: the constructors, prototypes, slots and Records of the generated program are as the sentences of the text say.
- `Zones/`: the lines of the time zone database (`Source`), when a zone changes its clocks (`Transitions`), its names (`Database`), what an implementation answers to the operations of ECMA-262 and Temporal with them (`Answers`), and which version and names each engine has (`Profiles`). `Names` has what a locale calls a zone, by the data of Unicode; `ByIcu` has what ICU's data say of zones in their place, which all engines go by, and `Formatter` how each engine names the zone of a formatter. `Zones/Gen/` has the lines of each version of the database and of each update of ICU's data; `cargo run -p tzdb -- gen` writes them. `Compiled` reads the files that `zic` makes of these lines (RFC 9636) and the rules of `TZ`, and says what a clock of a machine shows: Node has it for the time in a report.
- `ZonesTest.lean`: the examples of the manual of `zic`, and that every line of the database is read. `ZonesByIcuTest.lean`: that every line of ICU's data is, and the names that engines have with them. `CompiledTest.lean`: the five files of RFC 9636, files that break one of its rules each, and the examples of the manual `tzset`.
- `RoundingTest.lean`: the steps of rounding give the text's own table of examples.

UTS #35 says how Unicode's locale data (CLDR) are read and what they mean. It is Lean here, too, and the data are an argument: `cargo run -p cldr -- data 49-1 <file>` writes those of a version as one file, and `Data.Release.read` reads it.

- `Syntax/`: the grammars of the text, generated from its pages, with a program that says whether a string is of one and takes it apart (`Accepts`, `Tree`), ranges of strings, and sets of characters.
- `Data/`: the elements of the data without those that nobody has confirmed, and where a value is found that a locale does not have: in the same locale, in its parents, or by an alias (`Lookup`).
- `Locale/`: identifiers and their canonical forms, likely subtags, and which subdivisions there are.
- `Names/`: names of languages, regions, scripts, calendars and fields of a date.
- `Numbers/`: patterns with their digits, compact and scientific numbers, currencies, units and quotients of two, ranges, plural rules with their samples, and numbers by rules (`Rbnf`).
- `Dates/`: patterns, the best one for a request, intervals, what each letter of a pattern writes, eras, periods of the day, and names such as "tomorrow".
- `Zones/`: the time zone database, its rules as transitions, and names of zones.
- `Regions/`, `Lists.lean`, `Segments.lean`: what regions prefer, lists, and breaks by language.
- `Collation/`: which collation a locale has, and a collator from its rules, which is made when somebody asks for it (`Collators`). The order itself is in `subprojects/unicode`.
- `RequestsTest.lean`: what the engines and the text say otherwise of a request for a date, one thing at a time, in a small release.
- `Matching.lean`: which tags a range such as `de-*-DE` is for (RFC 4647).

The words of ECMA-402 are not in this repository, so what is said about a step names its section. `lake build Intl` makes the library.
