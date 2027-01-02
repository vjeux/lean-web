# The notation

The notation is the language in which this project writes down what a standard says, so that a program can read it and an auditor can compare it with the standard (spec 010). A transcription is checked against the standard's text byte for byte, and Lean definitions are generated from it.

This is what a clause of ECMA-262 looks like in it (§14.6.2, the `if` statement):

```text
clause sec-if-statement-runtime-semantics-evaluation

  rules Evaluation

  rule IfStatement : `if` `(` Expression `)` Statement `else` Statement
    let exprRef = ? Evaluation of |Expression|
    let exprValue = ToBoolean(? GetValue(exprRef))
    if exprValue is true then
      let stmtCompletion = Completion(Evaluation of |Statement|^1)
    else
      let stmtCompletion = Completion(Evaluation of |Statement|^2)
    return ? UpdateEmpty(stmtCompletion, undefined)
```

## The files of an edition

Everything about an edition is in `spec-data/ecma262/<edition>/`:

| File | What it holds |
|---|---|
| `<top clause>/<clause>.notation` | The transcription of a second-level clause with everything under it, or of a first-level clause without its subclauses. |
| `layout/<top clause>/<clause>.html` | The clause's text with a hole in the place of everything that is transcribed: headings, notes and prose stay. |
| `layout/<top clause>/<clause>.words` | Where the standard does not use a construct's usual words, which of the others it uses. |
| `contents.txt` | The parts of the standard in its order, each with its number: properties are defined in this order. |
| `phrasebook.txt` | The words of every construct. |
| `missing.txt` | The clauses with something that is not transcribed yet, and how much. Steps with a mark, which names the Lean that does what they say, are nothing that is missing. `gen --check` compares it with the transcription. |
| `readings.txt` | Who has read which mark of a sentence (see "Sentences outside the lists"). `notation read` writes it. |
| `corrections.txt` | What the generated Lean has differently, because the standard contradicts itself there, or because engines or test262 do something else. |
| `LICENSE.md` | The standard's copyright notice and license. |

`cargo xtask gen` writes `lean/Ecma/Gen/<Edition>/` from the `.notation` files. `cargo xtask gen --check` prints them into the layouts and compares the result with the published `spec.html`, with the files that it imports in their place. `cargo xtask gen --coverage` lists the clauses that are not transcribed, or not whole.

`cargo run --release -p notation -- draft 14.6` reads a clause of the standard with the phrasebook and prints its notation; with `--write` it writes the three files, with `--problems` it lists the lines it can not read. A draft is only a start: what counts is what is committed and passes `--check`.

## Later texts

What comes after an edition, a proposal, a chapter that the standard's draft has by now or another standard that changes some of its clauses, is a text of its own: `spec-data/ecma262/<name>/`, or `spec-data/<input>/<version>/` of another standard. `about.txt` says what it is (spec 010 FR10):

```text
title: Temporal
input: tc39-temporal
file: spec.html
edition: es2026
without: sec-temporal-intl amends ECMA-402
instead: UTCOffset of sec-time-zone-offset-strings #667a3db4d1306faf
differs: sec-timestring #cbce06c0e539b631
```

ECMA-402 is such a text, `ecma402/13`, and the chapter of Temporal that amends it is one that comes after both. `about.txt` of that one says so:

```text
after: temporal, ecma402/13
takes-away: sec-formatoffsettimezoneidentifier of ecma402/13, for Temporal's has it with one parameter more
```

A chapter need not be a file: `era-monthcode` and `era-monthcode-intl` are both `spec.emu`, and each leaves out the chapters that the other has. A chapter that nobody has is an error.

- **`input` and `file`** say where its text is, and `edition` what it adds to. `after` has the later texts that it is written for as well: it is read with their names and words, and what it changes is a clause of the last of them that has one with that id. `without` names a chapter that is about another standard, which can be a text of its own.
- **It uses the edition's words**, and `phrasebook.txt` has those that are its own. Its `corrections.txt` is like that of an edition.
- **A sentence can say it, too**: “This definition supersedes the one provided in …” is the fact `supersedes(~sec-date~)`, and its clause `clause sup-date takes the place of sec-date`. It has all of its steps then, and none of the old ones to compare.
- **Between `<ins>` and `</ins>`** it has what it adds to the edition's text, and between `<del>` and `</del>` what it takes out: it is read with these changes made.
- **A clause can change one of the edition**: its id is that clause's, now or in `oldids`, or its heading is a link there. The notation says so, `clause sec-temporal-date in the place of sec-date`. One with `[...]` in it, or with rows of a table and no headings, adds to the clause: `clause sec-more-sizes adds to sec-sizes`. A production that takes the place of another in words only has a line `instead`, with a number that is made of the one that is there.
- **What it says again is no change.** In a clause that adds to another one, a sentence that stands there already only shows where the changes are. A table that the new steps of a clause look something up in stays, though the text does not show it again.
- **It can show only the beginning of an algorithm** and say that the rest is unchanged (“Intl era and monthCode”, CreateDateTimeFormat). What is new there stands behind the step that the text shows in front of it, also when another text changed the steps after this one was written, and all else stays with its corrections. What it takes out there is an error: nobody has said yet what that means where the steps are others.
- **It can show only a part of a clause**, such as one production of ten, or the early errors of one. What it doesn't show stays: a production, a rule, a table, an operation with another name. What it shows with `<del>` around it goes. The two look the same as a clause that is shown whole, so `gen` names what would stay, and `about.txt` has to say that this is meant: `shows-some: sec-imports-static-semantics-early-errors`. When the clause has one operation and the text shows one with another name, that is the old one's new name.
- **It can be in Markdown** (`markdown.rs`), as `README.md` of RegExp Legacy Features. It is read as a text that is written like the standard: a heading that leads to a clause of the edition is that clause, and any other one is a clause with the anchor that GitHub gives it, `get-regexpinput`; “Introduction” and “Current status” are none.
- **Its headings can be without types**: `RegExpAlloc ( _newTarget_ )`. Then `[headers]` of its phrasebook has the header in the notation, a line for each, and `RegExpBuiltInExec | operation RegExpBuiltinExec(…)` where the heading has another name for the operation.
- **It can say in sentences what it changes in the steps of the edition**, as Legacy reflection features for functions. Each such sentence is a correction, also of a header, and a theorem holds the generated steps against it.
- **It can have been written for an older edition**: `older: sec-patterns`. Then it adds only what the clause of today does not have, and a correction puts each of its other changes onto what is there; `gen` refuses a clause of which neither is the case, for a change got lost. A rule that it shows in an older form is nothing new. Where what it changes is in another clause by now, a correction of that one has the change; one that the edition has made itself is named with the reason, `there-by-now: sec-HostLoadImportedModule, it gets a ModuleRequest Record in ES2026`; and `stands-for: sec-imports-static-semantics-boundnames sec-static-semantics-boundnames` says which clause of today an operation was moved to. `adds-rows: sec-code-realms` says that a table of the text has only the rows that are new.
- **Its table of abstract methods can have names without types**: `ResolveExport(_exportName_ [, _resolveSet_])`. `[headers]` of the phrasebook has the cell and the header, `Link() | method Link(): normal(~unused~) | throw`. A method for which no Record of the program has steps, since those of another text have, stands under `[without]`: `Module Record.GetModuleSourceKind`.
- **Two texts can add rows to the same table.** All else that two of them change has to be written for the other.
- **A text can take a clause of another one away.** It strikes it: a clause between `<del>` and `</del>`, or one whose heading is between them, has the id of the other one, or that with `-deleted` behind it or `del-` in front of it. What goes although the text does not say so has a line `takes-away` with the reason. The clauses in it have to go, too. A clause that is new by its heading, `<h1><ins>…</ins></h1>`, can have taken in another one that `oldids` names; when it has a place of its own in the text before, too, the other one has to go.
- **Proposals are not written as evenly as the standard.** What is read is the standard's way to write the same: a step stands two characters deeper than the one above it and has one line, a heading without parameters has one, and `«` is not `&laquo;`. The place of a line is that of its first one in the file.
- **A sentence that it only repeats counts with the edition**: where a clause takes the place of another one, a sentence that both have is a unit there, and one that is new is a unit of this text, which waits for a mark. So does a clause that is there only for what stands in it.
- **An operation of our own goes where its text is there.** A text can call one of a text that it does without, and its phrasebook has steps of our own for it then. A program with both texts has that of the text, when the two have the same header.
- **Its corrections can be about a clause of an earlier text** that it says nothing about, where what it changes elsewhere asks for that. The program with both has them, and the one of the earlier text alone does not.
- **A name of a type means what its own text says**, also in a program with several texts: a “rounding mode” is a String of ECMA-402 and one of nine enums of Temporal. A text that comes after two that say different things has to say what it means itself.
- **What is changed is there.** `gen` fails when the clause or the production is not in the edition or is another one there, when a heading leads to nothing, when two texts change the same and neither comes after the other, when a text defines something again without saying what it takes the place of (an operation that two of them have with the same header and the same steps is the same one, and there once), when a table gets a second row for the same key, when a step still calls or a production still has what is gone, and when a correction of the edition is about what goes, unless the text corrects it too. `gen --check` also compares the heading, the steps and the grammar that such a clause had before its changes with those of the edition, since the text can have been written for an older one: `differs` has the clauses in which somebody has looked at what is not the same, with a number that is made of both.

**A whole standard that comes after an edition is read for some of its clauses.** The draft of the next edition says in most of its clauses the same as the edition in other words. `about.txt` of `ecma262/next` names the clauses that are read of it, and what each of them is for:

```text
has: joint iteration: sec-iterator.zip, sec-iterator.zipkeyed, sec-iteratorzip, sec-ifabruptcloseiterators, sec-getstringoption, sec-validatestringoption
```

A clause is read without those inside of it, which have to be named, too. One with the id of a clause of the edition takes its place, and all others are new. Steps that call what is neither here nor in a text before are refused, so nothing is forgotten that a feature needs. `gen --check` does not compare such a clause with the edition's, since it was not written for this one. A sentence that the replaced clause has as well is a unit of the edition and none of this text, and a mark can name the steps and the data of a text before it. The grammar behind “is refined using the following grammar:” is a definition also where its tag doesn't say so.

**Where the terms of a text do not let us write down what it says**, it has no `contents.txt`, no notation and no layouts. `gen` reads it from the pinned source each time, and every line has to be read; `gen --check` prints it back all the same. What a layout would have is in a file: `marks.txt` has a line `<unit> <mark>` for each sentence that has one (see "Sentences outside the lists").

**Which of them go together is in `layers.txt` of the edition.** A layer is a program of its own, beside that of the edition and that of the edition with Annex B:

```text
Next: next, defer-import-eval, source-phase-imports, regexp-buffer-boundaries, await-dictionary, error-stack-accessor, error-capturestacktrace, regexp-legacy-features, legacy-function-reflection in lean/Ecma/Gen/Es2026/AnnexB/Next
Next.Later: temporal, era-monthcode, import-text in lean/Ecma/Gen/Es2026/AnnexB/Next/Later
Intl: ecma402/13 in lean/Intl/Gen
Next.Later.Intl: ecma402/13, temporal-intl, era-monthcode-intl in lean/Intl/Gen/Next/Later
```

A line has the name of the layer, the texts that it adds in their order, and where its modules go, which is a directory of the same name. `Next.Later` is inside of `Next`: it has the texts of that one first, and defines only what is not the same as there. So there is a program with the draft's features and the proposals whose license lets a release have them, and one with Temporal on top of it. A program has every proposal, and what an engine doesn't ship is a correction by which its profile refuses the syntax or leaves out the property (`no-deferred-imports`). The programs without a text are the same whether it is there or not: what is made of a text whose words must not be in a release is in modules that no release has, and in no other (spec 003 FR14, spec 007 FR12). What is made of every one of them is committed, so `gen` needs them all, and writes nothing where one is not fetched. A later text changes the edition first, and Annex B changes what comes of that. It applies to modules, and Annex B doesn't: a layer whose texts change what a |Module| can have in it has a grammar for modules, too, `ModuleGrammar`.

### Another standard that is written so

ECMA-404, the syntax of JSON, is in the markup of ECMA-262, so the same reader takes it (`json.rs`): a standard by itself, which comes after none. `spec-data/ecma404/<edition>/` has its phrasebook, with the tables whose cells the Lean has, and its marks. Its productions and tables are read from its own page each time, and `gen --check` prints the whole page back. `notation units --text ecma404` lists its sentences. In a table, `U+0074 U+0072` are the characters of one cell, a code point has the name that stands beside it on either side, and `` `\b` `` with one backslash is as it stands, where ECMA-262 writes two.

## A transcription file

A file is a list of clauses. What a clause defines is indented by two spaces, steps by four, and the steps under a step by two more. An empty line means nothing.

| Item | What it defines |
|---|---|
| `grammar` | Productions, on the lines under it (see [Grammar](#grammar)). |
| `operation ToBoolean(argument: language value): Boolean` | An abstract operation. |
| `numeric operation Number::add(x: Number, y: Number): Number` | An operation of a numeric type. |
| `host operation HostMakeJobCallback(callback: function object): JobCallback Record` | A host-defined operation. Steps under it are its default implementation; without any, the host does it. |
| `implementation operation …` | An implementation-defined operation. Steps under it are the default implementation of the standard, which this implementation has; without any, the host does it. |
| `sdo BoundNames(): List of String` | A syntax-directed operation. Its rules follow; steps under the header are for the alternatives without a rule. |
| `method HasBinding(N: String): Boolean for Declarative Environment Record as envRec` | A method of the Records of a schema, and the alias its steps use for the receiver. |
| `internal method [[Get]](…): … for ordinary object as O` | An internal method of a kind of object. |
| `function Promise.prototype.then(onFulfilled: anything, onRejected: anything)` | A built-in function. `function get Map.prototype.size` is a getter. |
| `shorthand IfAbruptCloseIterator(value: anything, iteratorRecord: anything)` | A name for some steps, written out wherever it is used. |
| `rules Evaluation` | The rules after it define more of an operation that another clause declares. In Annex B it can have facts, for rules of the main text that are also those of other alternatives: `where ruleLike(⟨Term :: ExtendedAtom⟩, ⟨Term :: Atom⟩, symbol \|ExtendedAtom\|, symbol \|Atom\|)`. |
| ``rule Statement : LabelledStatement`` | The definition of the operation for an alternative. Several `rule` lines after each other share the steps under the last one. |
| ``errors Block : `{` StatementList `}` `` | The early errors of an alternative, one per line under it. |
| `table table-…` | A table that algorithms look something up in: `` `b` => 0x0008 `` per line. With more than two columns it has their headings, `table table-x ("Element Type", "Element Size", …)`, and a step names the ones it means: `#tableValue(~table-x~, "Element Type", type, "Element Size")`, `#isInTable(~table-x~, "Code Point", cp)`. It can also name them by the numbers that they have in the text: `#tableValue(~table-x~, 1, type, 3)`. `#tableColumn(~table-x~, 1)` is the List of everything in a column, and `#tableRows(~table-x~)` that of the rows, each a Record with a field for every column: `for each row in #tableRows(~table-x~)`, `row.[[Size]]`. `#recordOfColumn(~Hat Record~, ~table-x~, "Size")` is a Record with a field for each row, which the first column names. A cell can be a List, `« "s", "m" »`; one with nothing in it is `~empty~`. |
| `object %Promise.prototype%` | An intrinsic object, and what the clause says about it (see [Objects](#objects-of-a-realm)). |
| `property Promise.prototype.constructor` | A property that has a clause of its own and is not a function defined there. |
| `defaults` | What holds for built-in objects unless a clause says otherwise (§18). |
| `extension` | Productions of Annex B, which add to those of the main text or take their place, with what the text says about them as facts: `where augments(symbol \|IfStatement\|, ~sec-if-statement~)`, `where nonstrict()`. |
| `redefinition ParsePattern(patternText, u, v)` | Other steps for an operation of the main text, in Annex B. |
| `equation EpochTimeToDayNumber(t)` | A function of numbers that an equation of the text defines, with one step for its value, or one for each case: `if y modulo 4 != 0 then return 365`. What it calls twice with the same arguments is generated once, before the steps. |
| `constants` | Constants with their values, one `where constant(@msPerDay, 86400000𝔽, @msPerHour * …)` for each: its value, and how the text calculates it when it says so, which has to give the same number (§21.4.1.2). |

A parameter is `x: T`, `optional x: T` or `rest x: T`. A header can end in `skipping return checks` (§5.2.4.1).

**Corrections.** A transcription says what the standard says, also where that can not be run. `corrections.txt` lists the steps that are generated differently: the clause, the algorithm, the step as it is written, and the one that takes its place. Several steps can take the place of one, and all have its number then, so that a run that stops there names a step of the standard. One that is there already can be one of them, `step 5 …`, with `…` for what stands under it, and others in front of it and behind it. When it goes on with an “else”, one that ends with an “if” can stand in front of it: `if x is ~huge~ then return 5`, `else if x is ~small~ then …`. With `member`, one of the fields that a table lists of `<clause> <Record>` has another type. With `adds`, a correction adds items to a clause instead, such as an early error rule that is missing. With `production`, it has another production in the place of one, and with `production A, alternative 2 #<number>` only another alternative, or several, whose number is made of the one that is there. With `header` and `becomes`, an operation has another header: so it is where a text says in a sentence that it takes one parameter more. A step can have such a number, too, `step 7 #<number>`, and only the one that takes its place is written: so it is for a text whose words are not here. Or only the part of its line that is another one: `has`, an expression, `in the place of` and the one that is there. What only some engines do asks for the profile: `if #has(~limit-of-an-iterator~) and … then` holds where the profile has the correction of that name (`Profile.corrections`), and `gen` writes the names that are asked for to `Corrections.lean`. The same question on a property that a correction adds, `where #has(~internal-error~)`, gives the property to these profiles only, and `leaves out` in the place of `adds` takes a property that the standard has away from them (`PropertyDef.only`). On a setter alone it gives these profiles the setter, and the others have the getter without it. A correction can only ask for itself, and a transcription for none. A text of the web has corrections of its steps only, and none of a `helper`, which is ours and has no text to be wrong about. The name of a correction is that of the page in [spec-issues](spec-issues/README.md) that explains it (spec 010 FR7).

**`untranscribed`** in the place of steps, or of an early error, says that the standard defines something here that is not in the notation yet. Its text stays in the layout, `--coverage` counts it, and the generated Lean carries the mark, so that a run which needs it stops as unsupported instead of doing something wrong (spec 004 FR17).

## What Records and objects have

A table that lists what a Record, an object, a property, an execution context or an interface has is an item with that word and what it lists the members of:

| Item | A line under it |
|---|---|
| `fields Iterator Record` | `[[Done]]: Boolean`, the name of a field and its type. The type can be one of the values that a table lists: `one of #tableColumn(~table-x~, "Size")`, or `one of #flattened(…)` where its cells are Lists. `for ~field~, ~method~` says for which values of [[Kind]] it is there. When steps look something up in the other columns of the table, these stand behind it: `fields Hat Record in table-hats ("Field Name", "Size", "Colour")` with `[[Top]]: integer => 2 => ~red~`. A step can then make a Record with one value in every field: `#recordOfAll(~Hat Record~, 0)`. |
| `slots bound function exotic object` | `[[BoundThis]]: language value`, an internal slot and its type. |
| `attributes property` | `[[Writable]] for data: Boolean default false`: what the attribute is there for, its type and its default value. |
| `components execution context` | `~Function~`, a state component. |
| `properties iterator interface`, `optional properties iterator interface` | `"next": function object` |
| `results numeric type` | `algorithm "Number::add": Number`, an operation and what it returns. |
| `abstract Environment Record` | `HasBinding(N: String): normal(Boolean) \| throw`: the header of a method that the schema's subclasses have steps for. |
| `closure Matcher(MatchState, MatcherContinuation): MatchState \| ~failure~` | Nothing: a kind of Abstract Closure, by what a sentence says that it takes and returns. |
| `abstract object` | `[[Set]](propertyKey, value, Receiver): Boolean`: an essential internal method. A parameter without a name is `_`. |

`cargo xtask gen` checks them against the steps, the headers of methods and the realm (spec 010 FR13): a step can not make a Record with a field that its schema does not have, nor read, ask for or set a field or slot that no table, list of slots, fact, Record or sentence of the phrasebook gives to anything. In a layout the captions of these tables are `{{members * Fields}}`, `{{abstract}}` or `{{internal}}`, and their cells `{{name}}`, `{{type}}`, `{{only}}`, `{{default}}`, `{{method}}` and `{{signature}}`; `{{name same}}` says that the type of the row above holds for this one, too. A sentence that says what a Record has is `{{record}}`, and one that says what a kind of closure takes and returns `{{closure}}`.

## Objects of a realm

What a clause says about an object, a property or a built-in function is written as facts, one `where …` line for each sentence:

```text
clause sec-properties-of-the-promise-prototype-object

  object %Promise.prototype%
    where is(%Promise.prototype%)
    where ordinary()
    where slot([[Prototype]], %Object.prototype%)

clause sec-promise.prototype.constructor

  property Promise.prototype.constructor
    where value(`Promise.prototype.constructor`, %Promise%)
```

The facts are the patterns of the phrasebook's `[fact]` section: `constructor(%C%)`, `slot([[F]], v)`, `property("name", v)`, `exotic(~Array exotic object~)`, `length(2𝔽)`, `name("[Symbol.iterator]")`, `async()`, `attributes(Record { [[Writable]]: false, … })`, `value(p, v)`, `accessor(p, …)`, `see(~sec-math-object~)` and a few more. `slots([[F]], v, [[G]], w)` is `slot` for several at once. What a slot has can be a List or a Record, `#newSymbol("description")` for a new Symbol in each realm, or `~implementation-defined~`: then the implementation is asked for it by the name of the object and the slot, `%Intl.Collator%.[[AvailableLocales]]`. `valueOf(%Intl%, "Collator")` says that another clause makes this object the value of that property, and `gen` looks whether it does. `_NativeError_` in a name stands for each of the native errors (§20.5.6), and `_TypedArray_` for each of the constructors in the table of §23.2. A property's steps, when it has any, are those of “an object created by the following steps”.

From these items the generator makes the intrinsic objects with their properties, and the properties of the global object. The *"length"* of a function is the number of required parameters in its heading, and its *"name"* the key of its property, unless a fact says otherwise. A kind of function that has no name, and only sentences about it, is `function Collator compare function(optional x, optional y)` with the facts `anonymousFunction(~Collator compare function~, [[Collator]])`, `called(F, x, y)` and `length(2𝔽)`. It is no object of the realm: `#anonymousFunction(~sec-collator-compare-functions~)` in a step creates one, and *F* is the one that runs. A function that something names, such as `%Array.prototype.values%` or `%get RegExp.prototype.flags%`, is an intrinsic of its own.

## Grammar

Productions are written the way ECMA-262's source writes them, with an alternative on each line:

```text
  grammar
    ArrowFunction[In, Yield, Await] :
      ArrowParameters[?Yield, ?Await] [no LineTerminator here] `=>` ConciseBody[?In]
```

`` `if` `` is a terminal, `Name[+A, ~B, ?C]` a nonterminal with its arguments, `X?` an optional symbol, `<LF>` a code point with a name, `[+P]` and `[~P]` conditions on a parameter, `[lookahead != …]`, `[lookahead == …]`, `[lookahead ∈ …]` and `[lookahead ∉ …]` lookahead restrictions, `but not` an exclusion, `one of` a list of terminals, `> any Unicode code point` a phrase, `[> but only if …]` a condition on the text that was matched. `:`, `::` and `:::` are the syntactic, the lexical and the numeric string grammar (§5.1.5).

An alternative of a production has an id, `IfStatement.2`: the nonterminal and the position of the alternative, from 1, as written. A rule names it by its text. When a rule writes an optional symbol without its `?`, it is for Parse Nodes that have it; when it leaves it out, for those that do not.

## Steps

| Notation | The standard's usual words |
|---|---|
| `let x = e` | Let _x_ be e. |
| `let (a, b) = e` | several aliases from one List |
| `set x = e`, `set o.[[F]] = e` | Set _x_ to e. |
| `return e`, `perform e` | Return e. Perform e. |
| `throw TypeError` | Throw a *TypeError* exception. |
| `assert c` | Assert: c. |
| `assert "…"` | An assertion that a run can not check. The phrasebook lists them. |
| `note "…"` | NOTE: … |
| `if c then s`, `if c then s else t` | If c, s. If c, s; else t. |
| `if c then`, `else if c then`, `else`, with steps under them | If c, then … |
| `while c`, `until c`, `repeat` | Repeat, while c, … |
| `while c do step` | the same on one line, with a single step |
| `for each x in xs` | For each element _x_ of xs, do … |
| `for each x in xs do step` | the same on one line, with a single step |
| `for each (k, v) in x` | For each _k_ → _v_ of _x_: the entries of a map, or the items of a struct |
| `for each (a, b, c) in xs`, `for each tuple (a, b) in xs` | For each (_a_, _b_, _c_) of _xs_: each item is a List, and its parts get these names. One of two says that it is a tuple |
| `by type of x in ~table-t~`, with a `case Boolean` for each type under it | Return the value that _x_ corresponds to in Table t, whose rows have the steps for each type |
| `in any order` | Perform the following substeps in an implementation-defined order … |
| `break`, `continue` | not in ECMA-262; other standards use them |
| `catch e of result` (block) | And then, if an exception _e_ was thrown: (Web IDL) |
| `jump to "loop"`, `[loop] s` | Jump to the step labeled _loop_. _Loop_: s. A jump goes to a step of the lists around it, forwards or backwards. |
| `let x = Op(y) or jump to "return" with z` | Let _x_ be …. If this throws an exception, set _z_ to the completion value representing the thrown exception and jump to the step labeled return. (Web IDL) |
| `landing` (block) | At this point _z_ will be set to …, with the steps from there on. (Web IDL) |
| `#append(x, xs)` | an action of the notation (see [Primitives](#primitives)) |
| `IfAbruptCloseIterator(value, iteratorRecord)` | a shorthand |
| `s; t` | two steps on one line. Nothing stands behind one that leaves (`return`, `throw`, `break`, `continue`, `jump to`): it would never run, and is refused. `if c then return x else t` says what is meant |

`[step-label] s` is a step with an id, or in a web standard one that others jump to. In the generated Lean a list with such steps is a loop over the pieces that start at them (`Scope` in `crates/notation/src/lean.rs`), so the machine needs nothing for it. A closure's steps are under the step that makes it:

```text
    let stepsFulfilled = closure(value) captures (promiseCapability)
      return ? Call(promiseCapability.[[Resolve]], undefined, « value »)
```

## Expressions

| Notation | Meaning |
|---|---|
| `x`, `this`, `NewTarget` | an alias, the *this* value, NewTarget |
| `undefined`, `null`, `true`, `"text"`, `1𝔽`, `-0𝔽`, `NaN𝔽`, `1ℤ`, `%Promise%` | values of the language |
| `10`, `0x10FFFF`, `0.5`, `+∞` | mathematical values |
| `@msPerDay` | a constant that a clause of the standard defines; the generated Lean has its value |
| `~normal~`, `[[Value]]`, `` `if` ``, `<0x0020 SPACE>` | an enumeration value, a field's name, source text, a code unit |
| `« a, b »` | a List |
| `Property Descriptor { [[Value]]: v }`, `Record { [[Key]]: k }` | a Record |
| `x.[[F]]` | a field of a Record, or an internal slot of an object |
| `#fieldNamed(x, n)`, `#hasFieldNamed(x, n)` | the one whose name is the value of _n_, an enumeration value, a String or an integer: _x_.[[<_n_>]] (ECMA-402 §5) |
| `xs[i]` | an element of a List, from 0 |
| `ToString(x)` | an abstract operation |
| `envRec.HasBinding(N)`, `O.[[Get]](P, Receiver)` | a method of a Record, an internal method of an object |
| `f.(a, b)` | calling a closure or an algorithm that `f` holds |
| `BoundNames of \|BindingList\|`, `Contains of n with (symbol \|SuperCall\|)` | a syntax-directed operation, with arguments |
| `\|Expression\|`, `\|Statement\|^2` | the part of the Parse Node that the rule is for: its only |Expression|, its second |Statement| |
| `thisNode`, `this \|ObjectLiteral\|` | that Parse Node itself |
| `symbol \|Script\|`, `symbol \|FormalParameters[+Yield, ~Await]\|`, `` symbol `super` ``, `algorithm "Number::add"` | a grammar symbol, one with its parameters, an algorithm, as values |
| `? e`, `! e` | ReturnIfAbrupt, and an operation that never gives an abrupt completion (§5.2.4) |
| `a + b`, `a - b`, `a * b`, `a / b`, `a modulo b`, `a ^ b`, `- a` | arithmetic (§5.2.6) |
| `closure(x, optional y) captures (a)`, `job closure()` | an Abstract Closure, a Job Abstract Closure |
| `the r in rs satisfying (c)`, `all r in rs satisfying (c)` | the element that fits, a List of those that do |
| ``table (`+` => algorithm "Number::add", …)[opText]`` | the value beside `opText` in a table written in the step |
| `#stringLength(s)` | a primitive |

## Conditions

`x is y`, `x is not y`, `x is one of (a, b)`, `x is not one of (a, b)`; `x is a Number`, `x is not a (String | Symbol)`; `x is present`; `d has field [[Get]]`, `O has slot [[Call]]`, `O has method [[Construct]]`, and `has no …`; `xs contains x`, `xs does not contain x`; `some r in rs satisfies (c)` (its steps can use `r`), `every …`, `exactly one …`; `a < b`, `<=`, `>`, `>=`, `=`, `!=` on mathematical values; ``n derives ⟨Statement : LabelledStatement⟩``; `not`, `and`, `or`, `if a then b`, with parentheses; `#isFinite(x)`, a predicate.

`and` and `or` are decided from the left and stop when they are.

## Types

Words name a type (`language value`, `nonnegative integer`, `Property Descriptor`, `Realm Record`, `ordinary object`); `T | U` is either; `List of T`, `nonempty List of T`; `normal(T)`, `throw`, `return`, `break`, `continue`, `abrupt` are completions; `Record { [[K]]: T }`; `closure(T, U): V` is an Abstract Closure with those parameters and that result; `T except U`; `integer from 2 to 36`, and `integral Number from +0𝔽 to below @msPerDay` without the upper bound; `Object with slot [[S]]`; `|FormalParameters|` is a Parse Node; `~unused~`, `undefined` and other values are the type with that one value; `anything`.

## Early errors

`error if c` is “It is a Syntax Error if c.”, `x must cover |N|` a cover grammar's rule (§5.1.4), `when c: rule` a rule that depends on a condition, `rules of ⟨A : B⟩` the rules of another alternative.

## Primitives

What the standard says in prose is one primitive each: `#name(…)` in an expression is a `Prim` of `lean/Ecma/Notation/Prim.lean`, in a condition a `Pred`, as a step an `Action`. There, each has the sentence it stands for and its clause as its documentation, and the machine gives its meaning (spec 011 FR2). There is no other way to say something in prose: a sentence that fits no phrase stays `untranscribed`.

`|A[+B]|` is a nonterminal of its own (§5.1.5.4), and our Parse Nodes do not say with which arguments they were made. For `#itemsIn(symbol |A[+B]|, node)` the generator takes the production that has `A[+B]` on its right-hand side, and makes an operation that looks for the `|A|` among the children of its nodes. Where the grammar alone does not tell the arguments, as in `C[B] : A[?B]`, it refuses the step.

## The phrasebook

`phrasebook.txt` is the only place where English gets a meaning (spec 010 FR3). An entry is a pattern in the notation and, under it, the words that stand for it:

```text
#stringConcat($xs...)
  the string-concatenation of $xs{,and}

$op of $n
  $op of $n:single
  the $op of $n:single {the}
```

The first wording is the usual one. Another has a label, and the words file says where it is used: `sec-isstrict 1 1 2=the` is clause, item, step, and the part of the step's term whose wording it is. Of several entries that fit, the most specific pattern gives the usual words.

A place is `$x`. After a colon it can have a category: `$x:sum` takes a sum or something narrower. Categories are levels of precedence, so that “_a_ + _b_ × _c_” reads one way: `expr`, `sum`, `product`, `power`, `prefix`, `single`, `atom` for expressions; `cond`, `either`, `both`, `test` for conditions; `type`, `onetype`, `kind` for types. A phrase that ends in a place takes as much as fits there. `$x:Step` starts with a capital letter. `$xs{,}`, `$xs{,and}`, `$xs{,or}` are lists, `$xs{, and}` and `$xs{, or}` those with the word before every item, `$xs{•}` one with a line for each item, `$xs{¶}` the rows of a table. `a(n)` is “a” or “an” by the word after it. `_$x_` in a pattern is the alias whose name is in the place `$x`, for a step that gives an alias a value and then uses it. `@child($n, 2)` is a pattern for what has no notation of its own, by the name of its constructor; an argument can be a list, `@prim(neg, [@var($x)])`. `{unread}` marks words that are printed for a pattern but are read as something else first.

A name for a type is a line `name | one | several` under `[typenames]`, or `name` alone when these are “a name” and “names”. What the type is, when the generator does not know the name, stands behind it: `month code = String`, `hat | the hat | hats | String`. `[claims]` lists the assertions that a run can not check, `[host]` the host-defined operations that the text asks for in passing, `[parents]` which schema of Records extends which, `[created]` the internal slots that a kind of object is created with, where no table lists them, `[forms]` the fields and slots that only a sentence gives to Records, values and objects, `[members]` what tables list the members of that is no type. `[asides]` lists what can follow a sentence for the reader only, such as `" (see {x})."`, where `{x}` is a reference to a clause. `[remarks]` lists the sentences about built-in objects that say nothing the data needs, by how they start, or whole clauses, `#sec-…`: any other sentence there has to be a fact.

`[tables]` lists the tables that steps look something up in, with the columns that they need: `table-x: 1 3`. With more than two of them, or with `by name` behind them, steps name the columns, by their headings or by the numbers that they have in the text. What is generated has the numbers only, `table-x:1:3`, and a field `1` in the Record that a row is (`columns.rs`); in the texts of the web such a field has the heading as its name. `with plain keys` says that the first column has Strings without a mark: `fluid-ounce`. `[captions]` has the captions of tables with members that have none of the usual forms, each with the kind and the name in front: `fields ToLocalTime Record | …`. `[cell]` is for what stands in cells alone.

`[operations]` has operations of our own, in the notation, for words whose meaning needs steps, by the clause with those words: “If _R_ contains any |GroupName|” asks for the pattern that an object was made from. They are generated into `Clauses/OwnOperations.lean`. `[implementation]` has the steps of the operations that the text leaves to an implementation, by their clause and with the header that the text gives them.

`[prose]` is for the built-in functions that the standard describes in a sentence instead of steps: the pattern has the steps that the sentence means, with `;` between them. A function without steps and without such a sentence is in the notation as `untranscribed`, so that its object is there and a call of it stops as unsupported. Where the sentence comes after steps that do not end with a result, it is a fact of the function, `where result(#localeCompare(S, thatValue))`: the last step. Every algorithm that gives a result has to give one wherever its steps end.

**One reading.** The words of a line must have exactly one reading; `draft` refuses a line with several, and `gen --check` reads the standard's text again and compares what it reads with the transcription. Without that, two constructs with the same words could be mixed up and still print the right text. A wording without any place says what exactly that text means, as a whole, and no other reading of it counts. A line with more readings than can be looked at is refused too.

**No call the text does not make.** A meaning that calls an operation of the standard has its name in the words; the few that do not are listed under `[unnamed]`, each with what the words say. (The web standards name an algorithm by other words than its name, so their phrasebooks have no such section.) “Create own properties” is not a call of DefinePropertyOrThrow. A place that a meaning uses twice can not hold a call: “the A of _x_ has two different entries” would evaluate it twice, and two evaluations give two sets of Records. `some xs in « A of x » satisfies (…)` names the one result. In a text of the web the reader gives it the name `it` by itself: “append _c_ to the current attribute's name” is `let it = TheCurrentAttribute(); set it.[[name]] = Appended(it.[[name]], c)`, and a condition becomes `some it in « … » satisfies (…)`. Where the meaning makes the call in some cases only, or makes a new value of it, such words stay without a meaning, and a phrase with their own words says what they mean.

**Nothing is lost.** A new phrase can make a line unreadable that was read before. `draft --write` writes nothing when a clause would have less than it has; `--lose` writes it all the same.

**Words by their place.** Where the terms of a later text do not let us write its words down, its phrasebook has the place where they stand instead, and `gen` takes them from the pinned source:

```text
let $x = #floor($q)
  @sec-round:12.4-61 $x=9 $x=42 $q=48-60 #7c0361be6c297fee {largest}
```

That is line 12 of the clause, counted from its opening tag in the file that has this tag, and there the characters 4 to 61, with `$x` in the place of the 9th and the 42nd, and `$q` in that of the 48th to the 60th. The number at the end is made of the words, so that `gen` refuses a meaning whose words have changed. Several lines are one with a space between them: `@sec-round:12-14.4-161`. A place can stand wherever words do, also under `[typenames]` and `[asides]`.

**An entry says what a wording means, and does not repeat a step.** A whole step with its own names, `if a is not b and … then return c`, is that step again in our spelling, which is what must not be here. So the names are places, and what the step is made of has entries of its own.

- `notation places --edition <name> <file>` takes a phrasebook with words and prints it by places. For each wording it takes the first place in the text that has it.
- `notation words --edition <name>` prints the phrasebook of a text with the words at its places, to read it or to add to it.

## The layout

A layout is the standard's text with a hole for each transcribed piece, in order: `{{header}}`, `{{for}}`, `{{skip}}`, `{{param}}`, `{{use}}`, `{{steps}}`, `{{prose}}` for the steps that a paragraph says, `{{grammar}}`, `{{rules}}`, `{{rule}}`, `{{error}}` and `{{more}}` for its further lines, `{{value}}` for a rule written “The MV of … is …”, `{{property}}` for the path in a heading, `{{fact}}`, `{{table}}`, `{{key}}` for the first cell of a row and `{{cell}}` for another; `{{cell same}}` says that the next cells of the row are those above, which are as high as both rows, `{{cell under=1}}` that the first cell of the row is the one above it, `{{cell words}}` that it has a calculation, `{{cell sentence}}` something that the phrasebook has for cells alone, `{{cell code points}}` the characters whose numbers it lists, `{{cell nothing}}` nothing, `{{cell empty}}` that nothing is in the next one, and `{{cell wide}}` that the cell is in two columns at once. `{{instead}}` is the sentence that says which clause this one takes the place of. `{{equation}}` is an equation, `{{fact 7 9}}` a sentence whose first line has seven words and whose second has nine. The table with the cases of an algorithm is after `{{steps}}`: `{{key}}` is the type of a case, `{{cell}}` its step as a sentence, and `{{cell steps}}` its steps as an algorithm. `{{clause <id>}}` stands for a subclause with files of its own. Some holes have options for how the source is written: `{{rule block}}`, `{{grammar keep=A}}`, `{{header flat open}}` for parameters that are no deeper than the name and the last without a comma. Every part of every item has to be in exactly one hole.

In a words file, ` @declared="x"` after the labels gives the attributes of a step, ` ~ (see …)` what follows it for the reader only, and ` %tbody` how the table under it is written, or ` %rows=4,2,comma` a Record with a line for each field: how much deeper than the step these are, and the line that ends it, and whether the last has a comma.

## The web standards

The texts of the web are transcribed into the same notation, each as a whole before the next (spec 020 FR1). The Infra Standard, whose words all the others use, is the first. `spec-data/<standard>/<version>/` has a phrasebook and files with entries:

```text
clause concept-event-listener-flatten: To flatten _options_:

  operation FlattenOptions(options)
    if options is a Boolean then return options
    return options.[[capture]]
```

The id is that of the definition in the standard, and the words after it are the standard's own. A sentence in a paragraph that defines nothing has no id: the entry has that of its heading, `prose shadows: On getting, they must return their current value.`, and whatever calls the operation rests on the unit of that paragraph (`shadows/requirement-2`). An entry says where its steps come from:

| | |
|---|---|
| `clause` | an algorithm that the standard writes as steps |
| `prose` | a definition that it gives in a sentence |
| `open` | what it leaves to the user agent, with a line `chosen: …` for what is decided here |
| `helper` | an operation of ours beside a definition, with our own words for what it does: what several sentences say with it (“remove the first code point from _s_”), or what a word of the notation is. It transcribes nothing, so no unit is done by it. A second agent reads it all the same, and every unit whose steps call it waits for that |
| `own` | only in `spec-data/page/`: an algorithm that no standard has, with the reason for it |
| `data` | only in `tables.notation`: a table of the page, which a program writes ("Tables of a fixed form") |

`gen --check` reads every step of the standard with the phrasebook, compares what it reads with the entry, prints the entry back (below), and looks for every quoted sentence. There is no layout: the standard's text is not kept here.

What differs from ECMA-262's transcription:

- **The largest phrase is meant.** These standards leave to the reader what a thing is (“append _attribute_ to _element_” is not about a list), so of several readings the one with the fewest phrases counts. Two that are equally large are still an error.
- **`[slots]` and `[attributes]`** in a phrasebook list what an object has (“_event_'s dispatch flag”, “_event_'s `type` attribute”), a line each. A phrasebook goes on with that of the Infra Standard.
- **What a closure captures** is found out, and an algorithm without a last “return” returns `~unused~`. An alias that a closure takes and that some step sets is one place for all of them, a Record with the field `[[value]]` in the generated Lean. A closure can also take an alias that only a later step gives a value, or itself, as the steps of Streams' _pullAlgorithm_ perform _pullAlgorithm_: that Record is there before the first step.
- **A text can begin an alias with “Set”.** The first step that sets one which nothing lets be something is the one that defines it, unless a step before it speaks of the alias or is left out. It is refused when nothing reads the alias, for that is what a name with a mistake looks like, and when a step reads it where a run can come without a value for it: every way there is followed, through conditions, loops and jumps (`crates/notation/src/given.rs`). The aliases that begin so stand in `missing.txt`, under `[begun with set]`.
- **Several members can share a definition**: “The ⟦`x`⟧ attribute” of `DOMPointReadOnly` and of `DOMPoint` (Geometry §2). Its steps are written once, `operation get DOMPointReadOnly.x(thisObject)` with `where also("DOMPoint")` under it, and each interface has the member with them. `gen --check` compares the names with the IDL.
- **A text describes an algorithm for an interface** and gives it no name: “Their transfer steps, given _value_ and _dataHolder_, are:” (HTML §2.7.2). The entry has a name of its own, and `where called("transfer steps of ImageBitmap")` under it says by which name the Record of the interface has it (`lean/Web/Idl/Records.lean`). Several interfaces can have one algorithm in this way, as the five lists of SVG have one for `supported property indices of SVGLengthList` (SVG 2 §4.5.4).
- **Nothing gets lost on the way to the Lean.** The generator refuses a closure without steps, steps under a line that has no place for them, and a step that uses a name after a loop over things with the same name: a loop writes over it (`crates/notation/src/loops.rs`).
- **An answer that a text does not say.** “A given `GPUObjectBase` _object_ is valid to use with a _targetObject_ if the all of the requirements in the following device timeline steps are met” (WebGPU §3.1.2) has points that say when the answer is no. An algorithm whose steps return `false` somewhere and `true` nowhere returns `true` at its end. That step is ours: the generated Lean has a remark in front of it, and `web check` says of each text how many there are.
- **A step that is left out** is `untranscribed`, and a run that gets there stops with its place; `note "(left out) …"` stands for steps that nothing can see, with the reason.

`cargo run --release -p notation -- web text <standard> <id> …` shows what the standard says, `web draft` reads it, `web fill <standard> <file>` writes the steps of the entries that have none, and `web missing` lists the operations that are called and not defined. `missing.txt` has them too, with the steps that are left out and the words that nothing has: `web lists` writes it, and `gen --check` compares it, so that nothing goes missing without being seen. The last line of `web lists` and of `web check` says how much is to be repaired, when something is.

**One call for many.** A call takes a few seconds, and nearly all of it goes into reading the texts, which is the same for one name and for a hundred. Only `web check` and `web stops` take longer, by half a minute for one text and for all, when a step of any text has changed since the last time: they follow every value through the steps of all texts. So nobody calls it in a loop: `web text dom,html <id> <id> …` looks for each id in both, `web units dom,html <id> …` shows the units with these names, or all of them without one, `web listing <standard> …` has the units of many texts with the text in front of each line, and `web check`, `web mark` and `web agree` take several as well. A name that nothing has is said, and the others are shown. Whoever asks again and again starts `web shell`, which reads the texts once and then takes a command on each line, such as `units fetch body`.

**What a text declares.** `web lists` writes the IDL of a text's page into `idl.txt`, each definition once, and `gen` makes `Declared.lean` of it, where Lean reads it by the grammar of the Web IDL Standard, so nothing of a declaration passes through this crate's own reading. A text in the syntax of its time (`in float x`, `raises (DOMException)`, several parents, `[Constructor]`) is written in that of today: what the next version of the text has goes first, where web-platform-tests keeps one, then what only the old one has, and of both only what has steps. The steps of a member are the algorithm with its name: `get URL.host`, `set URL.host`, `URL.toJSON`, `static URL.parse`, `new URL`, and with a number from the second declaration of the same name on, `Document.open#2`. `members.txt` has those with another name, by what the IDL links to: a getter without an identifier, an operation whose definition belongs to several interfaces. A parameter gets the argument with its name, or the one at its place, and `web lists` refuses one that would get nothing. What proposals add to a text's IDL is in its `more-idl.txt`, by hand: under a line `# from <input>, <file>, <section>` the definitions that stand in that file, a member of one of the page's in a partial definition. `web lists` puts them behind the page's, and refuses one that the file does not have so, and one that the page has too. What is wrong in a text's IDL is in its `corrections-idl.txt`, by hand: under a line `correction <page>`, where `docs/spec-issues/<page>.md` says what is wrong, the definition as the page has it, a line `becomes`, and the definition that takes its place.

Where the IDL itself is wrong, or lacks a value that every browser takes, `corrections-idl.txt` has it corrected: `correction <page>`, the definition as `idl.txt` has it without correction, `becomes`, and the other one. The page is one of `docs/spec-issues/`. A definition that the text has not is refused, so that a correction of an edition that says it by now doesn't stay. What a proposal or a later edition adds stands in `more-idl.txt`, under `# from <input>, <file>, <section>`, and `# not <name>: <why>` or `# not the rest: <why>` says what of that document is not taken.

**What an object has from the start** are the slots of the entries `fields X`, and what an algorithm `initial X(object)` sets, or `initial X of <text>` where another text says more of the same interface: “its path must be initialized to zero subpaths”. Web IDL's steps run these when they make an object of the interface, those of the interfaces above it first. In the same way `after creating X(namespaceObject)` runs once the namespace object of `X` is there, or the interface object with its prototype object where `X` is an interface. What a step reads and nothing gives stops a run there, and is refused (`web stops`, below).

**What a text defines for DOM's algorithms**, “Specifications may define insertion steps for all or some nodes”, is an algorithm that is called by what it is for and by its text: `insertion steps of html(insertedNode)`, with the parameters that DOM passes. There can be several of one text, `attribute change steps of html, nonce`: what stands behind “of” is only a name. The purposes are DOM's own words: `insertion steps`, `post-connection steps`, `removing steps`, `moving steps`, `children changed steps`, `adopting steps`, `cloning steps`, `attribute change steps` and `event constructing steps` do something. `activation behavior`, `legacy-pre-activation behavior`, `legacy-canceled-activation behavior`, `get the base URL`, `get the parent` and `supported tokens` are asked for an object, and the algorithm gives null for one that has none. DOM's steps run all that the linked program has, HTML's first (`TheAlgorithmsOfAllTexts`, `lean/Web/Idl/Bindings.lean`). Nothing else has to be said for them, and a run that makes an element of HTML stops where one of HTML's is missing.

**A step that no run gets past is refused, where the steps show it.** `gen --check` follows every value through the steps of all texts (`crates/notation/src/flow.rs`): what a program gives a member by its IDL, what a caller gives an operation, what that returns, what a step puts into a List, a Record or a slot. A value is known by its kinds, and an enum, a String, a Record or an object by which one it is; where two ways meet it can be what it is on either. Where nothing of that fits a step, the machine would stop: at a slot that no text gives, a field that this Record hasn't, a List where `#stringLength` takes a String, an alias without a value, `?` in front of what is no Completion Record, an operation that only asks for itself again. What each primitive, condition and step takes the machine says itself: `lean/Web/Takes.lean` has its answers, and `TakesTest.lean` holds them to it.

```text
url: a run stops in get URL.href at 1: nothing gives: [[url]] of URL
geometry: a run may stop in TransformAPointWithAMatrix at 1: a field that it hasn't: [[x coordinate]] of a Record of "ordered map", by what comes from DOMMatrixReadOnly.transformPoint
```

`stops` is said of a step that stops every run that comes to it. A run can go another way in the same algorithm. `may stop` is said when only what some callers give stops there, and names them. Both are refused. What stops only behind a condition is shown by `web stops` and refused by nobody, for the condition can keep every run away.

**A text without such a step can stop all the same.** Nothing is known of what comes from the host or from a text that nobody has written, so a step that gets such a value is let through, and a step that does something wrong and goes on isn't seen at all. On Dec 31 2026 a second reader's questions got 15 runs of SVG 2's steps stuck. The rules refuse 4 of these mistakes, show 1 behind a condition, and don't see the other 10 (`what_the_rules_see_of_the_mistakes_of_svg_2` has each kind). So this takes the place of no run and of no second reader. The other way round, a program whose host gives objects slots of its own gets past steps that are in a list.

`web stops <text>` shows all that is known, with who comes there; it also has what a condition asks for and no value ever is. `web stops values <operation>` says what an operation gets and gives, in each of its uses. What was there when this began is in the text's `stops.txt`, whose first line says at which commit that was and how many of each kind. That list only gets shorter: `web stops lists <text>` takes out what is repaired, a landing refuses what is new there (`xtask/src/stops.rs`), and a new text has none. A slot of a text that nobody has written is no find; it waits for that text.

What the steps of a member give is held to its IDL, too: a program gets ~unused~ from steps without a `return`, and that is right only for `undefined`. It found DOM's `TreeWalker`, where four members only performed the steps that they are to return.

**What nothing gives, and what has no steps, is not written.** “A request has an associated ⟦parser metadata⟧” is read as a field without anybody's doing, and a request never had one. So a definition that means a field waits for `something that gives the field`, until an entry `fields X` says what it holds, a step sets it, a Record is made with it, or a module of the host has the name. Where the words are no field at all (“A ⟦type list⟧ is a list of IDL types”), a mark in `marks.txt` says what they are. In the same way a member of an interface waits for `the steps of a member`, whatever its words say: a program calls it by the IDL, and stops there. One whose name leads to no definition, as XPath's in DOM, is a unit by its name, `operations:XPathResult.iterateNext`. Some need none: a constant, `[Default]`, an attribute that inherits its getter, a constructor of an event, the operation of a callback interface. What HTML says once for all attributes of a kind is one operation for each: `get and set of a reflected IDL attribute`, and for event handlers `TheValueOfAnEventHandlerIDLAttribute(name, thisObject)` with `SetAnEventHandlerIDLAttribute(name, thisObject, givenValue)`, which every attribute of the types `EventHandler`, `OnErrorEventHandler` and `OnBeforeUnloadEventHandler` gets by its IDL, in any text. A text says the type of an event with an algorithm `event handler event type of <text>(eventTarget, name)`, which gives null for a handler that isn't its own. `web members <text>` lists them.

**What nothing calls does nothing yet.** A sentence can be written, read and never be asked: the operation is there, and no steps call it. The phrasebook then says under `[callers]` whose steps have to, `PushTheBitmapToThePlaceholder: html#update-the-rendering`, and the unit of the operation waits for them, `a caller: html#update-the-rendering`, whoever has read it. `gen --check` refuses the line as soon as something calls the operation. `web loose` lists the operations without a caller of which nobody says it, a line for each, `html#offscreencanvas-placeholder PushTheBitmapToThePlaceholder`. What a program calls (the members of an interface) or whoever makes an object (`initial X`) is not among them, and neither is a definition that words link to which nobody has written yet, or that no words link to: that one is there for other texts.

**No word with a link is passed over.** A link in a sentence says what its word means, and the round trip can't see whether the phrase that reads it has done something with it: “push a ⟦copy of⟧ _input_ to _q_” is printed back from `perform PushEach(input, q)` too. So `gen --check` goes through every wording of a text's dictionary. Where a link leads to an operation, something in the meaning has to come to it, by itself or in an operation that it calls. Where it leads to a condition, only words that ask have to: “_x_ is a ⟦slot⟧”, and not “the ⟦slot⟧'s name”. What is passed over is refused, `the words link to GetACopyOfTheBytesHeldByTheBufferSource, and nothing in what they mean here calls it`. Some meanings are right without the call, since the text's operation is for another case, or these are its own steps. `passed-over.txt` beside the transcription then says why, once for all the meanings that it is true of:

```text
CodePointValue: a code point is its value here, a number
  if IsAnError($a) is true then return $a.[[code point]]
```

`web passed <standard>` prints what has no reason in this form, with the reason left empty. Whoever writes one looks at each step under it: the first search found eleven wordings with a wrong meaning, that of `new TextDecoder().decode(bytes)` among them. A reason for a meaning that passes over nothing any more is refused. A meaning that calls an operation which nobody has written yet needs none: its unit waits for that operation, whose steps will say whether it comes to what the link means.

### Words that a text has operations for

The notation has words for lists, `x[i]`, `x contains i`, `#isEmpty(x)`. ECMA-262 only has them for Lists. The Infra Standard defines them for lists, sets, maps and tuples alike, so **in a web standard each of these words calls the operation that is Infra's definition** (`WORDS` in `crates/notation/src/lean.rs`). Only inside of that operation it is the machine's.

| Word | Calls |
|---|---|
| `x[i]`, `set x[i] = v` | `ItemAt(x, i)`, `SetItemAt(x, i, v)` |
| `x contains i` | `IsAnItemOf(i, x) is true`: two tuples are the same item when their items are (§5 in `docs/open-points.md`) |
| `#isEmpty(x)`, `#listLength(x)` | `HasNoItems(x) is true`, `SizeOf(x)` |
| `#copy(x)`, `#remove(i, x)` | `CloneOf(x)`, `RemoveItem(i, x)` |
| `for each (k, v) in x` | goes through `PairsOf(x)` |

A map is a Record of the schema `ordered map` with its `[[entries]]`, a List of `map entry { [[key]], [[value]] }`. `MapOf(« k, v », …)` makes one, and `MapOf()` is “a new map”. A dictionary of Web IDL is a map with Strings as its keys: `options["signal"]`, and `Exists(options, "signal") is true` for “_options_[*"signal"*] exists”. A map that is written out, “«[ *"value"* → _chunk_, *"done"* → false ]»”, is read with any number of entries, and when each of its keys leads to a member of one dictionary of the IDL it is that dictionary: `NewDictionary("ReadableStreamReadResult", MapOf(…))`. Its members come back to JavaScript in the order that the dictionary has, not in that of the map (Web IDL §3.2.17). A tuple is a List of its items, or a Record whose schema is a `tuple` (`[parents]` in a phrasebook).

### The dictionary of a text

`dictionary.txt` beside a transcription has every wording that the steps of the text have, once each, under what it means, with a place for each part and with the links of the words:

```text
[line]
#append($a, $b)
  ⟦Append⟧(#list-append) $a to $b.
while $a
  While $a:
```

### What a text says in sentences

Nearly half of what a text like DOM says stands in no list. `web whole` makes entries of the sentences that have a form, and `gen --check` compares and prints them back like steps; whoever has read the wordings has read them:

- **An algorithm in one sentence** (`web/said.rs`) goes into `bulk-<section>-in-sentences.notation`: “The `size` getter steps are to return this's size.”, “To ⟦unset⟧ a _flag_, set _flag_ to false.” What introduces the step is the entry's first line, and the rest of the sentence its step. “A node is ⟦alone⟧ if its parent is null.” is an operation that returns whether it is; “it” is what the introduction names first. A sentence without a definition of its own has its place as its id: `url-class/prose-3`.
- **What a struct or an object has** (`web/fields.rs`) goes into `bulk-<section>-fields.notation`: “A request has an associated ⟦method⟧ (a method). Unless stated otherwise it is `GET`.”, and the terms under “Elements have an associated:”. The entry has one member with its type and its first value: `fields request`, and under it `[[method]]: method default …`. The phrases for it are in `[holds]`, `[type]`, `[onetype]`, `[kind]` and `[kinds]` of Infra's phrasebook, for all texts. A new struct starts with these values: `gen` makes the operation `a new request` from the entries, which gives the Record of `new request { [[method]]: m }` what the step did not say. An entry with that name takes its place, and can call `WithTheFirstValuesOfARequest`. A line `field body through TheResponseThatHas` in `[definitions]` says that the words “_x_'s body” ask `TheResponseThatHas(x, "body")` for the one that has it.

### Tables of a fixed form

What a property of CSS is, what an attribute takes and what an element of SVG can have stands in tables, one like the other. `crates/notation/src/forms.rs` reads them, in the forms of the CSS modules, of SVG 2 and of Bikeshed's SVG texts, and `web lists` writes `tables.notation` from the page. So nobody writes a row, and `gen --check` compares each with the page. An entry `data svg2-properties` has the table `svg2-properties ("Id", "Name", "Value", "Initial", …)`, whose name begins with that of its text; there are `-properties`, `-attributes`, `-elements`, `-groups` (a name for several attributes or elements, with these), `-constants` and `-productions`. A row that has the form and not all of its parts is not read, and `web lists` says so with its words.

Any other table is there when the phrasebook asks for it under `[tables]`, by the name of its unit and with the columns that are looked at: `InterfaceSVGLength/table-1: 1 2`. A block of a grammar in EBNF is asked for in the same way, `PathDataBNF/production-1`, and gives its productions with their definitions (`ebnf.rs`).

Steps look something up by the names of the columns, `#tableValue(~svg2-properties~, "Name", name, "Initial")`, or go through the rows, `for each row in #tableRows(~svg2-attributes~)` with `row.[[Initial value]]`. A row is a Record with these fields wherever it goes: an operation can return one, or get one as an argument, and read it by the headings. In a table of another text they name a column by its number: `#tableValue(~svg2-properties~, 2, name, 11)`.

### Calls fit what they call

`gen --check` holds each call in the steps of the web's texts against the header of what it calls, with the corrections of the text (`arguments.rs`). It refuses another number of arguments, `?` or `!` in front of something that returns no Completion Record, a call that returns one where nothing looks at it (an operation whose parameter is a completion by its header does, and `perform Completion(f(x))` says that the text goes on whatever comes of it), a List that is indexed by what ToUint32 gives, which is a Number, and a primitive (`#isEmpty(xs)`) that there is not or that stands where it can't: `lean/Ecma/Notation/Prim.lean` says which are values, which are true or false and which are steps. A wording that leaves out an argument reads well, and a run would stop there.

`gen --check` prints each entry back with these wordings and compares it with the published text, word for word and link for link (spec 010 FR3). What has no words on a page is compared too: `↪` in front of a case, `•` in front of a point, `|` between the cells of a table. So a word that the reader of a sentence passes over can not get lost: it stands in the dictionary, over it a meaning that does not have it, and **whoever reads the dictionary of a text has read all that its steps say.**

- The tool writes it: `web lists <text>`. Nobody edits it, and the check compares it with what the transcription needs.
- `{$c is not named}` behind some words: they say something of what stands elsewhere, as in “its ⟦size⟧”.
- **Words that mean something else in one place** make every sentence with them, in all texts, one that is read in its place: “Let _x_ be _y_.” is `let x = y`, and in Fetch §2.2, where _position_ is a position variable, it takes a copy. Such a phrase has the names and no places, and `{by name}` behind it: its line in the dictionary has the names too, and says nothing of the same words with other names.
- A name in its mark, a string and a number say what they are, and have no line. `${a}th` is the place `$a` with a word right behind it.
- The wordings come from the reader itself. It keeps which parts each reading is made of (`crates/notation/src/trace.rs`), and the words around them are the wording (`wording.rs`).

`web back <text>` shows what is not printed back, and why. `web lost <text>` shows the words of its page that are nowhere: neither in a list of steps, nor in a unit outside of the lists, nor in a note, an example, a heading or an index. Such words are open units of the text (`<heading>/lost-<n>`, waiting for “a reader of these words”), so that a text in which the reader passes over something is not complete (spec 004 FR25).

## Writing sentences

How to give a meaning to the sentences of a web standard that the reader does not read yet (spec 002 FR18). `web todo` says how many different sentences the steps of a text have left. Each has to be read by somebody, and most of them mean something that takes a line of notation.

**The loop**, for one text at a time:

```sh
cargo build --release -p notation
N=./target/release/notation
$N web todo webrtc                # writes target/todo/webrtc.tsv: every sentence that is not read, once, with a number
$N web todo webrtc 0 60           # prints a part of it; words of an id in the place of the numbers print those algorithms
$N web say webrtc sentences answers.txt
$N web bulk webrtc | cut -f4 | sort | uniq -c    # 1 is read, 0 is not, 2 has two readings
$N web whole webrtc               # the entries of its lists, and what does not read back or has no Lean
$N web lists webrtc               # writes the lists of what is left out and of what is read by a person
$N web check webrtc               # compares each step of the entries with the text
```

A line of the list has the sentence's number, its place, the sentence, and behind `⟶` the words where the reader stopped. What its links mean is under it: an operation with its parameters, a condition, a member that is called something else. A `?` in front of a name means that nothing is known for the definition: say what it is under `[definitions]` first, since the links to it are in other sentences too.

`answers.txt` has a line for each sentence: its number, a space and the notation. `web say` checks that it parses and that its names are in the sentence, and puts it into `phrasebook-sentences.txt` of the text. A `!` in front says that a name comes from the steps before, which is refused when the text has the same sentence several times: then the whole step gets a meaning (its number without a letter), or `!!` says that it means the same in all these places. A step with several sentences has a letter for each: `22a`, `22b`.

```text
23 #append(« modifier.[[supportedMethods]], serializedData », serializedModifierData)
26a if options.[[requestShipping]] is true then set request.[[shippingType]] = options.[[shippingType]]
28 return APromiseRejectedWith(NewDOMException("SecurityError"))
```

**Say what the sentence says, and nothing else.** Write no constant where it computes something, leave no part out, and add no test that it does not have. If a part has no meaning yet, call an operation for it that has the sentence's words as its name and everything that the sentence names as arguments (`IsAllowedToShowAPopup(global)`). `web missing` lists such names until somebody defines them. A run that needs one stops and says so, so a new name is always right, and a guess never is.

**A phrase that fits several sentences** goes into the text's phrasebook by hand, with places for what differs. One that fits several texts goes into `spec-data/infra/2026-07/phrasebook-general.txt`: tell notation's lane, or add it in a commit of its own. `web gain <file>` with lines `these words ⇒ others` says how many sentences would be read if these words were the others.

### Steps that a condition ends

“Run these steps, but abort when _c_:” (Infra §3.7) is `abort when c` with the steps under it: the condition is asked before each of them. “If aborted, then …” behind it is `if #aborted() then …`.

### Values

| The text | The notation |
|---|---|
| _x_'s origin, _x_.[[Slot]] | `x.[[origin]]`, `x.[[Slot]]` |
| the `src` member of _x_ | `x["src"]` when _x_ is a dictionary, which is a map; `x.[[src]]` when it is an object or a struct. The link says which: `entry src` or `field src` under `[definitions]`. Without a link the reader takes a field |
| the [[Slot]] of the object itself, "this" | `thisObject.[[Slot]]`, `thisObject` |
| the value that a setter gets, "the given value" | `givenValue` |
| *"text"*, `` `bytes` ``, U+0020 SPACE, 0x20 | `"text"`, `` `bytes` ``, `<U+0020 SPACE>`, `0x20` |
| a state that is a word: "failure", "the *Closed* state" | `~failure~`, `~closed~` |
| a number, `0`, `1.5`, −1 | `0`, `1.5`, `-1`: a mathematical value, also for a `double`. A Number beside it counts by its value |
| « _a_, _b_ », a tuple (_a_, _b_) | `« a, b »` |
| a new map, a map with entries | `MapOf()`, `MapOf(« "a", x », « "b", y »)`, and `m["a"]`, `MapHas(m, "a") is true`, `MapRemove(m, "a")` |
| a struct whose _a_ is … and _b_ is … | `request { [[url]]: u, [[client]]: null }`, or `Record { … }` when it has no name |
| a new `Foo` object | `NewObject(TheInterface("Foo"))` |
| a `FooInit` dictionary | `NewDictionary("FooInit", MapOf())`, and with members `NewDictionary("FooInit", MapOf(« "a", x »))` |
| a *"NotFoundError"* `DOMException`, a `TypeError` | `NewDOMException("NotFoundError")`, `#newError(~TypeError~)` |
| a new promise, a promise resolved or rejected with _x_ | `ANewPromise()`, `APromiseResolvedWith(x)`, `APromiseRejectedWith(x)` |
| the first, the last, the number of | `#first(xs)`, `#last(xs)`, `#listLength(xs)`, `#listLength(all x in xs satisfying (…))` |
| the items of _xs_ that …, the one that … | `all x in xs satisfying (…)`, `the x in xs satisfying (…)` |
| the element's `src` attribute | `AttributeWith(element, null, "src")`, which is null when it has none |
| the global object, the settings object, the realm of _x_ | `x.[[Realm]].[[GlobalObject]]`, `x.[[Realm]].[[HostDefined]]`, `x.[[Realm]]` |
| _x_ is an `a` element, is either a `thead` or a `tbody` | `IsAnHTMLElementNamed(x, "a") is true`, `IsAnHTMLElementNamedOneOf(x, « "thead", "tbody" ») is true`. The link says which text defines the element, and with that whether it is `IsAnSVGElementNamed` |
| the steps of a method or a getter of _x_ | `? algorithm "DOMMatrix.scaleSelf".(x, 2)`, `? algorithm "get SVGLength.value".(x)`, with the object first. An argument that is an alias without a value stays one that is not given |

### Steps

| The text | The notation |
|---|---|
| Let _x_ be _a_ if …, otherwise _b_. | `if … then let x = a else let x = b` |
| If …, then: / Otherwise, if …: / Otherwise: | `if … then`, `else if … then`, `else`, with the steps under them |
| Throw a *"SyntaxError"* `DOMException`. | `return ThrowCompletion(NewDOMException("SyntaxError"))` |
| Throw a `TypeError`. | `throw TypeError` |
| Return. Abort these steps. | `return ~unused~` |
| Do nothing. | `note "nothing"`: the steps after it follow |
| Append, prepend, insert, remove, empty | `#append(x, xs)`, `#prepend(x, xs)`, `#insertAt(x, xs, 0)`, `#remove(x, xs)`, `set xs = « »`. For a string, `set s = Appended(s, x)` |
| Append _x_ to the set | `perform AddToSet(x, xs)` |
| Resolve, reject _p_ | `perform Resolve(p, x)`, `perform Reject(p, x)` |
| Fire an event named `x` at _t_, using `Foo`, with its `a` attribute initialized to _b_ | `perform FireAnEvent("x", t, TheInterface("Foo"), Record { [[a]]: b })` |
| For each _x_ of _xs_:, For each _k_ → _v_ of _m_: | `for each x in xs`, `for each (k, v) in m` |
| While …:, Repeat until … | `while …`, `until …` |
| Jump to the step labeled _loop_. | `jump to "loop"`. The reader gives the step its label, `[loop] …` |
| Run these steps in parallel: | `perform InParallel(closure())`, with the steps under it |
| Return _p_ and perform the remaining steps in parallel. | `perform InParallel(rest()); return p`: `rest()` is all steps after this one. In steps behind a condition these are the rest of them, and then those after the whole “if”, which also run by themselves where the condition is false. The case has to end there, with a `return` or a `throw`, or they would run twice |
| Queue a global task on the _x_ task source given _g_ to …: | `perform QueueAGlobalTask(~x task source~, g, closure())`, or `steps(perform Resolve(p, x))` when they are on the line |
| Upon fulfillment of _p_ with value _v_: | `perform UponFulfillment(p, closure(v))` |
| Wait until … | `perform WaitUntil(steps(if … then return true else return false))` |
| Let _x_ be an algorithm that takes _a_ and …: | `let x = closure(a)`, called with `x.(a)`. On one line `steps(given a: return a)` |
| a collection whose filter matches elements that … | `steps(given element: if … then return true else return false)` |

### The step before

A step can say something of the one in front of it, in the same list or in the same paragraph:

| The text | The notation |
|---|---|
| If this throws an exception, … | `if #threw() then …`, or `if #threw(e) then …` when it has a name |
| that exception | `#exception()` |
| Rethrow it. | `return ThrowCompletion(#exception())` |
| If it returns false, … | `if #result() is false then …` |
| … and let _x_ be the result, "that value" | `let x = #result()` |
| Otherwise, set it to _x_. | `else set #target() = x`: what the last step sets |
| Call the following procedure with _x_. | `perform #following().(x)`: the closure that the next step makes, also when that is in the list around this one (SVG 2 §11.5) |
| return to step 2, return to the previous step | `#goTo(2)`, or `#goTo(5, 10)` for step 10 in the list under step 5, and `#goBack()`: jumps, for which the step gets a label (HTML §2.3.4.6) |
| act as described in the *"anything else"* entry below, … as described in step 9 | `#anythingElse()`, `#asInCase(9)`: what the last case of the algorithm does, or the one with that number. The step gets a copy of its steps, which keep their numbers (HTML §13.2.6.4) |
| … to the rest of this algorithm starting with the step labeled _Fetch_ | `restFrom("fetch")`, or `restFrom(3, 6)` by its place: a closure with all steps from that one on, for a step that runs at another time (HTML §4.8.8). A jump out of such a step to one in front of it does the same by itself |
| run the first appropriate steps from the … steps list below | `stepsOf(7)`: the closure that step 7 makes, or one with the steps under it (HTML §4.8.11.5) |
| User agents may limit _x_ to … (a paragraph behind some steps) | `earlier set x = AtMostAnImplementationSpecificMaximum(x)`: it runs right after the last step before it that gave _x_ a value (HTML §4.12.5.1.19). That step has to be in the same list, or the line is refused |

The generator keeps the completion of the step before in an alias and puts it in where these words stand (`crates/notation/src/before.rs`). A step whose words are about no step in front of it is left out, with the number of its place.

**What throws goes on by itself.** An operation that throws is called with `?` when a text does not say what happens then. The reader adds that itself for a link; write it for a name of your own when the sentence says that it can throw.

### What is left to the user agent

"The user agent may …", "optionally", "implementation-defined": the sentence leaves something open, and a program can see what is chosen.

- What can be asked for is an operation with the sentence's words as its name and what it depends on as arguments, `if TheUserAgentWishesToDisallowTheCall(request) then …`. Its definition is an `open` entry with a line `chosen: …` (the first part of this chapter), or a choice of the host (spec 014 FR11).
- What no program can see, such as an entry in a console, is an operation as well: it is an effect.
- A sentence that only explains something is no step: "This stops delaying the load event." The phrasebook has it under `[notes]`, word for word, and then it is a `note "…"` in the steps and stands in the text's dictionary too. Any other sentence is a step that has to be read, however it begins. One that asks for something (“must”, “may”) can't be such a note, and a step that is a note without being on that list is refused. A run goes past such a note.

### Definitions

The links of a text lead to its definitions, and `[definitions]` in a phrasebook says what one is, by its id:

```text
[definitions]
concept-request-url: field url
dom-navigator-id: operation NavigatorId(navigator)
concept-connected: condition IsConnected(node)
concept-event-phase-none: value 0
concept-shadow-root: interface ShadowRoot
concept-list-item: thing list item
dom-eventinit-bubbles: entry bubbles
concept-origin: kind origin
update-steps: nothing
```

`condition` is said of its first argument: "_x_ is connected" is `IsConnected(x) is true`. `thing` is a struct with that name, `entry` a key of a map or a dictionary, and `kind` something that a value can be: “_x_ is an origin” asks `IsAnOrigin(x)`. `nothing` takes back what the reader makes of the definition by itself. A line for a list of steps gives the operation another name or other parameters than its introduction does. `RectElement/1: no steps` says that a list is none, though its items sound like steps: what an attribute's values mean, or what an editor has to do. Its items then count as sentences of the text.

What a text shares or puts elsewhere is taken apart: a list that is introduced for two members is one for each (`dom-dommatrix-frommatrix` and `dom-dommatrixreadonly-frommatrix`), one in the description of a member is that member's, and a table whose cells have steps is a case for each row with one for each column in it.

A definition in a sentence that computes something ("A node's root is itself, if its parent is null, or else its parent's root") needs steps: a `prose` entry, which a second agent reads.

**What nobody has transcribed yet can be named.** A step that comes to a definition of a text without a transcription calls it by a name of ours. A small `phrasebook.txt` in the directory of that text says it, with `[definitions]` and nothing else, and its `LICENSE.md` beside it: `default-sizing-algorithm: operation TheDefaultSizingAlgorithm(specifiedSize, dimensions, defaultSize)`. So the unit that calls it waits for “a definition of another text”, `web missing` shows the name, and whoever writes the text finds it. Such a directory gets no Lean and no lists.

### Before a hand-off

- `web whole <text>` leaves no step out that `web bulk` reads, and says `no Lean` nowhere.
- `web check <text>`, after `web lists <text>`, finds nothing wrong.
- `web missing` lists every name that is called and not defined. None of them is a misspelling of one that there is.
- Another agent reads every sentence with its notation. `git diff` on the phrasebook shows both, one under the other.
- `spec-data/<text>/<version>/LICENSE.md` has the copyright notice and the license of the text (spec 003 FR14).

## Sentences outside the lists

Definitions, requirements and other paragraphs that are no data have a mark in the layout that says what makes them true here (spec 010 FR12):

```text
<p>{{= Ecma.Terms.object, Ecma.Property}}Each instance of the <dfn>Object type</dfn> …</p>
```

| Mark | What it says |
|---|---|
| `Ecma.Terms.object, Ecma.Property` | These definitions, theorems, constructors or fields of our Lean, by their whole names. |
| `steps`, `steps sec-toobject`, `steps helper:HslToRgb` | The steps of the clause do it, or those of the clauses that are named, or in a text of the web those of a helper. |
| `data`, `data table-x` | The data of the clause says it, or that of the clauses and tables that are named. |
| `words the ASCII word characters` | The phrasebook says what these words mean, and every step that has them is read so. |
| `text ecma402#sec-number.prototype.tolocalestring` | Another input has it. |
| `choice`, `choice sec-math.random` | It leaves something open, and `docs/open-points.md` has the section. |
| `issue descriptions-in-tables` | The text says something else elsewhere, or we run something else, so not all of the sentence is true here. The page of `docs/spec-issues/` with that name says what is not; `README` is the list of all of them. |
| `reader` | It explains something to whoever reads the text, and asks for nothing. |
| `head` | It only introduces what stands under it, which has its own units. |
| `out <reason>` | It is not to be done; the reasons are a list in `crates/units/src/marks.rs`. |

Several can stand behind each other with `; `. The last three stand alone. Every word of a clause is in a unit, but for headings, notes and examples: `gen --check` tells of others. Words beside data need a mark too, in front of it: `<dd>{{= Ecma.Machine.Realm.functionMethods}}{{for}} (when the method is present)</dd>`. A text of the web has its marks in `marks.txt` beside the transcription: a line `<unit> <mark>`, and under it, with two spaces in front, how the words of the unit begin, since its number is only its place. A text whose words may not be here has `#` and a number of the words there (`units::marks::number_of`), so that a mark is never taken for one of other words either. `web mark <text> <file>` takes the same lines. Where many units have one mark, the file has a line `= <mark>` and under it, with two spaces in front, their names, `hats/prose-1..4` for four that stand behind each other; the program puts the numbers of their words there. Behind `== <mark>` the units have another mark already, and get this one in its place. A mark can name the Lean of a sub-project, too. The words in a table that is data are units by their cells, `sec-cyclic-module-records/table-1/cell-7-3` in row 7 and column 3, with the mark behind the tag: `<td>{{= steps sec-parsemodule}}`. A sentence that means the same wherever it stands has its mark in the phrasebook's `[sentences]`: a line with the mark, and the words under it, where `…` is any text without a tag and `{x}` a reference. The mark can have `{x}` too, for the id that is referred to: `data {x}`.

**Numbers at the steps.** A mark names an entry, and an entry can have thirty lines. So a line of a transcription can end with the numbers of the sentences that it does, ` -- [calc-ieee/prose-8, prose-19, round-func/prose-2..5, deg]`, where a number without a section has that of the one before it. They are no part of the step. `web units` takes a sentence for held when its number stands in an entry that its mark names; a number that no sentence has, and one that stands where its sentence's mark doesn't lead, are refused (`crates/notation/src/web/numbered.rs`, spec 006 FR15). Where a heading has several entries, a mark can name the sentence that one of them quotes, `steps RX/prose-1`, and its number stands in that one. Where the mark names a section of another text, the number stands there with the name of its own text in front, ` -- [css-values-4: strings/prose-1]`, behind a `; ` where the line does something for both.

These take a later text with `--edition <name>`:

- `notation units [<unit or clause> …]` prints units with what they wait for, their mark and their words; `--lean` adds what the mark names, and `--unread` keeps to those that wait for a second reader. A clause has two names, its id and its number (`9.5.1`), and `9.5*` is all that is in §9.5.
- `notation mark <file>` writes marks into the layouts, from lines `<unit> <mark>`.
- `notation read --by <lane> <unit or clause> … [--but <unit or clause> …]` says that the lane has read them, but for those behind `--but`: whoever has read three hundred names the few in which something is wrong (spec 006 FR15). A name there that is none of the units that would be signed is refused, and then nothing is signed. `notation web agree`, `wasm-gen read` and `wgsl-gen agree` take it too. Until then the units wait for "a second reader"; and one whose mark is all that says that it is done waits for "somebody to hold the Lean against it" and is not written: put the number of the unit beside the Lean when you have held the two against each other, as the last thing of the comment, `[grid-track/prose-3, item-4 to item-6]`, or quote six words of the sentence there (spec 004 FR25, spec 006 DEC-26). Such a list opens no signature. `readings.txt` has a number for the words, the mark and the Lean it names: a definition with its `where` and `deriving`, a theorem with its statement and the hypotheses of its section, a field with the head of its structure. An attribute that only says how a definition is compiled, such as `@[inline]`, is no part of that; any other one is. When one of them changes, the unit waits again.

## What is done, and what is not

`notation coverage --input <name>=<directory> …` counts the units of the texts that this crate reads (spec 004 FR25): ECMA-262 with the texts that add to it, and every text of the web that is pinned as a page. The names of its inputs are in `crates/notation/Cargo.toml`, and `cargo xtask coverage` calls it with all of them at once. Each unit is a line of JSON:

```text
{"text":"dom","unit":"concept-node-append","kind":"algorithm","waits":["Return the result"],"uses":["dom:concept-node-pre-insert"]}
```

- **`unit`** is the id that the text gives it. What has none is counted under its heading: `interface-element/requirement-2`. A heading without an id is called by the number that it begins with, `1.1.1/requirement-1` or `appendix-a/prose-1`. In a text that numbers its headings so, one without a number is called by its place among all headings, `heading-3/prose-1`, for the words of some of these texts may not be here; in any other, by its words.
- **`kind`** is `algorithm` for a list of steps, `definition`, `requirement` for a paragraph outside a list that says what must be, `table`, `production`, `structure` for a block of IDL and for the table of a property or an element, and `data` for a style sheet. `prose` is every other paragraph, item or loose sentence. It can define something without a word that says so (“The supported property names are …”), or only tell the reader something, and nobody has looked at it yet: `cargo xtask coverage` counts these apart. Whoever does look makes it a definition or a requirement, or says why it is neither. Notes, examples, indexes and informative sections have no units.
- **`waits`** has the constructs that hold the unit back, with names, values and numbers taken out, so that equal ones add up over all texts. A unit without any is transcribed.
- **`uses`** has what it calls. In a text of the web these are the definitions that its steps link to, and what its entries call in the generated Lean, whether the words link to it or not (`crates/notation/src/calls.rs`, `web/names.rs`): a unit of another text, those of ECMA-262 for its operations, intrinsics and internal methods, and `operations:<name>` when nothing defines it, so that nothing which calls it is closed. Such an operation is a unit itself, in the first text whose steps call it: it waits for `an operation that nothing defines`, or, when the words of a definition of another text of ours are its name, for `a definition of another text: <text>#<id>`, which that text writes; so is a member of an interface that has no definition and no steps. In ECMA-262 they come from the transcription, by name (`crates/notation/src/clauses.rs`): the unit with the steps of an operation, every unit with rules of a syntax-directed operation, every one that defines a method or an internal method with that name, whatever has it, and the unit of a table, a constant, an intrinsic object or a production. A name that no unit defines is an error. What an operation of our own calls (`[operations]`), its callers call. The words of a unit mean the text's definitions as well: it uses those of the terms that it has (`<dfn>`, in all its `variants`, the longest one that stands there), those of the operations that its words name with arguments, and what its references lead to.
- **`excluded`** has the reason why something that looks like a unit is none: a block is code for the reader (below), or its section is informative as it says itself, is an index, says what has changed, or has what W3C asks of the text. When something that is to be done calls it, it is one.
  - **A block of code counts**, in whatever language, unless something calls it an example: its class or that of the box around it, the sentence in front of it (“For example:”, “consider”, “such as”), a heading above it; or it is a whole document. Many have no words but their own: the grammars of CSP, the formulas of PNG, the conversions of CSS Color in JavaScript, the style sheets that every browser has. Who finds one that only shows something marks it `reader`.
  - “This section is non-normative.” is said of the section with those in it, “This section (above) is not normative.” of what stands in front, “This section up to but not including its subsections is non-normative.” of the section alone, and “The remainder of this section” of what follows. A section that is informative “except for …” counts. Behind what a section has defined, such a sentence means its own paragraph.
  - A block with a class that says so is informative, an open question of the editors, or the caption of a figure, and what stands behind it in the same section counts.
  - What an informative section declares in IDL counts: browsers have `initUIEvent()` and `navigator.getUserMedia()`, which stand in such sections.
  - A term in front of its description and the title of a section are left out as long as they ask for nothing and nobody has given them a meaning or an entry: what they name is said behind them. A term whose description is only a note counts.
  - A mark that somebody has put there is stronger than any of these. What stands in a box beside the text, such as MDN's lists of browsers, is none of its words.

ECMA-262 says of some sections that they are not normative (§12.10.2, §12.10.3, §16.2.1.6.2), and marks only one of its annexes as normative (B). What is in the others is `excluded` with that reason. Of §4 it says that it “contains a non-normative overview”, but its subclauses define terms, so they count.

A unit of ECMA-262 is done when its place in the layout is a hole: `gen --check` puts the transcription there and compares the whole with the text, byte for byte. A unit of the web is read when each of its steps and sentences has a reading, and it waits for `a second reader` until somebody else has looked at it: at its words, its entries, the corrections of these, and the meaning of its definition. When one of them changes, it waits again. In a text of which nothing is transcribed, what the reader takes by itself, a definition that the general phrasebook has or a block of IDL, waits for `the transcription of its text`: there is no Lean yet that somebody could read.

An algorithm whose steps are all printed back with the dictionary waits for `a second reader of its wordings` instead: each wording says that some words mean something, wherever they stand, so whoever has read the wordings has read every step that is made of them. Two kinds of wordings don't say everything, and a sentence with one of them is read in its place, with its algorithm around it: words that mean several things in the dictionaries of all texts together, and a meaning with an alias that the words don't have (“Otherwise, the Number value is the one …” is `return value`). `notation web wordings <text>` prints those that nobody has read in any text, each once with its meaning and the first sentence that has it, then those sentences under their algorithms, and the headers that the phrasebook has beside the words that introduce the algorithm. `notation web agree <lane> <text> wordings` signs them all, and with `--but wording:<number>` behind it all but one that is wrong; `--but <algorithm>` leaves everything open that is in that algorithm. `readings.txt` has a line `wording:<number>` for each, `place:<algorithm>#<step>` for a sentence (`#<step>/2` for the second one of a step), with a number for the whole algorithm, and `header:<id>` for a header. An algorithm with a correction, or one that isn't printed back whole, is read by itself.

`crates/notation/src/whatwg.rs` reads a page of the WHATWG, the W3C or the Khronos Group into its lists of steps, definitions and other parts, and `library.rs` finds the pages that are pinned and names each link by the definition that it leads to: `dom#concept-node`, whichever address of that text the link has. The addresses are those of W3C's list of the web's specifications (`browser-specs`).

**IDL of its time.** SVG 1.1 and other texts of these years have a syntax that Web IDL has no more: `in float x`, `raises (DOMException)`, several parents, `void`, `[Constructor]`, `implements` (`idl.rs`). Such a block is read, and what is done of it is there: an interface that newer texts have gets the members that it lacks, one that another names behind its first parent is a mixin today, and what throws is known by `raises`.

**A list in a box.** A box without a name that is only drawn around a list, as SVG 2 has it for parts that wait for a review, takes nothing from the paragraph in front of it: the list is that paragraph's. A box with an id is about itself.

**Steps that are paragraphs.** CSS Syntax writes its algorithms without lists: “To ⟦consume a block⟧, from a token stream _input_:” or “This section describes how to ⟦consume comments⟧ from a stream of code points.”, and a paragraph behind it for each step, up to the next heading or introduction. These paragraphs become the items of a list (`crates/notation/src/paragraphs.rs`), and no word is changed. Points, cases and lists with numbers go with the paragraph in front of them that ends in a colon, and “then return true.” behind such points goes on with it. Where a list with numbers has the steps already, what stands in front of it stays what it was. CSS Properties and Values API 1 writes three of its algorithms so, too.

**A section without an id** is called by its number or by its place among the headings, as its units are: `prose 3.3.4: …`. A list of steps under it that no id names has its unit's name, `prose 3.6.4/1: …`.

### What the reader of the web's pages does not do yet

Each of these is to be done before the first text that it is about is handed off. Infra has none of them.

- **Words that are struck out** (`<del>`) are read as text: WebRTC, CSS Flexbox, Animations, UI 3 and Values 4.
- **Formulas in MathML** lose their structure, fractions, roots and powers: Filter Effects, Geometry, Web Animations, SVG 2, AV1 Image.
- **Images in a step** give no words, though their `alt` has some.
- **Items of a map** become conditions in a list that says what a map has: Geolocation.
- **A paragraph after the steps of a condition**, in the same item of a list, is always read as one of them, which is right in some texts and wrong in others (`is_under` in `whatwg.rs`). Under a case it stands for itself, as in HTML's start tag “input”.

## The generated Lean

`Ecma.Gen.<Edition>.Program.program` is an `Ecma.Notation.Program` (`lean/Ecma/Notation/Program.lean`): productions, algorithms, syntax-directed operations, early errors, schemas of Records, what tables list of Records and objects (`members`, `abstractMethods`), internal methods, tables, intrinsic objects, well-known symbols and the global object's properties. Every name in it is a number, the name's bytes read as one (`n%"ToBoolean"`), so it does not move when something is added, and the tables are balanced search trees that Lean's kernel can evaluate (spec 011 FR14).

**With Annex B.** `Ecma.Gen.<Edition>.AnnexB` has `productions`, `earlyErrors` and `program` once more, for the standard with Annex B in it: its productions, rules, early errors and algorithms take the place of those for the same alternative or of the same name, and its objects and properties are added. Only what differs is defined in that namespace. An alternative that the annex adds comes after the others of its production, so their ids stay. Text that “only applies when parsing non-strict code” is an early error for those alternatives, and `asBlocks` says which of them are “processed as if” a function declaration were alone in a block (B.3.3). A profile chooses one of the two programs (spec 012 FR9).

**With later texts.** Each layer of the texts that came after the edition has the same tables once more ("Later texts"): `Ecma.Gen.<Edition>.AnnexB.Next`, `….AnnexB.Next.Later`, `….AnnexB.Intl`. These are names of namespaces, wherever the modules are; only what differs from the program around it is defined in one. What is new in a text is in modules of its own, `<Layer>/<Text>/<Clause>.lean`; what takes the place of something is where that is, so that the properties of an object keep their order. The corrections that only some profiles have are listed in `Corrections` of the edition and of each layer whose texts have some. Every profile but `strict-spec` runs `Next.Later` (`Run.Later`), and one without the features of the draft that its engine doesn't ship has a correction that leaves them out.

The id of an algorithm is its name; a method has its owner in front (`Declarative Environment Record.HasBinding`, `ordinary object.[[Get]]`), a rule its operation and alternative (`BoundNames@LexicalDeclaration.1`), and a built-in function is between percent signs (`%Promise.prototype.then%`). A step has its place, packed: step 3.a.ii is `0x030102`; a step on the line of an `if` has 0 as its last digit.
