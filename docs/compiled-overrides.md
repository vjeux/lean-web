# Compiled overrides

Operations whose compiled code is not the definition the kernel sees, through `@[implemented_by]` or `@[extern]` (spec 005 FR5, spec 012 FR3). Each one would need a check against its exact definition.

| Definition | Test |
|---|---|
| `Run.counted` | it is the identity, and in compiled code it also counts how often it is called; `a_state_that_is_computed_again_is_a_crash` shows what a suite makes of the count |
| `Run.recomputations` | the counter itself, made when the program starts (`initialize`); the same test |
| `Run.Reached.notes` | which steps a run has come to, for `lean-web-mutations` alone (`initialize`); `lean-web-run` leaves it empty. The machine's run with notes is the run without them: the theorems `Run.Reached.noting_is_the_run` and `Run.notedPiece_is_the_piece`; `lean/Run/ReachedTest.lean` holds what they say to the steps of two small runs |
| `Run.Texts.asked` | the texts that the parser of `lean-web-mutations` was asked for (`initialize`); `lean-web-run` has no such parser |
| `Run.Texts.parse` | what the parser says, and in compiled code it also writes the text down in `Run.Texts.asked`; `Run.Texts.listening_is_the_parser` says that it is the same parser, and `lean/Run/TextsTest.lean` holds what is written down to the texts of a small run |
| `Run.look` | it gives the addresses in a value, and in compiled code it leaves out those in a part of it that the search has been to before; `looks_at_everything_once` holds both to the same addresses, and to one look at each part where there are 2^100 ways to it |

`Run.counted`, `Run.recomputations`, `Run.Reached.notes`, `Run.Texts.parse` and `Run.Texts.asked` are observers. Only the first changes the counter, and only the runner's report reads it, for the field `recomputed` of an
answer; it decides no result and no step. The notes are written after a piece of a run and read before its answer, for the file that `LEAN_WEB_REACHED` names, and decide none either; no more do the texts, for the directory that `LEAN_WEB_TEXTS` names. `Run.look` decides what stays in memory, which is no part of a state: `Ecma.Machine.Again.forget_state` is for every
function in its place, whatever it gives and remembers. **No operation of the semantics has another definition in compiled code,** but for one of Lean's own, which is next. Numbers are computed exactly, with natural numbers, in compiled code and in the kernel alike.

Whether two Parse Nodes are equal is asked with Lean's `withPtrEq` (`instance : DecidableEq ParseNode` in `lean/Ecma/ParseNode.lean`). Its definition compares the trees. In compiled code it first looks whether they are the same object in memory, and then it answers *true* at once. That is `@[implemented_by]` in Lean's library, so it can't be replaced by a theorem. But whoever uses it has to prove that equal trees give *true* (`ParseNode.beq_iff`), and one object is equal to itself, so the answer is the one of the definition. What is trusted is that two values at one address are one value, on which Lean's own library rests in many places. Two stores of one program share the code of its functions, which can be a tree of a million nodes: `lean/Ecma/Machine/TreeTest.lean` asks about one with 2^60 of them, and about two that are equal at different addresses.

Compiled code is faster than its definition in one way that needs no entry here: a `@[csimp]` theorem proves that two functions are equal, and the compiler uses the faster one. The kernel has checked the proof, so nothing is assumed. Compiled code takes the faster one only in what is defined after the theorem, so the theorem stands before the users of its function; `cargo xtask axioms` refuses a module where it doesn't, for nothing else would say it (Triple DES ran without its tables until Jan 1 2027, 25 times slower). They are:

- `lean/Ecma/Machine/Locals.lean`, for the arrays that hold an algorithm's locals;
- `Machine.Program.def?_eq`, for the search trees that find the definition of an algorithm: each value in an `Ecma.Memo` comes with the proof that it is the function's;
- `Machine.run_eq`, for the walks of `Contains`, `ContainsArguments` and `AllPrivateIdentifiersValid` over a tree: `run` takes all steps of such a walk in one go, counts them, and comes to the same configuration. Where such a walk is a thousand nodes deep, it only counts the steps of what is below (`Walk.cost`), if nothing in there stops it. And `run` looks an algorithm up only when it comes to another one, and parses no text that it has a tree of: what it keeps comes with the proof that it is that one's, `Ecma.Machine.Kept` and `Ecma.Machine.Trees`;
- `EcmaParse.Parser.loop_eq`, for the tree of a token that is read twice: the first one goes before the second is made;
- `Ecma.ParseNode.anyNode_eq` and `anyNodeIn_eq`, for whether a tree has a node of some kind, in a loop: a list in a JSON text nests as deep as it is long (`Ecma/Machine/JsonValue.lean`);
- `Ecma.Machine.Prim.nats_eq`, for numbers that come one after the other and are the same: they are one value in memory;
- `Ecma.Machine.earlyErrorsIn_eq`, for the early error rules of a tree, which are found while going along it, without a list of all its nodes;
- `Utf16.ofUnits_eq` and `log2_eq_nat`, for packing code units and for the highest bit of a number;
- `Raster.widen_eq` and `Raster.narrow_eq`, for the conversions between binary32 and binary64: a few operations on the bits, in the place of a mantissa and an exponent of any size.
- `Raster.Real.quotient_eq`, `Raster.Real.Interval.mul_eq` and `Raster.Real.Interval.div_eq`, for the quotient of two numbers as one division of integers, and for bounds that are one number, which have fewer products and quotients;
- `Shaders.Wgsl.linearOver_eq`, for the linear numbers of sRGB, which come from tables that are made once;
- `Protocol.Json.bytesOfHex?_eq` and `Protocol.Json.hexOf_eq`, for the hexadecimal digits of bytes, which go along the string and the bytes without a list of either;
- `EcmaEngine.Pairs.set_eq`, for the properties of an object and the bindings of an Environment Record: with more than 16 keys they go over from a list to a table;
- the theorems `…_eq` beside the operations of `EcmaEngine.Store` whose names end with `Knowing`: they keep what is known of Lists that were asked for elements by their keys, and give the same store;
- `Ecma.Machine.lookFor_eq`, `lookForFirst_eq`, `positionOf_eq`, `containsOf_eq` and `haveDuplicates_eq`, for what steps ask of the elements of a List by their keys: with 16 elements and more they ask the model where it has a key;
- a loop for each function that would take a stack frame for every element of a program's List or String (spec 011 FR17):
  `Ecma.eq_eachOnto`, and the theorems `…_eq` beside functions named `…Loop` and `…ByLoop`, in `Ecma/`, `Ecma/Machine/`,
  `EcmaEngine/`, `EcmaParse/Lex/`, `EcmaParse/Syntax/`, `Host/Test/State.lean` and `Protocol/Json.lean`.

Hardware floating point will come the same way (spec 012 DEC-1): since Lean 4.37 the arithmetic of `Float` has a logical model, so an exact operation can be proved equal to the hardware's instead of being replaced by it.
