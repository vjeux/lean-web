import EcmaEngine.Test

/-!
# Tests of primitives and calls

One small algorithm for each, run by the kernel. The answer is a number: where a primitive gives a List or a
String, the algorithm folds it into one.
-/

namespace EcmaEngine.PrimTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

def str (s : Utf16) : Expr := .lit (.string s)
def nt (x : Name) : Expr := .lit (.nonterminal x)

/-- The numbers of a List, as the digits of a number in base 1000. -/
def digits (xs : Expr) : List Notation.Step := [
  .let_ 90 n%"n" (num 0),
  .forEach 91 n%"d" xs [.set 92 (var n%"n") (.prim .add [.prim .mul [var n%"n", num 1000], var n%"d"])],
  .return_ 93 (var n%"n")]

/-- The code units of a String, in base 1000. -/
def unitsOf (s : Expr) : List Notation.Step := [
  .let_ 94 n%"s" s, .let_ 95 n%"n" (num 0), .let_ 96 n%"i" (num 0),
  .while_ 97 (.compare .lt (var n%"i") (.prim .stringLength [var n%"s"])) [
    .set 98 (var n%"n") (.prim .add [.prim .mul [var n%"n", num 1000],
      .prim .numericValue [.prim .codeUnitAt [var n%"s", var n%"i"]]]),
    .set 99 (var n%"i") (.prim .add [var n%"i", num 1])],
  .return_ 100 (var n%"n")]

/-- 1 when a condition holds, and otherwise 0. -/
def asks (c : Cond) : List Notation.Step := [.if_ 1 c [.return_ 2 (num 1)] [], .return_ 3 (num 0)]

/-- A built-in function with a rest parameter that another one follows, as Function ( ..._parameterArgs_,
_bodyArg_ ): 100 for each of the first, and the last. -/
def restThenOne : Alg :=
  { id := n%"%RestThenOne%", clause := n%"test", kind := .builtinFunction
    params := [{ name := n%"rest", mode := .rest }, { name := n%"last" }], completion := true
    body := .steps [
      .if_ 1 (.is (var n%"last") none_) [.return_ 2 (num (-1))] [],
      .return_ 3 (.prim .add [.prim .mul [num 100, .prim .listLength [var n%"rest"]], var n%"last"])] }

/-- A built-in function that reads an optional parameter, and asks whether it is present: 1 for *undefined*, and 10
for present. -/
def optional : Alg :=
  { id := n%"%Optional%", clause := n%"test", kind := .builtinFunction
    params := [{ name := n%"x", mode := .optional }], completion := true
    body := .steps [
      .let_ 1 n%"n" (num 0),
      .if_ 2 (.is (var n%"x") none_) [.set 3 (var n%"n") (.prim .add [var n%"n", num 1])] [],
      .if_ 4 (.isPresent (var n%"x")) [.set 5 (var n%"n") (.prim .add [var n%"n", num 10])] [],
      .return_ 6 (var n%"n")] }

/-- A built-in function that asks how many arguments it was passed, as Object.assign ( _target_, ..._sources_ ) does: that
number, and 10 more when the first one is *undefined*. -/
def counts : Alg :=
  { id := n%"%Counts%", clause := n%"test", kind := .builtinFunction
    params := [{ name := n%"x" }, { name := n%"rest", mode := .rest }], completion := true
    body := .steps [
      .let_ 1 n%"n" (.prim .listLength [.prim .passedArguments []]),
      .if_ 2 (.is (var n%"x") none_) [.set 3 (var n%"n") (.prim .add [var n%"n", num 10])] [],
      .return_ 4 (var n%"n")] }

/-- What a built-in function gives when it is called with arguments. -/
def callWith (id behaviour : Name) (args : List Expr) : Alg := alg id [] [
  .let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm behaviour), .list []]),
  .let_ 2 n%"result" (.prim .evaluateBuiltin [var n%"F", none_, .list args, none_]),
  .return_ 3 (.field (var n%"result") n%"Value")]

/-- An operation that returns Completion Records, and returns an alias that holds one: “Return _R_.” -/
def returnsRecord : Alg :=
  { alg n%"ReturnsRecord" [] [
      .let_ 1 n%"R" (.call n%"Seven" []),
      .return_ 2 (var n%"R")] with completion := true }
def seven : Alg := { alg n%"Seven" [] [.return_ 1 (num 7)] with completion := true }
def eight : Alg := { alg n%"Eight" [] [.return_ 1 (num 8)] with completion := true }
def completion : Alg := { alg n%"Completion" [n%"record"] [.return_ 1 (var n%"record")] with completion := true }

/-- A generator's body: it gives 1 to whoever resumes it, then what it was resumed with plus 1, and returns 9. The
context that runs it is on the stack while it runs (§27.5.3). -/
def body : List Notation.Step := [
  .act 1 .removeContext [var n%"genContext"],
  .let_ 2 n%"x" (.prim .resumeCaller [.prim .runningContext [], num 1, var n%"genContext"]),
  .act 3 .removeContext [var n%"genContext"],
  .let_ 4 n%"y" (.prim .resumeCaller
    [.prim .runningContext [], .prim .add [var n%"x", num 1], var n%"genContext"]),
  .act 5 .removeContext [var n%"genContext"],
  .return_ 6 (num 9)]

/-- Resumes the generator three times: with nothing, 20 and 30. -/
def generator : Alg := alg n%"Generator" [] [
  .let_ 1 n%"callerContext" (.prim .newContext []),
  .act 2 .pushContext [var n%"callerContext"],
  .let_ 3 n%"genContext" (.prim .newContext []),
  .act 4 .setResumption [var n%"genContext", .closure false [] [n%"genContext"] body],
  .act 5 .pushContext [var n%"genContext"],
  .let_ 6 n%"a" (.prim .resume [var n%"genContext", .lit (.enum n%"empty")]),
  .act 7 .pushContext [var n%"genContext"],
  .let_ 8 n%"b" (.prim .resume [var n%"genContext", num 20]),
  .act 9 .pushContext [var n%"genContext"],
  .let_ 10 n%"c" (.prim .resume [var n%"genContext", num 30]),
  .return_ 11 (.prim .add [.prim .mul [num 10000, var n%"a"],
    .prim .add [.prim .mul [num 100, var n%"b"], var n%"c"]])]

/-- The caller passed to `resumeCaller` is not the running context. -/
def wrongCaller : Alg := alg n%"WrongCaller" [] [
  .let_ 1 n%"callerContext" (.prim .newContext []),
  .act 2 .pushContext [var n%"callerContext"],
  .let_ 3 n%"genContext" (.prim .newContext []),
  .act 4 .setResumption [var n%"genContext", .closure false [] [n%"genContext"] [
    .let_ 1 n%"x" (.prim .resumeCaller [var n%"genContext", num 1, var n%"genContext"]), .return_ 2 (num 0)]],
  .return_ 5 (.prim .resume [var n%"genContext", .lit (.enum n%"empty")])]

/-- Whether two aliases hold the same Completion Record, and the same closure: 1 and 10. The third is another one. -/
def compares (same : Bool) : List Notation.Step :=
  let other (x y : Expr) : Expr := match same with | true => x | false => y
  [ .let_ 1 n%"R" (.call n%"Completion" [.call n%"Seven" []]),
    .let_ 2 n%"S" (other (var n%"R") (.call n%"Completion" [.call n%"Eight" []])),
    .let_ 3 n%"k" (num 5),
    .let_ 4 n%"f" (.closure false [] [n%"k"] [.return_ 1 (var n%"k")]),
    .let_ 5 n%"g" (var n%"f"),
    .set 6 (var n%"k") (num 6),
    .let_ 7 n%"h" (other (var n%"g") (.closure false [] [n%"k"] [.return_ 1 (var n%"k")])),
    .let_ 8 n%"n" (num 0),
    .if_ 9 (.is (var n%"R") (var n%"S")) [.set 10 (var n%"n") (.prim .add [var n%"n", num 1])] [],
    .if_ 11 (.is (var n%"f") (var n%"h")) [.set 12 (var n%"n") (.prim .add [var n%"n", num 10])] [],
    .return_ 13 (var n%"n")]

def big (n : Int) : Expr := .lit (.bigint n)

set_option maxRecDepth 2000 in
set_option exponentiation.threshold 1000 in
def programs : List (Name × List Notation.Step) := [
  (n%"BigInts", asks (.and [
    .is (.prim .pow [big 2, big 100]) (big (2 ^ 100)), .is (.prim .pow [big (-3), big 3]) (big (-27)),
    .is (.prim .pow [big 0, big 0]) (big 1), .is (.prim .pow [big 0, big 4]) (big 0),
    .is (.prim .pow [big (-1), big (2 ^ 80)]) (big 1), .is (.prim .pow [big (-1), big (2 ^ 80 + 1)]) (big (-1)),
    .is (.prim .mul [big 5, .prim .pow [big 2, big 3]]) (big 40), .pred .isFinite [big 7]])),
  (n%"Interval", digits (.prim .integersFromTo [num 3, num 6])),
  (n%"EmptyInterval", [.return_ 1 (.prim .listLength [.prim .integersFromTo [num 0, num (-1)]])]),
  (n%"HugeInterval", [
    .let_ 1 n%"xs" (.prim .integersFromTo [num 0, num (2 ^ 53 - 2)]),
    .if_ 2 (.not (.isA (var n%"xs") (.kind .list))) [.return_ 3 (num (-1))] [],
    .if_ 4 (.not (.is (.prim .listLength [var n%"xs"]) (num (2 ^ 53 - 1)))) [.return_ 5 (num (-2))] [],
    .forEach 6 n%"i" (.prim .reverse [var n%"xs"]) [
      .if_ 7 (.compare .lt (var n%"i") (num (2 ^ 53 - 4))) [.return_ 8 (var n%"i")] []]]),
  (n%"BigTooLarge", [.return_ 1 (.prim .pow [big 2, big (2 ^ 40)])]),
  (n%"OrdinaryMethod", [
    .let_ 1 n%"O" (.prim .newObject [.list []]),
    .if_ 2 (.is (.field (var n%"O") n%"Get") (.lit (.algorithm n%"Seven"))) [.return_ 3 (num 1)] [],
    .return_ 4 (num 0)]),
  (n%"NoSlot", [.let_ 1 n%"O" (.prim .newObject [.list []]), .return_ 2 (.field (var n%"O") n%"Slot")]),
  (n%"Same", compares true), (n%"Different", compares false),
  (n%"Occurrences", [.return_ 1 (.prim .occurrences [.list [num 1, num 2, num 1, str u%"a"], num 1])]),
  (n%"DigitsEnd", [.return_ 1 (.prim .radixDigitsEnd [str u%"1fGz", num 16])]),
  (n%"InRadix", [.return_ 1 (.prim .integerInRadix [str u%"zZ", num 36])]),
  (n%"InRadixApproximate", [.return_ 1 (.prim .integerInRadix [str u%"zzzzzzzzzzzz", num 36])]),
  (n%"Encode", digits (.prim .utf8Encode [num 0x20AC])),
  (n%"Decode", [.return_ 1 (.prim .utf8Decode [.list [num 0xF0, num 0x9F, num 0x98, num 0x80]])]),
  -- an overlong encoding, a surrogate, and a code point beyond the last
  (n%"Invalid", asks (.or [
    .pred .isValidUtf8 [.list [num 0xC0, num 0x80]],
    .pred .isValidUtf8 [.list [num 0xED, num 0xA0, num 0x80]],
    .pred .isValidUtf8 [.list [num 0xF4, num 0x90, num 0x80, num 0x80]]])),
  (n%"Hex", unitsOf (.prim .uppercaseHex [num 0xA0F])),
  (n%"LeadingOnes", [.return_ 1 (.prim .leadingOnes [num 0xE2])]),
  (n%"Sorted", [
    .let_ 1 n%"xs" (.prim .sortedStrings [.list [str u%"b", str u%"ab", str u%"a", str u%"B"]]),
    .return_ 2 (.prim .stringLength [.prim .stringConcat [.index (var n%"xs") (num 2)]])]),
  (n%"IntegerIndex", asks (.and [
    .pred .isIntegerIndex [str u%"0"], .pred .isIntegerIndex [str u%"9007199254740991"],
    .not (.pred .isIntegerIndex [str u%"9007199254740992"]), .not (.pred .isIntegerIndex [str u%"01"]),
    .not (.pred .isIntegerIndex [str u%"-0"]), .not (.pred .isIntegerIndex [str u%""])])),
  (n%"Native", [
    .let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm n%"%Optional%"), .list [.lit (.field n%"InitialName")]]),
    .set 2 (.field (var n%"F") n%"InitialName") (str u%"get size"),
    .if_ 3 (.is (.prim .nativeFunctionSource [var n%"F"]) (str u%"function get size() { [native code] }"))
      [.return_ 4 (num 1)] [],
    .return_ 5 (num 0)]),
  (n%"PrivateElements", [
    .let_ 1 n%"F" (.prim .newBuiltinFunction [.lit (.algorithm n%"%Optional%"), .list []]),
    .return_ 2 (.prim .listLength [.field (var n%"F") n%"PrivateElements"])]),
  (n%"NewCodeContext", asks (.is (.prim .component [.prim .newCodeContext [], .lit (.enum n%"PrivateEnvironment")])
    (.lit .null))),
  -- the field of a Record that a value names
  (n%"FieldNamed", [
    .let_ 1 n%"r" (.record n%"Hat" [n%"Width", n%"Height"] [num 3, num 7]),
    .act 2 .setFieldNamed [var n%"r", .lit (.enum n%"Width"), num 5],
    .return_ 3 (.prim .add [.prim .mul [.prim .fieldNamed [var n%"r", .lit (.enum n%"Width")], num 100],
      .prim .fieldNamed [var n%"r", .lit (.enum n%"Height")]])]),
  -- the same with a String and with a number, as steps of ECMA-402 have it, and a field that is not there any more
  (n%"FieldNamedByString", [
    .let_ 1 n%"r" (.record n%"Hat" [n%"Width"] [num 3]),
    .act 2 .setFieldNamed [var n%"r", str u%"en-US", num 5],
    .act 3 .removeField [var n%"r", .lit (.field n%"Width")],
    .act 4 .setFieldNamed [var n%"r", num 1030, num 7],
    .act 5 .setFieldNamed [var n%"r", num (-12), num 9],
    .return_ 6 (.prim .add [.prim .mul [.prim .fieldNamed [var n%"r", str u%"en-US"], num 100],
      .prim .add [.prim .mul [.prim .fieldNamed [var n%"r", .lit (.field n%"1030")], num 10],
        .prim .fieldNamed [var n%"r", str u%"-12"]]])]),
  (n%"HasFieldNamed", [
    .let_ 1 n%"r" (.record n%"Hat" [n%"Width", n%"Height"] [num 3, num 7]),
    .act 2 .removeField [var n%"r", .lit (.field n%"Height")],
    .if_ 3 (.and [.pred .hasFieldNamed [var n%"r", str u%"Width"],
      .not (.pred .hasFieldNamed [var n%"r", str u%"Height"]), .not (.pred .hasFieldNamed [var n%"r", str u%"\u00e9"])])
      [.return_ 4 (num 1)] [],
    .return_ 5 (num 0)]),
  (n%"Contains", asks (.and [
    .contains (.lit (.text [0x67, 0x1F600])) (.lit (.text [0x1F600])),
    .not (.contains (.lit (.text [0x67])) (.lit (.text [0x75]))),
    .contains (str u%"gu") (str u%"u"), .contains (str u%"gu") (.lit (.codeUnit 0x67)),
    .not (.contains (str u%"g") (str u%"gu"))])),
  -- the flags of a regular expression, as a String and as source text
  (n%"Flags", asks (.and ([str u%"dgy", .lit (.text [0x64, 0x67, 0x79])].map fun flags => .and [
    .not (.pred .hasCodePointsOtherThan [flags, .list [str u%"d", .lit (.text [0x67]), str u%"y"]]),
    .pred .hasCodePointsOtherThan [flags, .list [str u%"d", str u%"g"]],
    .not (.pred .hasRepeatedCodePoint [flags]), .pred .hasRepeatedCodePoint [.prim .stringConcat [str u%"ggd"]]]))),
  (n%"TextToString", asks (.is (.prim .stringConcat [str u%"\\", .prim .toString [.lit (.text [0x74])]]) (str u%"\\t"))),
  (n%"Join", unitsOf (.prim .join [.list [str u%"a", str u%"", str u%"bc"], str u%", "])),
  (n%"JoinNone", [.return_ 1 (.prim .stringLength [.prim .join [.list [], str u%", "]])]),
  (n%"Prefix", asks (.is (.prim .codePointCount [.prim .longestPrefix [.lit (.text [0x31, 0x32, 0x70]), nt n%"Digits"]])
    (num 2))),
  (n%"NoPrefix", asks (.is (.prim .longestPrefix [.lit (.text [0x70]), nt n%"Digits"]) (.lit (.enum n%"empty"))))]

/-- A parser for one goal symbol: a text of digits is |Digits|, or nothing with the parameter 1. -/
def parser : ParserOps where
  parse goal args _ src :=
    match Nat.beq goal n%"Digits", src with
    | true, u :: us => match (u :: us).all fun u => Nat.ble 0x30 u && Nat.ble u 0x39 with
      | true => .ok (.node 0 n%"Digits.1" args false 0 src.length [] [])
      | false => .error (.syntaxError 0)
    | true, [] => .error (.syntaxError 0)
    | false, _ => .error (.unsupported goal)

def primProgram : Machine.Program :=
  lower { algs := .ofEntries (([callWith n%"Counts0" n%"%Counts%" [], callWith n%"Counts1" n%"%Counts%" [none_],
    callWith n%"Counts3" n%"%Counts%" [num 3, num 4, num 5], counts, restThenOne, optional, returnsRecord, seven, eight, completion, generator, wrongCaller,
    callWith n%"Rest0" n%"%RestThenOne%" [], callWith n%"Rest1" n%"%RestThenOne%" [num 5],
    callWith n%"Rest3" n%"%RestThenOne%" [num 3, num 4, num 5],
    callWith n%"Missing" n%"%Optional%" [], callWith n%"Undefined" n%"%Optional%" [none_],
    callWith n%"Given" n%"%Optional%" [num 5]] ++ programs.map fun (id, steps) => alg id [] steps).map
      fun (a : Alg) => (a.id, a))
          objects := .node n%"ordinary object" [(n%"Get", n%"Seven")] .leaf .leaf } parser

/-- The number an algorithm returns; `none` when it does not. -/
def result (main : Name) : Option Int :=
  match outcomeOf primProgram 2000 main [] with
  | .returns n _ _ => some n
  | _ => none

/-- spec 011 FR4, FR5 (§9.4, §27.5.3): a context that suspends itself gives a value to the one that resumed it, and goes
on with the value it is resumed with. -/
theorem generators_resume : result n%"Generator" = some (1 * 10000 + 21 * 100 + 9) := by decide +kernel

/-- spec 011 FR5: the context that is resumed has to be the running one. -/
example : outcomeOf primProgram 100 n%"WrongCaller" [] =
    .stops (.stuck n%"WrongCaller#01" 1 n%"execution context") := by decide +kernel

/-- spec 011 FR4 (§18): a missing argument of a built-in function is *undefined*, and not present; *undefined* itself is
present. -/
theorem missing_arguments :
    result n%"Missing" = some 1 ∧ result n%"Undefined" = some 11 ∧ result n%"Given" = some 10 := by
  decide +kernel

/-- spec 011 FR4 (§20.1.2.1): "If only one argument was passed" counts what was passed, *undefined* included. -/
theorem passed_arguments_are_counted :
    result n%"Counts0" = some 10 ∧ result n%"Counts1" = some 11 ∧ result n%"Counts3" = some 3 := by decide +kernel

/-- spec 011 FR4 (§20.2.1.1): the parameters after a rest parameter get the last arguments. -/
theorem rest_leaves_the_last :
    result n%"Rest0" = some (-1) ∧ result n%"Rest1" = some 5 ∧ result n%"Rest3" = some 205 := by
  decide +kernel

/-- spec 011 FR4 (§5.2.4.4, §14.12.4): an alias that holds a Completion Record is returned as that record. -/
example : outcomeOf primProgram 100 n%"ReturnsRecord" [] = .other 3 := by decide +kernel

/-- spec 011 FR2: numbers in text (§19.2.5), UTF-8 (§19.2.6), and what no engine has to agree on has no answer. -/
theorem text_primitives :
    result n%"DigitsEnd" = some 2 ∧ result n%"InRadix" = some 1295 ∧
    result n%"InRadixApproximate" = none ∧
    result n%"Encode" = some 226130172 ∧ result n%"Decode" = some 0x1F600 ∧ result n%"Invalid" = some 0 ∧
    result n%"Hex" = some 65048070 ∧ result n%"LeadingOnes" = some 3 ∧
    result n%"Prefix" = some 1 ∧ result n%"NoPrefix" = some 1 ∧ result n%"Contains" = some 1 ∧
    result n%"Join" = some 97044032044032098099 ∧ result n%"JoinNone" = some 0 := by
  decide +kernel

/-- spec 011 FR2 (§22.2.3.3, step 5; §22.2.5.1.1, step 2.a): what the flags of a regular expression contain is asked of a
String as of source text, and a table's source text is a String where one is needed. -/
theorem flags_are_strings : result n%"Flags" = some 1 ∧ result n%"TextToString" = some 1 := by decide +kernel

/-- spec 011 FR2: counting and sorting (§15.7.1, §10.4.6.12), integer indices (§6.1.7). -/
theorem list_primitives :
    result n%"Occurrences" = some 2 ∧ result n%"Sorted" = some 2 ∧ result n%"IntegerIndex" = some 1 := by
  decide +kernel

/-- spec 011 FR2 (§5.2.8, §16.2.1.6.1.3): "are the same Completion Record" holds for one and itself, and not for two
that differ; so it is for Abstract Closures. -/
theorem same_records_and_closures : result n%"Same" = some 11 ∧ result n%"Different" = some 0 := by decide +kernel

/-- spec 011 FR2 (§6.1.6.2.3, §7.2.13): powers of BigInts, exact and signed, and a BigInt is finite. -/
theorem powers_of_bigints : result n%"BigInts" = some 1 := by decide +kernel

/-- spec 011 FR2, FR8 (§23.1.3.12.1): the integers of an interval, in order; and the last of 2^53 - 1 of them, from the end:
a loop needs no more of them than it visits. -/
theorem intervals :
    result n%"Interval" = some 3004005006 ∧ result n%"EmptyInterval" = some 0 ∧
    result n%"HugeInterval" = some (2 ^ 53 - 5) := by decide +kernel

/-- spec 011 FR8: a BigInt that is too large stops the run before it is computed. -/
example : outcomeOf primProgram 100 n%"BigTooLarge" [] = .stops (.limit n%"BigInt size") := by decide +kernel

/-- spec 011 FR2 (§10.1.2.1): `p.[[GetPrototypeOf]]` is the ordinary internal method where the object has none of its own,
and a slot that is not there is an error of the transcription. -/
theorem ordinary_methods_are_read : result n%"OrdinaryMethod" = some 1 ∧
    outcomeOf primProgram 100 n%"NoSlot" [] = .stops (.stuck n%"NoSlot" 2 n%"Slot") := by decide +kernel

/-- spec 011 FR2 (§6.1.7.2): every object has [[PrivateElements]], which is empty. -/
example : result n%"PrivateElements" = some 0 := by decide +kernel

/-- spec 010 FR7, spec 011 FR2 (§9.4, §16.2.1.7.3.2): a context for the code of a module, whose PrivateEnvironment no step
sets, has none. -/
example : result n%"NewCodeContext" = some 1 := by decide +kernel

/-- spec 011 FR2 (Temporal, `sec-temporal-calendarmergefields`): a field of a Record by a name that is a value, after one was set so. -/
example : result n%"FieldNamed" = some 507 := by decide +kernel

/-- spec 011 FR2, spec 017 FR1 (ECMA-402 §5, §16.5.13): a String or a number names a field, too, and one that a step removes is not there any more. -/
example : result n%"FieldNamedByString" = some 579 ∧ result n%"HasFieldNamed" = some 1 := by decide +kernel

/-- spec 012 FR8 (§20.2.3.5): the source text of a built-in function, as V8 writes it. -/
example : result n%"Native" = some 1 := by decide +kernel

end EcmaEngine.PrimTest
