/-!
# Where browsers do otherwise than the text says

`standard` follows the words of WGSL. The profile of a browser does what that browser does; `docs/disagreements.md` says in which version, and
whether it was run or its source was read (spec 067 FR11).
-/

namespace Shaders.Wgsl

/-- What a profile says. Where it says nothing, the words of the text hold. -/
structure Profile where
  /-- Whether every `/*` begins a comment, in another one too, and one without an end is an error (§3.3,
  `docs/spec-issues/wgsl-nested-comments.md`). By the words the `/` in `/*/*/` can be a text, so this is a whole comment when no other `*/` follows, and
  what has no end is no comment, so that `6/*p` is `6 / *p`. -/
  opensEveryComment : Bool := false
  /-- Whether the search for template lists looks at the name right behind the `=` of an assignment (§3.9,
  `docs/spec-issues/wgsl-assignment-in-template-lists.md`). By the words it passes over the code point there. -/
  looksBehindEquals : Bool := false
  /-- Whether no name at all can start with two underscores (§3.7, `docs/spec-issues/wgsl-names-of-diagnostics.md`). By the words an identifier
  cannot, and the name of a rule for diagnostics is none. -/
  refusesEveryUnderscore : Bool := false
  /-- Whether the name of a rule for diagnostics can be a keyword or a reserved word (§3.8, `docs/spec-issues/wgsl-names-of-diagnostics.md`). By
  the words it cannot. -/
  takesWordsForRules : Bool := false
  /-- Whether a name in an expression or of a type can be a keyword or a reserved word, or start with two underscores (§3.7). Nothing can be declared with such a name, so it is an error
  wherever somebody looks for what it stands for. -/
  takesWordsForNames : Bool := false
  /-- Whether the scanner gives the longest token whatever the parser can go on with (§3.1, `docs/spec-issues/wgsl-two-minus-signs.md`), so that `--` is one
  in `a--2` too. The conformance suite asks for two minus signs there. -/
  takesEveryToken : Bool := false
  /-- Whether a `;` can stand behind the `break if` at the end of a continuing block (§9.4.9), where the grammar has none. -/
  passesSemicolons : Bool := false
  /-- The built-in functions that are never evaluated before a shader runs (§17), so that a call of one is a runtime expression. Each with whether it takes numbers without a type as `f32`. Without that,
  a call is none if its result would have no type. -/
  runtimeOnly : List (String × Bool) := []
  /-- The functions that take numbers without a type as `f32` (§17.5). By the words these stay without one. -/
  floatsOnly : List String := []
  /-- The greatest number that `workgroup_size` can have in a module (§12.15). The words have no such bound, and a device has its limits where a pipeline is made. -/
  largestWorkgroup : Option Nat := none
  /-- Whether an assertion that begins with a parenthesis ends where that is closed (§10.1). By the words an expression follows, and this one can go on. -/
  closesAssertions : Bool := false
  /-- Whether `&&` and `||` are a const-expression as soon as the left side decides, whatever stands on the right. By the words every identifier in a const-expression
  stands for something constant (§8.1.1). -/
  decidedIsConst : Bool := false
  /-- Whether that is so only where a const-expression has to be. Anywhere else such an operator is what its sides are, and the right side is worked out too. -/
  evaluatesBothSides : Bool := false
  /-- Whether `&&` and `||` are no const-expressions in a function but where one has to be, whatever their sides are (§8.1.1). -/
  decidesLate : Bool := false
  /-- Whether an integer without a type gets the first of `i32`, `u32` and `f32` that has all of its numbers (§6.1.2). By the words it gets `i32`, and is an error if that has not. -/
  fitsIntegers : Bool := false
  /-- Whether a `let` can stand for a texture or a sampler (§7.2.3) where `texture_and_sampler_let` is not among the language extensions that are there. -/
  namesHandles : Bool := false
  /-- Whether nobody asks for the behavior of a function (§9.7), but for how the last blocks of one with a result end. -/
  looksAtEnds : Bool := false
  /-- Whether the constants of a pipeline are only put in where the functions of its entry point use one, so that a stage without them is not looked at again. Where they are, the names of `let` stand for what they
  are known to be, and `&&` and `||` are never worked out, and both of their sides are looked at (§8.1.2). -/
  putsInWhole : Bool := false
  /-- Whether `workgroup_size` says nothing on a function that is no entry point, so that nobody looks at what it says (§12.15). By the words it must not stand there. -/
  passesOverSizes : Bool := false
  /-- Whether `clamp(e, low, high)` is only refused for its ends where `e` is known, too (§17.5.14). -/
  clampsWhole : Bool := false
  /-- Whether a constant counts as known behind the name of a `let`, too, and inside of a vector that is made of several values: as what an integer is divided by, as what it is shifted by, and as an index.
  By the words the operand has to be a const-expression (§8.5, §8.7, §8.9). -/
  seesConstants : Bool := false
  /-- Whether nothing that is made of a constant of a function is a const-expression behind a `let` that has that constant for its value, and the same with a part of one (§8.1.1). -/
  hidesConstants : Bool := false
  /-- Whether a negative number without a type gives the bits that it has as an `i32` in `bitcast<u32>` (§17.2.1). By the words it is an error if it is not a number of `u32`. -/
  takesNegativeBits : Bool := false
  /-- Whether nothing is left of an abstract integer that is shifted right by 64 and more, and a 0 that is shifted left so far is an error (§8.9). -/
  losesFarShifts : Bool := false
  /-- Whether `pack4x8snorm` and `pack2x16snorm` take the half between two negative numbers to the lower one while a shader runs (§17.9). By the words they add a half and take the greatest integer below,
  which is the upper one. -/
  roundsHalvesDown : Bool := false
  /-- Whether a hexadecimal number with a suffix is cut to an `f64` first, and only that has to be a number of its type (§3.5.2). By the words the number itself has to be one. And whether one is an error
  that has more than 64 bits behind its first 1. -/
  cutsHexadecimals : Bool := false
  /-- Whether a hexadecimal number without a suffix has to be an `f64` too (§3.5.2), of which the words say nothing. -/
  exactHexadecimals : Bool := false
deriving DecidableEq, Repr

namespace Profile

/-- What the text says. -/
def standard : Profile := {}

/-- Chromium 159.0.8154.112, which was run. -/
def chromium : Profile := {
  opensEveryComment := true, looksBehindEquals := true, refusesEveryUnderscore := true, passesSemicolons := true, decidedIsConst := true, roundsHalvesDown := true
  cutsHexadecimals := true, takesNegativeBits := true }

/-- Firefox 162.0.2, which was run. -/
def firefox : Profile := { chromium with
  takesWordsForRules := true, takesEveryToken := true, passesSemicolons := false, evaluatesBothSides := true, clampsWhole := true, losesFarShifts := true, seesConstants := true, takesNegativeBits := false
  floatsOnly := ["distance", "faceForward", "reflect", "refract"], largestWorkgroup := some 16384, closesAssertions := true
  cutsHexadecimals := false, exactHexadecimals := true, decidesLate := true, fitsIntegers := true, passesOverSizes := true, takesWordsForNames := true, hidesConstants := true, looksAtEnds := true
  namesHandles := true, putsInWhole := true
  runtimeOnly := [("frexp", true), ("ldexp", true), ("modf", true)] ++ ["bitcast", "determinant", "mix", "quantizeToF16", "smoothstep", "transpose", "pack4x8snorm", "pack4x8unorm", "pack4xI8",
    "pack4xU8", "pack4xI8Clamp", "pack4xU8Clamp", "pack2x16snorm", "pack2x16unorm", "pack2x16float", "unpack4x8snorm", "unpack4x8unorm", "unpack4xI8", "unpack4xU8", "unpack2x16snorm",
    "unpack2x16unorm", "unpack2x16float"].map (·, false) }

/-- WebKit at 89ba57fa, by its source: its build for Linux has no WebGPU. What is not about the parser was not looked at there. -/
def webkit : Profile := { opensEveryComment := true, looksBehindEquals := true, refusesEveryUnderscore := true }

end Profile

end Shaders.Wgsl
