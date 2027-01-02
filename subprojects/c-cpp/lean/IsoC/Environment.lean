import IsoC.Core

/-!
# The floating-point environment

C23 F.8 and 7.6: the flags that operations set and the directions in which they round, which are side effects and are global to a thread, and what of that holds for an operation that could be done at translation time. The header's functions are in
`Library.Math`. This annex has no other way to handle an exception than to set its flag and to go on (C23 F.8.1p2).
-/

namespace IsoC

/-- The dynamic floating-point environment of a thread: the modes that a program can set, and the flags (C23 F.8.1p1/1, 7.6.1p1/2, 7.6.1p3/1, 7.6.1p2/2). -/
structure Environment where
  /-- C23 7.6.1p1/4 -/
  rounding : Floating.Direction := .toNearest
  /-- C23 7.6.1p16 -/
  decimalRounding : Floating.Direction := .toNearest
  /-- C23 7.6.1p1/3, 7.6.1p10 -/
  flags : Floating.Exceptions := {}
  /-- The flags that nobody knows, since execution has come from a part of the program that isn't for looking at them, and whether it is in one that is (C23 7.6.2p2/9). -/
  unknown : Floating.Exceptions := {}
  isObserved : Bool := true
  /-- Whether the modes are what the handler of a signal has found, and nothing that the program has set itself (C23 5.2.2.4p5/1, 7.6.2p2/7). -/
  isFound : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The direction in which standard types are rounded where nobody has set another one: to the nearest number for ISO/IEC 60559, and otherwise as the implementation says by FLT_ROUNDS (C23 F.8.3p1/3, F.8.4p1/3, 5.3.5.3.3p23/1). -/
def FloatingProfile.usual (own : FloatingProfile) : Floating.Direction := if own.isIec60559 then .toNearest else own.rounding

/-- The environment at the start of a program, which `FE_DFL_ENV` stands for (C23 7.6.1p17/3): no flag is set, rounding is as usual, and for decimal types to the nearest number (C23 F.8.4p1/1, F.8.4p1/2, 7.6.1p16/1). There is no mode for a shorter
precision, and nothing traps or stops here (C23 F.8.4p1/4, F.8.4p1/5). -/
def Environment.atStartup (own : FloatingProfile) : Environment := { rounding := own.usual }

/-- An operation sets its flags, and execution goes on with its result (C23 F.8.1p2/2, F.8.2p1/1). No other one has a flag changed (C23 F.8.7p1/2, F.8.7p1/1, H.10p2). -/
def Environment.raise (own : Environment) (flags : Floating.Exceptions) : Environment := { own with flags := own.flags.union flags, unknown := own.unknown.without flags }

/-- The direction for an operation whose types are decimal or not: that of a pragma, which is constant, or that which the program has set (C23 F.8.2p1/1, 7.6.3p3/3, 7.6.4p2/5, 7.6.1p14/4, 7.6.3p4/1, 7.6.4p2/2). -/
def Environment.direction (own : Environment) (pragmas : Pragmas) (isDecimal : Bool) : Floating.Direction :=
  if isDecimal then pragmas.decimalRounding.getD own.decimalRounding else pragmas.rounding.getD own.rounding

/-! ## What is done at translation time -/

/-- The direction during translation: a constant one where a pragma says one, and the usual one elsewhere (C23 F.8.3p1/1 to F.8.3p1/5, 7.6.3p4/4, 7.6.1p15/1, 7.6.1p15/2). -/
def Pragmas.earlyDirection (own : Pragmas) (profile : FloatingProfile) (isDecimal : Bool) : Floating.Direction :=
  (Environment.atStartup profile).direction own isDecimal

/-- Whether an operation whose result is known is done all the same when the program runs. A constant expression of floating type is evaluated as if during execution, and so is all that initializes an object of a block: with the modes that
hold there, and with its flags. That matters where the program may look at them (C23 F.8.5p1, F.8.6p1/1), and where an implementation gets near to a result only, by so many units (C23 5.3.5.3.3p20/1, F.9.5p1/1). -/
def Pragmas.isLate (own : Pragmas) (units : Nat) (types : List Ty) : Bool := types.any (·.isFloating) && (own.accesses || 0 < units)

mutual

/-- What initializes an object that exists as long as the program or its thread, or that is `constexpr`, is computed as if at translation time, wherever it stands: it raises nothing, and no mode that the program sets holds for it (C23 F.8.6p1/2). -/
def Expression.early : Expression Operator Operand → Expression Operator Operand
  | .node operator operands =>
    let quiet (pragmas : Pragmas) : Pragmas := { pragmas with accesses := false }
    let operator := match operator with
      | .convert from_ to pragmas => Operator.convert from_ to (quiet pragmas)
      | .binary operator type pragmas => .binary operator type (quiet pragmas)
      | .fused type isProductNegative isSummandNegative pragmas => .fused type isProductNegative isSummandNegative (quiet pragmas)
      | own => own
    .node operator (Expression.earlyAll operands)
  | .branch condition a b => .branch condition.early a.early b.early
  | .comma first second => .comma first.early second.early
  | .after evaluations rest => .after evaluations rest.early
  | own => own

/-- The same for some operands. -/
def Expression.earlyAll : List (Expression Operator Operand) → List (Expression Operator Operand)
  | [] => []
  | first :: rest => first.early :: Expression.earlyAll rest

end

end IsoC
