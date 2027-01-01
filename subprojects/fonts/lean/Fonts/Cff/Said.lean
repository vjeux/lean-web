import Fonts.Cff.Table

/-!
# What the DICTs of a font say

Each operator by its name, with a value of the type that Adobe #5176 gives it, or with its default.
-/

namespace Fonts.Cff

/-- A value of a DICT, by its type (§4, Table 6). -/
inductive Value where
  | number (x : Rat)
  | boolean (isSo : Bool)
  | string (s : String)
  /-- The numbers of an array, or of a delta as they are once its differences are added up. -/
  | numbers (all : Array Rat)
deriving Repr, DecidableEq

/-- What the numbers before an operator are, one for each type (§4, Table 6). An array or a delta takes all that are left: its length is what stands there. -/
def valuesOf (t : Table) : List Operand → List Rat → Read (List Value)
  | [], [] => .ok []
  | .array :: _, numbers => .ok [.numbers numbers.toArray]
  | .delta :: _, numbers => .ok [.numbers (sums numbers)]
  | .number :: types, x :: numbers => return .number x :: (← valuesOf t types numbers)
  | .boolean :: types, x :: numbers => do
    unless x = 0 ∨ x = 1 do throw "a boolean of a DICT that is neither 0 nor 1"
    return .boolean (x = 1) :: (← valuesOf t types numbers)
  | .sid :: types, x :: numbers => do
    unless x.den = 1 ∧ x.num ≥ 0 do throw "an SID that is not natural"
    return .string (← t.string x.num.toNat) :: (← valuesOf t types numbers)
  | _, _ => throw "an operator of a DICT with more or fewer numbers than it takes"
where
  /-- Each number of a delta but the first is the difference from the one before it. -/
  sums (numbers : List Rat) : Array Rat := (numbers.foldl (init := (#[], (0 : Rat))) fun (all, sum) x => (all.push (sum + x), sum + x)).1

/-- What a DICT says, in the order of its table in the note: each operator that it has, or that has a default, by its name. -/
def Table.said (t : Table) (operators : List Values) (operands : List (Nat × List Operand)) (defaults : List (Nat × Array Rat)) (d : Dict) : Read (List (String × List Value)) :=
  (operators.flatMap (·.rows)).filterMapM fun (operator, _, name) => do
    match d.get? operator.toNat <|> defaults.lookup operator.toNat with
    | none => return none
    | some numbers => return some (name, ← valuesOf t ((operands.lookup operator.toNat).getD []) numbers.toList)

/-- The operators of Table 10 with a default, which only a CIDFont has (§9). -/
def ofCidFonts : List Nat := [TopDict.CIDFontVersion, TopDict.CIDFontRevision, TopDict.CIDFontType, TopDict.CIDCount]

/-- What the Top DICT says (§9, Tables 9 and 10). -/
def Table.topSaid (t : Table) : Read (List (String × List Value)) :=
  t.said TopDict.tables topOperands (if t.isCid then topDefaults else topDefaults.filter fun (operator, _) => !ofCidFonts.contains operator) t.top

/-- What each Font DICT says, which has operators of a Top DICT and no defaults (§18), and its Private DICT (§15). A font without CIDs has its only Private DICT from the Top DICT. -/
def Table.dictsSaid (t : Table) : Read (List (List (String × List Value) × List (String × List Value))) :=
  (List.range (match t.dicts? with | some dicts => dicts.count | none => 1)).mapM fun k => do
    let own ← t.fontDict k
    return (← if t.dicts?.isSome then t.said TopDict.tables topOperands [] own.dict else pure [], ← t.said PrivateDict.tables privateOperands privateDefaults own.privateDict)

end Fonts.Cff
