import Crypto.Test.Asn1Modules

/-!
# Types without a value

Modules drawn at random, for the question whether a type has a value: `isEmptyType` against a search for one. And tables on whole numbers over every kind of field, as forms that no module
gives: what these functions say of a form does not go by how it was made. The compiled program says whether the first three hold (`Crypto.Test.Held`).
-/

namespace Crypto.Test.Asn1

open Crypto.Asn1 Crypto.Ber

/-- What draws numbers, for modules that nobody has written (Knuth's multiplier with 64 bits). -/
abbrev Draw := StateM Nat

def draw (n : Nat) : Draw Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 2 ^ 33 % n, s)

/-- A set of values of whole numbers (`kind` 0), octets (1), an enumeration that can get more (2) or bits with names (3), over the numbers from 0 to 6, in which `B` is a type. -/
def drawSet (kind : Nat) : (depth : Nat) → Draw String
  | 0 => do
    let (n, m, i) := (← draw 7, ← draw 7, ← draw 7)
    if kind = 0 then return [s!"{n}", s!"{n}..MAX", s!"MIN..{n}", s!"{n}<..{m + 3}", "INCLUDES B", s!"{n}..{n + m % 3}", s!"{n} | {m}"][i]!
    else if kind = 2 then return ["a", "b", "c", "INCLUDES B"][i % 4]!
    else return [s!"SIZE ({n})", s!"SIZE ({n}..MAX)", s!"SIZE ({n} | {m})", "INCLUDES B", s!"SIZE ({n}..{n + m % 3})", s!"SIZE ({n}..{n + 2}, ..., {m})", s!"SIZE ({m})"][i]!
  | depth + 1 => do
    let (a, b) := (← drawSet kind depth, ← drawSet kind depth)
    return [s!"({a}) | ({b})", s!"({a}) ^ ({b})", s!"({a}) EXCEPT ({b})", s!"ALL EXCEPT ({a})", a, a][← draw 6]!

def drawConstraint (kind : Nat) : Draw String := do
  let (root, more) := (← drawSet kind (← draw 3), ← drawSet kind (← draw 2))
  return [s!"({root}, ...)", s!"({root}, ..., {more})", s!"({root})", s!"({root})"][← draw 4]!

/-- Types with one or two constraints, `X` and `Y`, and what both have in common, `Z`. -/
def drawModule (kind : Nat) : Draw String := do
  let of := ["INTEGER", "OCTET STRING", "E", "BIT STRING { x(0), y(2) }"][kind]!
  let some_ : Draw String := do if (← draw 2) = 0 then drawConstraint kind else return s!"{← drawConstraint kind} {← drawConstraint kind}"
  let b := (← drawConstraint kind).replace "INCLUDES B" (["1..3", "SIZE (1..3)", "a", "SIZE (1..3)"][kind]!)
  return s!"E ::= ENUMERATED \{ a, b, ..., c } B ::= {of} {b} X ::= {of} {← some_} Y ::= {of} {← some_} Z ::= X (INCLUDES Y)"

/-- spec 063 FR8: whether a type has a value is what trying all values says, in modules that a program writes: for `X`, whose last constraint can let more in than its root, and for
what `X` and `Y` have in common (X.680, 49.7 and C.6.2). -/
def empty_types_have_no_value (_ : Unit) : Bool :=
  let values (kind : Nat) : List Val := match kind with
    | 0 => (List.range 18).map fun (n : Nat) => .integer (Int.ofNat n - 3)
    | 1 => (List.range 14).map fun n => .octets ⟨Array.replicate n 0⟩
    | 2 => .unknown (.integer 9) :: ["a", "b", "c"].map .enumerated
    | _ => [[], [true], [false, false, true], [true, false, true]].map .bits
  (List.range 200).all fun i =>
    let kind := i % 4
    (specOf [withIn ((drawModule kind).run' (7 + 1000003 * i))]).any fun spec => ["X", "Z"].all fun name => match spec.type? "M" name with
      | .ok own =>
        let hasOne := (values kind).any fun value => belongs spec spec.fuel [] own value matches .ok true
        isEmptyType spec own != hasOne && (values kind).all fun value => (belongs spec spec.fuel [] own value).isOk
      | .error _ => false

/-! ## Tables on whole numbers -/

/-- The five kinds of fields that a value can be of: a type, a value and a set of values of a type that the class has, and both of a type that another field has. -/
def fieldsOfValues : List String := ["T", "v", "V", "w", "W"]

/-- A whole number as a field of the class `C`, with the table of the set `S` on it and the constraints of the type `X` behind that. A module gives such a form no `INTEGER` for a type field or
for a field whose type another one has, but any type (X.681, 14.2). -/
def tableOn (spec : Spec) (field : String) : Result Form := do
  let some own := spec.modules.find? (·.name == "M") | throw ⟨"13.10", "no module"⟩
  let place : Scope := .mk own []
  let type ← spec.type? "M" "X"
  let class_ ← classNamed spec spec.fuel place ⟨none, "C"⟩ none
  return { type with builtin := "ObjectClassFieldType", class_ := some class_, field := (place, .field ⟨none, "C"⟩ none [field]),
                     constraints := (place, .mk (.relation (tokensOf [.sign "{", .name "S", .sign "}"]) []) none) :: type.constraints, inherited := type.constraints.length + 2 }

/-- What trying the numbers from -2 to 9 finds of a type, with what is behind its extension marker: those that it has, or that one of them can't be tried. -/
def numbersThere (spec : Spec) (own : Form) : Result (List Int) :=
  ((List.range 12).map fun (n : Nat) => Int.ofNat n - 2).filterM fun n => belongs spec spec.fuel [] own (.integer n)

/-- spec 063 FR8: a table lets through what its cells have, by each kind of field, and no kind is taken for one without a value. In `V` the type of the field has a constraint of its own,
which is all that cuts the set down: its numbers count, too (X.681, 9.5 to 9.10; X.680, 49.7). The gap was Aaron Shafovaloff's find (lean-web, pull request 59). -/
def tables_of_every_field (_ : Unit) : Bool :=
  let ofObject (object : String) := (specOf [withIn s!"C ::= CLASS \{ &T, &v INTEGER, &V INTEGER (5), &w &T, &W &T } S C ::= \{ {object} } X ::= INTEGER (MIN..MAX)"]).any fun spec =>
    fieldsOfValues.all fun field => match tableOn spec field with
      | .ok own => (numbersThere spec own matches .ok [5]) && !isEmptyType spec own && (own.samples? spec).any (·.any fun one => one.same (.integer 5))
      | .error _ => false
  ofObject "{ &T INTEGER (5), &v 5, &V { 1..9 }, &w 5, &W { 5 } }" && ofObject "{ &T INTEGER (1..9) (5), &v 5, &V { MIN..MAX }, &w 5, &W { 1..20 } }"

/-- An object of `C` with settings that are drawn. -/
def drawObject : Draw String := do
  let set : Draw String := return s!"\{ {← drawSet 0 1} }"
  let type : Draw String := return s!"INTEGER {← drawConstraint 0}"
  return s!"\{ &T {← type}, &v {← draw 7}, &V {← set}, &w {← draw 7}, &W {← set} }"

/-- A module with a table of one or two such objects. -/
def drawTables : Draw String := do
  let own := ("INTEGER " ++ (← drawConstraint 0)).replace "INCLUDES B" "1..3"
  let (first, second) := (← drawObject, ← drawObject)
  let objects := if (← draw 2) = 0 then first else s!"{first} | {second}"
  return s!"B ::= INTEGER (1..4) C ::= CLASS \{ &T, &v INTEGER, &V {own}, &w &T, &W &T } S C ::= \{ {objects} } X ::= INTEGER {← drawConstraint 0}"

/-- What `isEmptyType` says of the table number `i`, for one kind of field, and whether trying finds nothing; none where something can't be tried, as an empty set of values in a cell. -/
def answerOnTable (i : Nat) (field : String) : Option (Bool × Bool) := do
  let spec ← specOf [withIn (drawTables.run' (11 + 1000003 * i))]
  let own ← (tableOn spec field).toOption
  return (isEmptyType spec own, (← (numbersThere spec own).toOption).isEmpty)

/-- spec 063 FR8: whether a whole number that is a field of a class has a value is what trying them says, for tables that a program writes and all five kinds of fields. -/
def empty_tables_have_no_value (_ : Unit) : Bool :=
  let answers := (List.range 30).filterMap fun i => answerOnTable i (fieldsOfValues[i % 5]!)
  answers.all (fun (says, isEmpty) => says == isEmpty) && 5 < answers.count (true, true) && 10 < answers.count (false, false)

/-! ### The form of pull request 59, as Aaron Shafovaloff wrote it -/

def ceTokSign (s : String) : Token := ⟨"", s, .sign s⟩
def ceTokName (s : String) : Token := ⟨"", s, .name s⟩
def ceTokNum (s : String) : Token := ⟨"", s, .number s⟩

/-- `INTEGER (5)` as a type. -/
def ceFiveTy : Ty := .constrained (.integer []) (.mk (.subtype (.one [ceTokNum "5"]) none) none)

/-- A class `C` with a type field `&T` that has the default `INTEGER (5)`, and one `D` with an object field `&c` of the class `C`, whose default is `{ }`. -/
def ceClassC : ClassDefinition := { fields := [.type "T" (.default ceFiveTy)] }
def ceClassD : ClassDefinition := { fields := [.object "c" ⟨none, "C"⟩ (.default [ceTokSign "{", ceTokSign "}"])] }

/-- The module with both, and with the object `d D ::= { }`. -/
def ceMod : Module := { name := "M", assignments := [
  { name := "C", written := [], meaning := .class (.definition ceClassC) },
  { name := "D", written := [], meaning := .class (.definition ceClassD) },
  { name := "d", written := [], meaning := .object ⟨none, "D"⟩ [ceTokSign "{", ceTokSign "}"] }] }

def ceSpec : Spec := { modules := [ceMod], fuel := 10 }

/-- `C.&T` as a whole number, constrained by the objects of `d.&c`, whose one object has `INTEGER (5)`, and then by `(ALL)`. -/
def ceForm : Form :=
  let place : Scope := .mk ceMod []
  { kind := .integer []
    tags := [universal 2]
    builtin := "ObjectClassFieldType"
    class_ := some { key := "M.C", scope := place, own := ceClassC }
    field := (place, .field ⟨none, "C"⟩ none ["T"])
    constraints := [(place, .mk (.relation [ceTokName "d", ceTokSign ".", ⟨"", "&c", .field "c"⟩] []) none), (place, .mk (.subtype .all none) none)] }

/-- spec 063 FR8: this form has the value 5, so nobody calls it empty, and 5 is among its samples (lean-web, pull request 59). -/
def form_of_pull_request_59 : Bool :=
  (isInRoot ceSpec ceForm (.integer 5) matches .ok true) && !isEmptyType ceSpec ceForm && (ceForm.samples? ceSpec).any (·.any fun one => one.same (.integer 5))

#guard form_of_pull_request_59

end Crypto.Test.Asn1
