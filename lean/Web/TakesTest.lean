import Ecma.Lower.Alg
import Std.Data.TreeMap
import Web.InfraRun
import Web.Takes

/-!
# What each primitive takes and gives

`gen --check` says of a step that no run gets past it (spec 020 FR1), and for that it has to know what the machine takes at each place of a primitive, a condition and a step. Here the machine is
asked: each of them with values of every kind at every place. `Takes.lean` has what comes out.
-/

namespace Web.TakesTest

open Ecma Machine Notation Lower Web.InfraTest

/-- What takes arguments: a primitive, a condition, a step, a comparison of numbers. -/
inductive Op where
  | prim (p : Prim)
  | pred (p : Pred)
  | act (a : Action)
  | compare (op : Compare)

/-- A letter for each kind of value: undefined, null (0), a Boolean (t), a String, a Symbol (y), a Number, a BigInt, a mathematical value, source text or a byte sequence (x), an enum, a List, a Record, an
object, a closure or an algorithm, a Completion Record (p), and what else there is: a Parse Node, a CharSet (k). -/
def letter : Value M → Char
  | .undefined => 'u'
  | .null => '0'
  | .bool _ => 't'
  | .str _ => 's'
  | .sym _ => 'y'
  | .num _ => 'n'
  | .big _ => 'b'
  | .math _ | .real _ => 'm'
  | .text _ => 'x'
  | .enum _ => 'e'
  | .list _ | .interval .. => 'l'
  | .record _ => 'r'
  | .obj _ => 'o'
  | .closure .. | .alg _ => 'c'
  | .completion .. => 'p'
  | .node .. | .charSet _ | .prop .. => 'k'
  | .rest _ | .absent => '-'

def letters : List Char := "u0tsynbmxelrocpk".toList

/-- One or more values of each kind, such that every primitive that takes the kind takes one of these, and the store that they are in. -/
def samples : List (Value M) × M.Store :=
  let units := M.strLit u%"AAAA"
  let (none_, σ) := M.alloc M.empty n%"List" []
  let (numbers, σ) := M.alloc σ n%"List" []
  let σ := M.setElems σ numbers [Prim.nat 1]
  let (strings, σ) := M.alloc σ n%"List" []
  let σ := M.setElems σ strings [.str units]
  let (symbol, σ) := M.alloc σ n%"Symbol" [(n%"Description", .undefined)]
  let (record, σ) := M.alloc σ n%"Source Text" [(n%"Text", .text units)]
  let σ := M.setField σ record n%"Intrinsics" (.record record)
  let σ := M.setField σ record n%"binary64" .null
  let σ := M.setField σ record n%"AAAA" .null
  let (object, σ) := M.alloc σ n%"Object" [(n%"binary64", .null), (n%"AAAA", .null)]
  ([.undefined, .null, .bool true, .str units, .sym symbol, .num (M.numOf (.int 1)), .big (M.bigOf 1), Prim.nat 0, Prim.nat 1, .text units, .enum n%"binary64", .list none_, .list numbers,
    .list strings, .record record, .obj object, .alg n%"IsTwo", .completion n%"normal" .undefined .undefined, .node record (.node 0 0 0 false 0 1 [] []), .charSet default,
    .math (.ofRat (mkRat 1 2)), .math .posInf, .real .pi, .real (.decimal 1 5), .real (.nearPower 4 0), .interval 0 1 false, .closure n%"IsTwo" [], .prop object (.str units)], σ)

/-- What looks for a value among others gets one argument more in these texts (`Ecma.Lower.Alg`). -/
def asLowered : Op → List (Value M) → List (Value M)
  | .prim p, vs => bif searchesPrim p then vs ++ [.enum n%"by value"] else vs
  | .pred p, vs => bif searchesPred p then vs ++ [.enum n%"by value"] else vs
  | .act a, vs => bif searchesAction a then vs ++ [.enum n%"by value"] else vs
  | .compare _, vs => vs

/-- What the machine says to these: `none` when they aren't of the kinds that the sentence speaks of, and otherwise the letter of what comes; `-` for a step, which gives nothing, and `!` where the run stops
for another reason, as at an empty List. -/
def ask (σ : M.Store) (op : Op) (vs : List (Value M)) : Option Char :=
  let E : Env M := ⟨program, [], [], 0⟩
  let failed : Fault → Option Char
    | .stuck why => bif Nat.beq why n%"argument types" then none else some '!'
    | _ => some '!'
  let vs := asLowered op vs
  match op with
  | .prim p => match Prim.runByValue p E vs σ with
    | .ok v _ => some (letter v)
    | .fail why _ => failed why
  | .pred p => match predicate E σ p vs with
    | .ok _ => some 't'
    | .error why => failed why
  | .act a => match Act.run a E vs σ [] with
    | .ok .. => some '-'
    | .fail why _ => failed why
  | .compare op => match vs with
    | [v, w] => match compareByValue op v w with
      | .ok _ => some 't'
      | .error why => failed why
    | _ => none

/-- A set of letters. -/
def with_ (c : Char) (cs : List Char) : List Char := bif cs.contains c then cs else cs ++ [c]

/-- The kinds that are taken at each place, those with which the run always stops for another reason, and what comes. -/
structure Taken where
  taken : List (List Char) := []
  stopped : List (List Char) := []
  gives : List Char := []

/-- One letter more in the sets of these places. -/
def eachWith : List Char → List (List Char) → List (List Char)
  | [], sets => sets
  | c :: cs, [] => [c] :: eachWith cs []
  | c :: cs, set :: sets => with_ c set :: eachWith cs sets

/-- All answers for `count` arguments more. -/
def go (σ : M.Store) (all : List (Value M)) (op : Op) : Nat → List (Value M) → Taken → Taken
  | 0, vs, out => match ask σ op vs with
    | none => out
    | some '!' => { out with stopped := eachWith (vs.map letter) out.stopped }
    | some gives => { out with taken := eachWith (vs.map letter) out.taken, gives := with_ gives out.gives }
  | n + 1, vs, out => all.foldl (fun out v => go σ all op n (vs ++ [v]) out) out

/-- The letters in their order; `?` for all of them. -/
def inOrder (cs : List Char) : String :=
  let all := letters.filter cs.contains
  bif all.length == letters.length then "?" else String.ofList all

/-- `add`, with up to three arguments: `[bmn] [bmn] = bmn`. In round brackets is what stops for another reason. -/
def line (name : String) (op : Op) : String :=
  let (all, σ) := samples
  let out := (List.range 4).foldl (fun out count => go σ all op count [] out) {}
  let place (i : Nat) : String :=
    let taken := out.taken.getD i []
    let stopped := (out.stopped.getD i []).filter (!taken.contains ·)
    bif stopped.isEmpty then s!"[{inOrder taken}]" else
    bif taken.length + stopped.length == letters.length then s!"[{inOrder taken}](?)" else s!"[{inOrder taken}]({inOrder stopped})"
  let gives := inOrder out.gives
  let gives := bif gives.isEmpty then ["="] else ["=", gives]
  " ".intercalate (name :: (List.range (max out.taken.length out.stopped.length)).map place ++ gives)

/-- What two operands give, where that hangs on their kinds. -/
def operandsOf (name : String) (op : Op) : String :=
  let (all, σ) := samples
  let pairs := all.flatMap fun v => all.filterMap fun w => match ask σ op [v, w] with
    | none | some '!' => none
    | some c => some (String.ofList [letter v, letter w, '=', c])
  " ".intercalate (name :: pairs.eraseDups)

def named (kind text : String) : String := s!"{kind} {(text.splitOn ".").getLast!}"

/-- All of them, by the order of their constructors. -/
def asked : List String :=
  let prims := (List.range ((Prim.ofNat 100000).ctorIdx + 1)).map Prim.ofNat
  prims.map (fun p => line (named "prim" (reprStr p)) (.prim p)) ++
  ((List.range ((Pred.ofNat 100000).ctorIdx + 1)).map Pred.ofNat).map (fun p => line (named "pred" (reprStr p)) (.pred p)) ++
  ((List.range ((Action.ofNat 100000).ctorIdx + 1)).map Action.ofNat).map (fun a => line (named "act" (reprStr a)) (.act a)) ++
  [line "compare numbers" (.compare .lt)] ++
  (prims.filter isArithmetic).map fun p => operandsOf (named "operands" (reprStr p)) (.prim p)

/-- spec 020 FR1: the table that `gen --check` reads is what the machine says. -/
def the_table_is_what_the_machine_says : Bool := asked == Web.Takes.table
#guard the_table_is_what_the_machine_says

end Web.TakesTest
