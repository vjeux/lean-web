import Ecma.Loops
import Ecma.Machine.Code
import Ecma.Machine.Garbage
import Ecma.Machine.Locals
import Ecma.Machine.Syntax

/-!
# What every primitive is made of

What an evaluation gives and what it reads, when two values are the same, and the values that most primitives give (spec
011 FR2). The primitives themselves are in the modules beside this one, by subject, and `Ecma.Machine.Prim.Run` has them all.
-/

namespace Ecma.Machine

open Notation

/-- Why an evaluation has no result. The instruction that evaluates turns it into a `Stop`. -/
inductive Fault where
  /-- The specification gives this no meaning. -/
  | stuck (why : Name)
  /-- Not implemented yet (spec 004 FR17). -/
  | unsupported (what : Name)
  /-- An implementation limit (spec 011 FR8). -/
  | limit (which : Name)
deriving DecidableEq, Repr

/-- What an evaluation gives: a result and the store after it, or a fault and the store it happened in. -/
inductive Res (M : Model) (α : Type) where
  | ok (a : α) (σ : M.Store)
  | fail (why : Fault) (σ : M.Store)

/-- What an evaluation reads besides the locals and the store. -/
structure Env (M : Model) where
  prog : Program
  /-- The activations of the algorithms that called the current one, the innermost first. -/
  callers : List (Frame M.toSorts)
  /-- The execution context stack, the running execution context first. -/
  context : List Ref
  agent : Ref

variable {M : Model}

/-- How many elements a List, or code units a String, can have when one step makes all of them. A longer one stops the run
(spec 011 FR8). A List of consecutive integers has none of them in the store, however many they are (`Val.interval`). -/
def intervalLimit : Nat := 4194304

/-- `isSame` for the values that have no other values in them. -/
def isSameFlat : Value M → Value M → Bool
  | .undefined, .undefined => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .str a, .str b => M.strIs a b
  | .sym a, .sym b => Nat.beq a b
  | .num a, .num b => M.numIs a b
  | .big a, .big b => M.bigIs a b
  | .obj a, .obj b => Nat.beq a b
  | .math a, .math b => Math.same a b
  | .enum a, .enum b => Nat.beq a b
  | .list a, .list b => Nat.beq a b
  | .record a, .record b => Nat.beq a b
  | .alg a, .alg b => Nat.beq a b
  | .node t n, .node t' n' => Nat.beq t t' && Nat.beq n.id n'.id
  | .text a, .text b => M.strIs a b
  | .real x, .real y => decide (x = y)
  | .charSet A, .charSet B => A.same B
  | .prop o (.str a), .prop o' (.str b) => Nat.beq o o' && M.strIs a b
  | .prop o (.sym a), .prop o' (.sym b) => Nat.beq o o' && Nat.beq a b
  | _, _ => false

mutual
/-- `isSame` for every value. -/
def isSameDeep : Value M → Value M → Bool
  | .completion t v w, .completion t' v' w' => Nat.beq t t' && isSameDeep v v' && isSameDeep w w'
  | .closure a vs, .closure b ws => Nat.beq a b && areSameDeep vs ws
  | v, w => isSameFlat v w
/-- `isSame` for the elements of two lists. -/
def areSameDeep : List (Value M) → List (Value M) → Bool
  | [], [] => true
  | v :: vs, w :: ws => isSameDeep v w && areSameDeep vs ws
  | _, _ => false
end

/-- "the word “is” is used to compare two values for equality" (§5.2.8): the same value, by identity for
values with identity and by content for the others.

Completion Records and Abstract Closures have identity in the text, and here they are values without an address. So two of
them with the same content are the same, also when they were made one after the other. ES2026 compares Completion Records
in one place, an assertion (§16.2.1.6.1.3), and closures nowhere; a standard that keeps closures in sets has to give each
an address. -/
def isSame (v w : Value M) : Bool :=
  match v with
  | .completion .. | .closure .. => isSameDeep v w
  | _ => isSameFlat v w

/-- The value of an alias in an activation. -/
def aliasOf (P : Program) (x : Name) : Frame M.toSorts → Value M
  | .alg id _ L _ => match P.def? id with
    | some (.proc p) => match p.names.findIdx? (Nat.beq x) with
      | some i => local? L i
      | none => .absent
    | _ => .absent
  | .resumed .. => .absent

namespace Prim

/-- The arguments are not what the sentence speaks of. -/
def badArgs {α : Type} (σ : M.Store) : Res M α := .fail (.stuck n%"argument types") σ

/-- A value and the same store. -/
def pure (v : Value M) (σ : M.Store) : Res M (Value M) := .ok v σ

/-- Why no String has `n` code units, if none has: the implementation has a limit (spec 011 FR8). -/
def tooLong (M : Model) (n : Nat) : Option Fault :=
  match Nat.ble n M.limits.stringLength with
  | true => none
  | false => some (.limit n%"String length")

/-- The String with some code units, unless they are too many. -/
def stringOf (us : List Nat) : Except Fault M.Str :=
  match tooLong M us.length with
  | none => .ok (M.strOfUnits us)
  | some why => .error why

/-- The same, as what a primitive gives. -/
def newString (us : List Nat) (σ : M.Store) : Res M (Value M) :=
  match stringOf us with
  | .ok s => .ok (.str s) σ
  | .error why => .fail why σ

/-- An integer, as a value. -/
def int (n : Int) : Value M := .math (.int n)

/-- A natural number, as a value. -/
def nat (n : Nat) : Value M := .math (.int (Int.ofNat n))

/-- Natural numbers, as values. -/
@[reducible] def nats (ns : List Nat) : List (Value M) := ns.map nat

/-- The values of `ns` behind those that are there, the last one first. `v` is the value of the number before them, `n`: where the same number comes again, it is the same value in memory. A text can have
millions of characters that are all alike. -/
def natsLoop (done : List (Value M)) (n : Nat) (v : Value M) (h : v = nat n) : List Nat → List (Value M)
  | [] => done.reverse
  | m :: ms => match decEq m n with
    | isTrue _ => natsLoop (v :: done) n v h ms
    | isFalse _ => let w := nat m; natsLoop (w :: done) m w rfl ms

theorem natsLoop_eq : ∀ (ns : List Nat) (done : List (Value M)) (n : Nat) (v : Value M) (h : v = nat n), natsLoop done n v h ns = done.reverse ++ ns.map nat
  | [], done, _, _, _ => by rw [natsLoop, List.map_nil, List.append_nil]
  | m :: ms, done, n, v, h => by
    unfold natsLoop
    split
    · next e _ => rw [natsLoop_eq ms, List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons, h, e]
    · rw [natsLoop_eq ms, List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]

/-- `nats`, where equal neighbors are one value in memory. -/
def natsByLoop : List Nat → List (Value M)
  | [] => []
  | n :: ns => let v := nat n; natsLoop [v] n v rfl ns

/-- spec 011 FR15: the loop is the definition. -/
@[csimp] theorem nats_eq : @nats = @natsByLoop := by
  funext M ns
  cases ns with
  | nil => rfl
  | cons n ns => rw [natsByLoop, natsLoop_eq]; rfl

/-- ~empty~ -/
def empty : Value M := .enum n%"empty"

/-- The value, where the operation is defined (§5.2.6). -/
def defined (x : Option Math) (σ : M.Store) : Res M (Value M) :=
  match x with
  | some x => .ok (.math x) σ
  | none => .fail (.stuck n%"undefined arithmetic") σ

/-- A new List with the given elements (§6.2.2). -/
def newList (vs : List (Value M)) (σ : M.Store) : Res M (Value M) :=
  match M.alloc σ n%"List" [] with
  | (r, σ) => .ok (.list r) (M.setElems σ r vs)

/-- The integers that a List holds. -/
def intsOf : List (Value M) → Option (List Int)
  | [] => some []
  | .math (.int n) :: vs => match intsOf vs with
    | some ns => some (n :: ns)
    | none => none
  | _ => none

/-- `intsOf` in a loop (`Ecma.eachOnto`). -/
def intsOfLoop (vs : List (Value M)) : Option (List Int) := eachOnto (fun | .math (.int n) => some n | _ => none) [] vs

@[csimp] theorem intsOf_eq : @intsOf = @intsOfLoop := by
  funext M vs
  refine eq_eachOnto _ (intsOf (M := M)) rfl (fun v vs => ?_) vs
  cases v with
  | math a => cases a with
    | int n => cases h : intsOf vs <;> simp only [intsOf, h]
    | _ => rfl
  | _ => rfl

/-- A Number for a value that is one (§6.1.6.1). -/
def ofView : NumberView → M.Number
  | .nan => M.numNaN
  | .posInf => M.numOf .posInf
  | .negInf => M.numOf .negInf
  | .negZero => M.numNegZero
  | .real q => M.numOf (.ofRat q)

end Prim

end Ecma.Machine
