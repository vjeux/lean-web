import Ecma.Machine.Addresses.Prims

/-!
# Which steps name the two fields

What is in [[UnregisterToken]] is not followed, so a step may compare it and not have it. And what is in [[Intrinsics]] is read by names that only the run knows (§10.1.14), so a step may put only a
new Record there. `Instr.isPlain` says of an instruction that it keeps to both, and that it does not look for garbage. It is computed, for each line of a program.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation Reach

/-- Whether an operand is a name that stands in the step, and another one than `f`. -/
def isOther (f : Name) : Exp → Bool
  | .lit (.enum g) | .lit (.field g) => !Nat.beq g f
  | _ => false

/-- Whether a primitive gets the name of no field that it may not get. -/
def namesWell (p : Notation.Prim) (es : List Exp) : Bool := match p with
  | .component => match es with
    | [_, f] => isOther n%"UnregisterToken" f
    | _ => false
  | .newWrapper => match es with
    | [_, f, _] => isOther n%"Intrinsics" f
    | _ => false
  | p => !readsAny p

/-- A field of something in a local. -/
def isFieldOfLocal : Exp → Bool
  | .field (.var _) _ => true
  | _ => false

mutual
/-- Whether an expression gives nothing that is in [[UnregisterToken]], makes no Record with [[Intrinsics]], and looks for no garbage. -/
def _root_.Ecma.Machine.Exp.isPlain : Exp → Bool
  | .var _ | .lit _ | .closure _ _ => true
  | .list es | .childNodes es => allPlain es
  | .record _ fs es => !fs.contains n%"Intrinsics" && allPlain es
  | .field e f => !Nat.beq f n%"UnregisterToken" && e.isPlain
  | .index a b | .parse a b => a.isPlain && b.isPlain
  | .same _ a b => (isFieldOfLocal a || a.isPlain) && (isFieldOfLocal b || b.isPlain)
  | .prim p es => namesWell p es && allPlain es
  | .byValue p es => !takesName p && !readsAny p && allPlain es
  | .elements e | .asCompletion e | .earlyErrors e => e.isPlain
def allPlain : List Exp → Bool
  | [] => true
  | e :: es => e.isPlain && allPlain es
end

/-- Whether an expression may stand where its value is only compared. -/
def isSeen (e : Exp) : Bool := isFieldOfLocal e || e.isPlain

mutual
def _root_.Ecma.Machine.Test.isPlain : Test → Bool
  | .is a b => isSeen a && isSeen b
  | .compare _ a b | .contains a b | .compareByValue _ a b | .containsByValue a b => a.isPlain && b.isPlain
  | .isOneOf a bs | .isByValue a bs => a.isPlain && allPlain bs
  | .isA a _ | .isPresent a | .isInstanceOf a _ | .isAByValue a _ | .hasField a _ | .hasSlot a _ | .hasInternalMethod a _ => a.isPlain
  | .not c => c.isPlain
  | .and cs | .or cs => allPlainTests cs
  | .implies c d => c.isPlain && d.isPlain
  | .pred _ es => allPlain es
def allPlainTests : List Test → Bool
  | [] => true
  | c :: cs => c.isPlain && allPlainTests cs
end

/-- Whether an expression makes a Record without a field. -/
def isNew : Exp → Bool
  | .prim .newRecord [.lit (.enum _)] => true
  | _ => false

/-- Whether an action sets no field whose name only the run knows, or [[Intrinsics]], and takes no garbage. -/
def actsWell (a : Notation.Action) (es : List Exp) : Bool := match a with
  | .setFieldNamed | .removeField | .takeGarbage => false
  | .setComponent => match es with
    | [_, f, _] => isOther n%"Intrinsics" f
    | _ => false
  | _ => true

mutual
/-- Whether no Record in the value of a slot has [[Intrinsics]]. -/
def slotIsPlain : SlotValue → Bool
  | .record fs vs => !fs.contains n%"Intrinsics" && slotsArePlain vs
  | .list vs => slotsArePlain vs
  | _ => true
def slotsArePlain : List SlotValue → Bool
  | [] => true
  | v :: vs => slotIsPlain v && slotsArePlain vs
end

/-- Whether an intrinsic object is not called Intrinsics, and has no such slot. -/
def intrinsicIsPlain (i : Intrinsic) : Bool := !Nat.beq i.id n%"Intrinsics" && i.slots.all fun p => !Nat.beq p.1 n%"Intrinsics" && slotIsPlain p.2

/-- Whether a call is not one of what is in [[UnregisterToken]]. -/
def callsWell : Callee → Bool
  | .internalMethod m => !Nat.beq m n%"UnregisterToken"
  | _ => true

/-- Whether an instruction looks for garbage, or takes it. -/
def looksForGarbage : Instr → Bool
  | .eval _ (.prim .garbage es) | .act .takeGarbage es => allPlain es
  | _ => false

/-- Whether an instruction sees no more of the activations below it than the Parse Node that is evaluated. A search for garbage begins at all that they have, and `suspend` puts them into a context. -/
def isQuiet : Instr → Bool
  | .suspend _ _ _ _ => false
  | i => !looksForGarbage i

/-- Instruction 6 of the algorithm that collects: the chosen ones are in the local 3, what the host has is in the local 1, and the local 4 has a List for the registries that lose something. -/
def takes : Instr := .act .takeGarbage [.var 3, .var 1, .var 4]

/-- What the algorithm that collects does from there on: when it has taken what it takes, it asks for a job for each registry. None of this reads one of its first four locals, which have the
garbage. -/
def isCollectorLine : Nat → Instr → Bool
  | 6, .act .takeGarbage [.var 3, .var 1, .var 4] => true
  | 7, .eval 6 (.elements (.var 4)) | 8, .next 5 6 2 | 9, .call 7 (.alg _) [.var 5] | 10, .loop 2 | 11, .ret (.lit (.enum _)) => true
  | _, _ => false

/-- Whether an instruction can run while a collection asks for its jobs: it doesn't look for garbage, no context is suspended or goes on, and it calls only algorithms that `S` names. -/
def staysQuiet (S : AlgId → Bool) : Instr → Bool
  | .call _ (.alg b) _ => S b
  | .call _ _ _ | .suspend _ _ _ _ | .resume _ _ _ => false
  | i => !looksForGarbage i

/-- Whether an instruction keeps to what this file says. -/
def _root_.Ecma.Machine.Instr.isPlain : Instr → Bool
  | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => e.isPlain
  | .setField r f e => r.isPlain && e.isPlain && (!Nat.beq f n%"Intrinsics" || isNew e)
  | .setElem a b c | .suspend _ a b c => a.isPlain && b.isPlain && c.isPlain
  | .act a es => actsWell a es && allPlain es
  | .call _ f es => callsWell f && allPlain es
  | .resume _ a b => a.isPlain && b.isPlain
  | .branch c _ | .assert c | .nextSuch _ _ c _ => c.isPlain
  | .first _ _ xs c _ | .search _ _ _ xs c => xs.isPlain && c.isPlain
  | .jump _ | .loop _ | .next _ _ _ | .unsupported _ => true

/-- Whether an instruction is plain, or one of those two. -/
def _root_.Ecma.Machine.Instr.isFine (i : Instr) : Bool := i.isPlain || looksForGarbage i

end Ecma.Machine.Addresses
