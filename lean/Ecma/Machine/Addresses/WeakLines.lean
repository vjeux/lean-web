import Ecma.Machine.Addresses.WeakSearch
import Ecma.Machine.Reads

/-!
# The instructions that have to do with what is held weakly

`Shape` has a case for each kind of instruction that an execution before a collection can come to, and `isShape` computes whether an instruction is one of them. Nearly all are ordinary ones
(`isOrdinary`). `Weakly` is what a program has to keep to.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation

/-- The fields that are not followed here. -/
def weakly (f : Name) : Bool := isAside f

/-- Whether an activation has something left from a search, or is at the last instructions of a collection, when it is at one of these instructions. -/
def allClear (a : AlgId) (pcs : List Nat) : Bool := pcs.all fun pc => !isLooking a pc && (left a pc).isNone

/-- An ordinary instruction: it names none of these fields, and all locals count where it is and where it goes on. -/
def isOrdinary (a : AlgId) (pc : Nat) (i : Instr) : Bool := i.isPlain weakly && allClear a (pc :: nexts i pc)

/-- The instructions that are looked at one by one. -/
inductive Shape (a : AlgId) (pc : Nat) : Instr → Prop where
  | ordinary {i} (h : isOrdinary a pc i = true) : Shape a pc i
  /-- The algorithm that collects, from instruction 1 on. -/
  | collects {i} (ha : a = collector) (hp : 1 ≤ pc) (h : isCollectorLine pc i = true) : Shape a pc i
  /-- WeakRefDeref reads the target. -/
  | target (ha : a = n%"WeakRefDeref") (hp : pc = 1) : Shape a pc (.eval 1 (.field (.var 0) n%"WeakRefTarget"))
  /-- A search for the key that is in the local `k`, in the List of what is in the local `m`. Where it finds something nothing is left, and where not the local `x` has the last element. -/
  | search {isSet : Bool} {x r m k skip : Nat} (hx : x ≠ k) (hr : x ≠ r) (hm : x ≠ m) (hl : isLooking a pc = false ∧ isLooking a (pc + 1) = false ∧ isLooking a (pc + 1 + skip) = false)
      (h₀ : left a pc = none ∨ left a pc = some (x, isSet)) (h₁ : left a (pc + 1) = none) (h₂ : left a (pc + 1 + skip) = some (x, isSet)) :
      Shape a pc (.first x r (.field (.var m) (dataOf isSet)) (isWanted isSet x k) skip)
  /-- What is in the local `v` comes into the List of what is in the local `m`. -/
  | append {isSet : Bool} {v m : Nat} (hl : isLooking a pc = false ∧ isLooking a (pc + 1) = false) (h₁ : left a pc = left a (pc + 1)) (hv : ∀ b, left a pc ≠ some (v, b)) (hm : ∀ b, left a pc ≠ some (m, b)) :
      Shape a pc (.act .append [.var v, .field (.var m) (dataOf isSet)])
  /-- A member goes out of the List. -/
  | replace {isSet : Bool} {v m : Nat} {e : Name} (hl : isLooking a pc = false ∧ isLooking a (pc + 1) = false) (h₀ : left a pc = none) (h₁ : left a (pc + 1) = none) :
      Shape a pc (.act .replace [.var v, .field (.var m) (dataOf isSet), .lit (.enum e)])
  /-- Something else happens while a search has left something, which no step reads. -/
  | leaves {i} {x : Nat} {isSet : Bool} (hl : isLooking a pc = false ∧ ∀ pc' ∈ nexts i pc, isLooking a pc' = false) (h₀ : left a pc = some (x, isSet)) (hp : i.isPlain weakly = true)
      (hk : (∃ e, i = .ret e ∧ e.reads x = false ∧ left a (pc + 1) = some (x, isSet)) ∨
        (∃ d e, (i = .eval d e ∨ i = .returnIfAbrupt d e) ∧ e.reads x = false ∧ (left a (pc + 1) = some (x, isSet) ∨ left a (pc + 1) = none ∧ d = x)) ∨
        (∃ d f es, i = .call d f es ∧ Exp.anyReads x es = false ∧ left a (pc + 1) = some (x, isSet))) : Shape a pc i

/-! ## Whether it is one -/

def isKeyOf (isSet : Bool) (x : Nat) : Exp → Bool
  | .var y => isSet && Nat.beq y x
  | .field (.var y) f => !isSet && Nat.beq y x && Nat.beq f n%"Key"
  | _ => false

/-- The local in which the key is that is looked for. -/
def wantedKey? (isSet : Bool) (x : Nat) : Test → Option Nat
  | .and [.not (.is a (.lit (.enum e))), .is (.same .value b (.var k)) (.lit (.bool true))] => match isKeyOf isSet x a && isKeyOf isSet x b && Nat.beq e n%"empty" with
    | true => some k
    | false => none
  | _ => none

/-- The local whose List is meant, and whether that is a WeakSet's. -/
def dataOf? : Exp → Option (Nat × Bool)
  | .field (.var m) f => match Nat.beq f n%"WeakSetData", Nat.beq f n%"WeakMapData" with
    | true, _ => some (m, true)
    | _, true => some (m, false)
    | _, _ => none
  | _ => none

def isLeft (a : AlgId) (pc x : Nat) (isSet : Bool) : Bool := match left a pc with
  | some (y, b) => Nat.beq y x && (b == isSet)
  | none => false

/-- Whether it is one of those that read or change what is held weakly. -/
def isWeakly (a : AlgId) (pc : Nat) : Instr → Bool
  | .eval 1 (.field (.var 0) f) => Nat.beq f n%"WeakRefTarget" && Nat.beq a n%"WeakRefDeref" && Nat.beq pc 1
  | .first x r xs c skip => match dataOf? xs with
    | some (m, isSet) => match wantedKey? isSet x c with
      | some k => !Nat.beq x k && !Nat.beq x r && !Nat.beq x m && !isLooking a pc && !isLooking a (pc + 1) && !isLooking a (pc + 1 + skip) && ((left a pc).isNone || isLeft a pc x isSet) && (left a (pc + 1)).isNone &&
        isLeft a (pc + 1 + skip) x isSet
      | none => false
    | none => false
  | .act .append [.var v, xs] => match dataOf? xs with
    | some (m, _) => !isLooking a pc && !isLooking a (pc + 1) && match left a pc with
      | none => (left a (pc + 1)).isNone
      | some (x, isSet) => isLeft a (pc + 1) x isSet && !Nat.beq x v && !Nat.beq x m
    | none => false
  | .act .replace [.var _, xs, .lit (.enum _)] => (dataOf? xs).isSome && allClear a [pc, pc + 1]
  | _ => false

/-- Whether it happens while a search has left something, which it does not read. -/
def isLeaving (a : AlgId) (pc : Nat) (i : Instr) : Bool := match left a pc with
  | none => false
  | some (x, isSet) => i.isPlain weakly && !isLooking a pc && (nexts i pc).all (fun pc' => !isLooking a pc') && match i with
    | .ret e => !e.reads x && isLeft a (pc + 1) x isSet
    | .eval d e | .returnIfAbrupt d e => !e.reads x && (isLeft a (pc + 1) x isSet || (left a (pc + 1)).isNone && Nat.beq d x)
    | .call _ _ es => !Exp.anyReads x es && isLeft a (pc + 1) x isSet
    | _ => false

def isShape (a : AlgId) (pc : Nat) (i : Instr) : Bool := isOrdinary a pc i || (Nat.beq a collector && Nat.ble 1 pc && isCollectorLine pc i || (isWeakly a pc i || isLeaving a pc i))

theorem allClear_spec {a : AlgId} {pcs : List Nat} (h : allClear a pcs = true) {pc : Nat} (hp : pc ∈ pcs) : isLooking a pc = false ∧ left a pc = none := by
  have := List.all_eq_true.1 h pc hp
  simpa only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] using this

theorem isLeft_spec {a : AlgId} {pc x : Nat} {isSet : Bool} (h : isLeft a pc x isSet = true) : left a pc = some (x, isSet) := by
  unfold isLeft at h
  split at h
  · next y b hl => rw [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h; rw [hl, h.1, h.2]
  · cases h

theorem isKeyOf_spec {isSet : Bool} {x : Nat} {e : Exp} (h : isKeyOf isSet x e = true) : e = keyOf isSet x := by
  unfold isKeyOf at h
  split at h
  · rw [Bool.and_eq_true, Nat.beq_eq] at h; rw [h.1, h.2]; rfl
  · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h; rw [h.1.1, h.1.2, h.2]; rfl
  · cases h

theorem wantedKey_spec {isSet : Bool} {x k : Nat} {c : Test} (h : wantedKey? isSet x c = some k) : c = isWanted isSet x k := by
  unfold wantedKey? at h
  split at h
  · split at h
    · next ht =>
      cases h
      simp only [Bool.and_eq_true, Nat.beq_eq] at ht
      rw [isKeyOf_spec ht.1.1, isKeyOf_spec ht.1.2, ht.2]; rfl
    · cases h
  · cases h

theorem dataOf_eq {xs : Exp} {m : Nat} {isSet : Bool} (h : dataOf? xs = some (m, isSet)) : xs = .field (.var m) (dataOf isSet) := by
  unfold dataOf? at h
  split at h
  · split at h
    · next hf => cases h; rw [Nat.eq_of_beq_eq_true hf]; rfl
    · next hf _ => cases h; rw [Nat.eq_of_beq_eq_true hf]; rfl
    · cases h
  · cases h

theorem ne_of_false {x y : Nat} (h : Nat.beq x y = false) : x ≠ y := fun e => by rw [e, Nat.beq_refl] at h; cases h

/-- spec 013 FR5: what is computed is so. -/
theorem shape_of {a : AlgId} {pc : Nat} {i : Instr} (h : isShape a pc i = true) : Shape a pc i := by
  unfold isShape at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · exact .ordinary h
  · simp only [Bool.and_eq_true] at h
    exact .collects (Nat.eq_of_beq_eq_true h.1.1) (Nat.le_of_ble_eq_true h.1.2) h.2
  · unfold isWeakly at h
    split at h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1.1]; exact .target h.1.2 h.2
    · split at h
      · next hd =>
        split at h
        · next hk =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none] at h
          rw [dataOf_eq hd, wantedKey_spec hk]
          exact .search (ne_of_false h.1.1.1.1.1.1.1.1) (ne_of_false h.1.1.1.1.1.1.1.2) (ne_of_false h.1.1.1.1.1.1.2) ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩ (h.1.1.2.imp id isLeft_spec) h.1.2 (isLeft_spec h.2)
        · cases h
      · cases h
    · split at h
      · next hd =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        rw [dataOf_eq hd]
        obtain ⟨hl, h⟩ := h
        split at h
        · next h₀ => rw [Option.isNone_iff_eq_none] at h; exact .append hl (by rw [h₀, h]) (by rw [h₀]; exact nofun) (by rw [h₀]; exact nofun)
        · next x b h₀ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          exact .append hl (by rw [h₀, isLeft_spec h.1.1]) (by rw [h₀]; rintro b' ⟨⟩; exact ne_of_false h.1.2 rfl) (by rw [h₀]; rintro b' ⟨⟩; exact ne_of_false h.2 rfl)
      · cases h
    · rw [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨m, isSet⟩, hd⟩, hc⟩ := h
      have h₀ := allClear_spec hc (.head _)
      have h₁ := allClear_spec hc (.tail _ (.head _))
      rw [dataOf_eq hd]; exact .replace ⟨h₀.1, h₁.1⟩ h₀.2 h₁.2
    · cases h
  · unfold isLeaving at h
    split at h
    · cases h
    · next x isSet h₀ =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
      obtain ⟨⟨⟨hp, hl⟩, hn⟩, h⟩ := h
      refine .leaves ⟨hl, hn⟩ h₀ hp ?_
      split at h
      · rw [Bool.and_eq_true, Bool.not_eq_true'] at h; exact .inl ⟨_, rfl, h.1, isLeft_spec h.2⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none, Nat.beq_eq] at h
        exact .inr (.inl ⟨_, _, .inl rfl, h.1, h.2.imp isLeft_spec id⟩)
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none, Nat.beq_eq] at h
        exact .inr (.inl ⟨_, _, .inr rfl, h.1, h.2.imp isLeft_spec id⟩)
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact .inr (.inr ⟨_, _, _, rfl, h.1, isLeft_spec h.2⟩)
      · cases h

/-- What a program has to keep to, so that an execution gets to nothing that is only held weakly. All of it can be computed. -/
structure Weakly (P : Program) : Prop where
  shape : ∀ {a pc l}, fetch P a pc = some l → Shape a pc l.instr
  /-- No other algorithm is run under the name of one of these. -/
  ids : ∀ {a q}, P.def? a = some (.proc q) → q.id = a
  /-- None of these is a syntax-directed operation. -/
  nodes : ∀ {a q}, P.def? a = some (.proc q) → q.node ≠ none → ∀ pc, isLooking a pc = false ∧ left a pc = none
  intrinsics : P.intrinsics.all intrinsicIsPlain = true
  /-- The host answers what to take, and which objects it refers to. -/
  hosts : P.def? n%"#garbageToTake" = some .host ∧ P.def? n%"#hostReferences" = some .host

end Ecma.Machine.Addresses
