import Ecma.Machine.Addresses.Oblivious

/-!
# Searches in a WeakMap or a WeakSet

"For each Record { [[Key]], [[Value]] } _p_ of _M_.[[WeakMapData]], do: if _p_.[[Key]] is not ~empty~ and SameValue(_p_.[[Key]], _key_) is *true*" (§24.3.3) asks each entry for its key. An entry that
is found has the key that the caller has, so it can be got to. When none is found, the local still has the last entry, and no step reads it (`left`).
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation Reach

variable {M : Model} {E : Env M} {L : Locals M} {σ τ : M.Store}

/-- The store is the same whatever comes of it. -/
def Stays {X : Type} (σ : M.Store) : Res M X → Prop
  | .ok _ τ | .fail _ τ => τ = σ

/-- The key of the element in `x`: of a member of a WeakSet that is the member itself. -/
def keyOf (isSet : Bool) (x : Nat) : Exp := match isSet with
  | true => .var x
  | false => .field (.var x) n%"Key"

/-- "its key is not ~empty~ and SameValue of its key and the local `k` is *true*" -/
def isWanted (isSet : Bool) (x k : Nat) : Test :=
  .and [.not (.is (keyOf isSet x) (.lit (.enum n%"empty"))), .is (.same .value (keyOf isSet x) (.var k)) (.lit (.bool true))]

/-- The field that has the List. -/
def dataOf (isSet : Bool) : Name := match isSet with
  | true => n%"WeakSetData"
  | false => n%"WeakMapData"

theorem readLocal_stays (v : Value M) : Stays σ (readLocal v σ) := by unfold readLocal; split <;> rfl

theorem readLocal_ok {v w : Value M} (h : readLocal v σ = .ok w τ) : w = v ∧ τ = σ := by
  unfold readLocal at h; split at h <;> cases h; exact ⟨rfl, rfl⟩

theorem getField_stays {f : Name} {r : Res M (Value M)} (h : Stays σ r) : Stays σ (getField E f r) := by
  cases r with
  | fail => exact h
  | ok v τ =>
    cases h
    cases v with
    | completion t v w => show Stays σ (completionField f t v w σ); unfold completionField; (repeat' split) <;> rfl
    | obj o => unfold getField; simp only; split <;> rfl
    | record o => show Stays σ (Prim.fieldOf σ o f); unfold Prim.fieldOf; split <;> rfl
    | sym o => show Stays σ (Prim.fieldOf σ o f); unfold Prim.fieldOf; split <;> rfl
    | _ => rfl

theorem keyOf_stays (isSet : Bool) (x : Nat) : Stays σ (eval E L (keyOf isSet x) σ) := by
  cases isSet with
  | true => unfold keyOf; rw [eval]; exact readLocal_stays _
  | false => unfold keyOf; rw [eval, eval]; exact getField_stays (readLocal_stays _)

theorem isSame_true {b : Bool} (h : isSame (.bool b : Value M) (.bool true) = true) : b = true := by cases b <;> first | rfl | cases h

/-- What the condition asks changes nothing, and it holds only for an element whose key is there and the same value. -/
theorem wanted_spec (isSet : Bool) (x k : Nat) : Stays σ (test E L (isWanted isSet x k) σ) ∧
    ∀ τ, test E L (isWanted isSet x k) σ = .ok true τ → ∃ v, eval E L (keyOf isSet x) σ = .ok v σ ∧ isSame v (.enum n%"empty") = false ∧ compared .value v (local? L k) = true := by
  have hk := keyOf_stays (E := E) (L := L) (σ := σ) isSet x
  have empty_ : eval E L (.lit (.enum n%"empty")) σ = .ok (.enum n%"empty") σ := by rw [eval]; rfl
  have true_ : eval E L (.lit (.bool true)) σ = .ok (.bool true) σ := by rw [eval]; rfl
  unfold isWanted
  rw [test, testAll, test, test, evalAll]
  cases hv : eval E L (keyOf isSet x) σ with
  | fail why υ => rw [hv] at hk; obtain rfl : υ = σ := hk; exact ⟨rfl, nofun⟩
  | ok v υ =>
    rw [hv] at hk; obtain rfl : υ = σ := hk
    simp only [andThen]
    rw [evalAll, empty_]
    simp only [andThen, evalAll, prependTo, aboutAll, areSame, Res.ofExcept, negate]
    cases he : isSame v (.enum n%"empty") with
    | true => exact ⟨rfl, nofun⟩
    | false =>
      simp only [Bool.not_false, ifTrue]
      rw [testAll, test, evalAll, eval, hv]
      simp only [andThen]
      have hl := readLocal_stays (σ := υ) (local? L k)
      rw [eval]
      cases hr : readLocal (local? L k) υ with
      | fail why υ' => rw [hr] at hl; obtain rfl : υ' = υ := hl; exact ⟨rfl, nofun⟩
      | ok w υ' =>
        obtain ⟨rfl, rfl⟩ := readLocal_ok hr
        simp only [prependTo, compareTwoValues]
        rw [evalAll, true_]
        simp only [andThen, evalAll, prependTo, aboutAll, areSame, Res.ofExcept]
        cases hs : isSame (.bool (compared .value v (local? L k)) : Value M) (.bool true) with
        | true => simp only [ifTrue, testAll]; exact ⟨rfl, fun _ _ => ⟨v, rfl, he, isSame_true hs⟩⟩
        | false => exact ⟨rfl, nofun⟩

/-- What the key of the element in `x` is known to be when one was found. -/
def HasKey (E : Env M) (σ : M.Store) (isSet : Bool) (x : Nat) (L : Locals M) (w : Value M) : Prop :=
  ∃ v, eval E L (keyOf isSet x) σ = .ok v σ ∧ isSame v (.enum n%"empty") = false ∧ compared .value v w = true

theorem local_set (L : Locals M) (d : Nat) (v : Value M) : local? (setLocal L d v) d = v ∨ local? (setLocal L d v) d = .absent := by
  by_cases hs : d < L.size
  · exact .inl (local?_same v hs)
  · refine .inr ?_
    unfold local?
    rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := size_setLocal L d v; simp only [Array.size] at this hs; omega)]; rfl

theorem seekFirst_stays {isSet : Bool} {x k : Nat} (hk : x ≠ k) : ∀ {vs : List (Value M)} {L L' : Locals M} {found : Bool} {τ : M.Store}, seekFirst E (isWanted isSet x k) x vs L σ = .ok (found, L') τ →
    τ = σ ∧ (∀ i, i ≠ x → local? L' i = local? L i) ∧ (found = false ∧ local? L' x = local? L x ∨ local? L' x = .absent ∨ local? L' x ∈ vs) ∧ (found = true → HasKey E σ isSet x L' (local? L k))
  | [], L, L', found, τ, h => by cases h; exact ⟨rfl, fun _ _ => rfl, .inl ⟨rfl, rfl⟩, nofun⟩
  | v :: vs, L, L', found, τ, h => by
    unfold seekFirst at h
    simp only at h
    have hw := wanted_spec (E := E) (L := setLocal L x v) (σ := σ) isSet x k
    have apart (i : Nat) (hi : i ≠ x) : local? (setLocal L x v) i = local? L i := local?_apart v fun e => hi e.symm
    have here : local? (setLocal L x v) x = .absent ∨ local? (setLocal L x v) x ∈ v :: vs := by
      rcases local_set L x v with e | e
      · exact .inr (by rw [e]; exact .head _)
      · exact .inl e
    split at h
    · next ht =>
      cases h
      have hs := hw.1; rw [ht] at hs; cases hs
      exact ⟨rfl, apart, .inr here, fun _ => by have := hw.2 _ ht; rw [apart k fun e => hk e.symm] at this; exact this⟩
    · next ht =>
      have hs := hw.1; rw [ht] at hs; cases hs
      obtain ⟨h₁, h₂, h₃, h₄⟩ := seekFirst_stays hk h
      refine ⟨h₁, fun i hi => (h₂ i hi).trans (apart i hi), .inr ?_, fun hf => by have := h₄ hf; rw [apart k fun e => hk e.symm] at this; exact this⟩
      rcases h₃ with ⟨_, h⟩ | h | h
      · rw [h]; exact here
      · exact .inl h
      · exact .inr (.tail _ h)
    · cases h

theorem seekFirst_keeps {isSet : Bool} {x k : Nat} {vs : List (Value M)} {L : Locals M} : Stays σ (seekFirst E (isWanted isSet x k) x vs L σ) := by
  induction vs generalizing L with
  | nil => rfl
  | cons v vs ih =>
    unfold seekFirst
    simp only
    have hw := (wanted_spec (E := E) (L := setLocal L x v) (σ := σ) isSet x k).1
    cases ht : test E (setLocal L x v) (isWanted isSet x k) σ with
    | fail why τ => rw [ht] at hw; exact hw
    | ok b τ =>
      rw [ht] at hw
      obtain rfl : τ = σ := hw
      cases b with
      | true => rfl
      | false => exact ih

/-- A search changes nothing, also when it fails. -/
theorem lookForFirst_keeps {isSet : Bool} {m x r k : Nat} : Stays σ (lookForFirst E L x r (.field (.var m) (dataOf isSet)) (isWanted isSet x k) σ) := by
  unfold lookForFirst
  rw [eval]
  have hs : Stays σ (eval E L (.field (.var m) (dataOf isSet)) σ) := by rw [eval, eval]; exact getField_stays (readLocal_stays _)
  have go {vs : List (Value M)} {left : Value M} : Stays σ (withLeft r left (seekFirst E (isWanted isSet x k) x vs L σ)) := by
    have := seekFirst_keeps (E := E) (σ := σ) (isSet := isSet) (x := x) (k := k) (vs := vs) (L := L)
    revert this
    cases seekFirst E (isWanted isSet x k) x vs L σ <;> exact id
  cases hv : eval E L (.field (.var m) (dataOf isSet)) σ with
  | fail why τ => rw [hv] at hs; exact hs
  | ok v τ =>
    rw [hv] at hs
    obtain rfl : τ = σ := hs
    cases v <;> first | rfl | exact go

theorem noField_list {f : Name} {o l : Ref} (h : internalMethodOf E σ o f = .list l) : M.field σ o f = .list l := by
  unfold internalMethodOf at h
  split at h
  · unfold Prim.methodOf at h
    (repeat' split at h) <;> cases h
  · exact h

/-- Where the List comes from that a search goes through. -/
theorem dataOf_spec {isSet : Bool} {m : Nat} {l : Ref} {τ : M.Store} (h : eval E L (.field (.var m) (dataOf isSet)) σ = .ok (.list l) τ) :
    τ = σ ∧ ∃ o ∈ (local? L m).refs, M.field σ o (dataOf isSet) = .list l := by
  rw [eval, eval] at h
  have hs := getField_stays (E := E) (f := dataOf isSet) (readLocal_stays (σ := σ) (local? L m))
  rw [h] at hs; cases hs
  refine ⟨rfl, ?_⟩
  cases hr : readLocal (local? L m) σ with
  | fail => rw [hr] at h; cases h
  | ok v τ =>
    rw [hr] at h
    obtain ⟨rfl, rfl⟩ := readLocal_ok hr
    have field {r : Ref} (h : Prim.fieldOf τ r (dataOf isSet) = .ok (.list l) τ) : M.field τ r (dataOf isSet) = .list l := by
      unfold Prim.fieldOf at h
      split at h
      · cases h
      · exact (Res.ok.inj h).1
    generalize local? L m = v at h ⊢
    cases v with
    | record r => exact ⟨r, .head _, field h⟩
    | sym r => exact ⟨r, .head _, field h⟩
    | obj r =>
      unfold getField at h
      simp only at h
      split at h
      · cases h
      · exact ⟨r, .head _, noField_list (Res.ok.inj h).1⟩
    | completion t v w =>
      change completionField (dataOf isSet) t v w τ = _ at h
      unfold completionField at h
      cases isSet <;> (simp only [dataOf] at h; (repeat' split at h) <;> first | (cases h; done) | (next hf => exact absurd hf (by decide)))
    | _ => cases h

/-- What a search leaves in the locals. Only two are others: one has what is left to go through, which is nothing, and one an element of the List, whose key is the one that was looked for when it was found. -/
theorem search_spec {isSet : Bool} {m x r k : Nat} (hk : x ≠ k) (hr : x ≠ r) {L' : Locals M} {found : Bool} (h : lookForFirst E L x r (.field (.var m) (dataOf isSet)) (isWanted isSet x k) σ = .ok (found, L') τ) :
    τ = σ ∧ (∀ i, i ≠ x → i ≠ r → local? L' i = local? L i) ∧ (local? L' r).refs = [] ∧
    (found = false ∧ local? L' x = local? L x ∨ (local? L' x).refs = [] ∨ ∃ o ∈ (local? L m).refs, ∃ l, M.field σ o (dataOf isSet) = .list l ∧ local? L' x ∈ M.elems σ l) ∧
    (found = true → HasKey E σ isSet x L' (local? L k)) := by
  unfold lookForFirst at h
  rw [eval] at h
  have hs := getField_stays (E := E) (f := dataOf isSet) (readLocal_stays (σ := σ) (local? L m))
  cases hv : eval E L (.field (.var m) (dataOf isSet)) σ with
  | fail => rw [hv] at h; cases h
  | ok v υ =>
    have hυ : υ = σ := by rw [eval, eval] at hv; rw [hv] at hs; exact hs
    subst hυ
    rw [hv] at h
    -- what is left has nothing in it
    have go {vs : List (Value M)} {left : Value M} (hl : left.refs = []) (h : withLeft r left (seekFirst E (isWanted isSet x k) x vs L υ) = .ok (found, L') τ) :
        τ = υ ∧ (∀ i, i ≠ x → i ≠ r → local? L' i = local? L i) ∧ (local? L' r).refs = [] ∧
        (found = false ∧ local? L' x = local? L x ∨ (local? L' x).refs = [] ∨ local? L' x ∈ vs) ∧ (found = true → HasKey E υ isSet x L' (local? L k)) := by
      unfold withLeft at h
      split at h
      · next L₁ _ hs =>
        cases h
        obtain ⟨h₁, h₂, h₃, h₄⟩ := seekFirst_stays hk hs
        have hx : local? (setLocal L₁ r left) x = local? L₁ x := local?_apart left fun e => hr e.symm
        refine ⟨h₁, fun i hi hi' => (local?_apart left fun e => hi' e.symm).trans (h₂ i hi), (local_set L₁ r left).elim (fun e => by rw [e]; exact hl) fun e => by rw [e]; rfl, ?_, fun hf => ?_⟩
        · rw [hx]; exact h₃.imp id fun h => h.imp (fun h => by rw [h]; rfl) id
        · obtain ⟨v, hv, hrest⟩ := h₄ hf
          refine ⟨v, ?_, hrest⟩
          rw [← hv]
          cases isSet <;> simp only [keyOf, eval, hx]
      · cases h
    cases v with
    | list l =>
      obtain ⟨_, o, ho, hl⟩ := dataOf_spec hv
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := go (left := .rest []) rfl h
      exact ⟨h₁, h₂, h₃, h₄.imp id fun h => h.imp id fun h => ⟨o, ho, l, hl, h⟩, h₅⟩
    | interval a n d =>
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := go (left := .interval _ 0 d) rfl h
      have none_ : ∀ {n : Nat} {a : Int}, ∀ w ∈ (Val.integers d a n : List (Value M)), w.refs = [] := by
        intro n
        induction n with
        | zero => exact nofun
        | succ n ih => intro a w hw; rw [Val.integers] at hw; rcases List.mem_cons.1 hw with rfl | hw
                       · rfl
                       · exact ih w hw
      exact ⟨h₁, h₂, h₃, h₄.imp id fun h => .inl (h.elim id (none_ _)), h₅⟩
    | _ => cases h

end Ecma.Machine.Addresses
