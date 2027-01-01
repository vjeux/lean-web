import Ecma.Terms
import EcmaEngine.SortTest

/-!
# What the steps of a sort give is in order

§23.1.3.30.1 leaves the comparisons to the implementation, and says what has to come of them when the comparator is consistent: the values that were there, in its order, and equal ones as they stood
(`Ecma.Terms.IsSortOf`). The steps of `SortItems` are V8's. Here the kernel runs them, on every List of up to five values with every consistent comparator for these: such a comparator says of two values
which one comes first, or that they are equal, and no more than that counts, for the steps ask of what it returns only whether it is below or above 0. For five values these are 541
(`every_comparator_is_an_order`). What is here says so; the runs are in `EcmaEngine.SortedTest` and beside it.

This is no proof for all Lists. Spec 012 FR8 has that as a theorem that is not proved yet.
-/

namespace EcmaEngine.SortedTest

open Ecma Ecma.Notation Ecma.Machine Ecma.Terms EcmaEngine.Test

/-! ## The comparators -/

/-- Where the value `x` belongs. The values are the integers from 0 on, and each has its place in `ranks`. -/
def rank (ranks : List Nat) (x : Nat) : Nat := ranks[x]?.getD 0

/-- All Lists of `n` numbers below `k`. -/
def lists (k : Nat) : (n : Nat) → List (List Nat)
  | 0 => [[]]
  | n + 1 => (lists k n).flatMap fun rs => (List.range k).map (· :: rs)

/-- The ranks of `n` values: each is the number of those that come before it. -/
def orders (n : Nat) : List (List Nat) := (lists n n).filter fun rs => rs.all fun r => Nat.beq (rs.countP (Nat.blt · r)) r

/-- There is one for no value, and 1, 3, 13, 75 and 541 for one to five. -/
theorem how_many : [0, 1, 2, 3, 4, 5].map (fun n => (orders n).length) = [1, 1, 3, 13, 75, 541] := by decide +kernel

theorem length_of_lists {k : Nat} : ∀ {n : Nat} {rs : List Nat}, rs ∈ lists k n → rs.length = n
  | 0, rs, h => by simp only [lists, List.mem_singleton] at h; subst h; rfl
  | n + 1, rs, h => by
    simp only [lists, List.mem_flatMap, List.mem_map] at h
    obtain ⟨rs, h, r, _, rfl⟩ := h
    simp [length_of_lists h]

theorem length_of_orders {n : Nat} {rs : List Nat} (h : rs ∈ orders n) : rs.length = n := length_of_lists (List.mem_filter.mp h).1

theorem mem_lists {k : Nat} : ∀ {n : Nat} {rs : List Nat}, rs.length = n → (∀ r ∈ rs, r < k) → rs ∈ lists k n
  | 0, rs, h, _ => by simp [lists, List.eq_nil_of_length_eq_zero h]
  | n + 1, [], h, _ => by simp at h
  | n + 1, r :: rs, h, hk => by
    simp only [lists, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨rs, mem_lists (by simpa using h) fun x hx => hk x (List.mem_cons_of_mem _ hx), r, hk r (List.mem_cons_self ..), rfl⟩

/-- What holds of more elements has a larger count. -/
theorem countP_lt {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) {a : α} (ha : q a = true) (hp : p a = false) :
    ∀ {xs : List α}, a ∈ xs → xs.countP p < xs.countP q
  | x :: xs, hx => by
    have le : xs.countP p ≤ xs.countP q := List.countP_mono_left fun x _ => h x
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [List.countP_cons, ha, hp]; simp; omega
    · have := countP_lt h ha hp hx
      simp only [List.countP_cons]
      cases hx' : p x with
      | true => simp [h x hx']; omega
      | false => simp; split <;> omega

variable {M : Model}

open Classical in
/-- How many of the values below `n` a comparator has before `x`. -/
noncomputable def before (n : Nat) (compare : Nat → Nat → NumberView) (x : Nat) : Nat := (List.range n).countP fun y => Nat.blt y n && decide ((compare y x).Lt (.real 0))

section
variable {n : Nat} {obj : Ref} {Calls : Nat → Nat → M.Store → Option (Value M × M.Store) → Prop} {compare : Nat → Nat → NumberView}
  (h : ConsistentComparator (M := M) (· < n) obj Calls compare)
include h

theorem gt_of_lt {a b : Nat} (ha : a < n) (hb : b < n) (hab : (compare a b).Lt (.real 0)) : NumberView.Lt (.real 0) (compare b a) := by
  rcases exactlyOne _ (h.isNumber b a hb ha) with ⟨hba, _⟩ | ⟨_, hba, _⟩ | ⟨_, _, hba⟩
  · have := h.less_trans a b a ha hb ha hab hba
    rcases exactlyOne _ (h.isNumber a a ha ha) with ⟨_, h0, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · rw [h.reflexive a ha] at h0; cases h0
    · exact absurd this hn
    · exact absurd this hn
  · have := h.symmetric b a hb ha hba
    rcases exactlyOne _ (h.isNumber a b ha hb) with ⟨_, h0, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · rw [this] at h0; cases h0
    · exact absurd hab hn
    · exact absurd hab hn
  · exact hba

theorem lt_of_gt {a b : Nat} (ha : a < n) (hb : b < n) (hab : NumberView.Lt (.real 0) (compare a b)) : (compare b a).Lt (.real 0) := by
  rcases exactlyOne _ (h.isNumber b a hb ha) with ⟨hba, _⟩ | ⟨_, hba, _⟩ | ⟨_, _, hba⟩
  · exact hba
  · have := h.symmetric b a hb ha hba
    rcases exactlyOne _ (h.isNumber a b ha hb) with ⟨_, h0, _⟩ | ⟨_, _, hn⟩ | ⟨_, h0, _⟩
    · rw [this] at h0; cases h0
    · exact absurd hab hn
    · rw [this] at h0; cases h0
  · have := h.greater_trans a b a ha hb ha hab hba
    rcases exactlyOne _ (h.isNumber a a ha ha) with ⟨_, h0, _⟩ | ⟨_, _, hn⟩ | ⟨_, h0, _⟩
    · rw [h.reflexive a ha] at h0; cases h0
    · exact absurd this hn
    · rw [h.reflexive a ha] at h0; cases h0

theorem not_lt_self {a : Nat} (ha : a < n) : ¬(compare a a).Lt (.real 0) := by
  rcases exactlyOne _ (h.isNumber a a ha ha) with ⟨_, h0, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
  · rw [h.reflexive a ha] at h0; cases h0
  · exact hn
  · exact hn

/-- What comes before one of two equal values comes before the other one. -/
theorem lt_of_equal {a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hab : (compare a b).Lt (.real 0)) (hbc : (compare b c).isZero = true) : (compare a c).Lt (.real 0) := by
  have hcb := h.symmetric b c hb hc hbc
  rcases exactlyOne _ (h.isNumber a c ha hc) with ⟨hac, _⟩ | ⟨_, hac, _⟩ | ⟨_, _, hac⟩
  · exact hac
  · have := h.equal_trans a c b ha hc hb hac hcb
    rcases exactlyOne _ (h.isNumber a b ha hb) with ⟨_, h0, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · rw [this] at h0; cases h0
    · exact absurd hab hn
    · exact absurd hab hn
  · have := h.less_trans c a b hc ha hb (lt_of_gt h ha hc hac) hab
    rcases exactlyOne _ (h.isNumber c b hc hb) with ⟨_, h0, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · rw [hcb] at h0; cases h0
    · exact absurd this hn
    · exact absurd this hn

theorem before_lt {a b : Nat} (ha : a < n) (hb : b < n) (hab : (compare a b).Lt (.real 0)) : before n compare a < before n compare b := by
  apply countP_lt (a := a) _ _ _ (List.mem_range.mpr ha)
  · intro y hy
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hy ⊢
    exact ⟨hy.1, h.less_trans y a b hy.1 ha hb hy.2 hab⟩
  · simp [ha, hab]
  · simp [not_lt_self h ha]

theorem before_eq {a b : Nat} (ha : a < n) (hb : b < n) (hab : (compare a b).isZero = true) : before n compare a = before n compare b := by
  apply List.countP_congr
  intro y hy
  have hy := List.mem_range.mp hy
  simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq]
  exact ⟨fun h' => ⟨hy, lt_of_equal h hy ha hb h'.2 hab⟩, fun h' => ⟨hy, lt_of_equal h hy hb ha h'.2 (h.symmetric a b ha hb hab)⟩⟩

theorem before_iff {a b : Nat} (ha : a < n) (hb : b < n) :
    ((compare a b).Lt (.real 0) ↔ before n compare a < before n compare b) ∧ ((compare a b).isZero = true ↔ before n compare a = before n compare b) := by
  rcases exactlyOne _ (h.isNumber a b ha hb) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩
  · have := before_lt h ha hb h1
    exact ⟨⟨fun _ => this, fun _ => h1⟩, ⟨fun h' => (Bool.noConfusion (h2.symm.trans h')), fun h' => absurd h' (Nat.ne_of_lt this)⟩⟩
  · have := before_eq h ha hb h2
    exact ⟨⟨fun h' => absurd h' h1, fun h' => by omega⟩, ⟨fun _ => this, fun _ => h2⟩⟩
  · have := before_lt h hb ha (lt_of_gt h ha hb h3)
    exact ⟨⟨fun h' => absurd h' h1, fun h' => absurd h' (Nat.lt_asymm this)⟩, ⟨fun h' => (Bool.noConfusion (h2.symm.trans h')), fun h' => absurd h'.symm (Nat.ne_of_lt this)⟩⟩

/-- spec 012 FR8 (§23.1.3.30.1): every consistent comparator for the integers below `n` has them in one of the orders of `orders n`: "_a_ <C _b_" is that _a_ has the smaller rank, and "_a_ =C _b_" that
the two have the same one. -/
theorem every_comparator_is_an_order :
    ∃ ranks ∈ orders n, ∀ a b, a < n → b < n → ((compare a b).Lt (.real 0) ↔ rank ranks a < rank ranks b) ∧ ((compare a b).isZero = true ↔ rank ranks a = rank ranks b) := by
  have at_ {a : Nat} (ha : a < n) : rank ((List.range n).map (before n compare)) a = before n compare a := by simp [rank, ha]
  refine ⟨(List.range n).map (before n compare), ?_, fun a b ha hb => by rw [at_ ha, at_ hb]; exact before_iff h ha hb⟩
  refine List.mem_filter.mpr ⟨mem_lists (by simp) ?_, ?_⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hx := List.mem_range.mp hx
    have : before n compare x < (List.range n).countP fun _ => true := countP_lt (a := x) (fun _ _ => rfl) rfl (by simp [not_lt_self h hx]) (List.mem_range.mpr hx)
    simpa using this
  · refine List.all_eq_true.mpr fun r hr => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hx := List.mem_range.mp hx
    rw [Nat.beq_eq, List.countP_map]
    refine List.countP_congr fun y hy => ?_
    have hy := List.mem_range.mp hy
    simp only [Function.comp, Nat.blt_eq, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h' => ⟨hy, (before_iff h hy hx).1.mpr h'⟩, fun h' => (before_iff h hy hx).1.mp h'.2⟩
end

/-! ## What the text asks -/

/-- Whether each of these integers stands right in front of the next one: the smaller rank comes first, and of one rank the smaller integer. -/
def stand (ranks : List Nat) : List Nat → Bool
  | x :: y :: xs => (Nat.blt (rank ranks x) (rank ranks y) || Nat.beq (rank ranks x) (rank ranks y) && Nat.blt x y) && stand ranks (y :: xs)
  | _ => true

/-- Whether `new` has each integer below the number of `ranks` once, in the order of their ranks, and those of one rank by their size. -/
def isInOrder (ranks new : List Nat) : Bool := Nat.beq new.length ranks.length && (List.range ranks.length).all (new.contains ·) && stand ranks new

/-- Then every two of them stand right. -/
theorem stand_spec {ranks : List Nat} : ∀ {new : List Nat}, stand ranks new = true → ∀ (i j x y : Nat), i < j → new[i]? = some x → new[j]? = some y →
    rank ranks x < rank ranks y ∨ rank ranks x = rank ranks y ∧ x < y
  | [], _, _, _, _, _, _, hx, _ => by simp at hx
  | [z], _, i, j, x, y, hij, hx, hy => by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simp at this; omega
  | z :: w :: zs, h, i, j, x, y, hij, hx, hy => by
    simp only [stand, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    cases j with
    | zero => omega
    | succ j => cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hx hy
        subst hx
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy; exact h.1
        | succ j =>
          have := stand_spec h.2 0 (j + 1) w y (by omega) (by simp) hy
          omega
      | succ i =>
        simp only [List.getElem?_cons_succ] at hx hy
        exact stand_spec h.2 i j x y (by omega) hx hy

/-- spec 012 FR8 (§23.1.3.30.1): then it is a sort of the integers from 0 on by a comparator that says what the ranks say, as the three conditions of the text have it. -/
theorem isSortOf {ranks new : List Nat} (h : isInOrder ranks new = true) {compare : Nat → Nat → NumberView} (says : ∀ x y, x < ranks.length → y < ranks.length →
    ((compare x y).Lt (.real 0) → rank ranks x < rank ranks y) ∧ ((compare x y).isZero = true → rank ranks x = rank ranks y)) :
    IsSortOf new (List.range ranks.length) compare fun j => new.idxOf j := by
  simp only [isInOrder, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨length, all⟩, order⟩ := h
  have at_ {j : Nat} (hj : j < ranks.length) : new[new.idxOf j]? = some j := by
    have := List.idxOf_lt_length_iff.mpr (all j hj)
    rw [List.getElem?_eq_getElem this, List.getElem_idxOf this]
  have lt {j k : Nat} (hj : j < ranks.length) (hk : k < ranks.length) (h : rank ranks j < rank ranks k ∨ rank ranks j = rank ranks k ∧ j < k) : new.idxOf j < new.idxOf k := by
    rcases Nat.lt_trichotomy (new.idxOf j) (new.idxOf k) with h1 | h1 | h1
    · exact h1
    · have := at_ hj
      rw [h1, at_ hk] at this
      cases this
      omega
    · have := stand_spec order _ _ _ _ h1 (at_ hk) (at_ hj)
      omega
  have there {j a : Nat} (h : (List.range ranks.length)[j]? = some a) : j < ranks.length ∧ a = j := by
    obtain ⟨hj, h⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨by simpa using hj, by simpa using h.symm⟩
  refine ⟨by simp [length], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := List.idxOf_lt_length_iff.mpr (all j (by simpa using hj))
    simpa [length] using this
  · intro j k hj hk h
    have := at_ (j := j) (by simpa using hj)
    rw [h, at_ (by simpa using hk)] at this
    exact (Option.some.inj this).symm
  · intro j hj
    have hj : j < ranks.length := by simpa using hj
    rw [at_ hj]; simp [hj]
  · intro j k a b ha hb h
    obtain ⟨hj, rfl⟩ := there ha
    obtain ⟨hk, rfl⟩ := there hb
    exact lt hj hk (.inl ((says _ _ hj hk).1 h))
  · intro j k a b hjk ha hb h
    obtain ⟨hj, rfl⟩ := there ha
    obtain ⟨hk, rfl⟩ := there hb
    exact lt hj hk (.inr ⟨(says _ _ hj hk).2 h, hjk⟩)

/-! ## The runs -/

/-- Sorts these values, integers below 256, with the operation `by_`. The comparator asks the host about each pair, _x_ and _y_ as 256 _x_ + _y_: a choice of 0 is that _x_ comes first, 1 that they are
equal, and 2 that _y_ comes first. -/
def sorting (id by_ : Name) : Alg :=
  { alg id [] [
      .let_ 1 n%"SortCompare" (.closure false [{ name := n%"x" }, { name := n%"y" }] [] [
        .let_ 1 n%"pair" (.prim .add [.prim .mul [num 256, var n%"x"], var n%"y"]),
        .return_ 2 (.prim .toNumber [.prim .sub [.prim .sub [.call n%"HostAsk" [var n%"pair"], var n%"pair"], num 1]])]),
      .perform 2 (.returnIfAbrupt (.call by_ [var n%"items", var n%"SortCompare"])),
      .return_ 3 (var n%"items")] with completion := true, params := [{ name := n%"items", mode := .rest }] }

/-- The steps of a sort, called as the methods of arrays and of TypedArrays call them. -/
def program : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«SortItems», Ecma.Gen.Es2026.«SortHalves», Ecma.Gen.Es2026.«InsertEach»,
      Ecma.Gen.Es2026.«SortRuns», Ecma.Gen.Es2026.«FirstRun», Ecma.Gen.Es2026.«MergeRuns», Ecma.Gen.Es2026.«MergeTwo»,
      Ecma.Gen.Es2026.«Leap», Ecma.Gen.Es2026.«ComesBefore», Ecma.Gen.Es2026.«MergeUp», Ecma.Gen.Es2026.«MergeDown»,
      { id := n%"HostAsk", clause := n%"test", params := [{ name := n%"pair" }], body := .hostDefined },
      SortTest.passOn n%"SortIndexedProperties" n%"SortItems", SortTest.passOn n%"%Array.prototype.sort%" n%"SortIndexedProperties",
      SortTest.passOn n%"%TypedArray.prototype.sort%" n%"SortIndexedProperties", sorting n%"Array" n%"%Array.prototype.sort%",
      SortTest.passOn n%"%Array.prototype.toSorted%" n%"SortIndexedProperties", sorting n%"Copy" n%"%Array.prototype.toSorted%",
      sorting n%"Typed" n%"%TypedArray.prototype.sort%"]).map fun (a : Alg) => (a.id, a)) }
    PrimTest.parser

/-- How far a run is. -/
abbrev At := RunResult (model .v8) (host .v8)

/-- The run on `n` values, the integers from 0 on, up to the first question. -/
def begin_ (main : Name) (n : Nat) : Option At :=
  match start program (host .v8) main ((List.range n).map fun x => .math (.int (Int.ofNat x))) (0 : Nat) with
  | .error _ => none
  | .ok c => some (run 100000 program (host .v8) c [])

/-- The run up to the next question, after the answer `k` to this one. -/
def next (c : Config (model .v8) (host .v8)) (k : Nat) : At := run 100000 program (host .v8) c [k]

/-- The two values that a run asks about. -/
def asked (c : Config (model .v8) (host .v8)) : Option (Nat × Nat) :=
  match nextCall program c with
  | some (_, [.math (.int (.ofNat pair))]) => some (pair / 256, pair % 256)
  | _ => none

/-- The List that a run returns. -/
def returned : At → Option (List Nat)
  | .done (.completion _ (.list r) _) c _ => ((model .v8).elems c.store r).mapM fun
    | .math (.int (.ofNat x)) => some x
    | _ => none
  | _ => none

/-- What these ranks say of two values, as the choice for a question. -/
def answer (ranks : List Nat) (x y : Nat) : Nat := if Nat.blt (rank ranks x) (rank ranks y) then 0 else if Nat.beq (rank ranks x) (rank ranks y) then 1 else 2

open Classical in
/-- What a comparator says of two values: 0 for a Number below 0, 1 for 0, and 2 for one above. -/
noncomputable def says (compare : Nat → Nat → NumberView) (x y : Nat) : Nat := if (compare x y).Lt (.real 0) then 0 else if (compare x y).isZero then 1 else 2

/-- What a run gives when its questions get these answers. A question is a pair of values, and `answer` is also told how many more questions there can be, so that a pair can get another answer the next
time. -/
def sortedFrom (answer : Nat → Nat → Nat → Nat) : (questions : Nat) → At → Option (List Nat)
  | q + 1, .needsChoice c => match asked c with
    | some (x, y) => sortedFrom answer q (next c (answer q x y))
    | none => none
  | _, r => returned r

/-- How many questions a sort of `n` values has at most here. -/
def most (n : Nat) : Nat := n * n

/-- What the steps give for the integers below `n`. -/
def sorted (main : Name) (n : Nat) (answer : Nat → Nat → Nat → Nat) : Option (List Nat) := (begin_ main n).bind (sortedFrom answer (most n))

/-! ## Every List of up to five values -/

/-- Whether a run puts the integers below `n` in order for each of these ranks. It is one run for all of them until their answers differ, so the kernel takes a step once that several have in common. -/
def allSortedFrom (n : Nat) : (questions : Nat) → At → (os : List (List Nat)) → Bool
  | _, _, [] => true
  | q + 1, .needsChoice c, os => match asked c with
    | some (x, y) => Nat.blt x n && Nat.blt y n && [0, 1, 2].all fun k => allSortedFrom n q (next c k) (os.filter fun ranks => Nat.beq (answer ranks x y) k)
    | none => false
  | _, r, os => match returned r with
    | some new => os.all (isInOrder · new)
    | none => false

/-- Whether the steps put the integers below `n` in order for each of these ranks. -/
def allSorted (main : Name) (n : Nat) (os : List (List Nat)) : Bool :=
  match begin_ main n with
  | some r => allSortedFrom n (most n) r os
  | none => false

theorem answer_mem (ranks : List Nat) (x y : Nat) : answer ranks x y ∈ [0, 1, 2] := by
  unfold answer; split
  · simp
  · split <;> simp

/-- Then so does the run whose questions get the answers of one of them, whatever would be answered about other values. -/
theorem allSortedFrom_spec {n : Nat} : ∀ {q : Nat} {r : At} {os : List (List Nat)}, allSortedFrom n q r os = true → ∀ ranks ∈ os, ∀ answer' : Nat → Nat → Nat → Nat,
    (∀ q x y, x < n → y < n → answer' q x y = answer ranks x y) → ∃ new, sortedFrom answer' q r = some new ∧ isInOrder ranks new = true
  | _, _, [], _, _, hm, _, _ => by cases hm
  | q + 1, .needsChoice c, o :: os, h, ranks, hm, answer', ha => by
    simp only [allSortedFrom] at h
    simp only [sortedFrom]
    split at h
    · next x y hxy =>
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      rw [ha q x y h.1.1 h.1.2]
      exact allSortedFrom_spec (List.all_eq_true.mp h.2 _ (answer_mem ranks x y)) ranks (List.mem_filter.mpr ⟨hm, Nat.beq_refl _⟩) answer' ha
    · cases h
  | 0, .needsChoice c, o :: os, h, _, _, _, _ => by simp [allSortedFrom, returned] at h
  | q, .done v c cs, o :: os, h, ranks, hm, _, _ => by
    have h : (match returned (.done v c cs) with | some new => (o :: os).all (isInOrder · new) | none => false) = true := by cases q <;> exact h
    have e : ∀ f, sortedFrom f q (.done v c cs) = returned (.done v c cs) := by intro f; cases q <;> rfl
    simp only [e]
    split at h
    · next new hr => exact ⟨new, hr, List.all_eq_true.mp h _ hm⟩
    · cases h
  | q, .stop _ _ _, o :: os, h, _, _, _, _ => by cases q <;> simp [allSortedFrom, returned] at h
  | q, .outOfSteps _ _, o :: os, h, _, _, _, _ => by cases q <;> simp [allSortedFrom, returned] at h

theorem allSorted_spec {main : Name} {n : Nat} {os : List (List Nat)} (h : allSorted main n os = true) {ranks : List Nat} (hm : ranks ∈ os) {answer' : Nat → Nat → Nat → Nat}
    (ha : ∀ q x y, x < n → y < n → answer' q x y = answer ranks x y) : ∃ new, sorted main n answer' = some new ∧ isInOrder ranks new = true := by
  unfold allSorted at h
  unfold sorted
  split at h
  · next r hr => rw [hr]; exact allSortedFrom_spec h ranks hm answer' ha
  · cases h

/-- One of nine parts of all orders of `n` values: by what is said of the first two values, and of the next two. -/
def part (n k : Nat) : List (List Nat) := (orders n).filter fun ranks => Nat.beq (answer ranks 0 1 * 3 + answer ranks 2 3) k

/-- When the steps put the values in order for each of the nine parts, every order is in a part for which they do. -/
theorem of_parts {main : Name} {n : Nat} (h : ∀ k, k < 9 → allSorted main n (part n k) = true) {ranks : List Nat} (hm : ranks ∈ orders n) :
    ∃ os, ranks ∈ os ∧ allSorted main n os = true := by
  have le (x y : Nat) : answer ranks x y ≤ 2 := by have := answer_mem ranks x y; simp at this; omega
  exact ⟨_, List.mem_filter.mpr ⟨hm, Nat.beq_refl _⟩, h _ (by have := le 0 1; have := le 2 3; omega)⟩

end EcmaEngine.SortedTest
