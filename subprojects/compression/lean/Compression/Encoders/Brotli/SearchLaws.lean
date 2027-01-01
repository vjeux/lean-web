import Compression.Encoders.Brotli.CommandLaws

/-!
# What Brotli's encoder finds is there

Every string that `findAll` gives stands before the place where it was looked for, and every word is one of the dictionary's, at the distance that a decoder takes for it. Of the binary trees this needs that they are sorted: a string is
compared only from the byte on up to which its neighbours on the way are known to be the same.
-/

namespace Compression.Encoders.Brotli

variable {input : ByteArray}

/-! ## How long two strings are the same -/

theorem matchLength_spec {i j : Nat} : ∀ (limit done : Nat), done ≤ matchLength input i j limit done ∧ matchLength input i j limit done ≤ done + limit ∧
    (∀ k, done ≤ k → k < matchLength input i j limit done → input[i + k]! = input[j + k]!) ∧
    (matchLength input i j limit done < done + limit → input[i + matchLength input i j limit done]! ≠ input[j + matchLength input i j limit done]!)
  | 0, done => ⟨Nat.le_refl _, Nat.le_refl _, fun k h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩
  | limit + 1, done => by
    unfold matchLength
    by_cases h : input[i + done]! = input[j + done]!
    · rw [ite_eq_left h]
      have ⟨a, b, c, d⟩ := matchLength_spec (i := i) (j := j) limit (done + 1)
      refine ⟨by omega, by omega, fun k h1 h2 => ?_, fun h => d (by omega)⟩
      by_cases hk : k = done
      · subst hk; exact h
      · exact c k (by omega) h2
    · rw [ite_eq_right h]
      exact ⟨Nat.le_refl _, by omega, fun k h1 h2 => by omega, fun _ => h⟩

/-- A string that came before, at a place: what the searches have to give. -/
structure StringRight (input : ByteArray) (cur : Nat) (f : Match) : Prop where
  some_ : 1 ≤ f.distance
  most : f.distance ≤ mostAt cur
  code : f.code = f.length
  two : 2 ≤ f.length
  size : cur + f.length ≤ input.size
  same : ∀ k < f.length, input[cur + k]! = input[cur + k - f.distance]!

/-- All strings of a list are right when those before were, and one more is. -/
theorem all_push {P : Match → Prop} {found : Array Match} {f : Match} (h : ∀ g ∈ found, P g) (hf : P f) : ∀ g ∈ found.push f, P g := fun g hg => by
  rcases Array.mem_push.1 hg with hg | rfl
  · exact h g hg
  · exact hf

/-! ## The sorted trees -/

/-- The string of 128 bytes at a place comes before the one at another place. -/
def Less (input : ByteArray) (a b : Nat) : Prop := ∃ k < 128, (∀ j < k, input[a + j]! = input[b + j]!) ∧ input[a + k]!.toNat < input[b + k]!.toNat

theorem Less.trans {a b c : Nat} (h : Less input a b) (h' : Less input b c) : Less input a c := by
  obtain ⟨k, hk, same, less⟩ := h
  obtain ⟨k', hk', same', less'⟩ := h'
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hlt
  · exact ⟨k, hk, fun j hj => (same j hj).trans (same' j (by omega)), by rw [← same' k hlt]; exact less⟩
  · exact ⟨k, hk, fun j hj => (same j hj).trans (same' j hj), Nat.lt_trans less less'⟩
  · exact ⟨k', hk', fun j hj => (same j (by omega)).trans (same' j hj), by rw [same k' hlt]; exact less'⟩

theorem Less.irrefl {a : Nat} (h : Less input a a) : False := by
  obtain ⟨_, _, _, h⟩ := h
  exact Nat.lt_irrefl _ h

/-- Two strings with the same 128 bytes stand at the same place of the order. -/
theorem Less.same_right {a b b' : Nat} (h : Less input a b) (same : ∀ k < 128, input[b + k]! = input[b' + k]!) : Less input a b' := by
  obtain ⟨k, hk, h1, h2⟩ := h
  exact ⟨k, hk, fun j hj => (h1 j hj).trans (same j (by omega)), by rw [← same k hk]; exact h2⟩

theorem Less.same_left {a a' b : Nat} (h : Less input a b) (same : ∀ k < 128, input[a + k]! = input[a' + k]!) : Less input a' b := by
  obtain ⟨k, hk, h1, h2⟩ := h
  exact ⟨k, hk, fun j hj => (same j (by omega)).symm.trans (h1 j hj), by rw [← same k hk]; exact h2⟩

def Above (input : ByteArray) : Option Nat → Nat → Prop
  | none, _ => True
  | some a, b => Less input a b

def Below (input : ByteArray) : Nat → Option Nat → Prop
  | _, none => True
  | a, some b => Less input a b

theorem Above.trans {lo : Option Nat} {a b : Nat} (h : Above input lo a) (h' : Less input a b) : Above input lo b := by
  cases lo with
  | none => trivial
  | some _ => exact Less.trans h h'

theorem Below.trans {hi : Option Nat} {a b : Nat} (h' : Less input a b) (h : Below input b hi) : Below input a hi := by
  cases hi with
  | none => trivial
  | some _ => exact Less.trans h' h

/-- The tree that begins with `prev`, one more than its root: its strings are between two others, in order, and each child is older than its father. What is older than `oldest` is no part of it, whatever its places have. -/
inductive Ordered (input : ByteArray) (F : Array Nat) (key oldest : Nat) : (prev : Nat) → (lo hi : Option Nat) → Prop where
  | old {prev : Nat} {lo hi : Option Nat} (h : prev ≤ oldest) : Ordered input F key oldest prev lo hi
  | node {p : Nat} {lo hi : Option Nat} (h1 : Above input lo p) (h2 : Below input p hi) (hk : keyAt input p = key) (size : p + 128 ≤ input.size)
      (h3 : F[2 * (p % windowSize)]! ≤ p) (h4 : F[2 * (p % windowSize) + 1]! ≤ p) (left : Ordered input F key oldest F[2 * (p % windowSize)]! lo (some p))
      (right : Ordered input F key oldest F[2 * (p % windowSize) + 1]! (some p) hi) : Ordered input F key oldest (p + 1) lo hi

/-- A tree stays what it is when nothing is written to the places of its own strings. -/
theorem Ordered.frame {F F' : Array Nat} {key oldest oldest' prev : Nat} {lo hi : Option Nat} (h : Ordered input F key oldest prev lo hi) (ho : oldest ≤ oldest')
    (same : ∀ q, oldest' ≤ q → q < prev → Above input lo q → Below input q hi → keyAt input q = key →
      F'[2 * (q % windowSize)]! = F[2 * (q % windowSize)]! ∧ F'[2 * (q % windowSize) + 1]! = F[2 * (q % windowSize) + 1]!) : Ordered input F' key oldest' prev lo hi := by
  induction h with
  | old h => exact .old (Nat.le_trans h ho)
  | @node p lo hi h1 h2 hk size h3 h4 _ _ ih1 ih2 =>
    by_cases hp : p + 1 ≤ oldest'
    · exact .old hp
    · have ⟨e1, e2⟩ := same p (by omega) (by omega) h1 h2 hk
      refine .node h1 h2 hk size (by rw [e1]; exact h3) (by rw [e2]; exact h4) ?_ ?_
      · rw [e1]; exact ih1 fun q q1 q2 q3 q4 q5 => same q q1 (by omega) q3 (Below.trans q4 h2) q5
      · rw [e2]; exact ih2 fun q q1 q2 q3 q4 q5 => same q q1 (by omega) (Above.trans h1 q3) q4 q5

/-- A bound can be another string that has the same bytes. -/
theorem Ordered.bounds {F : Array Nat} {key oldest prev : Nat} {lo hi lo' hi' : Option Nat} (h : Ordered input F key oldest prev lo hi)
    (hl : ∀ q, Above input lo q → Above input lo' q) (hh : ∀ q, Below input q hi → Below input q hi') : Ordered input F key oldest prev lo' hi' := by
  induction h generalizing lo' hi' with
  | old h => exact .old h
  | node h1 h2 hk size h3 h4 _ _ ih1 ih2 => exact .node (hl _ h1) (hh _ h2) hk size h3 h4 (ih1 hl fun _ h => h) (ih2 (fun _ h => h) hh)

/-- What is known of a string by its neighbours on the way down: it has the bytes that both of them share with the one that is looked for. -/
def Known (input : ByteArray) (cur : Nat) (bound : Option Nat) (length : Nat) : Prop := match bound with
  | none => length = 0
  | some a => ∀ k < length, input[a + k]! = input[cur + k]!

theorem known_between {cur p bl br : Nat} {lo hi : Option Nat} (h1 : Known input cur lo bl) (h2 : Known input cur hi br) (a : Above input lo p) (b : Below input p hi) :
    ∀ k < min bl br, input[cur + k]! = input[p + k]! := by
  intro k hk
  match lo, hi with
  | none, _ => have : bl = 0 := h1; omega
  | some _, none => have : br = 0 := h2; omega
  | some lo, some hi =>
    obtain ⟨i, _, s1, l1⟩ := a
    obtain ⟨j, _, s2, l2⟩ := b
    have h1 : ∀ k < bl, input[lo + k]! = input[cur + k]! := h1
    have h2 : ∀ k < br, input[hi + k]! = input[cur + k]! := h2
    by_cases hi' : k < i
    · rw [← h1 k (by omega)]; exact s1 k hi'
    · by_cases hj' : k < j
      · rw [← h2 k (by omega)]; exact (s2 k hj').symm
      · exfalso
        have a1 := h1 i (by omega)
        have a2 := h2 i (by omega)
        have b1 := h1 j (by omega)
        have b2 := h2 j (by omega)
        rcases Nat.lt_trichotomy i j with hlt | rfl | hlt
        · have := s2 i hlt; rw [a1, this, a2] at l1; exact Nat.lt_irrefl _ l1
        · rw [a1] at l1; rw [a2] at l2; omega
        · have := s1 j hlt; rw [← this, b1, b2] at l2; exact Nat.lt_irrefl _ l2

theorem getElem!_set_self {F : Array Nat} {i v : Nat} (h : i < F.size) : (F.set! i v)[i]! = v := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by rw [Array.size_setIfInBounds]; exact h)]; simp

theorem getElem!_set_ne {F : Array Nat} {i j v : Nat} (h : i ≠ j) : (F.set! i v)[j]! = F[j]! := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]

/-- Places of the window that are not a whole window apart don't share their room. -/
theorem slots_differ {p q cur : Nat} (hp : cur - mostBackward ≤ p) (hq : p < q) (hc : q ≤ cur) : p % windowSize ≠ q % windowSize := by
  unfold mostBackward windowSize at *
  simp only [Nat.reducePow, Nat.reduceSub] at *
  omega

/-- spec 062 FR17: down a sorted tree every string that is found is right; and when the place becomes the root, what was the tree before is cut into the strings that come before it and those that come after it, both sorted again. -/
theorem descend_spec {cur most backward key : Nat} {reroots : Bool} (hs : cur + most ≤ input.size) (hb : backward ≤ mostBackward) (h128 : reroots = true → 128 ≤ most) :
    ∀ (fuel prev left right bl br best : Nat) (F : Array Nat) (found : Array Match) (lo hi : Option Nat) (ol or : Nat),
      Ordered input F key (cur - mostBackward) prev lo hi → Known input cur lo bl → Known input cur hi br → bl ≤ most → br ≤ most → 1 ≤ best →
      Above input lo cur → Below input cur hi → (∀ f ∈ found, StringRight input cur f) →
      left / 2 = ol % windowSize → right / 2 = or % windowSize → prev ≤ ol → ol ≤ cur → prev ≤ or → or ≤ cur → left ≠ right →
      (∀ q ≤ cur, 2 * (q % windowSize) + 1 < F.size) →
      (∀ f ∈ (descend input cur most backward reroots fuel prev left right bl br best F found).2, StringRight input cur f) ∧
      (descend input cur most backward reroots fuel prev left right bl br best F found).1.size = F.size ∧
      (reroots = false → (descend input cur most backward reroots fuel prev left right bl br best F found).1 = F) ∧
      (reroots = true →
        let F' := (descend input cur most backward reroots fuel prev left right bl br best F found).1
        Ordered input F' key (cur - mostBackward) F'[left]! lo (some cur) ∧ Ordered input F' key (cur - mostBackward) F'[right]! (some cur) hi ∧
          F'[left]! ≤ prev ∧ F'[right]! ≤ prev ∧
          ∀ s, s ≠ left → s ≠ right → (∀ q, cur - mostBackward ≤ q → q < prev → Above input lo q → Below input q hi → keyAt input q = key → s / 2 ≠ q % windowSize) →
            F'[s]! = F[s]!) := by
  have within (d : Nat) (h1 : d ≤ mostBackward) (h2 : d ≤ cur) : d ≤ mostAt cur := Nat.le_min.2 ⟨h1, h2⟩
  -- The end of the way: nothing is behind the two places.
  have ends (F : Array Nat) (found : Array Match) (prev left right ol or : Nat) (lo hi : Option Nat) (hf : ∀ f ∈ found, StringRight input cur f) (h1 : left / 2 = ol % windowSize)
      (h2 : right / 2 = or % windowSize) (h3 : ol ≤ cur) (h4 : or ≤ cur) (h5 : left ≠ right) (room : ∀ q ≤ cur, 2 * (q % windowSize) + 1 < F.size) :
      (∀ f ∈ found, StringRight input cur f) ∧ (if reroots then (F.set! left 0).set! right 0 else F).size = F.size ∧
      (reroots = false → (if reroots then (F.set! left 0).set! right 0 else F) = F) ∧
      (reroots = true →
        let F' := if reroots then (F.set! left 0).set! right 0 else F
        Ordered input F' key (cur - mostBackward) F'[left]! lo (some cur) ∧ Ordered input F' key (cur - mostBackward) F'[right]! (some cur) hi ∧
          F'[left]! ≤ prev ∧ F'[right]! ≤ prev ∧
          ∀ s, s ≠ left → s ≠ right → (∀ q, cur - mostBackward ≤ q → q < prev → Above input lo q → Below input q hi → keyAt input q = key → s / 2 ≠ q % windowSize) →
            F'[s]! = F[s]!) := by
    refine ⟨hf, by split <;> simp, fun h => by rw [h]; rfl, fun h => ?_⟩
    rw [ite_eq_left h]
    have l : left < F.size := by have := room ol h3; omega
    have r : right < (F.set! left 0).size := by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; have := room or h4; omega
    dsimp only
    rw [getElem!_set_ne h5.symm, getElem!_set_self l, getElem!_set_self r]
    exact ⟨.old (Nat.zero_le _), .old (Nat.zero_le _), Nat.zero_le _, Nat.zero_le _, fun s s1 s2 _ => by rw [getElem!_set_ne (Ne.symm s2), getElem!_set_ne (Ne.symm s1)]⟩
  intro fuel
  induction fuel with
  | zero =>
    intro prev left right bl br best F found lo hi ol or _ _ _ _ _ _ _ _ hf o1 o2 _ o4 _ o6 o7 room
    exact ends F found prev left right ol or lo hi hf o1 o2 o4 o6 o7 room
  | succ fuel ih =>
    intro prev left right bl br best F found lo hi ol or tree kl kr hbl hbr hbest above below hf o1 o2 o3 o4 o5 o6 o7 room
    unfold descend
    by_cases stop : (prev = 0 || cur < prev || backward < cur + 1 - prev) = true
    · rw [ite_eq_left stop]
      exact ends F found prev left right ol or lo hi hf o1 o2 o4 o6 o7 room
    · rw [ite_eq_right stop]
      have stop : prev ≠ 0 ∧ prev ≤ cur ∧ cur + 1 - prev ≤ backward := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at stop
        exact ⟨stop.1.1, stop.1.2, stop.2⟩
      obtain ⟨p, rfl⟩ : ∃ p, prev = p + 1 := ⟨prev - 1, by omega⟩
      have live : cur - mostBackward ≤ p := by omega
      -- The node has the order of the tree.
      cases tree with
      | old h => omega
      | node n1 n2 hk size n3 n4 treeL treeR =>
        dsimp only
        rw [Nat.add_sub_cancel]
        have same0 := known_between kl kr n1 n2
        have ⟨m1, m2, m3, m4⟩ := matchLength_spec (input := input) (i := cur) (j := p) (most - min bl br) (min bl br)
        generalize matchLength input cur p (most - min bl br) (min bl br) = length at *
        have same : ∀ k < length, input[cur + k]! = input[p + k]! := fun k hk => by
          by_cases h : k < min bl br
          · exact same0 k h
          · exact m3 k (by omega) hk
        have lengthMost : length ≤ most := by omega
        -- What is found here is right.
        have rightHere : best < length → StringRight input cur ⟨cur - p, length, length⟩ := fun h =>
          { some_ := by dsimp only; omega, most := within _ (by dsimp only; omega) (by dsimp only; omega), code := rfl, two := by dsimp only; omega, size := by dsimp only; omega
            same := fun k hk => by dsimp only at hk ⊢; rw [same k hk]; congr 1; omega }
        have foundNext : ∀ f ∈ (if best < length then (length, found.push ⟨cur - p, length, length⟩) else (best, found)).2, StringRight input cur f := by
          split
          · next h => exact all_push hf (rightHere h)
          · exact hf
        have bestNext : 1 ≤ (if best < length then (length, found.push (⟨cur - p, length, length⟩ : Match)) else (best, found)).1 := by split <;> (dsimp only; omega)
        generalize (if best < length then (length, found.push (⟨cur - p, length, length⟩ : Match)) else (best, found)) = next at *
        obtain ⟨best', found'⟩ := next
        dsimp only at foundNext bestNext ⊢
        -- The places that are written belong to younger strings than those of the tree.
        have apartL (q : Nat) (h1 : cur - mostBackward ≤ q) (h2 : q ≤ p) : left ≠ 2 * (q % windowSize) ∧ left ≠ 2 * (q % windowSize) + 1 := by
          have := slots_differ h1 (show q < ol by omega) o4; omega
        have apartR (q : Nat) (h1 : cur - mostBackward ≤ q) (h2 : q ≤ p) : right ≠ 2 * (q % windowSize) ∧ right ≠ 2 * (q % windowSize) + 1 := by
          have := slots_differ h1 (show q < or by omega) o6; omega
        have l : left < F.size := by have := room ol o4; omega
        have r : right < F.size := by have := room or o6; omega
        have pc : Less input p cur → p < cur := fun _ => by omega
        by_cases long : min most treeLength ≤ length
        · -- The same string for 128 bytes: the place takes that one's.
          rw [ite_eq_left long]
          refine ⟨foundNext, by split <;> simp, fun h => by rw [h]; rfl, fun h => ?_⟩
          rw [ite_eq_left h]
          have h128 := h128 h
          have same : ∀ k < 128, input[p + k]! = input[cur + k]! := fun k hk => (same k (by unfold treeLength at long; omega)).symm
          have r' : right < (F.set! left F[2 * (p % windowSize)]!).size := by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact r
          dsimp only
          rw [getElem!_set_ne o7.symm, getElem!_set_self l, getElem!_set_self r']
          have keep (q : Nat) (h1 : cur - mostBackward ≤ q) (h2 : q ≤ p) (v w : Nat) : ((F.set! left v).set! right w)[2 * (q % windowSize)]! = F[2 * (q % windowSize)]! ∧
              ((F.set! left v).set! right w)[2 * (q % windowSize) + 1]! = F[2 * (q % windowSize) + 1]! := by
            have ⟨a1, a2⟩ := apartL q h1 h2
            have ⟨b1, b2⟩ := apartR q h1 h2
            rw [getElem!_set_ne b1, getElem!_set_ne a1, getElem!_set_ne b2, getElem!_set_ne a2]
            exact ⟨rfl, rfl⟩
          refine ⟨?_, ?_, by omega, by omega, fun s s1 s2 _ => by rw [getElem!_set_ne (Ne.symm s2), getElem!_set_ne (Ne.symm s1)]⟩
          · exact (treeL.bounds (hi' := some cur) (fun _ h => h) fun q h => Less.same_right h same).frame (Nat.le_refl _) fun q q1 q2 _ _ _ => keep q q1 (by omega) _ _
          · exact (treeR.bounds (lo' := some cur) (fun q h => Less.same_left h same) fun _ h => h).frame (Nat.le_refl _) fun q q1 q2 _ _ _ => keep q q1 (by omega) _ _
        · rw [ite_eq_right long]
          have short : length < most ∧ length < 128 := by unfold treeLength at long; omega
          have differ := m4 (by omega)
          by_cases less : input[p + length]! < input[cur + length]!
          · -- The string comes before: what is behind it goes on.
            rw [ite_eq_left less]
            have isLess : Less input p cur := ⟨length, short.2, fun j hj => (same j hj).symm, UInt8.lt_iff_toNat_lt.1 less⟩
            have knownP : Known input cur (some p) length := fun k hk => (same k hk).symm
            have keep (q : Nat) (h1 : cur - mostBackward ≤ q) (h2 : q ≤ p) : (if reroots then F.set! left (p + 1) else F)[2 * (q % windowSize)]! = F[2 * (q % windowSize)]! ∧
                (if reroots then F.set! left (p + 1) else F)[2 * (q % windowSize) + 1]! = F[2 * (q % windowSize) + 1]! := by
              have ⟨a1, a2⟩ := apartL q h1 h2
              split
              · rw [getElem!_set_ne a1, getElem!_set_ne a2]; exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
            have size1 : (if reroots then F.set! left (p + 1) else F).size = F.size := by split <;> simp
            have leftNow : reroots = true → (if reroots then F.set! left (p + 1) else F)[left]! = p + 1 := fun h => by rw [ite_eq_left h, getElem!_set_self l]
            have elsewhere (s : Nat) (hs : s ≠ left) : (if reroots then F.set! left (p + 1) else F)[s]! = F[s]! := by
              split
              · rw [getElem!_set_ne (Ne.symm hs)]
              · rfl
            have same1 : reroots = false → (if reroots then F.set! left (p + 1) else F) = F := fun h => by rw [h]; rfl
            generalize (if reroots then F.set! left (p + 1) else F) = F1 at *
            have child := (keep p live (Nat.le_refl _)).2
            rw [child]
            have tree1 : Ordered input F1 key (cur - mostBackward) F[2 * (p % windowSize) + 1]! (some p) hi :=
              treeR.frame (Nat.le_refl _) fun q q1 q2 _ _ _ => keep q q1 (by omega)
            have ⟨i1, i2, i3, i4⟩ := ih F[2 * (p % windowSize) + 1]! (2 * (p % windowSize) + 1) right length br best' F1 found' (some p) hi p or tree1 knownP kr lengthMost hbr bestNext isLess below
              foundNext (by omega) o2 n4 (by omega) (by omega) o6 (Ne.symm (apartR p live (Nat.le_refl _)).2) (by rw [size1]; exact room)
            refine ⟨i1, i2.trans size1, fun h => (i3 h).trans (same1 h), fun h => ?_⟩
            have ⟨j1, j2, j3, j4, j5⟩ := i4 h
            generalize (descend input cur most backward reroots fuel F[2 * (p % windowSize) + 1]! (2 * (p % windowSize) + 1) right length br best' F1 found').1 = F' at *
            have leftStays : F'[left]! = p + 1 := by
              rw [j5 left (apartL p live (Nat.le_refl _)).2 o7 fun q q1 q2 _ _ _ => by have := apartL q q1 (by omega); omega]
              exact leftNow h
            have nodeLeft : F'[2 * (p % windowSize)]! = F[2 * (p % windowSize)]! := by
              rw [j5 _ (by omega) (Ne.symm (apartR p live (Nat.le_refl _)).1) fun q q1 q2 _ _ _ => by have := slots_differ q1 (show q < p by omega) (by omega); omega]
              exact (keep p live (Nat.le_refl _)).1
            refine ⟨?_, j2, by omega, by omega, fun s s1 s2 hq => ?_⟩
            · rw [leftStays]
              refine .node n1 isLess hk size (by rw [nodeLeft]; exact n3) (by omega) ?_ j1
              rw [nodeLeft]
              refine treeL.frame (Nat.le_refl _) fun q q1 q2 q3 q4 q5 => ?_
              -- A string of the left part is none of the right part, which alone was changed.
              have apart : ∀ q', cur - mostBackward ≤ q' → q' < F[2 * (p % windowSize) + 1]! → Above input (some p) q' → Below input q' hi → keyAt input q' = key → q % windowSize ≠ q' % windowSize := by
                intro q' r1 r2 r3 _ _ e
                have : q = q' := by
                  rcases Nat.lt_trichotomy q q' with h | h | h
                  · exact absurd e (slots_differ q1 h (by omega))
                  · exact h
                  · exact absurd e.symm (slots_differ r1 h (by omega))
                subst this
                exact (Less.trans q4 r3).irrefl
              have ⟨a1, a2⟩ := apartR q q1 (by omega)
              have pq := slots_differ q1 (show q < p by omega) (by omega)
              have ⟨k1, k2⟩ := keep q q1 (by omega)
              constructor
              · rw [j5 _ (by omega) (Ne.symm a1) fun q' r1 r2 r3 r4 r5 => by have := apart q' r1 r2 r3 r4 r5; omega]; exact k1
              · rw [j5 _ (by omega) (Ne.symm a2) fun q' r1 r2 r3 r4 r5 => by have := apart q' r1 r2 r3 r4 r5; omega]; exact k2
            · have hp := hq p live (by omega) n1 n2 hk
              rw [j5 s (by omega) s2 fun q q1 q2 q3 q4 q5 => hq q q1 (by omega) (Above.trans n1 q3) q4 q5]
              exact elsewhere s s1
          · -- It comes after: the same with the other side.
            rw [ite_eq_right less]
            have isLess : Less input cur p := ⟨length, short.2, same, by
              have a : ¬ input[p + length]!.toNat < input[cur + length]!.toNat := fun h => less (UInt8.lt_iff_toNat_lt.2 h)
              have b : input[cur + length]!.toNat ≠ input[p + length]!.toNat := fun h => differ (UInt8.toNat_inj.1 h)
              omega⟩
            have knownP : Known input cur (some p) length := fun k hk => (same k hk).symm
            have keep (q : Nat) (h1 : cur - mostBackward ≤ q) (h2 : q ≤ p) : (if reroots then F.set! right (p + 1) else F)[2 * (q % windowSize)]! = F[2 * (q % windowSize)]! ∧
                (if reroots then F.set! right (p + 1) else F)[2 * (q % windowSize) + 1]! = F[2 * (q % windowSize) + 1]! := by
              have ⟨a1, a2⟩ := apartR q h1 h2
              split
              · rw [getElem!_set_ne a1, getElem!_set_ne a2]; exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
            have size1 : (if reroots then F.set! right (p + 1) else F).size = F.size := by split <;> simp
            have rightNow : reroots = true → (if reroots then F.set! right (p + 1) else F)[right]! = p + 1 := fun h => by rw [ite_eq_left h, getElem!_set_self r]
            have elsewhere (s : Nat) (hs : s ≠ right) : (if reroots then F.set! right (p + 1) else F)[s]! = F[s]! := by
              split
              · rw [getElem!_set_ne (Ne.symm hs)]
              · rfl
            have same1 : reroots = false → (if reroots then F.set! right (p + 1) else F) = F := fun h => by rw [h]; rfl
            generalize (if reroots then F.set! right (p + 1) else F) = F1 at *
            have child := (keep p live (Nat.le_refl _)).1
            rw [child]
            have tree1 : Ordered input F1 key (cur - mostBackward) F[2 * (p % windowSize)]! lo (some p) :=
              treeL.frame (Nat.le_refl _) fun q q1 q2 _ _ _ => keep q q1 (by omega)
            have ⟨i1, i2, i3, i4⟩ := ih F[2 * (p % windowSize)]! left (2 * (p % windowSize)) bl length best' F1 found' lo (some p) ol p tree1 kl knownP hbl lengthMost bestNext above isLess
              foundNext o1 (by omega) (by omega) o4 n3 (by omega) (apartL p live (Nat.le_refl _)).1 (by rw [size1]; exact room)
            refine ⟨i1, i2.trans size1, fun h => (i3 h).trans (same1 h), fun h => ?_⟩
            have ⟨j1, j2, j3, j4, j5⟩ := i4 h
            generalize (descend input cur most backward reroots fuel F[2 * (p % windowSize)]! left (2 * (p % windowSize)) bl length best' F1 found').1 = F' at *
            have rightStays : F'[right]! = p + 1 := by
              rw [j5 right o7.symm (apartR p live (Nat.le_refl _)).1 fun q q1 q2 _ _ _ => by have := apartR q q1 (by omega); omega]
              exact rightNow h
            have nodeRight : F'[2 * (p % windowSize) + 1]! = F[2 * (p % windowSize) + 1]! := by
              rw [j5 _ (Ne.symm (apartL p live (Nat.le_refl _)).2) (by omega) fun q q1 q2 _ _ _ => by have := slots_differ q1 (show q < p by omega) (by omega); omega]
              exact (keep p live (Nat.le_refl _)).2
            refine ⟨j1, ?_, by omega, by omega, fun s s1 s2 hq => ?_⟩
            · rw [rightStays]
              refine .node isLess n2 hk size (by omega) (by rw [nodeRight]; exact n4) j2 ?_
              rw [nodeRight]
              refine treeR.frame (Nat.le_refl _) fun q q1 q2 q3 q4 q5 => ?_
              have apart : ∀ q', cur - mostBackward ≤ q' → q' < F[2 * (p % windowSize)]! → Above input lo q' → Below input q' (some p) → keyAt input q' = key → q % windowSize ≠ q' % windowSize := by
                intro q' r1 r2 _ r4 _ e
                have : q = q' := by
                  rcases Nat.lt_trichotomy q q' with h | h | h
                  · exact absurd e (slots_differ q1 h (by omega))
                  · exact h
                  · exact absurd e.symm (slots_differ r1 h (by omega))
                subst this
                exact (Less.trans q3 r4).irrefl
              have ⟨a1, a2⟩ := apartL q q1 (by omega)
              have pq := slots_differ q1 (show q < p by omega) (by omega)
              have ⟨k1, k2⟩ := keep q q1 (by omega)
              constructor
              · rw [j5 _ (Ne.symm a1) (by omega) fun q' r1 r2 r3 r4 r5 => by have := apart q' r1 r2 r3 r4 r5; omega]; exact k1
              · rw [j5 _ (Ne.symm a2) (by omega) fun q' r1 r2 r3 r4 r5 => by have := apart q' r1 r2 r3 r4 r5; omega]; exact k2
            · have hp := hq p live (by omega) n1 n2 hk
              rw [j5 s s1 (by omega) fun q q1 q2 q3 q4 q5 => hq q q1 (by omega) q3 (Below.trans q4 n2) q5]
              exact elsewhere s s2

/-! ## All trees -/

/-- All trees at a place: each bucket has a sorted tree of the strings with its key, none of which is at `cur` or behind it. `reach` is the oldest string that counts: the trees are also asked from places a little before the last ones. -/
structure Trees.Right (t : Trees) (input : ByteArray) (cur : Nat) : Prop where
  buckets : ∀ input p, keyAt input p < t.buckets.size
  before : ∀ key < t.buckets.size, t.buckets[key]! ≤ cur
  ordered : ∀ key < t.buckets.size, Ordered input t.forest key (cur - mostBackward) t.buckets[key]! none none

/-- Trees stay right at a later place. -/
theorem Trees.Right.later {t : Trees} {cur cur' : Nat} (h : t.Right input cur) (hc : cur ≤ cur') : t.Right input cur' where
  buckets := h.buckets
  before := fun key hk => Nat.le_trans (h.before key hk) hc
  ordered := fun key hk => (h.ordered key hk).frame (by omega) fun _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- What `store` gives, where the result of the way down has a name. -/
theorem Trees.store_eq {t : Trees} {cur most backward best depth : Nat} {found : Array Match} {r : Array Nat × Array Match}
    (hr : descend input cur most backward (treeLength ≤ most) depth t.buckets[keyAt input cur]! (2 * (cur % windowSize)) (2 * (cur % windowSize) + 1) 0 0 best t.forest found = r) :
    t.store input cur most backward best found depth = ({ buckets := if treeLength ≤ most then t.buckets.set! (keyAt input cur) (cur + 1) else t.buckets, forest := r.1 }, r.2) := by
  obtain ⟨buckets, forest⟩ := t
  unfold Trees.store
  dsimp only at hr ⊢
  rw [hr]

/-- spec 062 FR17: what the trees give for a place are strings that came before it, and the trees are right behind it, when it got into them. -/
theorem Trees.store_spec {t : Trees} {cur most backward best depth : Nat} {found : Array Match} (h : t.Right input cur) (hs : cur + most ≤ input.size) (hb : backward ≤ mostBackward)
    (h1 : 1 ≤ best) (hf : ∀ f ∈ found, StringRight input cur f) (room : ∀ q ≤ cur, 2 * (q % windowSize) + 1 < t.forest.size) :
    (∀ f ∈ (t.store input cur most backward best found depth).2, StringRight input cur f) ∧
      (if treeLength ≤ most then (t.store input cur most backward best found depth).1.Right input (cur + 1) else (t.store input cur most backward best found depth).1 = t) ∧
      (t.store input cur most backward best found depth).1.forest.size = t.forest.size := by
  have hkey := h.buckets input cur
  have pos : 2 * (cur % windowSize) / 2 = cur % windowSize := by omega
  have pos1 : (2 * (cur % windowSize) + 1) / 2 = cur % windowSize := by omega
  have d := descend_spec (input := input) (cur := cur) (most := most) (backward := backward) (key := keyAt input cur) (reroots := treeLength ≤ most) hs hb
    (fun h => by have := of_decide_eq_true h; unfold treeLength at this; exact this) depth t.buckets[keyAt input cur]! (2 * (cur % windowSize)) (2 * (cur % windowSize) + 1) 0 0 best t.forest found none none
    cur cur (h.ordered _ hkey) rfl rfl (Nat.zero_le _) (Nat.zero_le _) h1 trivial trivial hf pos pos1 (h.before _ hkey) (Nat.le_refl _) (h.before _ hkey) (Nat.le_refl _) (by omega) room
  generalize hr : descend input cur most backward (treeLength ≤ most) depth t.buckets[keyAt input cur]! (2 * (cur % windowSize)) (2 * (cur % windowSize) + 1) 0 0 best t.forest found = r at d
  rw [Trees.store_eq hr]
  clear hr
  obtain ⟨d1, d2, d3, d4⟩ := d
  refine ⟨d1, ?_, d2⟩
  by_cases hr : treeLength ≤ most
  · have ⟨e1, e2, e3, e4, e5⟩ := d4 (decide_eq_true hr)
    rw [ite_eq_left hr, ite_eq_left hr]
    have sizes : (t.buckets.set! (keyAt input cur) (cur + 1)).size = t.buckets.size := by simp
    have bs : ∀ key < t.buckets.size, (t.buckets.set! (keyAt input cur) (cur + 1))[key]! = if key = keyAt input cur then cur + 1 else t.buckets[key]! := fun key hk => by
      split
      · next h' => subst h'; exact getElem!_set_self hk
      · next h' => exact getElem!_set_ne (Ne.symm h')
    have before := h.before _ hkey
    exact {
      buckets := fun input p => by dsimp only; rw [sizes]; exact h.buckets input p
      before := fun key hk => by
        dsimp only at hk ⊢
        rw [sizes] at hk
        rw [bs key hk]
        split
        · exact Nat.le_refl _
        · have := h.before key hk; omega
      ordered := fun key hk => by
        dsimp only at hk ⊢
        rw [sizes] at hk
        rw [bs key hk]
        have grown {prev lo hi} (o : Ordered input r.1 key (cur - mostBackward) prev lo hi) : Ordered input r.1 key (cur + 1 - mostBackward) prev lo hi :=
          o.frame (by omega) fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
        split
        · next h' =>
          subst h'
          exact .node trivial trivial rfl (by unfold treeLength at hr; omega) (by omega) (by omega) (grown e1) (grown e2)
        · next h' =>
          -- The tree of another key has none of the strings whose places were written.
          refine grown ((h.ordered key hk).frame (Nat.le_refl _) fun q q1 q2 _ _ q5 => ?_)
          have := h.before key hk
          have ne := slots_differ q1 (show q < cur by omega) (Nat.le_refl _)
          have other : ∀ q', cur - mostBackward ≤ q' → q' < t.buckets[keyAt input cur]! → Above input none q' → Below input q' none → keyAt input q' = keyAt input cur → q % windowSize ≠ q' % windowSize := by
            intro q' r1 r2 _ _ r5 e
            have : q = q' := by
              rcases Nat.lt_trichotomy q q' with h | h | h
              · exact absurd e (slots_differ q1 h (by omega))
              · exact h
              · exact absurd e.symm (slots_differ r1 h (by omega))
            subst this
            exact h' (q5.symm.trans r5)
          constructor
          · exact e5 _ (by omega) (by omega) fun q' r1 r2 r3 r4 r5 => by have := other q' r1 r2 r3 r4 r5; omega
          · exact e5 _ (by omega) (by omega) fun q' r1 r2 r3 r4 r5 => by have := other q' r1 r2 r3 r4 r5; omega }
  · rw [ite_eq_right hr, ite_eq_right hr, d3 (decide_eq_false hr)]

/-! ## The other ways into the trees -/

/-- Trees that are right at a place, with room for each position of the input. -/
structure Trees.Good (t : Trees) (input : ByteArray) (cur : Nat) : Prop where
  right : t.Right input cur
  room : ∀ q < input.size, 2 * (q % windowSize) + 1 < t.forest.size

theorem Trees.Good.later {t : Trees} {cur cur' : Nat} (h : t.Good input cur) (hc : cur ≤ cur') : t.Good input cur' := ⟨h.right.later hc, h.room⟩

theorem Trees.Good.store {t : Trees} {c cur most backward best depth : Nat} {found : Array Match} (h : t.Good input c) (hc : c ≤ cur) (h0 : 1 ≤ most) (hs : cur + most ≤ input.size)
    (hb : backward ≤ mostBackward) (h1 : 1 ≤ best) (hf : ∀ f ∈ found, StringRight input cur f) :
    (∀ f ∈ (t.store input cur most backward best found depth).2, StringRight input cur f) ∧
      (t.store input cur most backward best found depth).1.Good input (if treeLength ≤ most then cur + 1 else c) := by
  have ⟨a, b, d⟩ := Trees.store_spec (depth := depth) (h.right.later hc) hs hb h1 hf fun q hq => h.room q (by omega)
  refine ⟨a, ?_⟩
  by_cases hr : treeLength ≤ most
  · rw [ite_eq_left hr] at b ⊢
    exact ⟨b, by rw [d]; exact h.room⟩
  · rw [ite_eq_right hr] at b ⊢
    rw [b]; exact h

theorem none_found {cur : Nat} : ∀ f ∈ (#[] : Array Match), StringRight input cur f := fun f hf => absurd hf (Array.not_mem_empty f)

/-- A place that gets into the trees because there is enough behind it. -/
theorem Trees.Good.storeAll {t : Trees} {c cur backward best depth : Nat} (h : t.Good input c) (hc : c ≤ cur) (hs : cur + treeLength ≤ input.size) (hb : backward ≤ mostBackward) (h1 : 1 ≤ best) :
    (t.store input cur treeLength backward best #[] depth).1.Good input (cur + 1) := by
  have := (h.store (depth := depth) hc (by decide) hs hb h1 none_found).2
  rwa [ite_eq_left (Nat.le_refl _)] at this

theorem Trees.Good.put {t : Trees} {c cur depth : Nat} (h : t.Good input c) (hc : c ≤ cur) (hs : cur + treeLength ≤ input.size) : (t.put input cur depth).Good input (cur + 1) := by
  unfold Trees.put
  exact h.storeAll hc hs (Nat.le_refl _) (by decide)

/-- Places one after the other, each at `place k`. -/
theorem good_foldl {step : Trees → Nat → Trees} {place : Nat → Nat} (up : ∀ k, place k + 1 ≤ place (k + 1)) (hstep : ∀ t k c, t.Good input c → c ≤ place k → (step t k).Good input (place k + 1)) :
    ∀ (n : Nat) (t : Trees), t.Good input (place 0) → ((List.range n).foldl step t).Good input (place n)
  | 0, _, h => h
  | n + 1, t, h => by
    rw [List.range_succ, List.foldl_append]
    exact (hstep _ n _ (good_foldl up hstep n t h) (Nat.le_refl _)).later (up n)

/-- The same when a step is only known for the places that come up. -/
theorem good_foldl_upTo {step : Trees → Nat → Trees} {place : Nat → Nat} {n : Nat} (up : ∀ k, place k + 1 ≤ place (k + 1))
    (hstep : ∀ t k c, k < n → t.Good input c → c ≤ place k → (step t k).Good input (place k + 1)) :
    ∀ m ≤ n, ∀ (t : Trees) (c : Nat), c ≤ place 0 → t.Good input c → ((List.range m).foldl step t).Good input (if m = 0 then c else place (m - 1) + 1)
  | 0, _, _, _, _, h => h
  | m + 1, hm, t, c, hc, h => by
    rw [List.range_succ, List.foldl_append, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    have before := good_foldl_upTo up hstep m (by omega) t c hc h
    refine hstep _ m _ (by omega) before ?_
    split
    · next h0 => subst h0; exact hc
    · next h0 => have := up (m - 1); rwa [show m - 1 + 1 = m by omega] at this

theorem Trees.Good.putRange {t : Trees} {c start stop depth : Nat} (h : t.Good input c) (hc : c ≤ start) (hs : start < stop → stop + treeLength ≤ input.size + 1) :
    (t.putRange input start stop depth).Good input (if start < stop then max c stop else c) := by
  unfold Trees.putRange
  dsimp only
  generalize hi : (if start + 63 ≤ stop then stop - 63 else start) = i
  have hi1 : start ≤ i := by rw [← hi]; split <;> omega
  have hi2 : start + 512 ≤ i → i + 63 = stop := by rw [← hi]; split <;> omega
  -- The places far before the end, one of eight.
  have first : (if start + 512 ≤ i then (List.range ((i - start + 7) / 8)).foldl (fun t k => t.put input (start + 8 * k) depth) t else t).Good input (if start + 512 ≤ i then i else c) := by
    by_cases far : start + 512 ≤ i
    · rw [ite_eq_left far, ite_eq_left far]
      have := hi2 far
      have := good_foldl_upTo (input := input) (step := fun t k => t.put input (start + 8 * k) depth) (place := fun k => start + 8 * k) (n := (i - start + 7) / 8) (fun k => by omega)
        (fun t k c hk ht hc => ht.put hc (by have := hs (by omega); omega)) _ (Nat.le_refl _) t c (by omega) h
      refine this.later ?_
      rw [ite_eq_right (by omega)]; omega
    · rw [ite_eq_right far, ite_eq_right far]; exact h
  generalize (if start + 512 ≤ i then (List.range ((i - start + 7) / 8)).foldl (fun t k => t.put input (start + 8 * k) depth) t else t) = t' at *
  have := good_foldl_upTo (input := input) (step := fun t k => t.put input (i + k) depth) (place := fun k => i + k) (n := stop - i) (fun k => by omega)
    (fun t k c hk ht hc => ht.put hc (by have := hs (by omega); omega)) _ (Nat.le_refl _) t' _ (by split <;> omega) first
  refine this.later ?_
  have hi3 : start < stop → i < stop := fun h => by rw [← hi]; split <;> omega
  by_cases h : start < stop
  · have := hi3 h
    rw [ite_eq_left h, ite_eq_right (by omega)]; omega
  · have far : ¬start + 512 ≤ i := fun far => by have := hi2 far; omega
    rw [ite_eq_right h, ite_eq_right far, ite_eq_left (by omega)]
    exact Nat.le_refl _

/-- The last places before a block get into the trees when the block is there. -/
theorem Trees.Good.stitch {t : Trees} {pos size depth : Nat} (h : t.Good input (pos - 127)) (hs : pos + size ≤ input.size) :
    (t.stitch input pos size depth).Good input (min pos (pos + size - 127)) := by
  unfold Trees.stitch
  split
  · next hc =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    have h128 : treeLength = 128 := rfl
    dsimp only
    have := good_foldl_upTo (input := input)
      (step := fun t k => (t.store input (pos - treeLength + 1 + k) treeLength (windowSize - 1 - max 15 (pos - (pos - treeLength + 1 + k))) treeLength #[] depth).1)
      (place := fun k => pos - treeLength + 1 + k) (n := min pos (pos - treeLength + 1 + size) - (pos - treeLength + 1)) (fun k => by omega)
      (fun t k c hk ht hc => ht.storeAll hc (by omega) (by unfold mostBackward; omega) (by decide)) _ (Nat.le_refl _) t _ (by omega) h
    refine this.later ?_
    split <;> omega
  · exact h.later (by omega)

/-! ## The strings next to a place -/

theorem near_spec {cur most : Nat} (hs : cur + most ≤ input.size) : ∀ (left i best : Nat) (found : Array Match), left ≤ i → i < cur ∨ left = 0 → 1 ≤ best →
    (∀ f ∈ found, StringRight input cur f) → 1 ≤ (near input cur most left i best found).1 ∧ ∀ f ∈ (near input cur most left i best found).2, StringRight input cur f
  | 0, _, _, _, _, _, hb, hf => ⟨hb, hf⟩
  | left + 1, i, best, found, hi, hc, hb, hf => by
    have hc : i < cur := by omega
    unfold near
    split
    · exact ⟨hb, hf⟩
    · next h1 =>
      have h1 : cur - i ≤ mostBackward := by simp at h1; omega
      split
      · exact near_spec hs left (i - 1) best found (by omega) (by omega) hb hf
      · dsimp only
        have ⟨m1, m2, m3, _⟩ := matchLength_spec (input := input) (i := i) (j := cur) most 0
        generalize matchLength input i cur most 0 = length at *
        split
        · next h2 =>
          refine near_spec hs left (i - 1) length _ (by omega) (by omega) (by omega) (all_push hf ?_)
          exact { some_ := by dsimp only; omega, most := Nat.le_min.2 ⟨h1, by dsimp only; omega⟩, code := rfl, two := by dsimp only; omega, size := by dsimp only; omega
                  same := fun k hk => by dsimp only at hk ⊢; rw [← m3 k (Nat.zero_le _) hk]; congr 1; omega }
        · exact near_spec hs left (i - 1) best found (by omega) (by omega) hb hf

end Compression.Encoders.Brotli
