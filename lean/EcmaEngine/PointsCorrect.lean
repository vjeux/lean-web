import EcmaEngine.DateSteps
import EcmaEngine.Straight

/-!
# The code points of a String

CodePointAt (§11.1.4) finds one, StringToCodePoints (§11.1.5) makes a List of all, and GetStringIndex (§22.2.7.5) counts them up to one. Here is that these give what the functions
`Prim.codePointsOf` and `indexOfPoint` say of the code units, whatever the String is: also with surrogates that have no other half.
-/

namespace EcmaEngine.ShortcutCorrect.Points

open Ecma Ecma.Machine KernelTest Dates
open EcmaEngine.ListCorrect (makesList_of)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-- A program has the steps of ES2026 for these operations. -/
def HasPoints (P : Machine.Program) : Prop := ∀ a ∈ pointing, P.def? a = (Es2026.def? a).map Def.plain

theorem HasPoints.fetch (has : HasPoints P) {a : AlgId} (ha : a ∈ pointing) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has a ha) pc

/-! ## The first code point -/

/-- Whether a code unit is a leading surrogate, and whether it is a trailing one, as `Prim.codePointsOf` asks. -/
def isLeading (u : Nat) : Bool := Nat.beq (Nat.div u 1024) 54
def isTrailing (u : Nat) : Bool := Nat.beq (Nat.div u 1024) 55

/-- Whether these code units begin with the two halves of a code point. -/
def isPair : List Nat → Bool
  | u :: v :: _ => isLeading u && isTrailing v
  | _ => false

/-- The first code point of these code units, and how many of them it is. -/
def pointOf (u : Nat) (us : List Nat) : Nat × Nat :=
  match us with
  | [] => (u, 1)
  | v :: _ => match isLeading u && isTrailing v with
    | true => ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000, 2)
    | false => (u, 1)

theorem pointOf_two (u v : Nat) (vs : List Nat) : pointOf u (v :: vs) = match isLeading u && isTrailing v with
    | true => ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000, 2)
    | false => (u, 1) := rfl

theorem codePointsOf_first (u : Nat) (us : List Nat) : Prim.codePointsOf (u :: us) = (pointOf u us).1 :: Prim.codePointsOf ((u :: us).drop (pointOf u us).2) := by
  cases us with
  | nil => rfl
  | cons v vs =>
    conv => lhs; unfold Prim.codePointsOf
    rw [pointOf_two]
    change (match isLeading u && isTrailing v with | true => _ | false => _) = _
    cases isLeading u && isTrailing v <;> rfl

theorem indexOfPoint_first (u : Nat) (us : List Nat) (k done : Nat) : indexOfPoint (k + 1) (u :: us) done = indexOfPoint k ((u :: us).drop (pointOf u us).2) (done + (pointOf u us).2) := by
  cases us with
  | nil => cases k <;> rfl
  | cons v vs =>
    conv => lhs; unfold indexOfPoint
    rw [pointOf_two]
    change (match isLeading u && isTrailing v with | true => _ | false => _) = _
    cases isLeading u && isTrailing v <;> rfl

theorem pointOf_takes (u : Nat) (us : List Nat) : 0 < (pointOf u us).2 ∧ (pointOf u us).2 ≤ (u :: us).length := by
  unfold pointOf
  split
  · exact ⟨Nat.one_pos, by simp⟩
  · split
    · exact ⟨Nat.two_pos, by simp⟩
    · exact ⟨Nat.one_pos, by simp⟩

/-- "_x_ is a leading surrogate" and "a trailing surrogate" (§6.1.4) -/
theorem leading_is (E : Env M) (u : Nat) : isA E σ (.kind .leadingSurrogate) (Prim.nat u) = isLeading u := by
  show (Nat.ble 0xD800 u && Nat.ble u 0xDBFF) = Nat.beq (u / 1024) 54
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.beq_eq]; omega

theorem trailing_is (E : Env M) (u : Nat) : isA E σ (.kind .trailingSurrogate) (Prim.nat u) = isTrailing u := by
  show (Nat.ble 0xDC00 u && Nat.ble u 0xDFFF) = Nat.beq (u / 1024) 55
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.beq_eq]; omega

theorem test_unit {E : Env M} {L : Locals M} {x u : Nat} {t : Notation.Ty} {b : Bool} (hx : local? L x = Prim.nat u) (hb : isA E σ t (Prim.nat u) = b) : test E L (.isA (.var x) t) σ = .ok b σ := by
  show isAOf E t (readLocal (local? L x) σ) = _
  rw [hx]
  show Res.ok (isA E σ t (Prim.nat u)) σ = _
  rw [hb]

section
variable (has : HasPoints P)
include has

/-- UTF16SurrogatePairToCodePoint (§11.1.3) -/
theorem pair {u v : Nat} (hu : isLeading u = true) (hv : isTrailing v = true) : YieldsIn P σ n%"UTF16SurrogatePairToCodePoint" [Prim.nat u, Prim.nat v] fun x σ' =>
    x = Prim.nat ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"UTF16SurrogatePairToCodePoint") (by decide)
  have lu : 55296 ≤ u := by have := Nat.eq_of_beq_eq_true hu; change u / 1024 = 54 at this; omega
  have lv : 56320 ≤ v := by have := Nat.eq_of_beq_eq_true hv; change v / 1024 = 55 at this; omega
  refine ⟨_, has n%"UTF16SurrogatePairToCodePoint" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) (test_unit rfl ((leading_is E u).trans hu))
    (fun _ => test_unit rfl ((trailing_is E v).trans hv)) nofun) (.eval (at_ 1) (v := Prim.nat ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000)) (fun E _ => ?_) (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, rfl⟩))⟩
  have : (((u : Int) - 55296) * 1024 + ((v : Int) - 56320) + 65536) = (((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000 : Nat) : Int) := by omega
  exact (eval_add (eval_add (eval_mul (b := 1024) (eval_sub (a := u) (b := 55296) rfl rfl) rfl) (eval_sub (a := v) (b := 56320) rfl rfl)) (b := 65536) rfl).trans (congrArg (fun n : Int => Res.ok (int n) σ) this)

/-- CodePointAt (§11.1.4) -/
theorem point_at {s : M.Str} {i u : Nat} {us : List Nat} (h : (M.strUnits s).drop i = u :: us) : YieldsIn P σ n%"CodePointAt" [.str s, Prim.nat i] fun v σ' =>
    Keeps σ σ' ∧ ∃ r, v = .record r ∧ M.field σ' r n%"CodePoint" = Prim.nat (pointOf u us).1 ∧ M.field σ' r n%"CodeUnitCount" = Prim.nat (pointOf u us).2 := by
  have at_ := has.fetch (a := n%"CodePointAt") (by decide)
  have size := congrArg List.length h
  rw [List.length_drop, List.length_cons] at size
  have there : (M.strUnits s)[i]? = some u := by rw [← List.head?_drop, h]; rfl
  have next : (M.strUnits s)[i + 1]? = us.head? := by rw [← List.head?_drop, ← List.drop_drop, h]; rfl
  -- the record that the steps end with
  have made {τ : M.Store} (hk : Keeps σ τ) (c m : Nat) (b : Bool) (hc : (pointOf u us) = (c, m)) :
      let fs : List (Name × Value M) := [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"].zip [Prim.nat c, Prim.nat m, .bool b]
      Keeps σ (M.alloc τ n%"Record" fs).2 ∧ ∃ r, (Val.record (M.alloc τ n%"Record" fs).1 : Value M) = .record r ∧ M.field (M.alloc τ n%"Record" fs).2 r n%"CodePoint" = Prim.nat (pointOf u us).1 ∧
        M.field (M.alloc τ n%"Record" fs).2 r n%"CodeUnitCount" = Prim.nat (pointOf u us).2 := by
    rw [hc]
    exact ⟨hk.trans (.alloc _ _ _), _, rfl, field_new (names := [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"]) (vs := [Prim.nat c, Prim.nat m, .bool b]) (by decide) (Nat.le_refl 3) _,
      field_new (names := [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"]) (vs := [Prim.nat c, Prim.nat m, .bool b]) (by decide) (Nat.le_refl 3) _⟩
  have record (E : Env M) (L : Locals M) (c m : Nat) (b : Bool) (h4 : local? L 4 = Prim.nat c) : eval E L (.record n%"Record" [n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"]
      [.var 4, .lit (.math m 1), .lit (.bool b)]) σ = .ok (.record (M.alloc σ n%"Record" ([n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"].zip [Prim.nat c, Prim.nat m, .bool b])).1)
        (M.alloc σ n%"Record" ([n%"CodePoint", n%"CodeUnitCount", n%"IsUnpairedSurrogate"].zip [Prim.nat c, Prim.nat m, .bool b])).2 := by
    refine eval_record rfl ?_
    show andThen _ (readLocal (local? L 4) σ) = _
    rw [h4]; rfl
  have second {E : Env M} {L : Locals M} (h1 : local? L 1 = Prim.nat i) : eval E L (.prim .add [.var 1, .lit (.math 1 1)]) σ = .ok (int ((i : Int) + 1)) σ := eval_add (eval_var h1 nofun) rfl
  refine ⟨_, has n%"CodePointAt" (by decide), rfl, rfl, .eval (at_ 0) (v := Prim.nat (M.strLength s)) (fun E _ => rfl) (.assert (at_ 1) (fun E _ => ?_) ?_)⟩
  · refine test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) ?_ (fun _ => ?_) nofun
    · exact (test_compare .ge (a := i) (b := 0) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by omega)))
    · exact (test_compare .lt (a := i) (b := M.strLength s) rfl rfl).trans (congrArg (Res.ok · σ) (decide_eq_true (by rw [M.laws.strLength_eq]; omega)))
  refine .eval (at_ 2) (v := Prim.nat u) (σ' := σ) (fun E _ => ?_) (.eval (at_ 3) (v := Prim.nat u) (σ' := σ) (fun E _ => rfl) ?_)
  · show (match M.strUnit s i with | some u => Prim.pure (Prim.nat u) σ | none => _) = _
    rw [M.laws.strUnit_eq, there]; rfl
  -- a code unit that is no half
  refine .branch (at_ 4) (b := !(isLeading u || isTrailing u)) (fun E _ => test_not (test_unit rfl ?_)) (fun hu => .ret (at_ 5) (fun E _ => record E _ u 1 false rfl) (made (.refl σ) u 1 false ?_)) fun hu => ?_
  · rw [← leading_is (σ := σ) E u, ← trailing_is (σ := σ) E u]
    show (match isA E σ (.kind .leadingSurrogate) (Prim.nat u) with | true => true | false => match isA E σ (.kind .trailingSurrogate) (Prim.nat u) with | true => true | false => false) = _
    cases isA E σ (.kind .leadingSurrogate) (Prim.nat u) <;> cases isA E σ (.kind .trailingSurrogate) (Prim.nat u) <;> rfl
  · rw [Bool.not_eq_true', Bool.or_eq_false_iff] at hu
    unfold pointOf; split <;> simp only [hu.1, Bool.false_and]
  rw [Bool.not_eq_false'] at hu
  -- a trailing one, or a leading one at the end
  refine .branch (at_ 6) (b := isTrailing u || decide (us = [])) (fun E _ => test_or (test_unit rfl (trailing_is E u)) ?_) (fun hu' => .ret (at_ 7) (fun E _ => record E _ u 1 true rfl)
    (made (.refl σ) u 1 true ?_)) fun hu' => ?_
  · refine (test_compare .eq (a := (i : Int) + 1) (b := M.strLength s) (second rfl) rfl).trans (congrArg (Res.ok · σ) ?_)
    rw [M.laws.strLength_eq, decide_eq_decide, ← List.length_eq_zero_iff]; omega
  · unfold pointOf
    rw [Bool.or_eq_true] at hu'
    rcases hu' with ht | he
    · have hl : isLeading u = false := by
        rw [← Bool.not_eq_true]; intro hl
        have := Nat.eq_of_beq_eq_true hl; have := Nat.eq_of_beq_eq_true ht; omega
      split <;> simp only [hl, Bool.false_and]
    · rw [of_decide_eq_true he]
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hu'
  have lead : isLeading u = true := by rw [hu'.1, Bool.or_false] at hu; exact hu
  obtain ⟨v, vs, rfl⟩ : ∃ v vs, us = v :: vs := by cases us with
    | nil => exact absurd rfl hu'.2
    | cons v vs => exact ⟨v, vs, rfl⟩
  refine .eval (at_ 8) (v := Prim.nat v) (σ' := σ) (fun E _ => ?_) (.branch (at_ 9) (b := !isTrailing v) (fun E _ => test_not (test_unit rfl (trailing_is E v))) (fun hv => .ret (at_ 10)
    (fun E _ => record E _ u 1 true rfl) (made (.refl σ) u 1 true ?_)) fun hv => ?_)
  · refine (eval_prim (vs := [.str s, int ((i : Int) + 1)]) (evalArgs_one rfl (evalArgs_one (second rfl) rfl))).trans ?_
    show (match M.strUnit s (i + 1) with | some u => Prim.pure (Prim.nat u) σ | none => _) = _
    rw [M.laws.strUnit_eq, next]; rfl
  · rw [Bool.not_eq_true'] at hv
    unfold pointOf; simp only [hv, Bool.and_false]
  rw [Bool.not_eq_false'] at hv
  refine .gives (at_ 11) (.inl (silent_of (has n%"UTF16SurrogatePairToCodePoint" (by decide)) (by decide +kernel))) (vs := [Prim.nat u, Prim.nat v]) (fun E _ => rfl) (pair has lead hv) fun x σ₁ ⟨e, k⟩ => ?_
  subst e; subst k
  refine .ret (at_ 12) (fun E _ => record E _ _ 2 false rfl) (made (.refl σ₁) _ 2 false ?_)
  unfold pointOf; simp only [lead, hv, Bool.and_true]

/-! ## All of them (§11.1.5) -/

/-- The loop of StringToCodePoints: the List `r` has the code points before the code unit `i`. Nothing was at `r` in the store `σ₀` that it began with. -/
theorem points_loop {σ₀ : M.Store} {s : M.Str} {r : Ref} (new : M.contents σ₀ r = .none M.toSorts) : ∀ (left i : Nat) (σ : M.Store) (L : Locals M) (done : List Nat),
    (M.strUnits s).length ≤ i + left → i ≤ (M.strUnits s).length → Keeps σ₀ σ → M.contents σ r = listOf (done.map Prim.nat) → L.size = 6 → local? L 0 = .str s → local? L 1 = .list r →
    local? L 2 = Prim.nat (M.strLength s) → local? L 3 = Prim.nat i →
    Yields P σ n%"StringToCodePoints" 3 L fun v σ' => Keeps σ₀ σ' ∧ v = .list r ∧ M.contents σ' r = listOf ((done ++ Prim.codePointsOf ((M.strUnits s).drop i)).map Prim.nat)
  | left, i, σ, L, done, hi, hle, hk, he, hs, h0, h1, h2, h3 => by
    have at_ := has.fetch (a := n%"StringToCodePoints") (by decide)
    have asks : ∀ E : Env M, test E L (.compare .lt (.var 3) (.var 2)) σ = .ok (decide (i < (M.strUnits s).length)) σ := fun E =>
      (test_compare .lt (a := i) (b := M.strLength s) (eval_var h3 nofun) (eval_var h2 nofun)).trans (congrArg (Res.ok · σ) (by rw [M.laws.strLength_eq, decide_eq_decide]; omega))
    by_cases less : i < (M.strUnits s).length
    case neg =>
      refine .no (at_ 3) (fun E _ => (asks E).trans (by rw [decide_eq_false less])) (.ret (at_ 8) (fun E _ => eval_var h1 nofun) ⟨hk, rfl, ?_⟩)
      rw [he, List.drop_eq_nil_of_le (by omega)]; exact congrArg (fun ps => listOf (List.map Prim.nat ps)) (List.append_nil _).symm
    obtain ⟨left, rfl⟩ : ∃ n, left = n + 1 := ⟨left - 1, by omega⟩
    obtain ⟨u, us, hd⟩ : ∃ u us, (M.strUnits s).drop i = u :: us := by
      cases hd : (M.strUnits s).drop i with
      | nil => have := List.drop_eq_nil_iff.1 hd; omega
      | cons u us => exact ⟨u, us, rfl⟩
    obtain ⟨hpos, hfit⟩ := pointOf_takes u us
    have size := congrArg List.length hd
    rw [List.length_drop] at size
    refine .yes (at_ 3) (fun E _ => (asks E).trans (by rw [decide_eq_true less])) (.gives (at_ 4) (.inl (silent_of (has n%"CodePointAt" (by decide)) (by decide +kernel))) (vs := [.str s, Prim.nat i]) (fun E _ => ?_) (point_at has hd) fun v σ₁ ⟨hk₁, d, e, hc, hn⟩ => ?_)
    · show prependTo (local? L 0) (prependTo (local? L 3) (.ok [] σ)) = _
      rw [h0, h3]; rfl
    subst e
    generalize hp : pointOf u us = p at hc hn hpos hfit
    obtain ⟨c, n⟩ := p
    simp only at hc hn hpos hfit
    have hr : M.kind σ r ≠ none := by rw [show M.kind σ r = _ from congrArg Contents.kind he]; exact nofun
    have old : M.contents σ r ≠ .none M.toSorts := fun e => hr (congrArg Contents.kind e)
    have same := hk₁ r old
    have hr₁ : M.kind σ₁ r ≠ none := by rw [show M.kind σ₁ r = M.kind σ r from congrArg Contents.kind same]; exact hr
    have pushed := M.laws.push_eq σ₁ r (Prim.nat c) hr₁
    have at_r : M.contents (M.push σ₁ r (Prim.nat c)) r = { M.contents σ₁ r with elems := M.elems σ₁ r ++ [Prim.nat c] } := by
      rw [pushed r, ite_eq_left rfl]
    have h1' : local? (setLocal L 4 (.record d)) 1 = .list r := (local?_apart _ (by decide)).trans h1
    have h4 : local? (setLocal L 4 (.record d)) 4 = .record d := local?_same _ (by rw [hs]; decide)
    refine .act (at_ 5) nofun (vs := [Prim.nat c, .list r]) (σ' := M.push σ₁ r (Prim.nat c)) (fun E _ => ?_) (fun E _ _ => rfl) ?_
    · refine evalArgs_one (eval_field (eval_var h4 nofun) hc nofun) ?_
      show prependTo (local? (setLocal L 4 (.record d)) 1) (.ok [] σ₁) = _
      rw [h1']; rfl
    have hd' : M.field (M.push σ₁ r (Prim.nat c)) d n%"CodeUnitCount" = Prim.nat n := by
      have : M.fields (M.push σ₁ r (Prim.nat c)) d = M.fields σ₁ d := by
        show (M.contents _ d).fields = _
        rw [pushed d]; split
        · next e => subst e; rfl
        · rfl
      rw [M.laws.fields_eq, this, ← M.laws.fields_eq]; exact hn
    refine .eval (at_ 6) (v := Prim.nat (i + n)) (σ' := M.push σ₁ r (Prim.nat c)) (fun E _ => ?_) (.loop (at_ 7) ?_)
    · exact eval_add (a := i) (b := n) (eval_var ((local?_apart _ (by decide)).trans h3) nofun) (eval_field (eval_var h4 nofun) hd' nofun)
    have rest : Prim.codePointsOf ((M.strUnits s).drop i) = c :: Prim.codePointsOf ((M.strUnits s).drop (i + n)) := by rw [← List.drop_drop, hd, codePointsOf_first, hp]
    rw [rest, show done ++ c :: Prim.codePointsOf ((M.strUnits s).drop (i + n)) = done ++ [c] ++ Prim.codePointsOf ((M.strUnits s).drop (i + n)) by simp]
    refine points_loop new left (i + n) _ _ (done ++ [c]) (by omega) (by omega) ?_ ?_ (by rw [size_setLocal, size_setLocal, hs]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pushed x, ite_eq_right (by rintro rfl; exact hx new)]
      exact (hk.trans hk₁) x hx
    · rw [at_r, show M.elems σ₁ r = M.elems σ r from congrArg Contents.elems same, show M.elems σ r = _ from congrArg Contents.elems he, same, he, List.map_append]; rfl
    · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h0)
    · exact (local?_apart _ (by decide)).trans h1'
    · exact (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h2)
    · exact local?_same _ (by rw [size_setLocal, hs]; decide)

theorem points_of (s : M.Str) :
    YieldsIn P σ n%"StringToCodePoints" [.str s] fun v σ' => Keeps σ σ' ∧ ∃ r, v = .list r ∧ M.contents σ r = .none M.toSorts ∧ M.contents σ' r = listOf ((Prim.codePointsOf (M.strUnits s)).map Prim.nat) := by
  have at_ := has.fetch (a := n%"StringToCodePoints") (by decide)
  obtain ⟨r, σ₁, h₁, l₁⟩ := newList_makes σ ([] : List (Value M))
  refine ⟨_, has n%"StringToCodePoints" (by decide), rfl, rfl, .eval (at_ 0) (v := .list r) (σ' := σ₁) (fun E _ => h₁) (.eval (at_ 1) (v := Prim.nat (M.strLength s)) (fun E _ => rfl)
    (.eval (at_ 2) (v := Prim.nat 0) (fun E _ => rfl) ?_))⟩
  exact (points_loop has l₁.1 _ 0 σ₁ _ [] (Nat.le_add_left _ _) (Nat.zero_le _) (.list l₁) ((l₁.2 r).trans (ite_eq_left rfl)) rfl rfl rfl rfl rfl).imp
    fun v σ' ⟨hk, e, hl⟩ => ⟨hk, r, e, l₁.1, hl⟩

/-! ## Up to one of them (§22.2.7.5) -/

theorem index_loop {σ₀ : M.Store} {s : M.Str} : ∀ (left i k : Nat) {count : Nat} (σ : M.Store) (L : Locals M), (M.strUnits s).length ≤ i + left → i ≤ (M.strUnits s).length → Keeps σ₀ σ →
    L.size = 7 → local? L 0 = .str s → local? L 1 = Prim.nat (k + count) → local? L 2 = Prim.nat (M.strLength s) → local? L 3 = Prim.nat i → local? L 4 = Prim.nat k →
    Yields P σ n%"GetStringIndex" 5 L fun v σ' => Keeps σ₀ σ' ∧ v = Prim.nat (indexOfPoint count ((M.strUnits s).drop i) i)
  | left, i, k, count, σ, L, hi, hle, hk, hs, h0, h1, h2, h3, h4 => by
    have at_ := has.fetch (a := n%"GetStringIndex") (by decide)
    have asks : ∀ E : Env M, test E L (.compare .lt (.var 3) (.var 2)) σ = .ok (decide (i < (M.strUnits s).length)) σ := fun E =>
      (test_compare .lt (a := i) (b := M.strLength s) (eval_var h3 nofun) (eval_var h2 nofun)).trans (congrArg (Res.ok · σ) (by rw [M.laws.strLength_eq, decide_eq_decide]; omega))
    by_cases less : i < (M.strUnits s).length
    case neg =>
      refine .no (at_ 5) (fun E _ => (asks E).trans (by rw [decide_eq_false less])) (.ret (at_ 12) (fun E _ => eval_var h2 nofun) ⟨hk, ?_⟩)
      rw [List.drop_eq_nil_of_le (by omega), M.laws.strLength_eq, show i = (M.strUnits s).length by omega]
      cases count <;> rfl
    obtain ⟨left, rfl⟩ : ∃ n, left = n + 1 := ⟨left - 1, by omega⟩
    refine .yes (at_ 5) (fun E _ => (asks E).trans (by rw [decide_eq_true less])) ?_
    have equal : ∀ E : Env M, test E L (.compare .eq (.var 4) (.var 1)) σ = .ok (decide (count = 0)) σ := fun E =>
      (test_compare .eq (a := k) (b := (k + count : Nat)) (eval_var h4 nofun) (eval_var h1 nofun)).trans (congrArg (Res.ok · σ) (by rw [decide_eq_decide]; omega))
    cases count with
    | zero => exact .yes (at_ 6) (fun E _ => equal E) (.ret (at_ 7) (fun E _ => eval_var h3 nofun) ⟨hk, by unfold indexOfPoint; rfl⟩)
    | succ count =>
    refine .no (at_ 6) (fun E _ => equal E) ?_
    obtain ⟨u, us, hd⟩ : ∃ u us, (M.strUnits s).drop i = u :: us := by
      cases hd : (M.strUnits s).drop i with
      | nil => have := List.drop_eq_nil_iff.1 hd; omega
      | cons u us => exact ⟨u, us, rfl⟩
    obtain ⟨hpos, hfit⟩ := pointOf_takes u us
    have size := congrArg List.length hd
    rw [List.length_drop] at size
    refine .gives (at_ 8) (.inl (silent_of (has n%"CodePointAt" (by decide)) (by decide +kernel))) (vs := [.str s, Prim.nat i]) (fun E _ => ?_) (point_at has hd) fun v σ₁ ⟨hk₁, d, e, _, hn⟩ => ?_
    · show prependTo (local? L 0) (prependTo (local? L 3) (.ok [] σ)) = _
      rw [h0, h3]; rfl
    subst e
    have rest : indexOfPoint (count + 1) ((M.strUnits s).drop i) i = indexOfPoint count ((M.strUnits s).drop (i + (pointOf u us).2)) (i + (pointOf u us).2) := by
      rw [← List.drop_drop, hd, indexOfPoint_first]
    rw [rest]
    generalize hp : pointOf u us = p at hn hpos hfit
    obtain ⟨c, n⟩ := p
    simp only at hn hpos hfit ⊢
    have h5 : local? (setLocal L 5 (.record d)) 5 = .record d := local?_same _ (by rw [hs]; decide)
    refine .eval (at_ 9) (v := Prim.nat (i + n)) (fun E _ => eval_add (a := i) (b := n) (eval_var ((local?_apart _ (by decide)).trans h3) nofun) (eval_field (eval_var h5 nofun) hn nofun)) ?_
    refine .eval (at_ 10) (v := Prim.nat (k + 1)) (fun E _ => eval_add (a := k) (b := 1) (eval_var (by locals) nofun) rfl) (.loop (at_ 11) ?_)
    refine index_loop left (i + n) (k + 1) σ₁ _ (by omega) (by omega) (hk.trans hk₁) (by rw [size_setLocal, size_setLocal, size_setLocal, hs]) (by locals) ?_ (by locals) ?_ ?_
    · refine (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans (h1.trans ?_)))
      rw [show k + (count + 1) = k + 1 + count by omega]
    · exact (local?_apart _ (by decide)).trans (local?_same _ (by rw [size_setLocal, hs]; decide))
    · exact local?_same _ (by rw [size_setLocal, size_setLocal, hs]; decide)

theorem index_of (s : M.Str) (count : Nat) :
    YieldsIn P σ n%"GetStringIndex" [.str s, Prim.nat count] fun v σ' => Keeps σ σ' ∧ v = Prim.nat (indexOfPoint count (M.strUnits s) 0) := by
  have at_ := has.fetch (a := n%"GetStringIndex") (by decide)
  have empty : M.strUnits (M.strLit u%"") = [] := M.laws.strUnits_lit _
  refine ⟨_, has n%"GetStringIndex" (by decide), rfl, rfl, .branch (at_ 0) (b := M.strIs s (M.strLit u%"")) (fun E _ => test_is (v := .str s) (w := .str (M.strLit u%"")) rfl rfl)
    (fun h => .ret (at_ 1) (v := Prim.nat 0) (fun E _ => rfl) ⟨.refl _, ?_⟩) fun _ => ?_⟩
  · rw [M.laws.strIs_iff, empty] at h
    rw [h]; cases count <;> rfl
  refine .eval (at_ 2) (v := Prim.nat (M.strLength s)) (fun E _ => rfl) (.eval (at_ 3) (v := Prim.nat 0) (fun E _ => rfl) (.eval (at_ 4) (v := Prim.nat 0) (fun E _ => rfl) ?_))
  refine index_loop has _ 0 0 σ _ (Nat.le_add_left _ _) (Nat.zero_le _) (.refl _) rfl rfl ?_ rfl rfl rfl
  show _ = Prim.nat (0 + count)
  rw [Nat.zero_add]; rfl

/-! ## What the functions answer -/

/-- spec 011 FR4, spec 002 FR3 (§11.1.5): StringToCodePoints returns a new List of the code points. -/
theorem points_are_the_steps {P' : Machine.Program} {vs : List (Value M)} {v : Value M} (ha : Shortcut.codePoints.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"StringToCodePoints" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next s =>
    split at ha
    case h_2 => cases ha
    cases ha
    refine EndsIn.steps ((points_of has s).endsIn.imp fun w σ₁ ⟨hk, r, e, new, hr⟩ => ?_)
    subst e
    have made := makesList_of (σ := σ) (M.laws.setElems_eq _ _ ((Prim.codePointsOf (M.strUnits s)).map Prim.nat))
    refine .list made.1 new ((made.2 _).trans (ite_eq_left rfl)) hr (fun e he x hx => ?_) (fun x hx => (made.2 x).trans (ite_eq_right hx)) hk
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
    exact absurd hx List.not_mem_nil
  · cases ha

/-- spec 011 FR4, spec 002 FR3 (§22.2.7.5): GetStringIndex returns the code unit with which that code point begins. -/
theorem indices_are_the_steps {P' : Machine.Program} {vs : List (Value M)} {v : Value M} (ha : Shortcut.stringIndex.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"GetStringIndex" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next s n =>
    split at ha
    case h_2 => cases ha
    cases ha
    refine EndsIn.steps ((index_of has s n).endsIn.imp fun w σ₁ ⟨hk, e⟩ => ?_)
    subst e
    exact .alone rfl hk
  · cases ha
end

end EcmaEngine.ShortcutCorrect.Points
