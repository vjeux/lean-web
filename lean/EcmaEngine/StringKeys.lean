import EcmaEngine.Reads
import EcmaEngine.Strings

/-!
# The keys of String objects (§10.4.3.3)

The [[OwnPropertyKeys]] of a String object makes a text of each index of its String, and puts the keys that are in the store behind them.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest Ecma.Terms

variable {M : Model} {P : Machine.Program} {a : AlgId} {L : Locals M} {σ σ' : M.Store}

/-! ## The keys of a String object (§10.4.3.3) -/

/-- The key that is the text of an index, as Number::toString writes it. -/
def textOf (M : Model) (i : Nat) : M.Str := (textOfNumber (M := M) (M.numOf (.int i))).getD (M.strLit u%"")

theorem textOf_integer (hr : ReadsNumbers P) (hi : ReadsIndices M P) {i : Nat} (h : i < 9007199254740992) : Writes P (.num (M.numOf (.int i)) : Value M) (.str (textOf M i)) ∧ Prim.integerIndex? (textOf M i) = some i := by
  obtain ⟨s, hs, hd⟩ := index_text (M := M) h hi.room
  obtain ⟨s', hw, hx⟩ := writes_integer (M := M) hr hi h
  have : textOf M i = s := by unfold textOf; rw [hs]; rfl
  rw [this]
  obtain rfl : s' = s := M.laws.strUnits_inj _ _ (IsDecimal.unique (integerIndex_iff.1 hx).1 hd)
  exact ⟨hw, hx⟩

theorem textOf_is (hr : ReadsNumbers P) (hi : ReadsIndices M P) {i : Nat} (h : i < 4294967295) : Writes P (.num (M.numOf (.int i)) : Value M) (.str (textOf M i)) ∧ Prim.arrayIndex? (textOf M i) = some i :=
  have := textOf_integer hr hi (Nat.lt_trans h (by decide))
  ⟨this.1, array_integer.2 ⟨this.2, h⟩⟩

/-- A text with this index is that one. -/
theorem textOf_unique (hr : ReadsNumbers P) (hi : ReadsIndices M P) {i : Nat} (h : i < 4294967295) {t : M.Str} (ht : Prim.arrayIndex? t = some i) : t = textOf M i :=
  M.laws.strUnits_inj _ _ (IsDecimal.unique (arrayIndex_iff.1 ht).1 (arrayIndex_iff.1 (textOf_is hr hi h).2).1)

section
variable {H : HostOps M} (s : Setting M P H) {σ₀ : M.Store} {L₀ : Locals M}
include s

/-- ToIntegerOrInfinity (§7.1.5) of an array index. -/
theorem toIntegerOrInfinity_returns (hl : PassesOn P H (specs P) n%"ToIntegerOrInfinity") : ReturnsWell P H (specs P) n%"ToIntegerOrInfinity" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ToIntegerOrInfinity") (by decide)
  by_cases hv : ReadsNumbers P ∧ ReadsIndices M P ∧ ∃ (t : M.Str) (i : Nat), v = .str t ∧ Prim.arrayIndex? t = some i
  case neg => exact .anything fun r σ' => s.post (a := n%"ToIntegerOrInfinity") (by decide) rfl rfl fun _ _ _ h₁ h₂ t i e ht => absurd ⟨h₁, h₂, t, i, (List.cons.inj e).1, ht⟩ hv
  obtain ⟨hr, hi, t, i, rfl, ht⟩ := hv
  have hlt := (arrayIndex_iff.1 ht).2
  have post_ {r : Value M} {σ' : M.Store} (hk : Keeps σ₀ σ') (h : ∀ x y, r = .completion n%"normal" x y → x = Prim.nat i) : (specs P).post n%"ToIntegerOrInfinity" (initialLocals [.str t] 3) σ₀ r σ' :=
    s.post (a := n%"ToIntegerOrInfinity") (by decide) rfl rfl fun x y e _ _ t' i' e' ht' => by
      cases e'
      rw [ht] at ht'; cases ht'
      exact ⟨h x y e, hk⟩
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c y e => ?_) fun t u x e ht => .inr (s.post (a := n%"ToIntegerOrInfinity") (by decide) rfl rfl fun x' y' e' => by rw [e] at e'; injection e' with e' _ _; exact absurd e' ht)
  subst e
  obtain ⟨hx, hk⟩ : Reads P t c ∧ Keeps σ₀ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => (show numbers P _ _ _ _ from h c y rfl).2 hr t rfl
  obtain rfl := reads_integer hr hi (array_integer.1 ht).1 hx
  have hv : M.numView (M.numOf (.int i)) = .real (i : Rat) := Dates.view_int (int_small (Nat.lt_trans hlt (by decide)))
  have hm : M.numMath (M.numOf (.int i)) = some (.int i) := Dates.math_int (int_small (Nat.lt_trans hlt (by decide)))
  have view {y : M.Number} {v : NumberView} (hy : M.numView y = v) (hn : NumberView.real (i : Rat) ≠ v) : M.numIs (M.numOf (.int i)) y = false := by
    rw [← Bool.not_eq_true, M.laws.numIs_iff, hv, hy]; exact hn
  let L : Locals M := setLocal (setLocal (initialLocals [.str t] 3) 2 (.completion n%"normal" (.num (M.numOf (.int i))) y)) 1 (.num (M.numOf (.int i)))
  refine .branch s.answers (at_ 2) (fun E σ₂ _ hb => ?_) fun E σ₂ _ hb => ?_
  · -- it is zero
    have hz : (M.numIs (M.numOf (.int i)) M.numNaN || (M.numIs (M.numOf (.int i)) (M.numOf (.int 0)) || (M.numIs (M.numOf (.int i)) M.numNegZero || false))) = true := by
      have hb : Res.ok (isAmong (.num (M.numOf (.int i))) [.num M.numNaN, .num (M.numOf (.int 0)), .num M.numNegZero]) σ₁ = .ok true σ₂ := hb
      injection hb with hb
      rw [isAmong_eq] at hb; exact hb
    obtain rfl : σ₂ = σ₁ := by have hb : Res.ok _ σ₁ = Res.ok true σ₂ := hb; injection hb with _ hb; exact hb.symm
    rw [view M.laws.numView_nan nofun, view M.laws.numView_negZero nofun, Bool.false_or, Bool.or_false, Bool.or_false, M.laws.numIs_iff, hv, Dates.view_int (n := 0) (by decide)] at hz
    have h0 : i = 0 := by injection hz with hz; exact Rat.natCast_inj.1 hz
    subst h0
    refine .gives (at_ 3) rfl fun _ r _ he _ _ => post_ hk fun x y e => ?_
    subst e
    have he : toCompletion (.ok (Prim.int 0) σ₂) = .ok (.completion n%"normal" x y) σ₂ := he
    cases he; rfl
  · obtain rfl : σ₂ = σ₁ := by have hb : Res.ok _ σ₁ = Res.ok false σ₂ := hb; injection hb with _ hb; exact hb.symm
    refine .no s.answers (at_ 4) (fun E _ => ?_) (.no s.answers (at_ 6) (fun E _ => ?_) (.ret (at_ 8) fun E r σ₃ _ he _ _ => ?_))
    · show Res.ok (M.numIs (M.numOf (.int i)) (M.numOf .posInf)) σ₂ = _
      rw [view M.laws.numView_of_inf.1 nofun]
    · show Res.ok (M.numIs (M.numOf (.int i)) (M.numOf .negInf)) σ₂ = _
      rw [view M.laws.numView_of_inf.2 nofun]
    · have hy (L : Locals M) (h1 : local? L 1 = .num (M.numOf (.int i))) : Machine.eval E L (.asCompletion (.prim .truncate [.prim .toMath [.var 1]])) σ₂ = .ok (.normal (Prim.nat i)) σ₂ := by
        have h₁ : Machine.eval E L (.prim .toMath [.var 1]) σ₂ = .ok (Prim.nat i) σ₂ := by
          show runPrim .toMath E (prependTo (local? L 1) (.ok [] σ₂)) = _
          rw [h1]
          show Prim.defined (M.numMath (M.numOf (.int i))) σ₂ = _
          rw [hm]; rfl
        show toCompletion (Machine.eval E L (.prim .truncate [.prim .toMath [.var 1]]) σ₂) = _
        rw [Dates.eval_prim (vs := [Prim.nat i]) (Dates.evalArgs_one h₁ rfl)]
        rfl
      rw [hy _ rfl] at he
      cases he
      exact post_ hk fun x y e => by cases e; rfl

/-! ### The loops of [[OwnPropertyKeys]] -/

/-- What the loops don't write: the object, the List of keys, the String and its length. -/
structure Listing (L : Locals M) (o l : Ref) (txt : M.Str) : Prop where
  size : L.size = 8
  object : local? L 0 = .obj o
  keys : local? L 1 = .list l
  text : local? L 2 = .str txt
  length : local? L 3 = Prim.nat (M.strLength txt)

omit s in
theorem Listing.set {L : Locals M} {o l : Ref} {txt : M.Str} (h : Listing L o l txt) (i : Nat) (v : Value M) (hi : 4 ≤ i := by decide) : Listing (setLocal L i v) o l txt :=
  ⟨(size_setLocal _ _ _).trans h.size, (local_set (by omega)).trans h.object, (local_set (by omega)).trans h.keys, (local_set (by omega)).trans h.text, (local_set (by omega)).trans h.length⟩

/-- "For each integer _i_ such that 0 ≤ _i_ < _len_, in ascending order, do: Append ! ToString(𝔽(_i_)) to _keys_." (§10.4.3.3, §10.4.5.8), from the line that takes the next integer. `Q` says what the
loop doesn't write. -/
theorem Setting.indices {g : AlgId} {o l : Ref} {p₀ p₁ p₂ p₃ p₄ : Notation.StepPath} {pc x r t c len : Nat} {Q : Locals M → Prop} (hr : ReadsNumbers P) (hi : ReadsIndices M P)
    (h₀ : Machine.fetch P g pc = some ⟨p₀, .next x r 4⟩) (h₁ : Machine.fetch P g (pc + 1) = some ⟨p₁, .call t (.alg n%"ToString") [.prim .toNumber [.var x]]⟩)
    (h₂ : Machine.fetch P g (pc + 2) = some ⟨p₂, .mustBeNormal t (.var t)⟩) (h₃ : Machine.fetch P g (pc + 3) = some ⟨p₃, .act .append [.var t, .var c]⟩) (h₄ : Machine.fetch P g (pc + 4) = some ⟨p₄, .loop 4⟩)
    (hn : o ≠ l) (there : There σ₀ o) (hlen : len ≤ 4294967295) (hxr : x ≠ r) (htr : t ≠ r)
    (hQ : ∀ L, Q L → (∀ i v, i = x ∨ i = r ∨ i = t → Q (setLocal L i v)) ∧ x < L.size ∧ r < L.size ∧ t < L.size ∧ local? L c = .list l)
    (next : ∀ (n : Nat) (b : M.Store) (L : Locals M) σ', Q L → M.kind σ' l ≠ none → M.contents σ' o = M.contents σ₀ o →
      M.elems σ' l = (List.range len).map (fun i => .str (textOf M i)) → FineFor P H (specs P) g False L₀ σ₀ n b (pc + 5) L σ') :
    ∀ (n i m : Nat) (b : M.Store) (L : Locals M) σ, i + m = len → Q L → local? L r = .interval i m false → M.kind σ l ≠ none → M.contents σ o = M.contents σ₀ o →
      M.elems σ l = (List.range i).map (fun i => .str (textOf M i)) → FineFor P H (specs P) g False L₀ σ₀ n b pc L σ := by
  intro n
  induction n with
  | zero => intros; exact trivial
  | succ n ih =>
    intro i m b L σ him hL hrest hk ho he
    refine .next h₀ (fun v rest hv => ?_) fun hv => ?_
    · rw [hrest] at hv
      cases m with
      | zero => cases hv
      | succ m =>
        obtain ⟨rfl, rfl⟩ : v = Prim.nat i ∧ rest = .interval ((i : Int) + 1) m false := by cases hv; exact ⟨rfl, rfl⟩
        have hL₁ := (hQ L hL).1 r (.interval ((i : Int) + 1) m false) (.inr (.inl rfl))
        have hL₂ := (hQ _ hL₁).1 x (Prim.nat i) (.inl rfl)
        have hx : local? (setLocal (setLocal L r (.interval ((i : Int) + 1) m false)) x (Prim.nat i)) x = Prim.nat i := local?_same _ (hQ _ hL₁).2.1
        have hr₂ : local? (setLocal (setLocal L r (.interval ((i : Int) + 1) m false)) x (Prim.nat i)) r = .interval ((i : Int) + 1) m false := (local_set hxr).trans (local?_same _ (hQ _ hL).2.2.1)
        generalize setLocal (setLocal L r (.interval ((i : Int) + 1) m false)) x (Prim.nat i) = K at hL₂ hx hr₂ ⊢
        have hargs (E : Env M) : evalArgs E K [.prim .toNumber [.var x]] σ = .ok [.num (M.numOf (.int i))] σ := by
          refine Dates.evalArgs_one ?_ rfl
          show runPrim .toNumber E (prependTo (local? K x) (.ok [] σ)) = _
          rw [hx]; rfl
        refine s.named h₁ (by decide) rfl rfl rfl rfl hargs fun u σ₁ b₁ _ _ h => ?_
        refine .surely s.answers h₂ (v := u) (local?_same _ (hQ _ hL₂).2.2.2.1) fun w y e => ?_
        subst e
        obtain ⟨hw, hk₁⟩ : Writes P (.num (M.numOf (.int i))) w ∧ Keeps σ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h w y rfl hr _ rfl
        have ht := textOf_is (M := M) hr hi (show i < 4294967295 by omega)
        obtain rfl : w = .str (textOf M i) := writes_one hr.settled rfl hw ht.1 (by obtain ⟨_, rfl⟩ := writes_text hr.settled hw; rfl)
        have hL₃ := (hQ _ hL₂).1 t (.completion n%"normal" (.str (textOf M i)) y) (.inr (.inr rfl))
        have hL₄ := (hQ _ hL₃).1 t (.str (textOf M i)) (.inr (.inr rfl))
        have ht₄ : local? (setLocal (setLocal K t (.completion n%"normal" (.str (textOf M i)) y)) t (.str (textOf M i))) t = .str (textOf M i) := local?_same _ (hQ _ hL₃).2.2.2.1
        have hr₄ : local? (setLocal (setLocal K t (.completion n%"normal" (.str (textOf M i)) y)) t (.str (textOf M i))) r = .interval ((i : Int) + 1) m false := ((local_set htr).trans (local_set htr)).trans hr₂
        generalize setLocal (setLocal K t (.completion n%"normal" (.str (textOf M i)) y)) t (.str (textOf M i)) = K' at hL₄ ht₄ hr₄ ⊢
        refine .acts s.answers h₃ nofun nofun (vs := [.str (textOf M i), .list l]) (fun E => (args_are [t, c]).trans (by rw [List.map, List.map, List.map, ht₄, (hQ _ hL₄).2.2.2.2])) fun E cx σ₂ cx' hr' _ => ?_
        cases hr'
        refine ⟨False.elim, .loop h₄ ?_⟩
        have hc : M.contents σ₁ l = M.contents σ l := hk₁ l (there_of_kind hk)
        have hp := pushed (σ := σ₁) (vs := M.elems σ l) (by rw [show M.kind σ₁ l = M.kind σ l from congrArg Contents.kind hc]; exact hk) (congrArg Contents.elems hc) (.str (textOf M i))
        refine ih (i + 1) m _ K' _ (by omega) hL₄ hr₄ hp.1 ((push_other hn).trans ((hk₁ o (fun e => there (ho.symm.trans e))).trans ho)) ?_
        rw [hp.2, he, List.range_succ, List.map_append]; rfl
    · rw [hrest] at hv
      cases m with
      | zero => exact next _ b L σ hL hk ho (by rw [he, ← him, Nat.add_zero])
      | succ _ => cases hv

/-- Step 6: "For each own property key _P_ of _O_ such that _P_ is an array index and ! ToIntegerOrInfinity(_P_) ≥ _len_, … Append _P_ to _keys_." No index below the length is in the store, so these
are all. -/
theorem behind_keys (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o l : Ref} {txt : M.Str} {ks : List (Value M)} (hn : o ≠ l)
    (next : ∀ (n : Nat) (b : M.Store) (L : Locals M) σ', Listing L o l txt → M.kind σ' l ≠ none → M.contents σ' o = M.contents σ₀ o → M.elems σ' l = ks →
      FineFor P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" False L₀ σ₀ n b 18 L σ') :
    ∀ (n : Nat) (rest done : List (Value M)) (b : M.Store) (L : Locals M) σ, done ++ rest = ks → (∀ v ∈ rest, ∃ (t : M.Str) (i : Nat), v = .str t ∧ Prim.arrayIndex? t = some i ∧ M.strLength txt ≤ i) → Listing L o l txt →
      local? L 6 = .rest rest → M.kind σ l ≠ none → M.contents σ o = M.contents σ₀ o → There σ₀ o → M.elems σ l = done →
      FineFor P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" False L₀ σ₀ n b 11 L σ := by
  have at_ := s.has.fetch (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide)
  intro n
  induction n with
  | zero => intros; exact trivial
  | succ n ih =>
    intro rest done b L σ hks hall hL h6 hk ho there he
    refine .next (at_ 11) (fun v rest' hv => ?_) fun hv => ?_
    · rw [h6] at hv
      cases rest with
      | nil => cases hv
      | cons w rest =>
        cases hv
        obtain ⟨t, i, rfl, ht, hle⟩ := hall _ (.head _)
        have hL₁ := (hL.set 6 (.rest rest)).set 5 (.str t)
        have hargs (E : Env M) : evalArgs E (setLocal (setLocal L 6 (.rest rest)) 5 (.str t)) [.var 5] σ = .ok [.str t] σ := by
          refine (args_are [5]).trans ?_
          show Res.ok [local? (setLocal (setLocal L 6 (.rest rest)) 5 (.str t)) 5] σ = _
          rw [local?_same _ (by rw [size_setLocal, hL.size]; decide)]
        refine s.named (at_ 12) (by decide) rfl rfl rfl rfl hargs fun r σ₁ b₁ _ _ h => ?_
        refine .surely s.answers (at_ 13) (v := r) (local?_same _ (Nat.lt_of_lt_of_eq (by decide) hL₁.size.symm)) fun c y e => ?_
        subst e
        obtain ⟨rfl, hk₁⟩ : c = Prim.nat i ∧ Keeps σ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl hr hi t i rfl ht
        have hL₂ := (hL₁.set 7 (.completion n%"normal" (Prim.nat i) y)).set 7 (Prim.nat i)
        generalize hL' : setLocal (setLocal (setLocal (setLocal L 6 (.rest rest)) 5 (.str t)) 7 (.completion n%"normal" (Prim.nat i) y)) 7 (Prim.nat i) = L' at hL₂
        have h7 : local? L' 7 = Prim.nat i := by rw [← hL']; exact local?_same _ (Nat.lt_of_lt_of_eq (by decide) ((size_setLocal _ _ _).trans hL₁.size).symm)
        have h5 : local? L' 5 = .str t := by
          rw [← hL', local_set (by decide), local_set (by decide)]; exact local?_same _ (by rw [size_setLocal, hL.size]; decide)
        have h6' : local? L' 6 = .rest rest := by
          rw [← hL', local_set (by decide), local_set (by decide), local_set (by decide)]; exact local?_same _ (by rw [hL.size]; decide)
        refine .no s.answers (at_ 14) (fun E _ => ?_) ?_
        · show negate (test E L' (.compare .ge (.var 7) (.var 3)) σ₁) = _
          rw [compare_is (v := Prim.nat i) (w := Prim.nat (M.strLength txt)) (r := true) ?_ ?_ ?_]
          · rfl
          · show readLocal (local? L' 7) σ₁ = _; rw [h7]; rfl
          · show readLocal (local? L' 3) σ₁ = _; rw [hL₂.length]; rfl
          · show Except.ok (!Math.lt (.int i) (.int (M.strLength txt))) = _
            rw [intLt_nat, decide_eq_false (Nat.not_lt.2 hle)]; rfl
        refine .acts s.answers (at_ 16) nofun nofun (vs := [.str t, .list l]) (fun E => (args_are [5, 1]).trans (by show Res.ok [local? L' 5, local? L' 1] σ₁ = _; rw [h5, hL₂.keys])) fun E cx σ₂ cx' hr' _ => ?_
        cases hr'
        refine ⟨False.elim, .loop (at_ 17) ?_⟩
        have hc : M.contents σ₁ l = M.contents σ l := hk₁ l (there_of_kind hk)
        have hp := pushed (σ := σ₁) (vs := M.elems σ l) (by rw [show M.kind σ₁ l = M.kind σ l from congrArg Contents.kind hc]; exact hk) (congrArg Contents.elems hc) (.str t)
        exact ih rest (done ++ [.str t]) _ L' _ (by rw [List.append_assoc]; exact hks) (fun v hv => hall v (.tail _ hv)) hL₂ h6' hp.1 ((push_other hn).trans ((hk₁ o (fun e => there (ho.symm.trans e))).trans ho)) there
          (by rw [hp.2, he])
    · rw [h6] at hv
      cases rest with
      | nil => exact next _ b L σ hL hk ho (by rw [he, ← hks, List.append_nil])
      | cons _ _ => cases hv

/-! ### The keys together -/

omit s in
/-- What is among the array indices of some keys. -/
theorem indexKeys_mem : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)) (p : Nat × Value M), p ∈ Prim.indexKeys ks acc → p ∈ acc ∨ ∃ t : M.Str, p.2 = .str t ∧ Prim.arrayIndex? t = some p.1 ∧ Key.str t ∈ ks
  | [], _, _, h => .inl h
  | .sym _ :: ks, acc, p, h => (indexKeys_mem ks acc p h).imp id fun ⟨t, h₁, h₂, h₃⟩ => ⟨t, h₁, h₂, .tail _ h₃⟩
  | .str t :: ks, acc, p, h => by
    unfold Prim.indexKeys at h
    split at h
    · next n hn =>
      rcases indexKeys_mem ks _ p h with h | ⟨t', h₁, h₂, h₃⟩
      · rcases List.mem_cons.1 ((perm_insert acc).mem_iff.1 h) with rfl | h
        · exact .inr ⟨t, rfl, hn, .head _⟩
        · exact .inl h
      · exact .inr ⟨t', h₁, h₂, .tail _ h₃⟩
    · exact (indexKeys_mem ks acc p h).imp id fun ⟨t, h₁, h₂, h₃⟩ => ⟨t, h₁, h₂, .tail _ h₃⟩

omit s in
/-- Values that are some keys in another order are keys. -/
theorem keys_of_perm {vs : List (Value M)} {ks : List (Key M.toSorts)} (h : vs.Perm (ks.map Key.val)) : ∃ ks' : List (Key M.toSorts), vs = ks'.map Key.val ∧ ks'.Perm ks := by
  have back : ∀ ks : List (Key M.toSorts), (ks.map Key.val).filterMap Val.key? = ks := fun ks => by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons, List.filterMap_cons, key_key, ih]
  refine ⟨vs.filterMap Val.key?, ?_, by have := h.filterMap Val.key?; rwa [back] at this⟩
  have all : ∀ v ∈ vs, ∃ k : Key M.toSorts, v = k.val := fun v hv => by
    obtain ⟨k, _, e⟩ := List.mem_map.1 (h.mem_iff.1 hv); exact ⟨k, e.symm⟩
  clear h
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨k, rfl⟩ := all v (.head _)
    rw [List.filterMap_cons, key_key, List.map_cons, ← ih fun v hv => all v (.tail _ hv)]

omit s in
/-- The texts of the indices below a length and the keys in the store, none of which is such a text, are keys, each once. -/
theorem indexed_keys (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o : Ref} {len : Nat} (hlen : len ≤ 4294967295) (apart : ∀ i, i < len → M.prop σ₀ o (.str (textOf M i)) = none) (once : (M.propKeys σ₀ o).Nodup)
    {vs : List (Value M)} (hp : vs.Perm ((M.propKeys σ₀ o).map Key.val)) :
    ∃ ks : List (Key M.toSorts), (List.range len).map (fun i => .str (textOf M i)) ++ vs = ks.map Key.val ∧ ks.Nodup ∧ ∀ k, k ∈ ks ↔ (∃ i, i < len ∧ k = .str (textOf M i)) ∨ M.prop σ₀ o k ≠ none := by
  obtain ⟨ks, rfl, hks⟩ := keys_of_perm hp
  have stored (k : Key M.toSorts) : k ∈ ks ↔ M.prop σ₀ o k ≠ none := by
    rw [hks.mem_iff, ← Option.isSome_iff_ne_none, M.laws.prop_isSome, List.any_eq_true]
    exact ⟨fun h => ⟨k, h, key_refl k⟩, fun ⟨k', h, e⟩ => key_eq e ▸ h⟩
  have units (k : Key M.toSorts) : k ∈ (List.range len).map (fun i => Key.str (textOf M i)) ↔ ∃ i, i < len ∧ k = .str (textOf M i) := by
    rw [List.mem_map]
    exact ⟨fun ⟨i, h, e⟩ => ⟨i, List.mem_range.1 h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, List.mem_range.2 h, e.symm⟩⟩
  refine ⟨(List.range len).map (fun i => Key.str (textOf M i)) ++ ks, by rw [List.map_append, List.map_map]; rfl, List.nodup_append.2 ⟨?_, hks.nodup_iff.2 once, fun k hk k' hk' e => ?_⟩, fun k => ?_⟩
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {i j} h₁ h₂ hne e => hne ?_) List.nodup_range)
    have h₁ := (textOf_is (M := M) hr hi (Nat.lt_of_lt_of_le (List.mem_range.1 h₁) hlen)).2
    have h₂ := (textOf_is (M := M) hr hi (Nat.lt_of_lt_of_le (List.mem_range.1 h₂) hlen)).2
    injection e with e
    rw [e, h₂] at h₁
    exact (Option.some.inj h₁).symm
  · subst e
    obtain ⟨i, hlt, rfl⟩ := (units k).1 hk
    exact (stored _).1 hk' (apart i hlt)
  · rw [List.mem_append, units, stored]

omit s in
/-- The indices of the String and the keys in the store are the keys of a String object, each once. -/
theorem string_keys (hr : ReadsNumbers P) (hi : ReadsIndices M P) {o : Ref} {txt : M.Str} (hm : M.field σ₀ o n%"GetOwnProperty" = .alg n%"String exotic object.[[GetOwnProperty]]")
    (hs : M.field σ₀ o n%"StringData" = .str txt) (hlen : M.strLength txt ≤ 4294967295) (apart : ∀ k, indexOf σ₀ o k ≠ none → M.prop σ₀ o k = none) (once : (M.propKeys σ₀ o).Nodup) {vs : List (Value M)}
    (hp : vs.Perm ((M.propKeys σ₀ o).map Key.val)) :
    ∃ ks : List (Key M.toSorts), (List.range (M.strLength txt)).map (fun i => .str (textOf M i)) ++ vs = ks.map Key.val ∧ ks.Nodup ∧ ∀ k, k ∈ ks ↔ own P σ₀ o k ≠ none := by
  have units (k : Key M.toSorts) : (∃ i, i < M.strLength txt ∧ k = .str (textOf M i)) ↔ indexOf σ₀ o k ≠ none := by
    rw [indexOf_string hm hs, unit_index]
    constructor
    · rintro ⟨i, h, rfl⟩; exact ⟨_, i, rfl, (textOf_is hr hi (Nat.lt_of_lt_of_le h hlen)).2, h⟩
    · rintro ⟨t, i, rfl, ht, h⟩; exact ⟨i, h, by rw [textOf_unique hr hi (Nat.lt_of_lt_of_le h hlen) ht]⟩
  obtain ⟨ks, hks, h₁, h₂⟩ := indexed_keys hr hi hlen (fun i h => apart _ ((units _).1 ⟨i, h, rfl⟩)) once hp
  refine ⟨ks, hks, h₁, fun k => ?_⟩
  rw [h₂, units, ne_eq, ne_eq, ne_eq, own_none, elementOf_none (not_typed (by rw [hm]; intro e; injection e with e; exact absurd e (by decide))), and_iff_left rfl, Classical.not_and_iff_not_or_not]; exact or_comm

/-- The [[OwnPropertyKeys]] of String objects (§10.4.3.3). -/
theorem stringOwnPropertyKeys_returns (hl : PassesOn P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]") : ReturnsWell P H (specs P) n%"String exotic object.[[OwnPropertyKeys]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide)
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  by_cases hv : ∃ (o : Ref) (txt : M.Str), v = .obj o ∧ IsString P σ₀ o ∧ (∀ k, indexOf σ₀ o k ≠ none → M.prop σ₀ o k = none) ∧ M.field σ₀ o n%"StringData" = .str txt ∧ M.strLength txt ≤ 4294967295 ∧
    (M.propKeys σ₀ o).Nodup
  case neg => exact .anything fun r σ' => s.post (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide) rfl rfl fun _ _ _ o e h₁ h₂ h₃ => absurd ⟨o, h₁.text.choose, (List.cons.inj e).1, h₁, h₂, h₁.text.choose_spec.1, h₁.text.choose_spec.2, h₃⟩ hv
  obtain ⟨o, txt, rfl, hstr, apart, hs, hle, once⟩ := hv
  have hr := hstr.numbers
  have hi := hstr.indices
  have there : There σ₀ o := there_of_field (f := n%"StringData") (by rw [hs]; exact nofun)
  refine .eval s.answers (at_ 0) fun E v σ' _ hv => ?_
  obtain ⟨l, rfl, hnew, hk, hl⟩ : ∃ r, v = .list r ∧ M.contents σ₀ r = .none M.toSorts ∧ M.kind σ' r ≠ none ∧ M.elems σ' r = [] := newList_ok (show Prim.newList [] σ₀ = .ok v σ' from hv)
  have hg : Grows σ₀ σ' := grows_ok newList_adds (show Prim.newList [] σ₀ = .ok _ σ' from hv)
  have hn : o ≠ l := by rintro rfl; exact there hnew
  have hs' : M.field σ' o n%"StringData" = .str txt := (Properties.kept_field hg.keeps there _).trans hs
  refine .read s.answers (at_ 1) rfl fun E v hE he => ?_
  obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 0) (o := o) rfl rfl he
  rw [hs']
  refine .sure s.answers (at_ 2) rfl fun _ _ _ => .evals s.answers (at_ 3) (v := Prim.nat (M.strLength txt)) (σ₁ := σ') (fun E _ => rfl)
    (.evals s.answers (at_ 4) (v := .interval 0 (M.strLength txt) false) (σ₁ := σ') (fun E _ => ?_) ?_)
  · have h := Dates.eval_prim (E := E) (L := setLocal (setLocal (setLocal (initialLocals [.obj o] 8) 1 (.list l)) 2 (.str txt)) 3 (Prim.nat (M.strLength txt))) (σ := σ') (p := .integersFromTo)
      (Dates.evalArgs_two (e := .lit (.math 0 1)) (f := .prim .sub [.var 3, .lit (.math 1 1)]) (v := Dates.int 0) rfl (Dates.eval_sub (a := M.strLength txt) (b := 1) rfl rfl))
    refine (congrArg elementsOf h).trans ?_
    show Res.ok (Val.interval 0 ((M.strLength txt : Int) - 1 - 0 + 1).toNat false) σ' = _
    congr 2; omega
  -- what the store has before the first loop
  refine s.indices (Q := (Listing · o l txt)) (c := 1) hr hi (at_ 5) (at_ 6) (at_ 7) (at_ 8) (at_ 9) hn there hle (by decide) (by decide)
    (fun L h => ⟨fun i v hi => h.set i v (by rcases hi with rfl | rfl | rfl <;> decide), by rw [h.size]; decide, by rw [h.size]; decide, by rw [h.size]; decide, h.keys⟩)
    (next := fun n b L σ₁ hL hk ho he => ?_) n 0 (M.strLength txt) _ _ σ' (Nat.zero_add _) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hk (hg.keeps o there) hl
  -- the array indices in the store
  refine .eval s.answers (at_ 10) fun E v σ₂ _ hv => ?_
  obtain ⟨rfl, hg₂⟩ := keys_ok (f := fun ks => Prim.reverseKeys (Prim.indexKeys ks []) []) (fun _ _ => rfl) hL.object hv
  have ho₂ : M.contents σ₂ o = M.contents σ₀ o := (hg₂.keeps o (fun e => there (ho.symm.trans e))).trans ho
  have hl₂ : M.contents σ₂ l = M.contents σ₁ l := hg₂.keeps l (there_of_kind hk)
  rw [show M.propKeys σ₁ o = M.propKeys σ₀ o from congrArg Contents.propKeys ho]
  refine behind_keys s hr hi hn (next := fun n b L σ₃ hL hk ho he => ?_) n _ _ b _ σ₂ rfl (fun v hv => ?_) (hL.set 6 _) (local?_same _ (by rw [hL.size]; decide))
    (by rw [show M.kind σ₂ l = M.kind σ₁ l from congrArg Contents.kind hl₂]; exact hk) ho₂ there ((congrArg Contents.elems hl₂).trans he)
  rotate_left
  · -- none of them is an index of the String
    rw [reverseKeys_eq, List.append_nil, List.mem_reverse, List.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨t, e, ht, hmem⟩ := (indexKeys_mem _ _ _ hp).resolve_left List.not_mem_nil
    refine ⟨t, p.1, e, ht, Nat.le_of_not_lt fun hlt => ?_⟩
    have := apart (.str t) (by rw [indexOf_string hstr.property hs]; exact unit_index.2 ⟨t, p.1, rfl, ht, hlt⟩)
    have := M.laws.prop_isSome σ₀ o (.str t)
    rw [‹M.prop σ₀ o (.str t) = none›, List.any_eq_true.2 ⟨_, hmem, key_refl _⟩] at this
    cases this
  -- the other keys
  have hw (L : Locals M) (w : Value M) (h : Listing L o l txt) : Listing (setLocal L 6 w) o l txt ∧ local? L 0 = .obj o := ⟨h.set 6 w, h.object⟩
  have hQ (L : Locals M) (v w : Value M) (h : Listing L o l txt) : Listing (setLocal (setLocal L 6 w) 5 v) o l txt ∧ 5 < L.size ∧ 6 < L.size ∧ local? L 1 = .list l :=
    ⟨(h.set 6 w).set 5 v, by rw [h.size]; decide, by rw [h.size]; decide, h.keys⟩
  refine s.parts (y := .ownStringKeys) (f := Prim.stringKeys) (fun _ _ => rfl) (at_ 18) (at_ 19) (at_ 20) (at_ 21) hn there (by decide) hQ hw hL hk ho he fun n b L σ₄ hL hk ho he => ?_
  refine s.parts (y := .ownSymbolKeys) (f := Prim.symbolKeys) (fun _ _ => rfl) (at_ 22) (at_ 23) (at_ 24) (at_ 25) hn there (by decide) hQ hw hL hk ho he fun n b L σ₅ hL hk ho he => ?_
  refine .gives (at_ 26) rfl fun E r _ hr' _ _ => ?_
  have hr' : toCompletion (readLocal (local? L 1) σ₅) = .ok r σ₅ := hr'
  rw [hL.keys] at hr'
  cases hr'
  refine s.post (a := n%"String exotic object.[[OwnPropertyKeys]]") (by decide) rfl rfl fun x y e o' e' _ _ _ => ?_
  cases e; cases e'
  obtain ⟨ks, hks, h₁, h₂⟩ := string_keys hr hi hstr.property hs hle apart once (((List.reverse_perm _).append_right _).trans (keys_perm (M.propKeys σ₀ o) []))
  refine ⟨l, ks, rfl, ?_, h₁, h₂⟩
  rw [he, reverseKeys_eq, List.append_nil, List.append_assoc, List.append_assoc]
  exact hks

end

end EcmaEngine.Invariants
