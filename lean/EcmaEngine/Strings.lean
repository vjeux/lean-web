import EcmaEngine.DateSteps
import EcmaEngine.Numerals

/-!
# String objects (§10.4.3)

A String object has the properties that are in the store, and one for each index of its String, which can't be changed. Its three internal methods say that, and add to the store nothing at an index.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-! ## Numbers that are indices -/

/-- What an integral Number is, and whether it is *-0* or less than that. -/
theorem index_cases {x : M.Number} {i : Int} (hi : Prim.intOfNum x = some i) :
    (i < 0 ∧ M.numLt x M.numNegZero = true ∧ indexIn (.num x) = none) ∨ (M.numIs x M.numNegZero = true ∧ indexIn (.num x) = none) ∨
      ∃ j : Nat, i = j ∧ M.numIs x M.numNegZero = false ∧ M.numLt x M.numNegZero = false ∧ indexIn (.num x) = some j ∧ M.numMath x = some (.int j) := by
  have hm : M.numMath x = some (.int i) := by
    unfold Prim.intOfNum at hi
    split at hi
    · next n h => cases hi; exact h
    · cases hi
  have hlt := M.laws.numLt_iff x M.numNegZero
  rw [M.laws.numView_negZero] at hlt
  have hs := M.laws.numIs_iff x M.numNegZero
  rw [M.laws.numView_negZero] at hs
  have hmath := M.laws.numMath_eq x
  rw [hm] at hmath
  cases hv : M.numView x with
  | nan => rw [hv] at hmath; cases hmath
  | posInf => rw [hv] at hmath; cases hmath
  | negInf => rw [hv] at hmath; cases hmath
  | negZero => exact .inr (.inl ⟨hs.2 hv, by simp only [indexIn, hs.2 hv]⟩)
  | real q =>
    rw [hv] at hmath hlt hs
    have hq : Math.ofRat q = .int i := (Option.some.inj hmath).symm
    have hqi : q = (i : Rat) := by
      have := congrArg Math.rat? hq
      rw [Math.rat?_ofRat] at this
      exact Option.some.inj this
    have hz : M.numIs x M.numNegZero = false := by rw [← Bool.not_eq_true, hs]; exact nofun
    by_cases hneg : i < 0
    · refine .inl ⟨hneg, hlt.2 ?_, ?_⟩
      · show q < 0
        rw [hqi]; exact_mod_cast hneg
      · simp only [indexIn, hz, hi]
        cases i with
        | ofNat j => exact absurd hneg (Int.not_lt.2 (Int.natCast_nonneg j))
        | negSucc j => rfl
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.1 hneg)
      refine .inr (.inr ⟨j, rfl, hz, ?_, by simp only [indexIn, hz, hi], hm⟩)
      rw [← Bool.not_eq_true, hlt]
      show ¬q < 0
      rw [hqi]; exact_mod_cast hneg

/-- A value that is no index is no unit of a String. -/
theorem unit_none {s t : M.Str} (h : indexIn (canonOf P t) = none) : unitOf P s (.str t) = none := unitOf_none fun i hi => by rw [h] at hi; cases hi

theorem intLt_nat (i j : Nat) : Math.lt (.int i) (.int j) = decide (i < j) := by
  show Nat.blt i j = _
  by_cases h : i < j
  · rw [decide_eq_true h]; exact Nat.ble_eq_true_of_le h
  · rw [decide_eq_false h, ← Bool.not_eq_true]; exact fun hb => h (Nat.le_of_ble_eq_true hb)

/-- A new Record that describes a data property. -/
theorem describes_new {v : LanguageValue M.toSorts} {w e c : Bool} {r : Value M}
    (h : makeRecord n%"Property Descriptor" [n%"Value", n%"Writable", n%"Enumerable", n%"Configurable"] (.ok [v.val, .bool w, .bool e, .bool c] σ) = .ok r σ') :
    Keeps σ σ' ∧ ∃ d, r = .record d ∧ Describes σ' d (.data v w e c) := by
  let fs : List (Name × Value M) := [(n%"Value", v.val), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)]
  have h : Res.ok (Val.record (M.alloc σ n%"Property Descriptor" fs).1) (M.alloc σ n%"Property Descriptor" fs).2 = .ok r σ' := h
  cases h
  have made := (M.laws.alloc_contents σ n%"Property Descriptor" fs (M.alloc σ n%"Property Descriptor" fs).1).trans (ite_eq_left rfl)
  have hf : present fs = fs := by
    have hv : v.val.isAbsent = false := by have := v.isLanguageValue; revert this; cases v.val <;> first | exact fun _ => rfl | exact nofun
    show (match v.val.isAbsent with | true => _ | false => _) = _
    rw [hv]; rfl
  refine ⟨(alloc_keeps (M := M) rfl).keeps, _, rfl, congrArg Contents.kind made, fun f hf' => ?_, ?_⟩
  all_goals rw [M.laws.fields_eq, show M.fields _ _ = _ from congrArg Contents.fields made, show present fs = fs from hf]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

/-- What a comparison of two evaluated expressions says. -/
theorem compare_is {x y : Exp} {op : Notation.Compare} {v w : Value M} {r : Bool} (hx : eval E L x σ = .ok v σ) (hy : eval E L y σ = .ok w σ) (h : compareValues op v w = .ok r) :
    test E L (.compare op x y) σ = .ok r σ := by
  unfold test
  have : evalAll E L [x, y] σ = .ok [v, w] σ := by
    unfold evalAll; rw [hx]
    show prependTo v (evalAll E L [y] σ) = _
    unfold evalAll; rw [hy]; rfl
  rw [this]
  show Res.ofExcept σ (compareValues op v w) = _
  rw [h]; rfl

section
variable (s : Setting M P H)
include s

/-- StringGetOwnProperty (§10.4.3.5): the unit at an index, and nothing for any other key. -/
theorem stringGetOwnProperty_returns (hl : PassesOn P H (specs P) n%"StringGetOwnProperty") : ReturnsWell P H (specs P) n%"StringGetOwnProperty" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"StringGetOwnProperty") (by decide)
  by_cases hv : ReadsNumbers P ∧ ∃ (o : Ref) (k : Key M.toSorts) (t : M.Str), v = .obj o ∧ w = k.val ∧ M.field σ₀ o n%"StringData" = .str t
  case neg => exact .anything fun r σ' => s.post (a := n%"StringGetOwnProperty") (by decide) rfl rfl fun hr o k t e h => absurd ⟨hr, o, k, t, (List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1, h⟩ hv
  obtain ⟨hr, o, k, txt, rfl, rfl, hs⟩ := hv
  have post_ {r : Value M} {σ' : M.Store} (hk : Keeps σ₀ σ') (h : Tells σ' (unitOf P txt k) r) : (specs P).post n%"StringGetOwnProperty" (initialLocals [.obj o, k.val] 7) σ₀ r σ' :=
    s.post (a := n%"StringGetOwnProperty") (by decide) rfl rfl fun _ o' k' t' e h' => by
      obtain ⟨rfl, rfl, _⟩ := same_call e
      rw [hs] at h'; cases h'
      exact ⟨hk, h⟩
  have nothing {pc n : Nat} {b σ : M.Store} {L : Locals M} {p : Notation.StepPath} (hf : Machine.fetch P n%"StringGetOwnProperty" pc = some ⟨p, .ret (.lit .undefined)⟩) (hk : Keeps σ₀ σ) (h : unitOf P txt k = none) :
      FineFor P H (specs P) n%"StringGetOwnProperty" False (initialLocals [.obj o, k.val] 7) σ₀ n b pc L σ := .gives hf rfl fun _ _ _ he _ _ => by cases he; exact post_ hk (.inl ⟨h, rfl⟩)
  cases k with
  | sym x => exact .yes s.answers (at_ 0) (fun E _ => rfl) (nothing (at_ 1) (.refl _) rfl)
  | str t =>
    refine .no s.answers (at_ 0) (fun E _ => rfl) ?_
    refine s.named (at_ 2) (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => rfl) fun c σ₁ b₁ _ _ h => ?_
    obtain ⟨hc, hk⟩ : c = canonOf P t ∧ Keeps σ₀ σ₁ := h.elim (fun h => nomatch h.2) fun h => h hr t rfl
    have hs₁ : M.field σ₁ o n%"StringData" = .str txt := (Properties.kept_field hk (there_of_field (by rw [hs]; exact nofun)) _).trans hs
    -- whether the Number is an integral one
    by_cases hx : ∃ x i, c = .num x ∧ Prim.intOfNum x = some i
    case neg =>
      refine .ask s.answers (at_ 3) rfl (fun _ _ _ => nothing (at_ 4) hk (unit_none ?_)) fun E _ ht => ?_
      · rw [← hc]
        cases c <;> first | rfl | skip
        next x =>
          unfold indexIn
          simp only
          split
          · next h => exact absurd ⟨_, _, rfl, h⟩ hx
          · rfl
      · -- it is one, so it has an integer
        have ht : about (fun v σ => .ok (isA E σ (.kind .integralNumber) v)) (readLocal c σ₁) = .ok true σ₁ := not_ok ht
        exfalso
        cases c with
        | num x =>
          have ht : Res.ok (Prim.intOfNum x).isSome σ₁ = .ok true σ₁ := ht
          injection ht with ht
          exact hx ⟨x, _, rfl, (Option.isSome_iff_exists.1 ht).choose_spec⟩
        | _ => cases ht
    obtain ⟨x, i, rfl, hi⟩ := hx
    refine .no s.answers (at_ 3) (fun E _ => ?_) ?_
    · show Res.ok (!(Prim.intOfNum x).isSome) σ₁ = _
      rw [hi]; rfl
    -- "_index_ is *-0* or _index_ < *-0*"
    have negative {E : Env M} : test E (setLocal (initialLocals [.obj o, (Key.str t).val] 7) 2 (.num x)) (.or [.is (.var 2) (.lit (.number .negativeZero)), .compare .lt (.var 2) (.lit (.number .negativeZero))]) σ₁ =
        .ok (M.numIs x M.numNegZero || M.numLt x M.numNegZero) σ₁ := by
      have h₁ : test E (setLocal (initialLocals [.obj o, (Key.str t).val] 7) 2 (.num x)) (.is (.var 2) (.lit (.number .negativeZero))) σ₁ = .ok (M.numIs x M.numNegZero) σ₁ := rfl
      have h₂ : test E (setLocal (initialLocals [.obj o, (Key.str t).val] 7) 2 (.num x)) (.compare .lt (.var 2) (.lit (.number .negativeZero))) σ₁ = .ok (M.numLt x M.numNegZero) σ₁ := compare_is rfl rfl rfl
      unfold test testAny
      rw [h₁]
      cases M.numIs x M.numNegZero with
      | true => rfl
      | false =>
        show testAny _ _ [_] σ₁ = _
        unfold testAny
        rw [h₂]
        cases M.numLt x M.numNegZero <;> rfl
    rcases index_cases hi with ⟨_, hlt, hn⟩ | ⟨hz, hn⟩ | ⟨j, rfl, hz, hlt, hj, hm⟩
    · exact .yes s.answers (at_ 5) (fun E _ => by rw [negative, hlt, Bool.or_true]) (nothing (at_ 6) hk (unit_none (by rw [← hc]; exact hn)))
    · exact .yes s.answers (at_ 5) (fun E _ => by rw [negative, hz, Bool.true_or]) (nothing (at_ 6) hk (unit_none (by rw [← hc]; exact hn)))
    rw [hc] at hj
    refine .no s.answers (at_ 5) (fun E _ => by rw [negative, hz, hlt]; rfl) ?_
    refine .read s.answers (at_ 7) rfl fun E v hE he => ?_
    obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 0) (o := o) rfl rfl he
    rw [hs₁]
    refine .sure s.answers (at_ 8) rfl fun _ _ _ => .evals s.answers (at_ 9) (v := Prim.nat (M.strLength txt)) (σ₁ := σ₁) (fun E _ => rfl) ?_
    -- the index as a mathematical value
    have index {L : Locals M} {E : Env M} (h2 : local? L 2 = .num x) : Machine.eval E L (.prim .toMath [.var 2]) σ₁ = .ok (Prim.nat j) σ₁ := by
      show runPrim .toMath E (prependTo (local? L 2) (.ok [] σ₁)) = _
      rw [h2]
      show Prim.defined (M.numMath x) σ₁ = _
      rw [hm]; rfl
    by_cases hlt : j < M.strLength txt
    case neg =>
      refine .yes s.answers (at_ 10) (fun E _ => compare_is (v := Prim.nat j) (w := Prim.nat (M.strLength txt)) (index rfl) rfl ?_) (nothing (at_ 11) hk (unitOf_none fun i hi => ?_))
      · show Except.ok (!Math.lt (.int j) (.int (M.strLength txt))) = _
        rw [intLt_nat, decide_eq_false hlt]; rfl
      · rw [hj] at hi; cases hi; exact Nat.le_of_not_lt hlt
    refine .no s.answers (at_ 10) (fun E _ => compare_is (v := Prim.nat j) (w := Prim.nat (M.strLength txt)) (index rfl) rfl ?_) ?_
    · show Except.ok (!Math.lt (.int j) (.int (M.strLength txt))) = _
      rw [intLt_nat, decide_eq_true hlt]; rfl
    refine .evals s.answers (at_ 12) (v := .str (M.strSub txt j (j + 1))) (σ₁ := σ₁) (fun E _ => ?_) (.ret (at_ 13) fun E r σ₂ _ he _ _ => ?_)
    · rw [Dates.eval_prim (vs := [.str txt, Prim.nat j, Prim.nat (j + 1)]) (Dates.evalArgs_one rfl (Dates.evalArgs_two (index rfl) (Dates.eval_add (a := j) (b := 1) (index rfl) rfl)))]
      show (match Nat.ble j (j + 1) && Nat.ble (j + 1) (M.strLength txt) with | true => _ | false => _) = _
      rw [Nat.ble_eq_true_of_le (Nat.le_succ j), Nat.ble_eq_true_of_le hlt]; rfl
    obtain ⟨hk', d, rfl, hd⟩ := describes_new (v := ⟨.str (M.strSub txt j (j + 1)), rfl⟩) he
    exact post_ (hk.trans hk') (.inr ⟨_, _, d, unitOf_at hj hlt, .inl rfl, rfl, hd⟩)

omit s in
theorem isString_kept {o : Ref} (hk : Keeps σ σ') (h : IsString P σ o) : IsString P σ' o := by
  have there := there_of_field (f := n%"GetOwnProperty") (by rw [h.2.1]; exact nofun)
  exact ⟨h.1, (Properties.kept_field hk there _).trans h.2.1, h.2.2.imp fun _ hs => (Properties.kept_field hk there _).trans hs⟩

/-- The [[GetOwnProperty]] of String objects (§10.4.3.1). -/
theorem stringGetOwnPropertyMethod_returns (hl : PassesOn P H (specs P) n%"String exotic object.[[GetOwnProperty]]") : ReturnsWell P H (specs P) n%"String exotic object.[[GetOwnProperty]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"String exotic object.[[GetOwnProperty]]") (by decide)
  by_cases hv : ∃ (o : Ref) (k : Key M.toSorts), v = .obj o ∧ w = k.val ∧ IsString P σ₀ o
  case neg => exact .anything fun r σ' => s.post (a := n%"String exotic object.[[GetOwnProperty]]") (by decide) rfl rfl fun _ _ _ o k e h => absurd ⟨o, k, (List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1, h⟩ hv
  obtain ⟨o, k, rfl, rfl, ho⟩ := hv
  have there : There σ₀ o := there_of_field (f := n%"GetOwnProperty") (by rw [ho.2.1]; exact nofun)
  obtain ⟨hr, hm, txt, hs⟩ := id ho
  have post_ {r : Value M} {σ' : M.Store} (h : tellsOwn P σ₀ o k r σ') {w : Value M} (hw : toCompletion (.ok r σ') = .ok w σ') :
      (specs P).post n%"String exotic object.[[GetOwnProperty]]" (initialLocals [.obj o, k.val] 4) σ₀ w σ' := by
    refine s.post (a := n%"String exotic object.[[GetOwnProperty]]") (by decide) rfl rfl fun x y e o' k' e' _ => ?_
    obtain ⟨rfl, rfl, _⟩ := same_call e'
    subst e
    rcases h.2.1 with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩ <;> (cases hw; exact h)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.obj o, k.val]) (fun E => by cases k <;> rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨hk, ht, _⟩ : tellsOf M.prop σ₀ o k r σ₁ := h.elim (fun h => nomatch h.2) fun h => h o k rfl
  refine .ask s.answers (at_ 1) rfl (fun _ _ hu => ?_) fun _ _ hu => ?_
  · -- it is in the store
    refine .ret (at_ 2) fun E w σ₂ _ he _ _ => ?_
    have hn : r ≠ .undefined := fun e => nomatch (is_undefined_ok (not_ok hu)).2 e
    have he : toCompletion (readLocal r σ₁) = .ok w σ₂ := he
    obtain ⟨p, p', c, hp, hnear, rfl, hd⟩ := ht.resolve_left fun h => hn h.2
    obtain rfl : σ₂ = σ₁ := by cases he; rfl
    exact post_ ⟨hk, .inr ⟨p, p', c, own_prop hp, hnear, rfl, hd⟩, .inl there⟩ he
  · have hn : r = .undefined := (is_undefined_ok (not_ok hu)).1 rfl
    obtain ⟨hp, _⟩ := ht.resolve_right fun ⟨_, _, _, _, _, e, _⟩ => by rw [hn] at e; cases e
    refine s.named (at_ 3) (by decide) rfl rfl rfl rfl (vs := [.obj o, k.val]) (fun E => by cases k <;> rfl) fun r' σ₂ b₂ _ _ h => ?_
    obtain ⟨hk', ht'⟩ : Keeps σ₁ σ₂ ∧ Tells σ₂ (unitOf P txt k) r' := h.elim (fun h => nomatch h.2) fun h => h hr o k txt rfl ((Properties.kept_field hk there _).trans hs)
    refine .ret (at_ 4) fun E w σ₃ _ he _ _ => ?_
    have he : toCompletion (readLocal r' σ₂) = .ok w σ₃ := he
    have hown : own P σ₀ o k = unitOf P txt k := by unfold own; rw [hp, indexOf_string hm hs]; rfl
    have hq : toCompletion (.ok r' σ₂) = .ok w σ₃ ∧ σ₃ = σ₂ := by
      rcases ht' with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩ <;> (cases he; exact ⟨rfl, rfl⟩)
    obtain ⟨he, rfl⟩ := hq
    exact post_ ⟨hk.trans hk', by rw [hown]; exact ht', .inl there⟩ he

/-- IsCompatiblePropertyDescriptor (§10.1.6.2). -/
theorem isCompatible_returns (hl : PassesOn P H (specs P) n%"IsCompatiblePropertyDescriptor") : ReturnsWell P H (specs P) n%"IsCompatiblePropertyDescriptor" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨e, d, c, rfl⟩ : ∃ v w d, ws = [v, w, d] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | cases hlen
  have at_ := s.has.fetch (a := n%"IsCompatiblePropertyDescriptor") (by decide)
  refine s.validates (at_ 0) (vs := [.undefined, .str (M.strLit u%""), e, d, c]) rfl (fun E => rfl) (fun o k e' d' c' h => by cases h) fun r σ₁ b₁ _ h => ?_
  refine .gives (at_ 1) rfl fun _ r' _ he _ _ => ?_
  obtain ⟨rfl, _⟩ := eval_var_ok he
  exact s.post (a := n%"IsCompatiblePropertyDescriptor") (by decide) rfl rfl ⟨h.1, fun e' d' c' h' hr => by
    injection h' with h₁ h'
    injection h' with h₂ h'
    injection h' with h₃ _
    subst h₁ h₂ h₃
    exact h.2 .undefined (.str (M.strLit u%"")) _ d' _ rfl hr⟩

/-- The [[DefineOwnProperty]] of String objects (§10.4.3.2): what is asked for at an index is compared with the unit that is there, and anything else goes into the store as for an ordinary object. -/
theorem stringDefineOwnProperty_returns (hl : PassesOn P H (specs P) n%"String exotic object.[[DefineOwnProperty]]") : ReturnsWell P H (specs P) n%"String exotic object.[[DefineOwnProperty]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, d, rfl⟩ : ∃ v w d, ws = [v, w, d] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | cases hlen
  have at_ := s.has.fetch (a := n%"String exotic object.[[DefineOwnProperty]]") (by decide)
  by_cases hv : ∃ (o : Ref) (k : Key M.toSorts) (d' : Ref), v = .obj o ∧ w = k.val ∧ d = .record d' ∧ IsObject σ₀ o ∧ IsPlain P σ₀ o ∧ IsString P σ₀ o
  case neg =>
    refine .anything fun r σ' => s.post (a := n%"String exotic object.[[DefineOwnProperty]]") (by decide) rfl rfl fun _ _ _ o k d' e h₁ h₂ h₃ => ?_
    injection e with e₁ e
    injection e with e₂ e
    injection e with e₃ _
    exact absurd ⟨o, k, d', e₁, e₂, e₃, h₁, h₂, h₃⟩ hv
  obtain ⟨o, k, d, rfl, rfl, rfl, ho, hp, hstr⟩ := hv
  have there := ho.there
  obtain ⟨hr, hm, txt, hs⟩ := id hstr
  -- what is returned of a truth value
  have post_ {r : Value M} {σ' : M.Store} (ht : ∃ t, r = .bool t) (h : r = .bool true → allowed P σ₀ o k d) {w : Value M} {σ : M.Store} (hw : toCompletion (.ok r σ') = .ok w σ) :
      (specs P).post n%"String exotic object.[[DefineOwnProperty]]" (initialLocals [.obj o, k.val, .record d] 6) σ₀ w σ := by
    refine s.post (a := n%"String exotic object.[[DefineOwnProperty]]") (by decide) rfl rfl fun x y e o' k' d' e' _ _ _ => ?_
    obtain ⟨rfl, rfl, same⟩ := same_call e'
    injection same with same _
    injection same with same
    subst same
    subst e
    obtain ⟨t, rfl⟩ := ht
    cases hw
    exact ⟨⟨t, rfl⟩, h⟩
  have hargs (E : Env M) : evalArgs E (initialLocals [.obj o, k.val, .record d] 6) [.var 0, .var 1] σ₀ = .ok [.obj o, k.val] σ₀ := by cases k <;> rfl
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl hargs fun r σ₁ b₁ _ hst h => ?_
  obtain ⟨hk, ht⟩ : Keeps σ₀ σ₁ ∧ Tells σ₁ (unitOf P txt k) r := h.elim (fun h => nomatch h.2) fun h => h hr o k txt rfl hs
  have index : indexOf P σ₀ o k = unitOf P txt k := indexOf_string hm hs k
  refine .ask s.answers (at_ 1) rfl (fun _ _ hu => ?_) fun _ _ hu => ?_
  · -- at an index
    have hn : r ≠ .undefined := fun e => nomatch (is_undefined_ok (not_ok hu)).2 e
    obtain ⟨p, p', c, hq, hnear, rfl, hd⟩ := ht.resolve_left fun h => hn h.2
    have hown : own P σ₀ o k = some p := by unfold own; rw [hp.apart k (by rw [index, hq]; exact nofun), index, hq]; rfl
    obtain ⟨u, rfl⟩ := unitOf_data hq
    have hnear : p' = .data u false true false := by rcases hnear with h | ⟨_, _, _, _, h, _⟩ <;> first | exact h.symm | cases h
    subst hnear
    refine .read s.answers (at_ 2) rfl fun E x _ _ => ?_
    refine s.named (at_ 3) (by decide) rfl rfl rfl rfl (vs := [x, .record d, .record c]) (fun E => rfl) fun r σ₂ b₂ _ _ h => ?_
    obtain ⟨hb, h⟩ : fits P [x, .record d, .record c] σ₁ r σ₂ := h.elim (fun h => nomatch h.2) id
    refine .ret (at_ 4) fun E w σ₃ _ he _ _ => ?_
    have he : toCompletion (readLocal r σ₂) = .ok w σ₃ := he
    have he : toCompletion (.ok r σ₂) = .ok w σ₃ := by obtain ⟨t, rfl⟩ := hb; exact he
    refine post_ hb (fun e => ⟨fun _ => by rw [hown]; exact nofun, fun q hq hf => ?_⟩) he
    rw [hown] at hq; cases hq
    exact Obeys.before hk ((h _ d _ rfl e).2 c rfl _ hd rfl fun ha => absurd ha hd.data.1)
  · -- in the store
    have hu : r = .undefined := (is_undefined_ok (not_ok hu)).1 rfl
    have hk' : M.field σ₁ o n%"Extensible" = M.field σ₀ o n%"Extensible" := Properties.kept_field hk there _
    have hargs (E : Env M) : evalArgs E (setLocal (initialLocals [.obj o, k.val, .record d] 6) 3 r) [.var 0, .var 1, .var 2] σ₁ = .ok [.obj o, k.val, .record d] σ₁ := by cases k <;> rfl
    refine s.named (at_ 5) (by decide) rfl rfl rfl rfl hargs fun r' σ₂ b₂ _ _ h => ?_
    refine .surely s.answers (at_ 6) (v := r') rfl fun c y e => ?_
    subst e
    obtain ⟨hb, h⟩ : defines P [.obj o, k.val, .record d] σ₁ c σ₂ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl
    refine .ret (at_ 7) fun E w σ₃ _ he _ _ => ?_
    have he : toCompletion (.ok c σ₂) = .ok w σ₃ := by obtain ⟨t, rfl⟩ := hb; exact he
    refine post_ hb (fun e => ?_) he
    obtain ⟨h₁, h₂⟩ := h o k d rfl (hst.object ho) (hst.plain ho hp) e
    have hsame : own P σ₁ o k = own P σ₀ o k := own_kept hk there k
    exact ⟨fun hc => by rw [← hsame]; exact h₁ (hk'.trans hc), fun q hq hf => Obeys.before hk (h₂ q (hsame.trans hq) hf)⟩

end

end EcmaEngine.Invariants
