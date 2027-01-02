import EcmaEngine.Leaves

/-!
# What the internal methods that read return (§10.1.1, §10.1.4, §10.1.7 to §10.1.9, §10.1.11)

[[HasProperty]], [[Get]] and [[Set]] ask for the own property of the object first, and that is what binds them: of a property that the object has they say what is in the store when they begin,
whatever runs after that.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

section
variable (s : Setting M P H)
include s

/-- "Return ? Ordinary…(…)": what an internal method returns that calls an operation with its arguments and passes its Completion Record on, from the line behind the call. -/
theorem Setting.passed {g : AlgId} {q : Proc} {Q : Says M} {ws : List (Value M)} {L : Locals M} {d pc : Nat} {r : Value M} {p₁ p₂ : Notation.StepPath} (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q))
    (hl : ws.length = q.params.length) (h₁ : Machine.fetch P g pc = some ⟨p₁, .returnIfAbrupt d (.var d)⟩) (h₂ : Machine.fetch P g (pc + 1) = some ⟨p₂, .ret (.asCompletion (.var d))⟩) (hd : d < L.size)
    (hr : local? L d = r) (hs : says P (M := M) g = normally Q) (h : normally Q ws σ₀ r σ) (n₁ : g ≠ n%"MakeBasicObject" := by decide) (n₂ : g ≠ n%"ToPropertyDescriptor" := by decide)
    -- what the operation returns is a value, and no other Completion Record
    (plain : ∀ u t w, Q ws σ₀ (.completion t u w) σ → Q ws σ₀ u σ) : FineFor P H (specs P) g False (initialLocals ws q.size) σ₀ n b pc L σ := by
  refine .unwrap s.answers h₁ (v := r) hr (fun c t e => ?_) fun t u x e ht => .inr (s.post hg hq hl (by rw [hs]; intro w x e'; rw [e] at e'; injection e' with e' _ _; exact absurd e' ht) n₁ n₂)
  refine .gives h₂ rfl fun E w hE he _ _ => s.post hg hq hl ?_ n₁ n₂
  rw [hs]
  intro w' x e'
  subst e'
  rcases completion_ok he (local?_same c hd) with ⟨e₁, t', u', w'', e₂⟩ | ⟨e₁, _⟩
  · subst e₂; cases e₁; exact plain _ _ _ (h _ _ e)
  · injection e₁ with _ e₁ _
    subst e₁; exact h _ _ e

/-- OrdinaryGetPrototypeOf (§10.1.1.1). -/
theorem ordinaryGetPrototypeOf_returns (hl : PassesOn P H (specs P) n%"OrdinaryGetPrototypeOf") : ReturnsWell P H (specs P) n%"OrdinaryGetPrototypeOf" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"OrdinaryGetPrototypeOf") (by decide)
  refine .gives (at_ 0) rfl fun E r hE he _ _ => s.post (by decide) rfl rfl ⟨rfl, fun o e => ?_⟩
  cases e
  exact (s.has.slot_ok hE (x := 0) (o := o) rfl rfl he).1

/-- The [[GetPrototypeOf]] of ordinary objects (§10.1.1). -/
theorem getPrototypeOfMethod_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[GetPrototypeOf]]") : ReturnsWell P H (specs P) n%"ordinary object.[[GetPrototypeOf]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[GetPrototypeOf]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  rcases h with ⟨_, h⟩ | h
  · cases h
  obtain ⟨rfl, h⟩ : tellsPrototype [v] σ₀ r σ' := h
  refine .gives (at_ 1) rfl fun E w hE he _ _ => s.post (a := n%"ordinary object.[[GetPrototypeOf]]") (by decide) rfl rfl fun x y e => ⟨rfl, fun o eo => ?_⟩
  subst e
  rw [← h o eo]
  rcases completion_ok he rfl with ⟨rfl, _⟩ | ⟨e₁, hr⟩
  · rfl
  · injection e₁ with _ e₁ _
    subst e₁
    cases x <;> first | rfl | exact absurd rfl (hr _ _ _)

/-- SetImmutablePrototype (§10.4.7.2). -/
theorem setImmutablePrototype_returns (hl : PassesOn P H (specs P) n%"SetImmutablePrototype") : ReturnsWell P H (specs P) n%"SetImmutablePrototype" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"SetImmutablePrototype") (by decide)
  by_cases hv : ∃ o, v = .obj o ∧ M.field σ₀ o n%"GetPrototypeOf" = .absent
  case neg => exact .anything fun r σ' => s.post (a := n%"SetImmutablePrototype") (by decide) rfl rfl fun _ _ _ o _ e h => absurd ⟨o, (List.cons.inj e).1, h⟩ hv
  obtain ⟨o, rfl, ho⟩ := hv
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ x y, r = .completion n%"normal" x y → (∃ t, x = .bool t) ∧ (x = .bool true → Same w (inner (M.field σ₀ o n%"Prototype")))) :
      (specs P).post n%"SetImmutablePrototype" (initialLocals [.obj o, w] 4) σ₀ r σ' := by
    refine s.post (a := n%"SetImmutablePrototype") (by decide) rfl rfl fun x y e o' w' e' _ => ?_
    injection e' with e₁ e'
    injection e' with e₂ _
    cases e₁
    exact e₂ ▸ h x y e
  refine s.ordinary (at_ 0) (g := n%"ordinary object.[[GetPrototypeOf]]") rfl rfl rfl (by decide) rfl rfl rfl (vs := []) rfl (fun E => rfl) ho fun r σ' b' _ _ h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c t e => ?_) fun t u x e ht => .inr (post_ fun _ _ e' => by rw [e] at e'; injection e' with e' _ _; exact absurd e' ht)
  subst e
  rcases h with h | h
  · exact absurd rfl (not_limit h)
  obtain ⟨rfl, h⟩ := h c t rfl
  have hc : c = inner (M.field σ' o n%"Prototype") := h o rfl
  refine .ask s.answers (at_ 2) rfl (fun _ _ ht => ?_) fun _ _ _ => ?_
  · refine .gives (at_ 3) rfl fun E r _ he _ _ => post_ fun x y e => ?_
    subst e
    have he : toCompletion (.ok (.bool true) σ') = .ok (.completion n%"normal" x y) σ' := he
    cases he
    refine ⟨⟨true, rfl⟩, fun _ => ?_⟩
    obtain ⟨v₁, v₂, h₁, h₂, h₃⟩ := is_ok rfl rfl ht
    cases h₂
    obtain ⟨a₁, a₂, e₁, e₂, rfl⟩ := same_ok rfl rfl h₁
    obtain ⟨rfl, _⟩ := eval_var_ok e₁
    obtain ⟨rfl, _⟩ := eval_var_ok e₂
    have h₃ := isSame_bool h₃.symm
    injection h₃ with h₃
    rw [← hc]; exact h₃
  · refine .gives (at_ 4) rfl fun E r _ he _ _ => post_ fun x y e => ?_
    subst e
    have he : toCompletion (.ok (.bool false) σ') = .ok (.completion n%"normal" x y) σ' := he
    cases he
    exact ⟨⟨false, rfl⟩, nofun⟩

/-- The [[SetPrototypeOf]] of immutable prototype exotic objects (§10.4.7.1). -/
theorem immutablePrototypeMethod_returns (hl : PassesOn P H (specs P) n%"immutable prototype exotic object.[[SetPrototypeOf]]") :
    ReturnsWell P H (specs P) n%"immutable prototype exotic object.[[SetPrototypeOf]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"immutable prototype exotic object.[[SetPrototypeOf]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v, w]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  exact s.passed (Q := keepsPrototype) (r := r) (by decide) rfl rfl (at_ 1) (at_ 2) (Nat.le_of_ble_eq_true rfl) rfl rfl (h.elim (fun h w x e => absurd e (not_limit h.1)) id)
    (plain := fun u t x (hq : keepsPrototype _ _ _ _) o w e₁ e₂ => nomatch (hq o w e₁ e₂).1)

/-- OrdinaryPreventExtensions (§10.1.4.1). Of a TypedArray it is asked only when that has a fixed length. -/
theorem ordinaryPreventExtensions_sees : PassesOn P H (specs (M := M) P) n%"OrdinaryPreventExtensions" ∧ ReturnsWell P H (specs (M := M) P) n%"OrdinaryPreventExtensions" :=
  s.both (by decide) rfl (by decide) fun ws σ₀ hlen hneeds n => by
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"OrdinaryPreventExtensions") (by decide)
  refine .put s.answers (at_ 0) fun E w x σ₁ hE he hl₁ => ?_
  have hw : σ₁ = σ₀ ∧ recordIn v = some x ∧ (∀ o, v = .obj o → x = o) ∧ w = .bool false ∧ (v = .obj x → isThere (M.field σ₁ x n%"Extensible") = true) := by
    rcases he with he | ⟨he, ht⟩ <;>
      (obtain ⟨y, σ₂, ws, h₁, h₂, h₃⟩ := evalAll_cons_ok he
       obtain ⟨z, σ₃, ws', h₄, h₅, rfl⟩ := evalAll_cons_ok h₂
       obtain ⟨rfl, rfl⟩ := eval_var_ok h₁
       obtain ⟨rfl, rfl⟩ := evalAll_nil_ok h₅
       injection h₃ with h₃ h₆
       injection h₆ with h₆ _
       subst h₆
       have h₃ : v = _ := h₃.symm
       cases h₄)
    · refine ⟨rfl, by rw [h₃]; rfl, fun o e => ?_, rfl, fun e => ?_⟩ <;> (rw [h₃] at e; cases e)
    · refine ⟨rfl, by rw [h₃]; rfl, fun o e => ?_, rfl, fun _ => ht⟩
      rw [h₃] at e; cases e; rfl
  obtain ⟨rfl, hrec, hx, rfl, ht⟩ := hw
  refine ⟨fun _ => Stays.trans hl₁ (setExtensible_stays (hneeds.2.2.2.2.2 rfl x hrec)), ?_⟩
  refine .gives (at_ 1) rfl fun _ r _ he _ _ => ?_
  cases he
  refine s.post (a := n%"OrdinaryPreventExtensions") (by decide) rfl rfl ⟨⟨true, rfl⟩, fun o e _ => ?_⟩
  cases e
  obtain rfl := hx o rfl
  have hk : M.kind σ₁ x ≠ none := fun hk => by have := ht rfl; rw [field_nowhere hk] at this; cases this
  unfold IsClosed
  rw [M.laws.fields_eq, show M.fields _ x = _ from congrArg Contents.fields ((M.laws.setField_eq σ₁ x _ _ hk x).trans (ite_eq_left rfl)), find?_setIn, ite_eq_left rfl]

/-- The [[PreventExtensions]] of ordinary objects (§10.1.4). -/
theorem preventExtensionsMethod_sees : PassesOn P H (specs (M := M) P) n%"ordinary object.[[PreventExtensions]]" ∧ ReturnsWell P H (specs (M := M) P) n%"ordinary object.[[PreventExtensions]]" :=
  s.both (by decide) rfl (by decide) fun ws σ₀ hlen hneeds n => by
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[PreventExtensions]]") (by decide)
  refine s.named_with (at_ 0) (by decide) rfl (by decide) rfl rfl (vs := [v]) (fun E => rfl) (fun _ => needs_passed (g := n%"ordinary object.[[PreventExtensions]]") hneeds rfl (by decide) (by decide) (by decide))
    fun r σ' b' _ _ h => ?_
  rcases h with ⟨_, h⟩ | h
  · cases h
  have h : prevents [v] σ₀ r σ' := h
  refine .gives (at_ 1) rfl fun E w' hE he _ _ => ?_
  exact Setting.returned (g := n%"ordinary object.[[PreventExtensions]]") (Q := prevents) (ws := [v]) (x := 1) (r := r) rfl he
    (fun t σ' _ h => s.post (by decide) rfl rfl fun _ _ e => by cases e; exact h) ⟨h.1, h⟩

/-! ## What begins with the object's own property -/

/-- What is known after "Let _ownDesc_ be ? _O_.[[GetOwnProperty]](_P_)", of an object that has that method from ordinary objects or from String objects: the local has a description of the property.
-/
theorem Setting.owns {full : Prop} {g : AlgId} {q : Proc} {ws : List (Value M)} {L : Locals M} {d x : Nat} {o : Ref} {k : Key M.toSorts} {p₀ p₁ : Notation.StepPath}
    (h₀ : Machine.fetch P g 0 = some ⟨p₀, .call d (.internalMethod n%"GetOwnProperty") [.var 0, .var 1]⟩) (h₁ : Machine.fetch P g 1 = some ⟨p₁, .returnIfAbrupt x (.var d)⟩)
    (hx : local? L 0 = .obj o) (hk : local? L 1 = k.val) (hd : d < L.size) (ho : Speaks P σ₀ o) (hf : IsTyped σ₀ o → ¬IsNumeric P k)
    (abrupt : ∀ t u r σ', t ≠ n%"normal" → Claims P (specs P) g (initialLocals ws q.size) σ₀ (.completion t u r) σ')
    (next : ∀ r c σ' b', tellsOwn P σ₀ o k c σ' → FineFor P H (specs P) g full (initialLocals ws q.size) σ₀ n b' 2 (setLocal (setLocal L d r) x c) σ') :
    FineFor P H (specs P) g full (initialLocals ws q.size) σ₀ n b 0 L σ₀ := by
  have hargs (E : Env M) : evalArgs E L [.var 0, .var 1] σ₀ = .ok [.obj o, k.val] σ₀ := (args_are [0, 1]).trans (by simp only [List.map, hx, hk])
  refine s.own_property h₀ hargs ho hf fun r σ' b' _ h => ?_
  refine .unwrap s.answers h₁ (v := r) (local?_same r hd) (fun c t e => ?_) fun t u r' e ht => by subst e; exact abrupt t u r' σ' ht
  subst e
  rcases h with h | h
  · exact absurd rfl (not_limit h)
  · exact next _ c σ' b' (h c t rfl)

omit s in
/-- An object that has the property: the local has a description of it. -/
theorem owned {o : Ref} {k : Key M.toSorts} {c : Value M} {p : Property M.toSorts} (h : tellsOwn P σ₀ o k c σ') (hp : own P σ₀ o k = some p) : ∃ r p', c = .record r ∧ Near p p' ∧ Describes σ' r p' := by
  rcases h.2.1 with ⟨hn, _⟩ | ⟨q, p', r, hq, hnear, rfl, hd⟩
  · rw [hp] at hn; cases hn
  · rw [hp] at hq; cases hq
    exact ⟨r, p', rfl, hnear, hd⟩

omit s in
theorem gets_near {p p' : Property M.toSorts} {v : Value M} (h : Near p p') (hg : gets v p') : gets v p := by
  rcases h with rfl | ⟨_, _, _, _, rfl, rfl⟩
  · exact hg
  · exact nofun

omit s in
theorem refuses_near {p p' : Property M.toSorts} {v : Value M} (h : Near p p') (hg : refuses v p') : refuses v p := by
  rcases h with rfl | ⟨_, _, _, _, rfl, rfl⟩
  · exact hg
  · exact nofun

omit s in
/-- An object that is asked for a property: nothing is said of one that answers [[GetOwnProperty]] itself, nor of a key for which it has no fixed property. -/
theorem asked (ws : List (Value M)) (σ₀ : M.Store) :
    (∃ (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts) (rest : List (Value M)), ws = .obj o :: k.val :: rest ∧ IsPlain P σ₀ o ∧ own P σ₀ o k = some p ∧ isFixed p = true) ∨
    ∀ (o : Ref) (k : Key M.toSorts) p rest, ws = .obj o :: k.val :: rest → IsPlain P σ₀ o → own P σ₀ o k = some p → isFixed p = true → False := by
  by_cases h : ∃ (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts) (rest : List (Value M)), ws = .obj o :: k.val :: rest ∧ IsPlain P σ₀ o ∧ own P σ₀ o k = some p ∧ isFixed p = true
  · exact .inl h
  · exact .inr fun o k p rest h₁ h₂ h₃ h₄ => h ⟨o, k, p, rest, h₁, h₂, h₃, h₄⟩

omit s in
/-- What a Record describes is one thing, as far as [[Set]] asks for it. -/
theorem refuses_same {c : Ref} {p p' : Property M.toSorts} {v : Value M} (h : Describes σ c p) (h' : Describes σ c p') (hr : refuses v p) : refuses v p' := by
  cases p with
  | data w wr e f => cases p' with
    | data w' wr' e' f' =>
      have : Val.bool wr = Val.bool wr' := (h.at n%"Writable").symm.trans (h'.at n%"Writable")
      intro hw; exact hr (by injection this with this; exact this.trans hw)
    | accessor _ _ _ _ => exact absurd h'.accessor.1 h.data.1
  | accessor g t e f => cases p' with
    | data _ _ _ _ => exact absurd h.accessor.1 h'.data.1
    | accessor g' t' e' f' =>
      have : t.val = t'.val := (h.at n%"Set").symm.trans (h'.at n%"Set")
      intro hu; exact hr (this.trans hu)

/-- OrdinaryHasProperty (§10.1.7.1). -/
theorem hasProperty_returns (hl : PassesOn P H (specs P) n%"OrdinaryHasProperty") : ReturnsWell P H (specs P) n%"OrdinaryHasProperty" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"OrdinaryHasProperty") (by decide)
  rcases asked ws σ₀ with ⟨o, k, p, rest, rfl, ho, hp, hfix⟩ | hv
  case inr => exact .anything fun r σ' => s.post (a := n%"OrdinaryHasProperty") (by decide) rfl hlen fun _ _ _ o k p e ho hp hf => (hv o k p [] e ho hp hf).elim
  obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj (Nat.succ.inj hlen))
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ x y, r = .completion n%"normal" x y → x = .bool true) : (specs P).post n%"OrdinaryHasProperty" (initialLocals [.obj o, k.val] 5) σ₀ r σ' :=
    s.post (a := n%"OrdinaryHasProperty") (by decide) rfl rfl fun x y e _ _ _ _ _ _ _ => h x y e
  refine s.owns (q := { id := 0, size := 5, code := ⟨[]⟩ }) (at_ 0) (at_ 1) (o := o) (k := k) rfl rfl (Nat.le_of_ble_eq_true rfl) ho.owns.speaks (ho.free hp hfix) (fun t u r σ' ht => .inr (post_ fun _ _ e => by injection e with e _ _; exact absurd e ht))
    fun r c σ' b' hc => ?_
  refine .ask s.answers (at_ 2) rfl (fun _ _ _ => .gives (at_ 3) rfl fun _ r _ he _ _ => post_ fun x y e => ?_) fun _ _ ht => ?_
  · subst e
    have he : toCompletion (.ok (.bool true) σ') = .ok (.completion n%"normal" x y) σ' := he
    cases he; rfl
  · -- it has the property, so the local isn't *undefined*
    obtain ⟨c, _, rfl, _⟩ := owned hc hp
    cases (is_undefined_ok (not_ok ht)).1 rfl

/-- The [[HasProperty]] of ordinary objects (§10.1.7). -/
theorem hasPropertyMethod_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[HasProperty]]") : ReturnsWell P H (specs P) n%"ordinary object.[[HasProperty]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[HasProperty]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v, w]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  exact s.passed (Q := finds P) (r := r) (by decide) rfl rfl (at_ 1) (at_ 2) (Nat.le_of_ble_eq_true rfl) rfl rfl (h.elim (fun h w x e => absurd e (not_limit h.1)) id)
    (plain := fun u t w (hq : finds P _ _ _ _) o k p e₁ e₂ e₃ e₄ => nomatch hq o k p e₁ e₂ e₃ e₄)

omit s in
/-- A value as what an algorithm returns: itself when it is a Completion Record, and otherwise a normal one with it. -/
theorem returned_ok {e : Exp} {w : Value M} (h : Machine.eval E L (.asCompletion e) σ = .ok w σ') : ∃ v, Machine.eval E L e σ = .ok v σ' ∧ ∀ x y, w = .completion n%"normal" x y → x = v ∨ ∃ t u r, v = .completion t u r := by
  have h : toCompletion (Machine.eval E L e σ) = .ok w σ' := h
  cases he : Machine.eval E L e σ with
  | fail _ _ => rw [he] at h; cases h
  | ok v σ₁ =>
    rw [he] at h
    refine ⟨v, ?_⟩
    cases v with
    | completion t u r => cases h; exact ⟨rfl, fun _ _ _ => .inr ⟨_, _, _, rfl⟩⟩
    | _ => cases h; exact ⟨rfl, fun _ _ e => by injection e with _ e _; exact .inl e.symm⟩

omit s in
theorem value_plain (v : LanguageValue M.toSorts) {t : Name} {u r : Value M} : v.val ≠ .completion t u r := fun e => by have := v.isLanguageValue; rw [e] at this; cases this

/-- OrdinaryGet (§10.1.8.1). -/
theorem get_returns (hl : PassesOn P H (specs P) n%"OrdinaryGet") : ReturnsWell P H (specs P) n%"OrdinaryGet" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"OrdinaryGet") (by decide)
  rcases asked ws σ₀ with ⟨o, k, p, rest, rfl, ho, hp, hfix⟩ | hv
  case inr => exact .anything fun r σ' => s.post (a := n%"OrdinaryGet") (by decide) rfl hlen fun _ _ _ o k r p e ho hp hf => (hv o k p [r] e ho hp hf).elim
  obtain ⟨receiver, rfl⟩ := List.length_eq_one_iff.1 (Nat.succ.inj (Nat.succ.inj hlen))
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ x y, r = .completion n%"normal" x y → gets x p) : (specs P).post n%"OrdinaryGet" (initialLocals [.obj o, k.val, receiver] 7) σ₀ r σ' :=
    s.post (a := n%"OrdinaryGet") (by decide) rfl rfl fun x y e o' k' r' p' e' _ hp' _ => by
      obtain ⟨rfl, rfl, _⟩ := same_call e'
      rw [hp] at hp'; cases hp'
      exact h x y e
  refine s.owns (q := { id := 0, size := 7, code := ⟨[]⟩ }) (at_ 0) (at_ 1) (o := o) (k := k) rfl rfl (Nat.le_of_ble_eq_true rfl) ho.owns.speaks (ho.free hp hfix) (fun t u r σ' ht => .inr (post_ fun _ _ e => by injection e with e _ _; exact absurd e ht))
    fun r c σ' b' hc => ?_
  obtain ⟨c, p', rfl, hnear, hd⟩ := owned hc hp
  have post_ {r : Value M} {σ' : M.Store} (h : ∀ x y, r = .completion n%"normal" x y → gets x p') : (specs P).post n%"OrdinaryGet" (initialLocals [.obj o, k.val, receiver] 7) σ₀ r σ' :=
    post_ fun x y e => gets_near hnear (h x y e)
  refine .no s.answers (at_ 2) (fun E _ => rfl) ?_
  refine s.named (at_ 10) (by decide) rfl rfl rfl rfl (vs := [.record c]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, hr⟩ : σ₁ = σ' ∧ (r = .bool true ∧ isData σ' c ∨ r = .bool false ∧ ¬isData σ' c) := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 c rfl⟩
  cases p' with
  | data w wr e f =>
    obtain ⟨rfl, _⟩ := hr.resolve_right fun h => h.2 hd.data.2
    refine .yes s.answers (at_ 11) (fun E _ => rfl) ?_
    refine .gives (at_ 12) rfl fun E r _ he _ _ => post_ fun x y e => ?_
    obtain ⟨v, hv, h⟩ := returned_ok he
    obtain ⟨rfl, _⟩ := field_ok (d := c) rfl hv
    have hw : M.field σ₁ c n%"Value" = w.val := hd.at n%"Value"
    rcases h x y e with rfl | ⟨t, u, r, h⟩
    · exact fun _ => hw
    · exact absurd (hw.symm.trans h) (value_plain w)
  | accessor g s' e f =>
    obtain ⟨rfl, _⟩ := hr.resolve_left fun h => hd.accessor.2 h.2
    refine .no s.answers (at_ 11) (fun E _ => rfl) ?_
    refine s.named (at_ 13) (by decide) rfl rfl rfl rfl (vs := [.record c]) (fun E => rfl) fun r σ₂ b₂ _ _ h => ?_
    obtain ⟨rfl, _⟩ : σ₂ = σ₁ ∧ True := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, trivial⟩
    refine .sure s.answers (at_ 14) rfl fun _ _ _ => ?_
    refine .read s.answers (at_ 15) rfl fun E v _ he => ?_
    obtain ⟨rfl, _⟩ := field_ok (d := c) rfl he
    have hg : M.field σ₂ c n%"Get" = g.val := hd.at n%"Get"
    by_cases hu : g.val = .undefined
    case neg => exact .anything fun _ _ => post_ fun _ _ _ h => absurd h hu
    refine .ask s.answers (at_ 16) rfl (fun _ _ _ => ?_) fun _ _ ht => ?_
    · refine .gives (at_ 17) rfl fun E r _ he _ _ => post_ fun x y e _ => ?_
      subst e
      have he : toCompletion (.ok .undefined σ₂) = .ok (.completion n%"normal" x y) σ₂ := he
      cases he; rfl
    · exact nomatch (is_undefined_ok ht).2 (hg.trans hu)

/-- The [[Get]] of ordinary objects (§10.1.8). -/
theorem getMethod_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[Get]]") : ReturnsWell P H (specs P) n%"ordinary object.[[Get]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, d, rfl⟩ : ∃ v w d, ws = [v, w, d] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | cases hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[Get]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v, w, d]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  refine s.passed (Q := reads P) (r := r) (by decide) rfl rfl (at_ 1) (at_ 2) (Nat.le_of_ble_eq_true rfl) rfl rfl (h.elim (fun h w x e => absurd e (not_limit h.1)) id)
    (plain := fun u t w (hq : reads P _ _ _ _) o k r p e₁ e₂ e₃ e₄ => ?_)
  have hq := hq o k r p e₁ e₂ e₃ e₄
  cases p with
  | data w _ _ _ => exact fun hw => absurd (hq hw).symm (value_plain w)
  | accessor g _ _ _ => exact fun hu => nomatch hq hu


/-- OrdinarySetWithOwnDescriptor (§10.1.9.2), when it gets a description of the property. -/
theorem setWithOwnDescriptor_returns (hl : PassesOn P H (specs P) n%"OrdinarySetWithOwnDescriptor") : ReturnsWell P H (specs P) n%"OrdinarySetWithOwnDescriptor" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"OrdinarySetWithOwnDescriptor") (by decide)
  obtain ⟨o, k, w, r, d, rfl⟩ : ∃ o k w r d, ws = [o, k, w, r, d] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hlen
  clear hlen
  by_cases hv : ∃ c p, d = .record c ∧ Describes σ₀ c p
  case neg =>
    refine .anything fun r σ' => s.post (a := n%"OrdinarySetWithOwnDescriptor") (by decide) rfl rfl fun _ _ _ _ _ _ _ d p e h => ?_
    injection e with _ e; injection e with _ e; injection e with _ e; injection e with _ e; injection e with e _
    exact absurd ⟨d, p, e, h⟩ hv
  obtain ⟨c, p, rfl, hd⟩ := hv
  have post_ {v : Value M} {σ' : M.Store} (h : ∀ x y, v = .completion n%"normal" x y → refuses x p) : (specs P).post n%"OrdinarySetWithOwnDescriptor" (initialLocals [o, k, w, r, .record c] 11) σ₀ v σ' := by
    refine s.post (a := n%"OrdinarySetWithOwnDescriptor") (by decide) rfl rfl fun x y e _ _ _ _ _ p' e' hd' => ?_
    injection e' with _ e'; injection e' with _ e'; injection e' with _ e'; injection e' with _ e'; injection e' with e' _
    cases e'
    exact refuses_same hd hd' (h x y e)
  refine .no s.answers (at_ 0) (fun E _ => rfl) ?_
  refine s.named (at_ 8) (by decide) rfl rfl rfl rfl (vs := [.record c]) (fun E => rfl) fun r' σ₁ b₁ _ _ h => ?_
  obtain ⟨rfl, hr⟩ : σ₁ = σ₀ ∧ (r' = .bool true ∧ isData σ₀ c ∨ r' = .bool false ∧ ¬isData σ₀ c) := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, h.2 c rfl⟩
  have no {pc n : Nat} {b : M.Store} {L : Locals M} {p' : Notation.StepPath} (hf : Machine.fetch P n%"OrdinarySetWithOwnDescriptor" pc = some ⟨p', .ret (.asCompletion (.lit (.bool false)))⟩) :
      FineFor P H (specs P) n%"OrdinarySetWithOwnDescriptor" False (initialLocals [o, k, w, r, .record c] 11) σ₁ n b pc L σ₁ := by
    refine .gives hf rfl fun E v _ he _ _ => post_ fun x y e => ?_
    subst e
    have he : toCompletion (.ok (.bool false) σ₁) = .ok (.completion n%"normal" x y) σ₁ := he
    cases he
    cases p <;> exact fun _ => rfl
  cases p with
  | data v wr e f =>
    obtain ⟨rfl, _⟩ := hr.resolve_right fun h => h.2 hd.data.2
    refine .yes s.answers (at_ 9) (fun E _ => rfl) ?_
    have hw : M.field σ₁ c n%"Writable" = .bool wr := hd.at n%"Writable"
    cases wr with
    | true => exact .anything fun _ _ => post_ fun _ _ _ => nofun
    | false =>
      refine .ask s.answers (at_ 10) rfl (fun _ _ _ => no (at_ 11)) fun _ _ ht => ?_
      obtain ⟨v₁, v₂, h₁, h₂, h₃⟩ := is_ok rfl rfl ht
      obtain ⟨rfl, _⟩ := field_ok (d := c) rfl h₁
      cases h₂
      rw [hw] at h₃; cases h₃
  | accessor g s' e f =>
    obtain ⟨rfl, _⟩ := hr.resolve_left fun h => hd.accessor.2 h.2
    refine .no s.answers (at_ 9) (fun E _ => rfl) ?_
    refine s.named (at_ 30) (by decide) rfl rfl rfl rfl (vs := [.record c]) (fun E => rfl) fun r' σ₂ b₂ _ _ h => ?_
    obtain ⟨rfl, _⟩ : σ₂ = σ₁ ∧ True := h.elim (fun h => nomatch h.2) fun h => ⟨h.1, trivial⟩
    refine .sure s.answers (at_ 31) rfl fun _ _ _ => ?_
    refine .read s.answers (at_ 32) rfl fun E v _ he => ?_
    obtain ⟨rfl, _⟩ := field_ok (d := c) rfl he
    have hg : M.field σ₂ c n%"Set" = s'.val := hd.at n%"Set"
    by_cases hu : s'.val = .undefined
    case neg => exact .anything fun _ _ => post_ fun _ _ _ h => absurd h hu
    exact .ask s.answers (at_ 33) rfl (fun _ _ _ => no (at_ 34)) fun _ _ ht => nomatch (is_undefined_ok ht).2 (hg.trans hu)

/-- OrdinarySet (§10.1.9.1). -/
theorem set_returns (hl : PassesOn P H (specs P) n%"OrdinarySet") : ReturnsWell P H (specs P) n%"OrdinarySet" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"OrdinarySet") (by decide)
  rcases asked ws σ₀ with ⟨o, k, p, rest, rfl, ho, hp, hfix⟩ | hv
  case inr => exact .anything fun r σ' => s.post (a := n%"OrdinarySet") (by decide) rfl hlen fun _ _ _ o k w r p e ho hp hf => (hv o k p [w, r] e ho hp hf).elim
  obtain ⟨w, receiver, rfl⟩ := two (Nat.succ.inj (Nat.succ.inj hlen))
  have post_ {r : Value M} {σ' : M.Store} (h : normally (fun _ _ v _ => refuses v p) [] σ₀ r σ') : (specs P).post n%"OrdinarySet" (initialLocals [.obj o, k.val, w, receiver] 6) σ₀ r σ' :=
    s.post (a := n%"OrdinarySet") (by decide) rfl rfl fun x y e o' k' w' r' p' e' _ hp' _ => by
      obtain ⟨rfl, rfl, _⟩ := same_call e'
      rw [hp] at hp'; cases hp'
      exact h x y e
  refine s.owns (q := { id := 0, size := 6, code := ⟨[]⟩ }) (at_ 0) (at_ 1) (o := o) (k := k) rfl rfl (Nat.le_of_ble_eq_true rfl) ho.owns.speaks (ho.free hp hfix) (fun t u r σ' ht => .inr (post_ fun _ _ e => by injection e with e _ _; exact absurd e ht))
    fun r c σ' b' hc => ?_
  obtain ⟨c, p', rfl, hnear, hd⟩ := owned hc hp
  refine s.named (at_ 2) (by decide) rfl rfl rfl rfl (vs := [.obj o, k.val, w, receiver, .record c]) (fun E => by cases k <;> rfl) fun r σ₁ b₁ _ _ h => ?_
  refine .unwrap s.answers (at_ 3) (v := r) rfl (fun v t e => ?_) fun t u x e ht => .inr (post_ fun x y e' => by rw [e] at e'; injection e' with e' _ _; exact absurd e' ht)
  subst e
  have hr : refuses v p := by
    rcases h with h | h
    · exact absurd rfl (not_limit h.1)
    · exact refuses_near hnear (h v t rfl _ k w receiver c p' rfl hd)
  refine .gives (at_ 4) rfl fun E x _ he _ _ => post_ fun u y e => ?_
  subst e
  rcases completion_ok he rfl with ⟨rfl, _⟩ | ⟨e₁, _⟩
  · cases p <;> exact fun hw => nomatch hr hw
  · injection e₁ with _ e₁ _
    subst e₁; exact hr

/-- The [[Set]] of ordinary objects (§10.1.9). -/
theorem setMethod_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[Set]]") : ReturnsWell P H (specs P) n%"ordinary object.[[Set]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, d, r, rfl⟩ : ∃ v w d r, ws = [v, w, d, r] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[Set]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v, w, d, r]) (fun E => rfl) fun r' σ' b' _ _ h => ?_
  refine s.passed (Q := writes P) (r := r') (by decide) rfl rfl (at_ 1) (at_ 2) (Nat.le_of_ble_eq_true rfl) rfl rfl (h.elim (fun h w x e => absurd e (not_limit h.1)) id)
    (plain := fun u t w (hq : writes P _ _ _ _) o k w r p e₁ e₂ e₃ e₄ => ?_)
  have hq := hq o k w r p e₁ e₂ e₃ e₄
  cases p <;> exact fun hw => nomatch hq hw

/-! ## Keys -/

omit s in
theorem perm_insert {n : Nat} {k : Value M} : ∀ ks : List (Nat × Value M), (Prim.insertIndex n k ks).Perm ((n, k) :: ks)
  | [] => .refl _
  | (m, j) :: rest => by
    unfold Prim.insertIndex
    split
    · exact .refl _
    · exact ((perm_insert rest).cons _).trans (.swap _ _ _)

omit s in
theorem reverseKeys_eq : ∀ (ks : List (Nat × Value M)) (acc : List (Value M)), Prim.reverseKeys ks acc = (ks.map (·.2)).reverse ++ acc
  | [], _ => rfl
  | (_, k) :: ks, acc => by unfold Prim.reverseKeys; rw [reverseKeys_eq ks]; simp

omit s in
/-- The keys that are array indices, the other Strings and the Symbols are all keys, each once. -/
theorem keys_perm : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)), ((Prim.indexKeys ks acc).map (·.2) ++ (Prim.stringKeys ks ++ Prim.symbolKeys ks)).Perm (acc.map (·.2) ++ ks.map Key.val)
  | [], acc => by unfold Prim.indexKeys Prim.stringKeys Prim.symbolKeys; simp
  | .sym r :: ks, acc => by
    unfold Prim.indexKeys Prim.stringKeys Prim.symbolKeys
    refine (List.Perm.trans ?_ ((keys_perm ks acc).cons (.sym r))).trans ?_
    · rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle
    · exact List.perm_middle.symm
  | .str t :: ks, acc => by
    unfold Prim.indexKeys Prim.stringKeys Prim.symbolKeys
    split
    · next n h =>
      refine (keys_perm ks _).trans ?_
      refine (((perm_insert acc).map (·.2)).append_right _).trans ?_
      exact List.perm_middle.symm
    · next h =>
      refine (List.Perm.trans ?_ ((keys_perm ks acc).cons (.str t))).trans ?_
      · exact List.perm_middle
      · exact List.perm_middle.symm

omit s in
/-- Another object than the List that is written has what it had. -/
theorem push_other {l : Ref} {v : Value M} {o : Ref} (h : o ≠ l) : M.contents (M.push σ l v) o = M.contents σ o := by
  by_cases hk : M.kind σ l = none
  · exact (M.laws.written_nowhere σ l hk).2.2.2.2.1 v o
  · exact (M.laws.push_eq σ l v hk o).trans (ite_eq_right h)

omit s in
/-- One element more. -/
theorem pushed {r : Ref} {vs : List (Value M)} (kind : M.kind σ r ≠ none) (h : M.elems σ r = vs) (v : Value M) : M.kind (M.push σ r v) r ≠ none ∧ M.elems (M.push σ r v) r = vs ++ [v] := by
  have at_ := (M.laws.push_eq σ r v kind r).trans (ite_eq_left rfl)
  exact ⟨by rw [show M.kind (M.push σ r v) r = M.kind σ r from congrArg Contents.kind at_]; exact kind, (congrArg Contents.elems at_).trans (by rw [h])⟩

omit s in
/-- A new List with these elements. -/
theorem newList_ok {vs : List (Value M)} {v : Value M} (h : Prim.newList vs σ = .ok v σ') : ∃ r, v = .list r ∧ M.contents σ r = .none M.toSorts ∧ M.kind σ' r ≠ none ∧ M.elems σ' r = vs := by
  unfold Prim.newList at h
  split at h
  next r σ₁ ha =>
  cases h
  have hn : M.contents σ r = .none M.toSorts := by have := M.laws.alloc_new σ n%"List" []; rw [ha] at this; exact this
  have hk : M.kind σ₁ r ≠ none := by
    have h₁ : r = (M.alloc σ n%"List" []).1 := by rw [ha]
    have h₂ : σ₁ = (M.alloc σ n%"List" []).2 := by rw [ha]
    subst h₂
    rw [show M.kind _ r = some n%"List" from congrArg Contents.kind ((M.laws.alloc_contents σ n%"List" [] r).trans (ite_eq_left h₁))]
    exact nofun
  have at_ := (M.laws.setElems_eq σ₁ r vs hk r).trans (ite_eq_left rfl)
  exact ⟨r, rfl, hn, by rw [show M.kind (M.setElems σ₁ r vs) r = M.kind σ₁ r from congrArg Contents.kind at_]; exact hk, congrArg Contents.elems at_⟩

/-- "For each … of …, do / Append … to _keys_" in any algorithm, from the line behind the one that makes the elements. `Q` is what is so of the locals that the loop doesn't write. -/
theorem Setting.appends {g : AlgId} {o l : Ref} {p₀ p₁ p₂ : Notation.StepPath} {pc x r c : Nat} {ks : List (Value M)} {Q : Locals M → Prop}
    (h₀ : Machine.fetch P g pc = some ⟨p₀, .next x r 2⟩) (h₁ : Machine.fetch P g (pc + 1) = some ⟨p₁, .act .append [.var x, .var c]⟩) (h₂ : Machine.fetch P g (pc + 2) = some ⟨p₂, .loop 2⟩) (hn : o ≠ l)
    (hxr : x ≠ r) (hQ : ∀ L v w, Q L → Q (setLocal (setLocal L r w) x v) ∧ x < L.size ∧ r < L.size ∧ local? L c = .list l)
    (next : ∀ (n : Nat) (b : M.Store) (L : Locals M) σ', Q L → M.kind σ' l ≠ none → M.contents σ' o = M.contents σ₀ o → M.elems σ' l = ks → FineFor P H (specs P) g False L₀ σ₀ n b (pc + 3) L σ') :
    ∀ (n : Nat) (rest done : List (Value M)) (b : M.Store) (L : Locals M) σ, done ++ rest = ks → Q L → local? L r = .rest rest → M.kind σ l ≠ none →
      M.contents σ o = M.contents σ₀ o → M.elems σ l = done → FineFor P H (specs P) g False L₀ σ₀ n b pc L σ := by
  intro n
  induction n with
  | zero => intros; exact trivial
  | succ n ih =>
    intro rest done b L σ hks hL h3 hk ho hl
    refine .next h₀ (fun v rest' hv => ?_) fun hv => ?_
    · rw [h3] at hv
      cases rest with
      | nil => cases hv
      | cons w rest =>
        cases hv
        obtain ⟨hL', hx, hr, _⟩ := hQ L v (.rest rest) hL
        refine .acts s.answers h₁ nofun nofun (vs := [v, .list l]) (fun E => (args_are [x, c]).trans ?_) fun E cx σ' cx' hr' hl' => ?_
        · simp only [List.map]
          rw [local?_same _ (by rw [size_setLocal]; exact hx), (hQ _ .absent .absent hL').2.2.2]
        · cases hr'
          refine ⟨False.elim, .loop h₂ ?_⟩
          have hp := pushed hk hl v
          exact ih rest (done ++ [v]) b _ _ (by rw [List.append_assoc]; exact hks) hL' (by rw [local?_apart _ hxr, local?_same _ hr]) hp.1 ((push_other hn).trans ho) hp.2
    · rw [h3] at hv
      cases rest with
      | nil => exact next _ b L σ hL hk ho (by rw [hl, ← hks, List.append_nil])
      | cons _ _ => cases hv

omit s in
/-- The elements of a List that a primitive makes of the keys of an object. -/
theorem keys_ok {x : Notation.Prim} {f : List (Key M.toSorts) → List (Value M)} {o : Ref} {v : Value M} (hf : ∀ E σ, Prim.run x E [.obj o] σ = Prim.newList (f (M.propKeys σ o)) σ) (h0 : local? L 0 = .obj o)
    (h : Machine.eval E L (.elements (.prim x [.var 0])) σ = .ok v σ') : v = .rest (f (M.propKeys σ o)) ∧ Grows σ σ' := by
  have h : elementsOf (runPrim x E (evalArgs E L [.var 0] σ)) = .ok v σ' := h
  rw [show evalArgs E L [.var 0] σ = .ok [.obj o] σ from (args_are [0]).trans (by simp only [List.map, h0])] at h
  have h : elementsOf (Prim.run x E [.obj o] σ) = .ok v σ' := h
  rw [hf] at h
  cases hn : Prim.newList (f (M.propKeys σ o)) σ with
  | fail _ _ => rw [hn] at h; cases h
  | ok w σ₁ =>
    rw [hn] at h
    obtain ⟨r, rfl, _, _, he⟩ := newList_ok hn
    cases h
    exact ⟨by rw [he], grows_ok newList_adds hn⟩

/-- The same from the line that makes the elements: a part of the keys that the object had in the beginning. -/
theorem Setting.parts {g : AlgId} {o l : Ref} {p₀ p₁ p₂ p₃ : Notation.StepPath} {pc x r c : Nat} {Q : Locals M → Prop} {y : Notation.Prim} {f : List (Key M.toSorts) → List (Value M)} {ks : List (Value M)}
    (hf : ∀ E σ, Prim.run y E [.obj o] σ = Prim.newList (f (M.propKeys σ o)) σ) (h₀ : Machine.fetch P g pc = some ⟨p₀, .eval r (.elements (.prim y [.var 0]))⟩)
    (h₁ : Machine.fetch P g (pc + 1) = some ⟨p₁, .next x r 2⟩) (h₂ : Machine.fetch P g (pc + 2) = some ⟨p₂, .act .append [.var x, .var c]⟩) (h₃ : Machine.fetch P g (pc + 3) = some ⟨p₃, .loop 2⟩)
    (hn : o ≠ l) (there : There σ₀ o) (hxr : x ≠ r) (hQ : ∀ L v w, Q L → Q (setLocal (setLocal L r w) x v) ∧ x < L.size ∧ r < L.size ∧ local? L c = .list l) (hw : ∀ L w, Q L → Q (setLocal L r w) ∧ local? L 0 = .obj o)
    (hL : Q L) (hk : M.kind σ l ≠ none) (ho : M.contents σ o = M.contents σ₀ o) (he : M.elems σ l = ks)
    (next : ∀ (n : Nat) (b : M.Store) (L : Locals M) σ', Q L → M.kind σ' l ≠ none → M.contents σ' o = M.contents σ₀ o → M.elems σ' l = ks ++ f (M.propKeys σ₀ o) →
      FineFor P H (specs P) g False L₀ σ₀ n b (pc + 4) L σ') : FineFor P H (specs P) g False L₀ σ₀ n b pc L σ := by
  refine .eval s.answers h₀ fun E v σ' _ hv => ?_
  obtain ⟨rfl, hg⟩ := keys_ok hf (hw L .absent hL).2 hv
  have hc : M.contents σ' o = M.contents σ₀ o := (hg.keeps o (fun e => there (ho.symm.trans e))).trans ho
  have hl : M.contents σ' l = M.contents σ l := hg.keeps l (there_of_kind hk)
  rw [show M.propKeys σ o = M.propKeys σ₀ o from congrArg Contents.propKeys ho]
  exact s.appends h₁ h₂ h₃ hn hxr hQ (next := next) n (f (M.propKeys σ₀ o)) ks b _ σ' rfl (hw L _ hL).1 (local?_same _ (hQ L .absent .absent hL).2.2.1)
    (by rw [show M.kind σ' l = M.kind σ l from congrArg Contents.kind hl]; exact hk) hc ((congrArg Contents.elems hl).trans he)

/-- OrdinaryOwnPropertyKeys (§10.1.11.1). -/
theorem ownPropertyKeys_returns (hl : PassesOn P H (specs P) n%"OrdinaryOwnPropertyKeys") : ReturnsWell P H (specs P) n%"OrdinaryOwnPropertyKeys" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  have at_ := s.has.fetch (a := n%"OrdinaryOwnPropertyKeys") (by decide)
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  by_cases hv : ∃ o, v = .obj o ∧ There σ₀ o
  case neg => exact .anything fun r σ' => s.post (a := n%"OrdinaryOwnPropertyKeys") (by decide) rfl rfl fun o e ht => (hv ⟨o, (List.cons.inj e).1, ht⟩).elim
  obtain ⟨o, rfl, there⟩ := hv
  refine .eval s.answers (at_ 0) fun E v σ' _ hv => ?_
  obtain ⟨l, rfl, hnew, hk, hl⟩ : ∃ r, v = .list r ∧ M.contents σ₀ r = .none M.toSorts ∧ M.kind σ' r ≠ none ∧ M.elems σ' r = [] := newList_ok (show Prim.newList [] σ₀ = .ok v σ' from hv)
  have hg : Grows σ₀ σ' := grows_ok newList_adds (show Prim.newList [] σ₀ = .ok _ σ' from hv)
  have hn : o ≠ l := by rintro rfl; exact there hnew
  -- what the loops don't write
  let Q (L : Locals M) : Prop := L.size = 4 ∧ local? L 0 = .obj o ∧ local? L 1 = .list l
  have hw (L : Locals M) (w : Value M) (h : Q L) : Q (setLocal L 3 w) ∧ local? L 0 = .obj o :=
    ⟨⟨by rw [size_setLocal]; exact h.1, by rw [local?_apart _ (by decide)]; exact h.2.1, by rw [local?_apart _ (by decide)]; exact h.2.2⟩, h.2.1⟩
  have hQ (L : Locals M) (v w : Value M) (h : Q L) : Q (setLocal (setLocal L 3 w) 2 v) ∧ 2 < L.size ∧ 3 < L.size ∧ local? L 1 = .list l := by
    have h' := (hw L w h).1
    exact ⟨⟨by rw [size_setLocal]; exact h'.1, by rw [local?_apart _ (by decide)]; exact h'.2.1, by rw [local?_apart _ (by decide)]; exact h'.2.2⟩, by rw [h.1]; decide, by rw [h.1]; decide, h.2.2⟩
  refine s.parts (y := .ownArrayIndexKeys) (f := fun ks => Prim.reverseKeys (Prim.indexKeys ks []) []) (fun _ _ => rfl) (at_ 1) (at_ 2) (at_ 3) (at_ 4) hn there (by decide) hQ hw ⟨rfl, rfl, rfl⟩ hk (hg.keeps o there) hl
    fun n b L σ₁ hL hk ho he => ?_
  refine s.parts (y := .ownStringKeys) (f := Prim.stringKeys) (fun _ _ => rfl) (at_ 5) (at_ 6) (at_ 7) (at_ 8) hn there (by decide) hQ hw hL hk ho he fun n b L σ₂ hL hk ho he => ?_
  refine s.parts (y := .ownSymbolKeys) (f := Prim.symbolKeys) (fun _ _ => rfl) (at_ 9) (at_ 10) (at_ 11) (at_ 12) hn there (by decide) hQ hw hL hk ho he fun n b L σ₃ hL hk ho he => ?_
  refine .gives (at_ 13) rfl fun E r _ hr _ _ => ?_
  obtain ⟨rfl, _⟩ := eval_var_ok hr
  refine s.post (a := n%"OrdinaryOwnPropertyKeys") (by decide) rfl rfl fun o' e _ => ⟨l, hL.2.2, ?_, ?_⟩
  · cases e
    rw [he, reverseKeys_eq, List.append_nil, List.nil_append, List.append_assoc]
    exact ((List.reverse_perm _).append_right _).trans (keys_perm _ _)
  · cases e; exact ho

/-- The [[OwnPropertyKeys]] of ordinary objects (§10.1.11). -/
theorem ownPropertyKeysMethod_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[OwnPropertyKeys]]") : ReturnsWell P H (specs P) n%"ordinary object.[[OwnPropertyKeys]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[OwnPropertyKeys]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  rcases h with ⟨_, h⟩ | h
  · cases h
  have h : lists [v] σ₀ r σ' := h
  refine .gives (at_ 1) rfl fun E w hE he _ _ => s.post (a := n%"ordinary object.[[OwnPropertyKeys]]") (by decide) rfl rfl fun x y e o eo ho => ?_
  subst e
  obtain ⟨l, rfl, hp⟩ := h o eo ho
  rcases completion_ok he rfl with ⟨_, _, _, _, e₁⟩ | ⟨e₁, _⟩
  · cases e₁
  · injection e₁ with _ e₁ _
    exact ⟨l, e₁, hp⟩

end

end EcmaEngine.Invariants
