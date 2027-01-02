import EcmaEngine.Validate

/-!
# The other operations that change objects

[[DefineOwnProperty]] asks for the property with the object's own [[GetOwnProperty]] and [[IsExtensible]], which for an exotic object can run a program; [[Delete]] does so, too. What they find out is
so of the store that they write to, when the object is plain (`plain_before`). `createIntrinsics` writes to nothing but objects that it has made itself.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-- Where there is nothing, there is no field. -/
theorem field_nowhere {r : Ref} {f : Name} (h : M.kind σ r = none) : M.field σ r f = .absent := by
  rw [M.laws.fields_eq, show M.fields σ r = [] from congrArg Contents.fields (M.laws.contents_none σ r h)]; rfl

/-- The internal methods of an object that is there later are those that it has had, or it is new. -/
theorem methods_before (h : Stays P σ σ') {o : Ref} (ho : IsObject σ' o) {m : Name} (hm : isFirm m = true) (hf : M.field σ' o m = .absent) : M.field σ o m = .absent := by
  by_cases hk : M.kind σ o = none
  · exact field_nowhere hk
  · have ho' : IsObject σ o := by have := h.kind o hk; rw [show M.kind σ' o = _ from ho] at this; exact this.symm
    exact (h.method o m ho' hm).symm.trans hf

/-- The own properties of an object that is there later are in the store then, if they are at all: it has had them there, or it is new. -/
theorem speaks_before (h : Stays P σ σ') {o : Ref} (ho : IsObject σ' o) (hp : Speaks P σ' o) : Speaks P σ o := by
  by_cases hk : M.kind σ o = none
  · exact .inl (field_nowhere hk)
  · have ho' : IsObject σ o := by have := h.kind o hk; rw [show M.kind σ' o = _ from ho] at this; exact this.symm
    exact hp.imp (h.method o _ ho' (by decide)).symm.trans (Or.imp (fun hp => ⟨hp.numbers, hp.indices, (h.method o _ ho' (by decide)).symm.trans hp.property, hp.text.imp fun _ ⟨h₁, h₂⟩ =>
      ⟨(h.method o _ ho' (by decide)).symm.trans h₁, h₂⟩⟩) fun ⟨hr, ht⟩ => ⟨hr, (h.typed ho').1 ht⟩)

/-- The own properties of an object are the same where nothing that is there has got another field or property. -/
theorem own_rests {o : Ref} {k : Key M.toSorts} (hk : Rests σ σ') (ho : There σ o) (hp : IsTyped σ o → IsSeated P σ o ∨ ¬IsNumeric P k) : own P σ' o k = own P σ o k := by
  have field (f : Name) := hk.field o ho f
  have typed : IsTyped σ' o ↔ IsTyped σ o := by unfold IsTyped; rw [field, field, field]
  have elements (ht : IsSeated P σ o) : elementsIn P σ' o = elementsIn P σ o := by
    obtain ⟨u, hu, hou, _, _⟩ := ht.buffer
    have hf (f : Name) := hk.field u hou.there f
    unfold elementsIn roomIn; simp only [field, hu, hf]
  have same : elementOf P σ' o k = elementOf P σ o k := by
    unfold elementOf
    by_cases ht : IsTyped σ o
    · rcases hp ht with hs | hn
      · rw [elements hs]
        by_cases hi : IsIndexBelow (elementsIn P σ o) k
        · rw [ite_eq_left ⟨typed.2 ht, hi⟩, ite_eq_left ⟨ht, hi⟩]
        · rw [ite_eq_right fun h => hi h.2, ite_eq_right fun h => hi h.2]
      · rw [ite_eq_right fun h => hn h.2.numeric, ite_eq_right fun h => hn h.2.numeric]
    · rw [ite_eq_right fun h => ht (typed.1 h.1), ite_eq_right fun h => ht h.1]
  unfold own; rw [hk.prop o ho k, indexOf_same (field _) (field _), same]

theorem own_kept {o : Ref} (hk : Keeps σ σ') (ho : There σ o) (hp : Owns P σ o) (k : Key M.toSorts) : own P σ' o k = own P σ o k := own_rests (.of_keeps hk) ho fun ht => .inl (hp.seated ht)

/-- A TypedArray is an object, later and before. -/
theorem typed_before (h : Stays P σ σ') {o : Ref} (ho : IsObject σ' o) (ht : IsTyped σ o) : IsObject σ o ∧ IsTyped σ' o := by
  have hk : M.kind σ o ≠ none := fun hk => by have := ht.1; rw [field_nowhere hk] at this; cases this
  have ho := (h.kind o hk).symm.trans ho
  exact ⟨ho, (h.typed ho).2 ht⟩

theorem key_val {v : Value M} {k : Key M.toSorts} (h : v.key? = some k) : v = k.val := by
  cases v with
  | str s => cases h; rfl
  | sym r => cases h; rfl
  | _ => cases h

theorem key_of_val {k k' : Key M.toSorts} (h : k.val = k'.val) : k = k' := by
  have := congrArg Val.key? h; rw [key_key, key_key] at this; exact Option.some.inj this

/-- The object and the key are those of the call. -/
theorem same_call {o o' : Ref} {k k' : Key M.toSorts} {vs vs' : List (Value M)} (h : Val.obj o :: k.val :: vs = .obj o' :: k'.val :: vs') : o' = o ∧ k' = k ∧ vs' = vs := by
  injection h with h₁ h
  injection h with h₂ h
  cases h₁
  exact ⟨rfl, key_of_val h₂.symm ▸ rfl, h.symm⟩

/-- A value is *undefined*, or it is not. -/
theorem is_undefined_ok {x : Nat} {r : Bool} (h : test E L (.is (.var x) (.lit .undefined)) σ = .ok r σ') : r = true ↔ local? L x = .undefined := by
  obtain ⟨v, w, h₁, h₂, rfl⟩ := is_ok rfl rfl h
  obtain ⟨rfl, _⟩ := eval_var_ok h₁
  cases h₂
  exact ⟨isSame_undefined', fun e => by rw [e]; rfl⟩

/-- What a descriptor asks for is the same in a store that has grown. -/
theorem Obeys.before {d : Ref} {p : Property M.toSorts} (hg : Rests σ σ') (hd : Obeys σ' d p) : Obeys σ d p := by
  by_cases hk : M.kind σ d = none
  · -- there is no Record: it asks for nothing
    have no (f : Name) : M.field σ d f = .absent := field_nowhere hk
    refine ⟨by rw [no]; exact nofun, .inl (no _), ?_⟩
    cases p with
    | data v w e c => exact ⟨fun h => h.elim (fun h => h (no _)) fun h => h (no _), fun _ => ⟨by rw [no]; exact nofun, .inl (no _)⟩⟩
    | accessor g s e c => exact ⟨fun h => h.elim (fun h => h (no _)) fun h => h (no _), .inl (no _), .inl (no _)⟩
  · have same (f : Name) : M.field σ' d f = M.field σ d f := hg.field d (there_of_kind hk) f
    have h₁ := hd.configurable
    have h₂ := hd.enumerable
    have h₃ := hd.rest
    rw [same] at h₁
    rw [same] at h₂
    refine ⟨h₁, h₂, ?_⟩
    cases p with
    | data v w e c => unfold isAccessor Has at h₃ ⊢; simp only [same] at h₃; exact h₃
    | accessor g s e c => unfold isData Has at h₃ ⊢; simp only [same] at h₃; exact h₃

section
variable (s : Setting M P H)
include s

/-- A call of which nothing is known: some value comes back, in a later store. -/
theorem Setting.call {full : Prop} {p : Notation.StepPath} {d : Nat} {f : Callee} {args : List Exp} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (hn : ∀ g, f = .alg g → asksNothing g = true)
    (next : ∀ v σ' b', Stays P σ σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') : FineFor P H (specs P) a full L₀ σ₀ n b pc L σ :=
  .calls s.answers s.host s.checked s.fit hf (by rintro rfl; exact absurd (hn _ rfl) (by decide)) (fun _ E vs σ₁ q L₁ σ₂ hE _ hb => hb.free s.host s.checked s.fit hE hn)
    fun E vs σ₁ v σ' b' _ he _ h₁ _ => next v σ' b' ((Stays.of_grows (grows_ok (evalArgs_adds s.answers _ _ _ _) he)).trans h₁)

/-- A call of the [[GetOwnProperty]] of an object whose own properties are in the store, or indices of its String: what comes back is an error at a limit, or a description of the property. -/
theorem Setting.own_property {full : Prop} {p : Notation.StepPath} {d : Nat} {args : List Exp} {o : Ref} {k : Key M.toSorts} (hf : Machine.fetch P a pc = some ⟨p, .call d (.internalMethod n%"GetOwnProperty") args⟩)
    (hargs : ∀ E : Env M, evalArgs E L args σ = .ok [.obj o, k.val] σ) (ho : Speaks P σ o) (hk : IsTyped σ o → ¬IsNumeric P k)
    (next : ∀ v σ' b', Stays P σ σ' → IsLimit v ∨ normally (fun _ _ w σ' => tellsOwn P σ o k w σ') [] σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  rcases ho with ho | ho | ⟨hr, ho⟩
  · refine s.ordinary hf (g := n%"ordinary object.[[GetOwnProperty]]") rfl rfl rfl (by decide) rfl rfl rfl (vs := [k.val]) rfl hargs ho fun v σ' b' _ hst h => next v σ' b' hst (h.imp id fun h w x e => ?_)
    obtain ⟨hg, ht, hs⟩ : tellsOf M.prop σ o k w σ' := h w x e o k rfl
    exact ⟨hg, by rw [own_ordinary ho]; exact ht, hs⟩
  · have hm := ho.property
    refine s.method hf (fun E _ => by unfold internalMethodOf; rw [hm]) (g := n%"String exotic object.[[GetOwnProperty]]") rfl rfl (by decide) rfl rfl rfl (vs := [k.val]) rfl hargs
      fun v σ' b' _ hst h => next v σ' b' hst (h.imp id fun h w x e => h w x e o k rfl ho)
  · refine s.method hf (fun E _ => by unfold internalMethodOf; rw [ho.1]) (g := n%"TypedArray.[[GetOwnProperty]]") rfl rfl (by decide) rfl rfl rfl (vs := [k.val]) rfl hargs
      fun v σ' b' _ hst h => next v σ' b' hst (h.imp id fun h w x e => ?_)
    unfold tellsOwn tellsOf; rw [own_apart ho (hk ho)]; exact (h w x e hr.1 hr.2 o k rfl ho).1 (hk ho)

/-- A call of ValidateAndApplyPropertyDescriptor. -/
theorem Setting.validates {full : Prop} {p : Notation.StepPath} {d : Nat} {args : List Exp} {vs : List (Value M)} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg n%"ValidateAndApplyPropertyDescriptor") args⟩)
    (hl : vs.length = 5) (hargs : ∀ E : Env M, evalArgs E L args σ = .ok vs σ) (hasks : AsksRight P σ vs)
    (next : ∀ v σ' b', Stays P σ σ' → says P n%"ValidateAndApplyPropertyDescriptor" vs σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  have hq := s.has.def? (a := n%"ValidateAndApplyPropertyDescriptor") (by decide) rfl
  refine .calls s.answers s.host s.checked s.fit hf (by intro e; injection e with e; exact absurd e (by decide)) (fun _ E vs₁ σ₁ q₁ L₁ σ₂ hE he hb => ?_) fun E vs₁ σ₁ v σ' b' hE he h₀ h₁ hc => ?_
  all_goals rw [hargs E] at he; cases he
  · have hbe := hb.begins s.checked.ids
    obtain ⟨rfl, ws, hbi, rfl⟩ := canBegin_alg hq hb
    obtain ⟨rfl, rfl⟩ := bind_required rfl hl hbi
    have hid := s.checked.ids _ _ hq
    rw [hid] at hbe ⊢
    refine ⟨hbe, fun _ ws' e hl' => ?_, fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    have : ws = ws' := pad_inj (hl.trans hl'.symm) (congrArg Array.toList e)
    subst this; exact hasks
  · rcases hc.named s.checked hq rfl hl with ⟨_, h⟩ | h
    · cases h
    · exact next v σ' b' h₁ h

/-- OrdinaryDefineOwnProperty (§10.1.6.1). -/
theorem defineOwnProperty_fine {ws : List (Value M)} (hlen : ws.length = 3) (hpre : needs P n%"OrdinaryDefineOwnProperty" (initialLocals ws 6) σ₀) : FineFor P H (specs P) n%"OrdinaryDefineOwnProperty" True (initialLocals ws 6) σ₀ n σ₀ 0 (initialLocals ws 6) σ₀ := by
  obtain ⟨v, w, d, rfl⟩ : ∃ v w d, ws = [v, w, d] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | cases hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"OrdinaryDefineOwnProperty") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : normally (defines P) [v, w, d] σ₀ r σ') : (specs P).post n%"OrdinaryDefineOwnProperty" (initialLocals [v, w, d] 6) σ₀ r σ' :=
    s.post (a := n%"OrdinaryDefineOwnProperty") (by decide) rfl rfl h
  have abrupt {u x : Value M} {y : Name} {σ' : M.Store} (ht : y ≠ n%"normal") : Claims P (specs P) n%"OrdinaryDefineOwnProperty" (initialLocals [v, w, d] 6) σ₀ (.completion y u x) σ' :=
    .inr (post_ fun _ _ e => by injection e with e _ _; exact absurd e ht)
  -- what ValidateAndApplyPropertyDescriptor returns is a truth value
  have returns {n : Nat} {b σ : M.Store} {L : Locals M} {r : Value M} (hr : local? L 5 = r) (ht : ∃ t, r = .bool t)
      (h : ∀ (o : Ref) (k : Key M.toSorts) d', [v, w, d] = [.obj o, k.val, .record d'] → IsObject σ₀ o → IsPlain P σ₀ o → r = .bool true → allowed P σ₀ o k d') :
      FineFor P H (specs P) n%"OrdinaryDefineOwnProperty" True (initialLocals [v, w, d] 6) σ₀ n b 5 L σ := by
    refine .ret (at_ 5) fun E r' σ' _ he _ _ => post_ fun w' x e => ?_
    subst e
    obtain ⟨t, rfl⟩ := ht
    rcases completion_ok he hr with ⟨_, _, _, _, e₁⟩ | ⟨e₁, _⟩
    · cases e₁
    · injection e₁ with _ e₁ _
      subst e₁
      exact ⟨⟨t, rfl⟩, h⟩
  have apart (hr : ReadsNumbers P ∧ ReadsIndices M P) (o : Ref) (k : Key M.toSorts) (e₁ : v = .obj o) (e₂ : w = k.val) : IsObject σ₀ o → IsTyped σ₀ o → ¬IsNumeric P k := hpre.2.2.2.2.1 rfl hr.1 hr.2 o k e₁ e₂
  by_cases hv : ∃ (o : Ref) (k : Key M.toSorts), v = .obj o ∧ w = k.val ∧ Speaks P σ₀ o ∧ (IsTyped σ₀ o → ¬IsNumeric P k) ∧ M.field σ₀ o n%"IsExtensible" = .absent
  case neg =>
    -- an object that answers for itself: nothing is said of it
    have none_ {σ : M.Store} (hs : Stays P σ₀ σ) (o : Ref) (k : Key M.toSorts) (e₁ : v = .obj o) (e₂ : w = k.val) (ho : IsObject σ o) (hp : IsPlain P σ o) : False :=
      hv ⟨o, k, e₁, e₂, speaks_before hs ho hp.owns.speaks, fun ht => have h := typed_before hs ho ht; have hr := hp.owns.seated h.2; apart ⟨hr.numbers, hr.indices⟩ o k e₁ e₂ h.1 ht, methods_before hs ho (by decide) hp.asks⟩
    refine s.call (at_ 0) nofun fun r σ₁ b₁ h₁ => ?_
    refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c t e => ?_) fun t u x e ht => by subst e; exact abrupt ht
    refine s.call (at_ 2) (fun g e => by cases e; rfl) fun r' σ₂ b₂ h₂ => ?_
    refine .unwrap s.answers (at_ 3) (v := r') rfl (fun x t e => ?_) fun t u x e ht => by subst e; exact abrupt ht
    refine s.validates (at_ 4) (vs := [v, w, x, d, c]) rfl (fun E => rfl) (fun o k e d' c' e ho hp => ?_) fun r σ₃ b₃ _ h => ?_
    · injection e with e₁ e
      injection e with e₂ _
      exact (none_ (h₁.trans h₂) o k e₁ e₂ ho hp).elim
    · refine returns rfl h.1 fun o k d' e ho hp => ?_
      injection e with e₁ e
      injection e with e₂ _
      exact (none_ (.refl _) o k e₁ e₂ ho hp).elim
  obtain ⟨o, k, rfl, rfl, hg, hfree, hx⟩ := hv
  have hcase (ht : IsTyped σ₀ o) : IsSeated P σ₀ o ∨ ¬IsNumeric P k := .inr (hfree ht)
  refine s.own_property (at_ 0) (k := k) (fun E => rfl) hg hfree fun r σ₁ b₁ hs h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c t e => ?_) fun t u x e ht => by subst e; exact abrupt ht
  subst e
  rcases h with h | h
  · exact absurd rfl (not_limit h)
  obtain ⟨hgr, htells, hsame⟩ : tellsOwn P σ₀ o k c σ₁ := h c t rfl
  -- its [[IsExtensible]] is still the ordinary one
  have hx₁ : M.field σ₁ o n%"IsExtensible" = .absent := hsame.elim (fun hk => (hgr.field o hk _).trans hx) fun e => by rw [e]; exact hx
  refine s.named (at_ 2) (by decide) rfl rfl rfl rfl (vs := [.obj o]) (fun E => rfl) fun r' σ₂ b₂ _ _ h => ?_
  refine .unwrap s.answers (at_ 3) (v := r') rfl (fun x t e => ?_) fun t u x e ht => by subst e; exact abrupt ht
  subst e
  rcases h with ⟨h, _⟩ | h
  · exact absurd rfl (not_limit h)
  obtain ⟨rfl, hb⟩ := h x t rfl o rfl hx₁
  refine s.validates (at_ 4) (vs := [.obj o, k.val, x, d, c]) rfl (fun E => by cases k <;> rfl) (fun o' k' e d' c' e ho hp => ?_) fun r σ₃ b₃ _ h => ?_
  · injection e with e₁ e
    injection e with e₂ e
    injection e with e₃ e
    injection e with _ e
    injection e with e₅ _
    cases e₁
    obtain rfl := key_of_val e₂
    subst e₃ e₅
    obtain ⟨t, ht⟩ := hp.slot
    refine ⟨(hb t ht).trans ht.symm, ?_, fun htyped => ?_⟩
    -- the object was there before, or its store is the same
    · rcases hsame with hk | e
      · rw [own_rests hgr hk hcase]; exact htells
      · rw [e] at htells ⊢; exact htells
    · rcases hsame with hk | e
      · refine hfree ?_
        unfold IsTyped at htyped ⊢; rw [← hgr.field _ hk, ← hgr.field _ hk, ← hgr.field _ hk]; exact htyped
      · rw [e] at htyped; exact hfree htyped
  · refine returns rfl h.1 fun o' k' d' e ho hp hr => ?_
    injection e with e₁ e
    injection e with e₂ e
    injection e with e₃ _
    cases e₁
    obtain rfl := key_of_val e₂
    subst e₃
    obtain ⟨h₁, h₂⟩ := h.2 _ k x d' c rfl hr
    obtain ⟨t, ht⟩ := (hs.plain ho hp).slot
    refine ⟨fun hc hn => ?_, fun p hp' hf => ?_⟩
    · rcases htells with ⟨_, e⟩ | ⟨_, _, _, h, _⟩
      · exact h₁ e ((hb t ht).trans (ht.symm.trans ((hgr.field _ ho.there _).trans hc)))
      · rw [hn] at h; cases h
    · rcases htells with ⟨h, _⟩ | ⟨p₁, p', c', h, hnear, e, hd⟩
      · rw [h] at hp'; cases hp'
      · rw [h] at hp'; cases hp'
        exact Obeys.before hgr ((h₂ c' e p' hd (hnear.fixed.symm.trans hf) fun _ => .inr ⟨o, rfl, hs.object ho, hs.plain ho hp⟩).near hnear)

/-- OrdinaryDelete (§10.1.10.1). -/
theorem delete_fine {ws : List (Value M)} (hlen : ws.length = 2) : FineFor P H (specs P) n%"OrdinaryDelete" True (initialLocals ws 4) σ₀ n σ₀ 0 (initialLocals ws 4) σ₀ := by
  obtain ⟨v, w, rfl⟩ := two hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"OrdinaryDelete") (by decide)
  have post_ {r : Value M} {σ' : M.Store} (h : normally (deletes P) [v, w] σ₀ r σ') : (specs P).post n%"OrdinaryDelete" (initialLocals [v, w] 4) σ₀ r σ' :=
    s.post (a := n%"OrdinaryDelete") (by decide) rfl rfl h
  have abrupt {u x : Value M} {y : Name} {σ' : M.Store} (ht : y ≠ n%"normal") : Claims P (specs P) n%"OrdinaryDelete" (initialLocals [v, w] 4) σ₀ (.completion y u x) σ' :=
    .inr (post_ fun _ _ e => by injection e with e _ _; exact absurd e ht)
  have returns {n pc : Nat} {b σ : M.Store} {L : Locals M} {t : Bool} {p : Notation.StepPath} (hf : Machine.fetch P n%"OrdinaryDelete" pc = some ⟨p, .ret (.asCompletion (.lit (.bool t)))⟩)
      (h : ∀ (o : Ref) (k : Key M.toSorts) q, v = .obj o → w = k.val → IsObject σ₀ o → IsPlain P σ₀ o → t = true → own P σ₀ o k = some q → isFixed q = false) :
      FineFor P H (specs P) n%"OrdinaryDelete" True (initialLocals [v, w] 4) σ₀ n b pc L σ := by
    refine .gives hf rfl fun _ r _ he _ _ => post_ fun w' x e => ?_
    subst e
    have he : toCompletion (.ok (.bool t) σ) = .ok (.completion n%"normal" w' x) σ := he
    cases he
    refine ⟨⟨t, rfl⟩, fun o k q e ho hp ht hq => ?_⟩
    injection e with e₁ e
    injection e with e₂ _
    exact h o k q e₁ e₂ ho hp (by injection ht) hq
  -- what is removed
  have removes {n : Nat} {b σ : M.Store} {L : Locals M} (h0 : local? L 0 = v) (h1 : local? L 1 = w)
      (still : ∀ (o : Ref) (k : Key M.toSorts) q, v = .obj o → w = k.val → IsObject σ o → IsPlain P σ o → M.prop σ o k = some q → isFixed q = false)
      (h : ∀ (o : Ref) (k : Key M.toSorts) q, v = .obj o → w = k.val → IsObject σ₀ o → IsPlain P σ₀ o → own P σ₀ o k = some q → isFixed q = false) :
      FineFor P H (specs P) n%"OrdinaryDelete" True (initialLocals [v, w] 4) σ₀ n b 5 L σ := by
    refine .acts s.answers (at_ 5) nofun nofun (vs := [w, v]) (fun E => (args_are [1, 0]).trans (by simp only [List.map, h0, h1])) fun E cx σ' cx' hr hl => ?_
    refine ⟨fun _ => Stays.trans hl ?_, returns (at_ 6) fun o k q e₁ e₂ ho hp _ hq => h o k q e₁ e₂ ho hp hq⟩
    replace hr : Act.removeOwnProperty E [w, v] σ cx = .ok σ' cx' := hr
    unfold Act.removeOwnProperty at hr
    split at hr
    · next heq =>
      injection heq with e₁ heq
      injection heq with e₂ _
      subst e₁ e₂
      split at hr
      · next k hk =>
        cases hr
        exact removeProp_stays fun ho hp q hq => still _ k q rfl (key_val hk) ho hp hq
      · cases hr
    · cases hr
  by_cases hv : ∃ (o : Ref) (k : Key M.toSorts), v = .obj o ∧ w = k.val ∧ Speaks P σ₀ o ∧ (IsTyped σ₀ o → ¬IsNumeric P k)
  case neg =>
    -- a TypedArray has nothing in the store for a Number, and nothing that is fixed
    have none₀ (o : Ref) (k : Key M.toSorts) (q : Property M.toSorts) (e₁ : v = .obj o) (e₂ : w = k.val) (hp : IsPlain P σ₀ o) (hq : own P σ₀ o k = some q) : isFixed q = false := by
      rw [← Bool.not_eq_true]; exact fun hf => hv ⟨o, k, e₁, e₂, hp.owns.speaks, hp.free hq hf⟩
    have none_ {σ : M.Store} (hs : Stays P σ₀ σ) (o : Ref) (k : Key M.toSorts) (e₁ : v = .obj o) (e₂ : w = k.val) (ho : IsObject σ o) (hp : IsPlain P σ o) : M.prop σ o k = none := by
      have hno : ¬(IsTyped σ₀ o → ¬IsNumeric P k) := fun h => hv ⟨o, k, e₁, e₂, speaks_before hs ho hp.owns.speaks, h⟩
      obtain ⟨ht, hk⟩ := Classical.not_imp.1 hno
      exact hp.apart k (.inr ⟨(typed_before hs ho ht).2, Classical.not_not.1 hk⟩)
    refine s.call (at_ 0) nofun fun r σ₁ b₁ h₁ => ?_
    refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c t e => ?_) fun t u x e ht => by subst e; exact abrupt ht
    refine .branch s.answers (at_ 2) (fun _ _ _ _ => returns (at_ 3) fun o k q e₁ e₂ ho hp _ hq => none₀ o k q e₁ e₂ hp hq) fun E σ₂ _ ht => ?_
    have h₂ := h₁.trans (.of_grows (grows_ok (test_adds s.answers _ _ _ _) ht))
    refine .branch s.answers (at_ 4) (fun E σ₃ _ ht => ?_) fun _ _ _ _ => returns (at_ 7) nofun
    have h₃ := h₂.trans (.of_grows (grows_ok (test_adds s.answers _ _ _ _) ht))
    exact removes rfl rfl (fun o k q e₁ e₂ ho hp hq => by rw [none_ h₃ o k e₁ e₂ ho hp] at hq; cases hq) fun o k q e₁ e₂ ho hp hq => none₀ o k q e₁ e₂ hp hq
  obtain ⟨o, k, rfl, rfl, hg, hfree⟩ := hv
  refine s.own_property (at_ 0) (k := k) (fun E => rfl) hg hfree fun r σ₁ b₁ hs h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c t e => ?_) fun t u x e ht => by subst e; exact abrupt ht
  subst e
  rcases h with h | h
  · exact absurd rfl (not_limit h)
  obtain ⟨hgr, htells, hsame⟩ : tellsOwn P σ₀ o k c σ₁ := h c t rfl
  refine .ask s.answers (at_ 2) rfl (fun _ _ ht => ?_) fun _ _ ht => ?_
  · -- there is none
    refine returns (at_ 3) fun o' k' q e₁ e₂ ho hp _ hq => ?_
    cases e₁
    obtain rfl := key_of_val e₂
    obtain ⟨v, w, h₁, h₂, h₃⟩ := is_ok rfl rfl ht
    obtain ⟨rfl, _⟩ := eval_var_ok h₁
    cases h₂
    have hc : c = .undefined := isSame_undefined' h₃.symm
    rcases htells with ⟨hn, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · rw [hn] at hq; cases hq
    · rw [hc] at e; cases e
  refine .ask s.answers (at_ 4) rfl (fun _ _ h₄ => ?_) fun _ _ _ => returns (at_ 7) nofun
  have conf (q : Property M.toSorts) (hq : own P σ₀ o k = some q) : isFixed q = false := by
    rcases htells with ⟨hn, _⟩ | ⟨p, p', c', hp, hnear, e, hd⟩
    · rw [hn] at hq; cases hq
    · rw [hq] at hp; cases hp
      have := (field_is_ok (x := 2) (d := c') (L := setLocal (setLocal (initialLocals [.obj o, k.val] 4) 3 _) 2 c) (by rw [e]; rfl) h₄).1 rfl
      rw [hd.configurable] at this
      injection this with this
      rw [hnear.fixed]
      cases hf : isFixed p' with
      | false => rfl
      | true => rw [hf] at this; cases this
  refine removes rfl (by cases k <;> rfl) (fun o' k' q e₁ e₂ ho hp hq => ?_) fun o' k' q e₁ e₂ ho hp hq => ?_
  · cases e₁
    obtain rfl := key_of_val e₂
    refine conf q (own_prop ?_)
    rcases hsame with hk | e
    · exact (hgr.prop _ hk k).symm.trans hq
    · rw [← e]; exact hq
  · cases e₁; obtain rfl := key_of_val e₂; exact conf q hq

/-- OrdinarySetPrototypeOf (§10.1.2.1). Its loop writes nothing, whatever it meets on its way. -/
theorem setPrototypeOf_fine {ws : List (Value M)} (hlen : ws.length = 2) : FineFor P H (specs P) n%"OrdinarySetPrototypeOf" True (initialLocals ws 6) σ₀ n σ₀ 0 (initialLocals ws 6) σ₀ := by
  obtain ⟨v, w, rfl⟩ := two hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"OrdinarySetPrototypeOf") (by decide)
  have returns {n pc : Nat} {b σ : M.Store} {L : Locals M} {t : Bool} {p : Notation.StepPath} (hf : Machine.fetch P n%"OrdinarySetPrototypeOf" pc = some ⟨p, .ret (.lit (.bool t))⟩)
      (h : ∀ o, v = .obj o → t = true → IsClosed σ₀ o → Same w (M.field σ₀ o n%"Prototype")) : FineFor P H (specs P) n%"OrdinarySetPrototypeOf" True (initialLocals [v, w] 6) σ₀ n b pc L σ := by
    refine .gives hf rfl fun _ r _ he _ _ => ?_
    cases he
    refine s.post (a := n%"OrdinarySetPrototypeOf") (by decide) rfl rfl ⟨⟨t, rfl⟩, fun o w' e ht hc => ?_⟩
    injection e with e₁ e
    injection e with e₂ _
    subst e₂
    exact h o e₁ (by injection ht) hc
  -- an internal slot of the object
  refine .read s.answers (at_ 0) rfl fun E c hE he => ?_
  refine .ask s.answers (at_ 1) rfl (fun _ _ ht => returns (at_ 2) fun o e _ _ => ?_) fun _ _ _ => ?_
  · -- "If SameValue(_V_, _current_) is *true*, return *true*."
    subst e
    obtain ⟨rfl, _⟩ := s.has.slot_ok hE (x := 0) (o := o) rfl rfl he
    obtain ⟨x, y, h₁, h₂, h₃⟩ := is_ok rfl rfl ht
    cases h₂
    obtain ⟨u, t, h₄, h₅, rfl⟩ := same_ok rfl rfl h₁
    obtain ⟨rfl, _⟩ := eval_var_ok h₄
    obtain ⟨rfl, _⟩ := eval_var_ok h₅
    have h₃ : isSame (Val.bool (compared .value w (M.field σ₀ o n%"Prototype")) : Value M) (.bool true) = true := h₃.symm
    have := isSame_bool h₃
    injection this
  refine .read s.answers (at_ 3) rfl fun E x hE he => ?_
  refine .ask s.answers (at_ 4) rfl (fun _ _ _ => returns (at_ 5) nofun) fun _ _ ht => ?_
  -- from here on the object can be extended
  have open_ (o : Ref) (e : v = .obj o ∨ v = .record o) : ¬IsClosed σ₀ o := fun hc => by
    obtain rfl : x = M.field σ₀ o n%"Extensible" := by
      rcases e with rfl | rfl
      · exact (s.has.slot_ok hE (x := 0) (o := o) rfl rfl he).1
      · exact (field_ok (x := 0) rfl he).1
    obtain ⟨y, z, h₁, h₂, h₃⟩ := is_ok rfl rfl ht
    obtain ⟨rfl, _⟩ := eval_var_ok h₁
    cases h₂
    have : isSame (M.field σ₀ o n%"Extensible") (.bool false) = true := by rw [show M.field σ₀ o _ = _ from hc]; rfl
    exact absurd (h₃.trans this) nofun
  refine .read s.answers (at_ 6) rfl fun _ _ _ _ => .read s.answers (at_ 7) rfl fun _ _ _ _ => ?_
  -- the loop, at its condition
  have loop : ∀ {n : Nat} {b : M.Store} {L : Locals M}, local? L 0 = v → local? L 1 = w → FineFor P H (specs P) n%"OrdinarySetPrototypeOf" True (initialLocals [v, w] 6) σ₀ n b 8 L σ₀ := by
    intro n
    induction n with
    | zero => intros; trivial
    | succ n ih =>
      intro b L h0 h1
      -- the end of its body
      have again {L : Locals M} (h0 : local? L 0 = v) (h1 : local? L 1 = w) : FineFor P H (specs P) n%"OrdinarySetPrototypeOf" True (initialLocals [v, w] 6) σ₀ (n + 1) b 19 L σ₀ := .loop (at_ 19) (ih h0 h1)
      refine .ask s.answers (at_ 8) rfl (fun _ _ _ => ?_) fun _ _ _ => ?_
      · refine .ask s.answers (at_ 9) rfl (fun _ _ _ => ?_) fun _ _ _ => ?_
        · exact .read s.answers (at_ 10) rfl fun _ _ _ _ => .jump (at_ 11) (again ((local_set (by decide)).trans h0) ((local_set (by decide)).trans h1))
        refine .ask s.answers (at_ 12) rfl (fun _ _ _ => returns (at_ 13) nofun) fun _ _ _ => ?_
        refine .ask s.answers (at_ 15) rfl (fun _ _ _ => ?_) fun _ _ _ => ?_
        · exact .read s.answers (at_ 16) rfl fun _ _ _ _ => .jump (at_ 17) (again ((local_set (by decide)).trans h0) ((local_set (by decide)).trans h1))
        · exact .read s.answers (at_ 18) rfl fun _ _ _ _ => again ((local_set (by decide)).trans h0) ((local_set (by decide)).trans h1)
      · -- "Set _O_.[[Prototype]] to _V_."
        refine .put s.answers (at_ 20) fun E u r σ₁ hE he hl => ?_
        have he : σ₁ = σ₀ ∧ (v = .obj r ∨ v = .record r) := by
          rcases he with he | ⟨he, _⟩ <;>
            (obtain ⟨y, σ₂, ws, h₁, h₂, h₃⟩ := evalAll_cons_ok he
             obtain ⟨z, σ₃, ws', h₄, h₅, rfl⟩ := evalAll_cons_ok h₂
             obtain ⟨rfl, rfl⟩ := eval_var_ok h₁
             obtain ⟨rfl, rfl⟩ := eval_var_ok h₄
             obtain ⟨rfl, rfl⟩ := evalAll_nil_ok h₅
             injection h₃ with h₃ _
             rw [h0] at h₃)
          · exact ⟨rfl, .inr h₃.symm⟩
          · exact ⟨rfl, .inl h₃.symm⟩
        obtain ⟨rfl, hr⟩ := he
        exact ⟨fun _ => Stays.trans hl (setPrototype_stays (open_ r hr)), returns (at_ 21) fun o e _ hc => absurd hc (open_ o (.inl e))⟩
  exact loop rfl rfl

omit s in
/-- None of them is a part of its caller. -/
theorem not_quick {g : AlgId} (h : g ≠ n%"MakeBasicObject" := by decide) : ¬(specs (M := M) P).quick g := h

/-- Steps that are as they have to be for every list of arguments are all that an algorithm owes that asks for nothing. -/
theorem Setting.both {g : AlgId} {q : Proc} (ha : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (h₁ : g ≠ n%"MakeBasicObject")
    (h : ∀ (ws : List (Value M)) σ₀, ws.length = q.params.length → needs P g (initialLocals ws q.size) σ₀ → ∀ n, FineFor P H (specs P) g True (initialLocals ws q.size) σ₀ n σ₀ 0 (initialLocals ws q.size) σ₀) :
    PassesOn P H (specs (M := M) P) g ∧ ReturnsWell P H (specs (M := M) P) g := by
  have fine (L₀ : Locals M) (σ₀ : M.Store) (hpre : (specs P).pre g L₀ σ₀) (n : Nat) : FineFor P H (specs P) g True L₀ σ₀ n σ₀ 0 L₀ σ₀ := by
    obtain ⟨ws, hl', rfl⟩ := begins_steps (s.has.def? ha hq) hpre.1
    exact h ws σ₀ hl' hpre.2 n
  have hp : PassesOn P H (specs (M := M) P) g := .of_fine s.answers s.plain h₁ fine
  exact ⟨hp, .of_fine s.answers s.plain hp fun L₀ σ₀ hpre n => (fine L₀ σ₀ hpre n).weaken⟩

theorem defineOwnProperty_sees : PassesOn P H (specs (M := M) P) n%"OrdinaryDefineOwnProperty" ∧ ReturnsWell P H (specs (M := M) P) n%"OrdinaryDefineOwnProperty" :=
  s.both (by decide) rfl (by decide) fun _ _ hl hn _ => defineOwnProperty_fine s hl hn

theorem delete_sees : PassesOn P H (specs (M := M) P) n%"OrdinaryDelete" ∧ ReturnsWell P H (specs (M := M) P) n%"OrdinaryDelete" := s.both (by decide) rfl (by decide) fun _ _ hl _ _ => delete_fine s hl

theorem setPrototypeOf_sees : PassesOn P H (specs (M := M) P) n%"OrdinarySetPrototypeOf" ∧ ReturnsWell P H (specs (M := M) P) n%"OrdinarySetPrototypeOf" :=
  s.both (by decide) rfl (by decide) fun _ _ hl _ _ => setPrototypeOf_fine s hl

/-! ## The internal methods that pass the answer on -/

omit s in
/-- "Return ? Ordinary…(…)": an internal method that only calls an operation with its arguments, and returns what that returns, a truth value. `as` is how the callee says it: of a normal completion or
of the value itself. -/
theorem Setting.returned {g : AlgId} {Q : Says M} {ws : List (Value M)} {σ σ' : M.Store} {L : Locals M} {x : Nat} {r w : Value M} {E : Env M} (hr : local? L x = r) (he : Machine.eval E L (.asCompletion (.var x)) σ = .ok w σ')
    (hg : ∀ t σ', r = .bool t → Q ws σ₀ r σ' → (specs P).post g L₀ σ₀ (.normal r) σ') (h : (∃ t, r = .bool t) ∧ Q ws σ₀ r σ') : (specs P).post g L₀ σ₀ w σ' := by
  obtain ⟨⟨t, rfl⟩, h⟩ := h
  rcases completion_ok he hr with ⟨_, _, _, _, e₁⟩ | ⟨rfl, _⟩
  · cases e₁
  · exact hg t σ' rfl h

theorem deleteMethod_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[Delete]]") : ReturnsWell P H (specs P) n%"ordinary object.[[Delete]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[Delete]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v, w]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c t e => ?_) fun t u x e ht => ?_
  · subst e
    rcases h with ⟨h, _⟩ | h
    · exact absurd rfl (not_limit h)
    have h : deletes P [v, w] σ₀ c σ' := h c t rfl
    refine .gives (at_ 2) rfl fun E w' hE he _ _ => ?_
    exact Setting.returned (g := n%"ordinary object.[[Delete]]") (Q := deletes P) (ws := [v, w]) (x := 2) (r := c) rfl he (fun t σ' _ h => s.post (by decide) rfl rfl fun _ _ e => by cases e; exact h) ⟨h.1, h⟩
  · subst e; exact .inr (s.post (by decide) rfl rfl fun _ _ e => by injection e with e _ _; exact absurd e ht)

omit s in
/-- What an algorithm wants that is told that the object is no TypedArray, when its caller has been told so. -/
theorem needs_passed {g g' : AlgId} {K K' : Locals M} (hn : needs P g K σ) (h₀ : local? K' 0 = local? K 0) (hg : isOfItsObject g = true)
    (hw : wantsForeign g' = true) (hget : getsForeign g' = false) : needs P g' K' σ :=
  needs_foreign (wants_others hw).1 (wants_others hw).2 (fun h => by rw [hget] at h; cases h) fun o e => hn.2.2.2.1 hg o (by rw [← h₀]; exact e)

theorem defineMethod_sees : PassesOn P H (specs (M := M) P) n%"ordinary object.[[DefineOwnProperty]]" ∧ ReturnsWell P H (specs (M := M) P) n%"ordinary object.[[DefineOwnProperty]]" :=
  s.both (by decide) rfl (by decide) fun ws σ₀ hlen hneeds n => by
  obtain ⟨v, w, d, rfl⟩ : ∃ v w d, ws = [v, w, d] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | cases hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[DefineOwnProperty]]") (by decide)
  refine s.named_with (at_ 0) (by decide) rfl (by decide) rfl rfl (vs := [v, w, d]) (fun E => rfl) (fun _ => needs_passed (g := n%"ordinary object.[[DefineOwnProperty]]") hneeds rfl (by decide) (by decide) (by decide))
    fun r σ' b' _ _ h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c t e => ?_) fun t u x e ht => ?_
  · subst e
    rcases h with ⟨h, _⟩ | h
    · exact absurd rfl (not_limit h)
    have h : defines P [v, w, d] σ₀ c σ' := h c t rfl
    refine .gives (at_ 2) rfl fun E w' hE he _ _ => ?_
    exact Setting.returned (g := n%"ordinary object.[[DefineOwnProperty]]") (Q := defines P) (ws := [v, w, d]) (x := 3) (r := c) rfl he (fun t σ' _ h => s.post (by decide) rfl rfl fun _ _ e => by cases e; exact h) ⟨h.1, h⟩
  · subst e; exact .inr (s.post (by decide) rfl rfl fun _ _ e => by injection e with e _ _; exact absurd e ht)

theorem setPrototypeMethod_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[SetPrototypeOf]]") : ReturnsWell P H (specs P) n%"ordinary object.[[SetPrototypeOf]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[SetPrototypeOf]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v, w]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  rcases h with ⟨_, h⟩ | h
  · cases h
  have h : setsPrototype [v, w] σ₀ r σ' := h
  refine .gives (at_ 1) rfl fun E w' hE he _ _ => ?_
  exact Setting.returned (g := n%"ordinary object.[[SetPrototypeOf]]") (Q := setsPrototype) (ws := [v, w]) (x := 2) (r := r) rfl he (fun t σ' _ h => s.post (by decide) rfl rfl fun _ _ e => by cases e; exact h) ⟨h.1, h⟩

end

end EcmaEngine.Invariants
