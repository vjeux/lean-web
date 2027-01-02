import EcmaEngine.Specs

/-!
# What the operations on Property Descriptors return, and OrdinaryGetOwnProperty

The first of the algorithms of `posts`: those that the internal methods of ordinary objects are made of.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat}

/-- Arguments for parameters that all have to be there are bound as they are. -/
theorem bind_required {lenient : Bool} : ∀ {ps : List Notation.ParamMode} {vs ws : List (Value M)}, ps.all (· == .required) = true → vs.length = ps.length → bindArgs lenient ps vs σ = .ok ws σ' → ws = vs ∧ σ' = σ
  | [], [], _, _, _, h => by unfold bindArgs at h; cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | p :: ps, v :: vs, ws, hp, hl, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    have : p = .required := eq_of_beq hp.1
    subst this
    unfold bindArgs at h
    obtain ⟨ws', h', rfl⟩ := prependTo_ok h
    obtain ⟨rfl, rfl⟩ := bind_required hp.2 (Nat.succ.inj hl) h'
    exact ⟨rfl, rfl⟩

/-- What comes back from a call by name of an algorithm that has these values for its parameters. -/
theorem Comes.named {E : Env M} {g : AlgId} {vs : List (Value M)} {v : Value M} {q : Proc} (hc : Checked P) (h : Comes P H (specs P) E (.alg g) vs σ v σ') (hq : P.def? g = some (.proc q))
    (hp : q.params.all (· == .required) = true) (hl : vs.length = q.params.length) : (IsLimit v ∧ q.onLimit = .throws) ∨ says P g vs σ v σ' := by
  rcases h with ⟨q', L₁, σ₂, hb, _, hg⟩ | ⟨t, ht, hd⟩ | ⟨w, hm⟩
  · obtain ⟨rfl, ws, hbi, rfl⟩ := canBegin_alg hq hb
    obtain ⟨rfl, rfl⟩ := bind_required hp hl hbi
    have hid := hc.ids _ _ hq
    rw [hid] at hg
    rcases hg with ⟨hlim, q₁, hq₁, ht⟩ | hpost
    · rw [hq] at hq₁; cases hq₁; exact .inl ⟨hlim, ht⟩
    · exact .inr (hpost.1.1 q' ws hq hl rfl)
  · cases ht; rw [hq] at hd; cases hd
  · cases hm

/-- The steps of one of the algorithms, as the proofs read them: it has steps, and these parameters. -/
theorem begins_steps {g : AlgId} {q : Proc} (hq : P.def? g = some (.proc q)) (h : Begins P g L₀) : ∃ ws, ws.length = q.params.length ∧ L₀ = initialLocals ws q.size := by
  obtain ⟨q', ws, hq', hl, hL⟩ := h
  rw [hq] at hq'; cases hq'; exact ⟨ws, hl, hL⟩

theorem pad_inj : ∀ {vs ws : List (Value M)} {n : Nat}, vs.length = ws.length → initialLocals.pad vs n = initialLocals.pad ws n → vs = ws
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | v :: vs, w :: ws, n, hl, h => by
    have h : v :: initialLocals.pad vs (n - 1) = w :: initialLocals.pad ws (n - 1) := h
    injection h with h₁ h₂
    rw [h₁, pad_inj (Nat.succ.inj hl) h₂]

/-- What a return has to show: what is known of the algorithm, for its arguments. -/
theorem post_of {g : AlgId} {q : Proc} {ws : List (Value M)} {v : Value M} (hq : P.def? g = some (.proc q)) (hl : ws.length = q.params.length)
    (h : says P g ws σ₀ v σ') (h₁ : g ≠ n%"MakeBasicObject") (h₂ : g ≠ n%"ToPropertyDescriptor") : (specs P).post g (initialLocals ws q.size) σ₀ v σ' := by
  refine ⟨fun q' ws' hq' hl' hL => ?_, fun e => absurd e h₁, fun e => absurd e h₂⟩
  rw [hq] at hq'; cases hq'
  have : ws = ws' := pad_inj (hl.trans hl'.symm) (congrArg Array.toList hL)
  subst this; exact h

/-- Everything that the proofs by hand rest on. -/
structure Setting (M : Model) (P : Machine.Program) (H : HostOps M) : Prop where
  answers : Answers M
  host : HostKeeps P H
  checked : Checked P
  plain : HasNoShortcuts P
  has : HasKeeping P

/-- It has steps, as they are in ES2026. -/
theorem HasKeeping.def? (has : HasKeeping P) {a : AlgId} (ha : a ∈ writing ++ keeping) {q : Proc} (hq : Es2026.def? a = some (.proc q)) : P.def? a = some (.proc { q with shortcut := none }) := by
  rw [has.steps a ha, hq]; rfl

theorem Setting.fit (s : Setting M P H) : Fits P (specs (M := M) P) := specs_fit P fun q hq => by
  have := s.has.def? (a := n%"ValidateAndApplyPropertyDescriptor") (by decide) rfl
  rw [this] at hq; cases hq; exact ⟨rfl, rfl⟩

section
variable (s : Setting M P H)
include s

/-- An algorithm returns what is known of it when its steps do, for every list of arguments. -/
theorem Setting.returns {a : AlgId} {q : Proc} (ha : a ∈ writing ++ keeping) (hq : Es2026.def? a = some (.proc q)) (hl : PassesOn P H (specs P) a)
    (h : ∀ (ws : List (Value M)) σ₀, ws.length = q.params.length → ∀ n, FineFor P H (specs P) a False (initialLocals ws q.size) σ₀ n σ₀ 0 (initialLocals ws q.size) σ₀) : ReturnsWell P H (specs P) a :=
  .of_fine s.answers s.plain hl fun L₀ σ₀ hpre n => by
    obtain ⟨ws, hl', rfl⟩ := begins_steps (s.has.def? ha hq) hpre.1
    exact h ws σ₀ hl' n

/-- The same for what a return has to show. -/
theorem Setting.post {a : AlgId} {q : Proc} {ws : List (Value M)} {v : Value M} (ha : a ∈ writing ++ keeping) (hq : Es2026.def? a = some (.proc q)) (hl : ws.length = q.params.length)
    (h : says P a ws σ₀ v σ') (h₁ : a ≠ n%"MakeBasicObject" := by decide) (h₂ : a ≠ n%"ToPropertyDescriptor" := by decide) : (specs P).post a (initialLocals ws q.size) σ₀ v σ' :=
  post_of (q := { q with shortcut := none }) (s.has.def? ha hq) hl h h₁ h₂

/-- IsAccessorDescriptor and IsDataDescriptor (§6.2.6.1, §6.2.6.2) have the same form: whether a Record has one of two fields. -/
theorem Setting.asks_fields {a : AlgId} {q : Proc} {f g : Name} (ha : a ∈ writing ++ keeping) (hq : Es2026.def? a = some (.proc q)) (hs : q.size = 1) (hlen : q.params.length = 1)
    (h0 : ∃ p, Machine.fetch Es2026 a 0 = some ⟨p, .branch (.hasField (.var 0) f) 1⟩) (h1 : ∃ p, Machine.fetch Es2026 a 1 = some ⟨p, .ret (.lit (.bool true))⟩)
    (h2 : ∃ p, Machine.fetch Es2026 a 2 = some ⟨p, .branch (.hasField (.var 0) g) 1⟩) (h3 : ∃ p, Machine.fetch Es2026 a 3 = some ⟨p, .ret (.lit (.bool true))⟩)
    (h4 : ∃ p, Machine.fetch Es2026 a 4 = some ⟨p, .ret (.lit (.bool false))⟩) (hsays : says P (M := M) a = asks fun σ d => Has σ d f ∨ Has σ d g)
    (n₁ : a ≠ n%"MakeBasicObject") (n₂ : a ≠ n%"ToPropertyDescriptor") (hl : PassesOn P H (specs P) a) : ReturnsWell P H (specs P) a := by
  refine s.returns ha hq hl fun ws σ₀ hlen' n => ?_
  rw [hlen] at hlen'
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen'
  have at_ := s.has.fetch (a := a) ha
  obtain ⟨p0, h0⟩ := h0; obtain ⟨p1, h1⟩ := h1; obtain ⟨p2, h2⟩ := h2; obtain ⟨p3, h3⟩ := h3; obtain ⟨p4, h4⟩ := h4
  have show_ {r : Value M} (h : ∀ d, v = .record d → (r = .bool true ∧ (Has σ₀ d f ∨ Has σ₀ d g)) ∨ (r = .bool false ∧ ¬(Has σ₀ d f ∨ Has σ₀ d g))) :
      (specs P).post a (initialLocals [v] q.size) σ₀ r σ₀ := s.post ha hq (hlen'.trans hlen.symm) (by rw [hsays]; exact ⟨rfl, fun d e => h d (List.cons.inj e).1⟩) n₁ n₂
  rw [hs] at show_ ⊢
  refine .ask s.answers ((at_ 0).trans h0) rfl (fun E _ ht => ?_) fun E _ ht => ?_
  · exact .gives ((at_ 1).trans h1) rfl fun _ w _ he _ _ => by
      cases he; exact show_ fun d e => .inl ⟨rfl, .inl ((hasField_ok (x := 0) (by rw [e]; rfl) ht).1 rfl)⟩
  refine .ask s.answers ((at_ 2).trans h2) rfl (fun E₂ _ ht₂ => ?_) fun E₂ _ ht₂ => ?_
  · exact .gives ((at_ 3).trans h3) rfl fun _ w _ he _ _ => by
      cases he; exact show_ fun d e => .inl ⟨rfl, .inr ((hasField_ok (x := 0) (by rw [e]; rfl) ht₂).1 rfl)⟩
  · refine .gives ((at_ 4).trans h4) rfl fun _ w _ he _ _ => ?_
    cases he
    refine show_ fun d e => .inr ⟨rfl, ?_⟩
    rintro (h | h)
    · exact absurd ((hasField_ok (x := 0) (by rw [e]; rfl) ht).2 h) nofun
    · exact absurd ((hasField_ok (x := 0) (by rw [e]; rfl) ht₂).2 h) nofun

/-- IsAccessorDescriptor (§6.2.6.1). -/
theorem isAccessorDescriptor_returns (hl : PassesOn P H (specs P) n%"IsAccessorDescriptor") : ReturnsWell P H (specs P) n%"IsAccessorDescriptor" :=
  s.asks_fields (by decide) rfl rfl rfl ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ rfl (by decide) (by decide) hl

/-- IsDataDescriptor (§6.2.6.2). -/
theorem isDataDescriptor_returns (hl : PassesOn P H (specs P) n%"IsDataDescriptor") : ReturnsWell P H (specs P) n%"IsDataDescriptor" :=
  s.asks_fields (by decide) rfl rfl rfl ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ rfl (by decide) (by decide) hl

/-- What a call of one of the operations on descriptors gives: a truth value, and nothing else has changed. -/
theorem Setting.asked {E : Env M} {g : AlgId} {q : Proc} {Q : M.Store → Ref → Prop} {d : Ref} {v : Value M} (ha : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q))
    (hp : q.params.all (· == .required) = true) (hl : q.params.length = 1) (hn : q.onLimit ≠ .throws) (hs : says P (M := M) g = asks Q) (h : Comes P H (specs P) E (.alg g) [.record d] σ v σ') :
    σ' = σ ∧ (v = .bool true ∧ Q σ d ∨ v = .bool false ∧ ¬Q σ d) := by
  rcases h.named s.checked (s.has.def? ha hq) hp hl.symm with ⟨_, ht⟩ | h
  · exact absurd ht hn
  · rw [hs] at h; exact ⟨h.1, h.2 d rfl⟩


theorem Setting.asked_accessor {E : Env M} {d : Ref} {v : Value M} (h : Comes P H (specs P) E (.alg n%"IsAccessorDescriptor") [.record d] σ v σ') :
    σ' = σ ∧ (v = .bool true ∧ isAccessor σ d ∨ v = .bool false ∧ ¬isAccessor σ d) := s.asked (by decide) rfl rfl rfl (by decide) rfl h

theorem Setting.asked_data {E : Env M} {d : Ref} {v : Value M} (h : Comes P H (specs P) E (.alg n%"IsDataDescriptor") [.record d] σ v σ') :
    σ' = σ ∧ (v = .bool true ∧ isData σ d ∨ v = .bool false ∧ ¬isData σ d) := s.asked (by decide) rfl rfl rfl (by decide) rfl h

theorem Setting.asked_generic {E : Env M} {d : Ref} {v : Value M} (h : Comes P H (specs P) E (.alg n%"IsGenericDescriptor") [.record d] σ v σ') :
    σ' = σ ∧ (v = .bool true ∧ (¬isAccessor σ d ∧ ¬isData σ d) ∨ v = .bool false ∧ ¬(¬isAccessor σ d ∧ ¬isData σ d)) := s.asked (by decide) rfl rfl rfl (by decide) rfl h

/-- A call by name of an algorithm that asks for nothing: what comes back is an error at a limit, or what is known of it. -/
theorem Setting.named {full : Prop} {p : Notation.StepPath} {d : Nat} {g : AlgId} {q : Proc} {args : List Exp} {vs : List (Value M)} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg g) args⟩)
    (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : asksNothing g = true) (hp : q.params.all (· == .required) = true) (hl : vs.length = q.params.length)
    (hargs : ∀ E : Env M, evalArgs E L args σ = .ok vs σ)
    (next : ∀ v σ' b', Stays P b σ → Stays P σ σ' → (IsLimit v ∧ q.onLimit = .throws) ∨ says P g vs σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  have hq' := s.has.def? hg hq
  refine .calls s.answers s.host s.checked s.fit hf (by intro e; injection e with e; subst e; cases hn) (fun _ E vs₁ σ₁ q₁ L₁ σ₂ hE he hb => ?_) fun E vs₁ σ₁ v σ' b' hE he h₀ h₁ hc => ?_
  · obtain ⟨rfl, _⟩ := canBegin_alg hq' hb
    have hid := s.checked.ids _ _ hq'
    have hbe := hb.begins s.checked.ids
    rw [hid] at hbe ⊢; exact s.fit.nothing hn hbe
  · rw [hargs E] at he; cases he
    exact next v σ' b' h₀ h₁ (hc.named (q := { q with shortcut := none }) s.checked hq' hp hl)

/-- The same of one that asks for something, which the caller sees to. -/
theorem Setting.named_with {full : Prop} {p : Notation.StepPath} {d : Nat} {g : AlgId} {q : Proc} {args : List Exp} {vs : List (Value M)} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg g) args⟩)
    (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : g ≠ n%"MakeBasicObject") (hp : q.params.all (· == .required) = true) (hl : vs.length = q.params.length)
    (hargs : ∀ E : Env M, evalArgs E L args σ = .ok vs σ) (needed : full → needs P g (initialLocals vs q.size) σ)
    (next : ∀ v σ' b', Stays P b σ → Stays P σ σ' → (IsLimit v ∧ q.onLimit = .throws) ∨ says P g vs σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  have hq' := s.has.def? hg hq
  refine .calls s.answers s.host s.checked s.fit hf (by intro e; injection e with e; exact hn e) (fun hfull E vs₁ σ₁ q₁ L₁ σ₂ hE he hb => ?_) fun E vs₁ σ₁ v σ' b' hE he h₀ h₁ hc => ?_
  all_goals rw [hargs E] at he; cases he
  · have hbe := hb.begins s.checked.ids
    obtain ⟨rfl, ws, hbi, rfl⟩ := canBegin_alg hq' hb
    obtain ⟨rfl, rfl⟩ := bind_exact hp hbi
    rw [s.checked.ids _ _ hq'] at hbe ⊢
    exact ⟨hbe, needed hfull⟩
  · exact next v σ' b' h₀ h₁ (hc.named (q := { q with shortcut := none }) s.checked hq' hp hl)

/-- The same of the operations on descriptors, when they get a Record. -/
theorem Setting.asks {full : Prop} {p : Notation.StepPath} {d : Nat} {g : AlgId} {q : Proc} {args : List Exp} {c : Ref} {Q : M.Store → Ref → Prop} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg g) args⟩)
    (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : asksNothing g = true) (hp : q.params.all (· == .required) = true) (hl : q.params.length = 1) (ht : q.onLimit ≠ .throws)
    (hs : says P (M := M) g = Invariants.asks Q) (hargs : ∀ E : Env M, evalArgs E L args σ = .ok [.record c] σ)
    (next : ∀ r b', (r = true ↔ Q σ c) → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d (.bool r)) σ) :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ :=
  s.named hf hg hq hn hp (vs := [.record c]) hl.symm hargs fun v σ' b' _ _ h => by
    rcases h with ⟨_, h⟩ | h
    · exact absurd h ht
    · rw [hs] at h
      obtain ⟨rfl, h⟩ := h
      rcases h c rfl with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · exact next true b' ⟨fun _ => hc, fun _ => rfl⟩
      · exact next false b' ⟨nofun, fun h' => absurd h' hc⟩

omit s in
theorem test_bool_ok {E : Env M} {x : Nat} {r r' t : Bool} (hx : local? L x = .bool r) (h : test E L (.is (.var x) (.lit (.bool r'))) σ = .ok t σ') : t = (r == r') := by
  obtain ⟨v, w, h₁, h₂, rfl⟩ := is_ok rfl rfl h
  obtain ⟨rfl, _⟩ := eval_var_ok h₁
  cases h₂
  rw [hx]; cases r <;> cases r' <;> rfl

/-- IsGenericDescriptor (§6.2.6.3). -/
theorem isGenericDescriptor_returns (hl : PassesOn P H (specs P) n%"IsGenericDescriptor") : ReturnsWell P H (specs P) n%"IsGenericDescriptor" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsGenericDescriptor") (by decide)
  by_cases hv : ∃ d, v = .record d
  case neg =>
    -- nothing is said of what it returns, only that the store is the same
    have show_ {r : Value M} {σ' : M.Store} (e : σ' = σ₀) : (specs P).post n%"IsGenericDescriptor" (initialLocals [v] 2) σ₀ r σ' :=
      s.post (a := n%"IsGenericDescriptor") (by decide) rfl rfl ⟨e, fun d e => absurd ⟨d, (List.cons.inj e).1⟩ hv⟩
    have same {g : AlgId} {Q : M.Store → Ref → Prop} {r : Value M} {σ σ' : M.Store} {o : OnLimit} (hs : says P (M := M) g = Invariants.asks Q) (ho : o ≠ .throws)
        (h : (IsLimit r ∧ o = .throws) ∨ says P g [v] σ r σ') : σ' = σ := by
      rcases h with ⟨_, h⟩ | h
      · exact absurd h ho
      · rw [hs] at h; exact h.1
    refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r σ' b' _ _ h => ?_
    obtain rfl := same (g := n%"IsAccessorDescriptor") rfl (by decide) h
    refine .ask s.answers (at_ 1) rfl (fun _ _ _ => .gives (at_ 2) rfl fun _ _ _ _ _ _ => show_ rfl) fun _ _ _ => ?_
    refine s.named (at_ 3) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r σ' b' _ _ h => ?_
    obtain rfl := same (g := n%"IsDataDescriptor") rfl (by decide) h
    exact .ask s.answers (at_ 4) rfl (fun _ _ _ => .gives (at_ 5) rfl fun _ _ _ _ _ _ => show_ rfl) fun _ _ _ => .gives (at_ 6) rfl fun _ _ _ _ _ _ => show_ rfl
  obtain ⟨d, rfl⟩ := hv
  have show_ {r : Bool} (h : r = true ↔ ¬isAccessor σ₀ d ∧ ¬isData σ₀ d) : (specs P).post n%"IsGenericDescriptor" (initialLocals [.record d] 2) σ₀ (.bool r) σ₀ := by
    refine s.post (a := n%"IsGenericDescriptor") (by decide) rfl rfl ⟨rfl, fun d' e => ?_⟩
    cases e
    cases r with
    | true => exact .inl ⟨rfl, h.1 rfl⟩
    | false => exact .inr ⟨rfl, fun h' => nomatch h.2 h'⟩
  refine s.asks (at_ 0) (by decide) rfl rfl rfl rfl (by decide) (Q := isAccessor) rfl (fun E => rfl) fun r b' hr => ?_
  refine .ask s.answers (at_ 1) rfl (fun E _ ht => ?_) fun E _ ht => ?_
  · have := test_bool_ok (x := 1) rfl ht
    obtain rfl : r = true := by cases r <;> first | rfl | cases this
    exact .gives (at_ 2) rfl fun _ _ _ he _ _ => by cases he; exact show_ ⟨nofun, fun h => absurd (hr.1 rfl) h.1⟩
  have := test_bool_ok (x := 1) rfl ht
  obtain rfl : r = false := by cases r <;> first | rfl | cases this
  refine s.asks (at_ 3) (by decide) rfl rfl rfl rfl (by decide) (Q := isData) rfl (fun E => rfl) fun r' b'' hr' => ?_
  refine .ask s.answers (at_ 4) rfl (fun E _ ht => ?_) fun E _ ht => ?_
  · have := test_bool_ok (x := 1) rfl ht
    obtain rfl : r' = true := by cases r' <;> first | rfl | cases this
    exact .gives (at_ 5) rfl fun _ _ _ he _ _ => by cases he; exact show_ ⟨nofun, fun h => absurd (hr'.1 rfl) h.2⟩
  · have := test_bool_ok (x := 1) rfl ht
    obtain rfl : r' = false := by cases r' <;> first | rfl | cases this
    exact .gives (at_ 6) rfl fun _ _ _ he _ _ => by
      cases he
      refine show_ ⟨fun _ => ⟨fun h => ?_, fun h => ?_⟩, fun _ => rfl⟩
      · cases hr.2 h
      · cases hr'.2 h


/-! ## Internal methods that an object has from ordinary objects -/

omit s in
/-- The definition of an internal method that an object has none of its own for. -/
theorem HasKeeping.method (has : HasKeeping P) {E : Env M} (hE : E.prog = P) {o : Ref} {m : Name} {g : AlgId} (h : M.field σ o m = .absent)
    (hm : (Es2026.objects.find? n%"ordinary object").bind (find? m) = some g) : internalMethodOf E σ o m = .alg g := by
  unfold internalMethodOf Prim.methodOf
  rw [h, hE, has.objects]
  cases ho : Es2026.objects.find? n%"ordinary object" with
  | none => rw [ho] at hm; cases hm
  | some ms => rw [ho] at hm; simp only; rw [show find? m ms = some g from hm]

/-- A call of an internal method, when it is known which algorithm the object has for it: what comes back is an error at a limit, or what is known of that algorithm. -/
theorem Setting.method {full : Prop} {p : Notation.StepPath} {d : Nat} {m : Name} {g : AlgId} {q : Proc} {args : List Exp} {o : Ref} {vs : List (Value M)}
    (hf : Machine.fetch P a pc = some ⟨p, .call d (.internalMethod m) args⟩) (hm : ∀ E : Env M, E.prog = P → internalMethodOf E σ o m = .alg g) (hc : Nat.beq m n%"Call" = false)
    (hc' : Nat.beq m n%"Construct" = false) (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : asksNothing g = true) (hp : q.params.all (· == .required) = true)
    (hl : (.obj o :: vs : List (Value M)).length = q.params.length) (hargs : ∀ E : Env M, evalArgs E L args σ = .ok (.obj o :: vs) σ)
    (next : ∀ v σ' b', Stays P b σ → Stays P σ σ' → IsLimit v ∨ says P g (.obj o :: vs) σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  have hq' := s.has.def? hg hq
  -- what the call finds
  have found {E : Env M} (hE : E.prog = P) {t : Target M} (ht : resolve E σ (.internalMethod m) (.obj o :: vs) = .ok t) : t = ⟨g, .obj o :: vs, false⟩ := by
    unfold resolve at ht
    simp only at ht
    rw [hm E hE] at ht
    exact (ofItsObject_ok ht).1
  refine .calls s.answers s.host s.checked s.fit hf nofun (fun _ E vs₁ σ₁ q₁ L₁ σ₂ hE he hb => ?_) fun E vs₁ σ₁ v σ' b' hE he h₀ h₁ hc => ?_
  all_goals rw [hargs E] at he; cases he
  · have hbe := hb.begins s.checked.ids
    obtain ⟨t, ws, ht, _, ⟨hd, _⟩ | ⟨hd, _⟩⟩ := hb
    · obtain rfl := found hE ht
      have hid := s.checked.ids _ _ hd
      rw [hid] at hbe ⊢; exact s.fit.nothing hn hbe
    · obtain rfl := found hE ht
      rw [hq'] at hd; cases hd
  · refine next v σ' b' h₀ h₁ ?_
    rcases hc with ⟨q₁, L₁, σ₂, ⟨t, ws, ht, rfl, hb⟩, _, hg₁⟩ | ⟨t, ht, hd⟩ | ⟨w, hw⟩
    · obtain rfl := found hE ht
      rcases hb with ⟨hd, hbi⟩ | ⟨hd, _⟩
      · rw [hq'] at hd; cases hd
        obtain ⟨rfl, rfl⟩ := bind_required hp hl hbi
        have hid := s.checked.ids _ _ hq'
        rw [hid] at hg₁
        rcases hg₁ with ⟨hlim, _⟩ | hpost
        · exact .inl hlim
        · exact .inr (hpost.1.1 _ _ hq' hl rfl)
      · rw [hq'] at hd; cases hd
    · obtain rfl := found hE ht
      rw [hq'] at hd; cases hd
    · have hw : (match Nat.beq m n%"Call", Nat.beq m n%"Construct", Nat.ble M.limits.callDepth (Act.contextDepth σ E.context), (.obj o :: vs : List (Value M)) with
        | false, false, _, _ => (none : Option Name)
        | _, _, true, _ => some n%"call depth"
        | true, _, false, [_, _, .list l] | false, true, false, [_, .list l, _] => match Nat.blt M.limits.arguments (M.length σ l) with | true => some n%"arguments" | false => none
        | _, _, false, _ => none) = some w := hw
      rw [hc, hc'] at hw; cases hw

/-- A call of an internal method that the object has from ordinary objects. -/
theorem Setting.ordinary {full : Prop} {p : Notation.StepPath} {d : Nat} {m : Name} {g : AlgId} {q : Proc} {args : List Exp} {o : Ref} {vs : List (Value M)}
    (hf : Machine.fetch P a pc = some ⟨p, .call d (.internalMethod m) args⟩) (hm : (Es2026.objects.find? n%"ordinary object").bind (find? m) = some g) (hc : Nat.beq m n%"Call" = false)
    (hc' : Nat.beq m n%"Construct" = false) (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : asksNothing g = true) (hp : q.params.all (· == .required) = true)
    (hl : (.obj o :: vs : List (Value M)).length = q.params.length) (hargs : ∀ E : Env M, evalArgs E L args σ = .ok (.obj o :: vs) σ) (ho : M.field σ o m = .absent)
    (next : ∀ v σ' b', Stays P b σ → Stays P σ σ' → IsLimit v ∨ says P g (.obj o :: vs) σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := s.method hf (fun _ hE => s.has.method hE ho hm) hc hc' hg hq hn hp hl hargs next

omit s in
/-- An error at a limit is no normal completion. -/
theorem not_limit {v w x : Value M} (h : IsLimit v) : v ≠ .completion n%"normal" w x := by
  obtain ⟨which, e, rfl⟩ := h
  exact nofun

/-! ## Whether an object can be extended (§7.2.5, §10.1.3) -/

omit s in
/-- An internal slot of an object, where ordinary objects have no method of that name. -/
theorem HasKeeping.slot_ok (has : HasKeeping P) {E : Env M} (hE : E.prog = P) {x : Nat} {o : Ref} {f : Name} {v : Value M} (hx : local? L x = .obj o)
    (hf : (Es2026.objects.find? n%"ordinary object").bind (find? f) = none) (h : Machine.eval E L (.field (.var x) f) σ = .ok v σ') : v = M.field σ o f ∧ v ≠ .absent := by
  have h : getField E f (readLocal (local? L x) σ) = .ok v σ' := h
  rw [hx] at h
  have h : (match internalMethodOf E σ o f with | .absent => Res.fail (.stuck f) σ | v => Res.ok v σ) = Res.ok v σ' := h
  have none_ : Prim.methodOf E n%"ordinary object" f = .absent := by
    unfold Prim.methodOf
    rw [hE, has.objects]
    cases ho : Es2026.objects.find? n%"ordinary object" with
    | none => rfl
    | some ms => rw [ho] at hf; simp only; rw [show find? f ms = none from hf]
  split at h
  · cases h
  · next hn =>
    cases h
    unfold internalMethodOf at hn ⊢
    split
    · next hz => rw [hz] at hn; exact absurd none_ hn
    · next hz => exact ⟨rfl, hz⟩

/-- OrdinaryIsExtensible (§10.1.3.1). -/
theorem ordinaryIsExtensible_returns (hl : PassesOn P H (specs P) n%"OrdinaryIsExtensible") : ReturnsWell P H (specs P) n%"OrdinaryIsExtensible" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"OrdinaryIsExtensible") (by decide)
  refine .gives (at_ 0) rfl fun E r _ he _ _ => s.post (by decide) rfl rfl ⟨rfl, fun o b e hb => ?_⟩
  cases e
  exact (s.has.slot_ok (by assumption) (x := 0) (o := o) rfl rfl he).1.trans hb

/-- The [[IsExtensible]] of ordinary objects (§10.1.3). -/
theorem isExtensible_method_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[IsExtensible]]") : ReturnsWell P H (specs P) n%"ordinary object.[[IsExtensible]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[IsExtensible]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  rcases h with ⟨_, h⟩ | ⟨rfl, h⟩
  · cases h
  refine .gives (at_ 1) rfl fun E w _ he _ _ => s.post (by decide) rfl rfl ?_
  rintro w' x rfl
  refine ⟨rfl, fun o b e hb => ?_⟩
  obtain rfl := h o b e hb
  rcases completion_ok he rfl with ⟨_, _, _, _, e₁⟩ | ⟨e₁, _⟩
  · cases e₁
  · injection e₁

/-- IsExtensible (§7.2.5), of an object that can be extended when its [[Extensible]] says so. -/
theorem isExtensible_returns (hl : PassesOn P H (specs P) n%"IsExtensible") : ReturnsWell P H (specs P) n%"IsExtensible" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"IsExtensible") (by decide)
  by_cases hv : ∃ o, v = .obj o ∧ M.field σ₀ o n%"IsExtensible" = .absent
  case neg => exact .anything fun r σ' => s.post (a := n%"IsExtensible") (by decide) rfl rfl fun w x _ o e ho => absurd ⟨o, (List.cons.inj e).1, ho⟩ hv
  obtain ⟨o, rfl, ho⟩ := hv
  refine s.ordinary (at_ 0) (g := n%"ordinary object.[[IsExtensible]]") rfl rfl rfl (by decide) rfl rfl rfl (vs := []) rfl (fun E => rfl) ho fun r σ' b' _ _ h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun w t e => ?_) fun t w u e ht => ?_
  · subst e
    rcases h with h | h
    · exact absurd rfl (not_limit h)
    obtain ⟨rfl, h⟩ := h w t rfl
    refine .gives (at_ 2) rfl fun E w' _ he _ _ => s.post (by decide) rfl rfl ?_
    rintro w'' x rfl o' e ho'
    cases e
    refine ⟨rfl, fun b hb => ?_⟩
    obtain rfl := h o b rfl hb
    rcases completion_ok (x := 1) he rfl with ⟨_, _, _, _, e₁⟩ | ⟨e₁, _⟩
    · cases e₁
    · injection e₁
  · subst e; exact .inr (s.post (by decide) rfl rfl fun w' x e => by injection e with e _ _; exact absurd e ht)


/-! ## The own property of an object (§10.1.5) -/

omit s in
theorem key_key (k : Key M.toSorts) : k.val.key? = some k := by cases k <;> rfl

omit s in
theorem property_of {o : Ref} {k : Key M.toSorts} : Prim.propertyOf σ o k.val = M.prop σ o k := by
  show (match k.val.key? with | some k => M.prop σ o k | none => none) = _
  rw [key_key]

omit s in
/-- An attribute of a property, and the Record that it is for. -/
theorem attribute_of {E : Env M} {o d : Ref} {k : Key M.toSorts} {q : Property M.toSorts} {f : Name} {v : Value M} (hq : M.prop σ o k = some q) (h2 : local? L 2 = .record d) (h3 : local? L 3 = .prop o k.val)
    (hv : Prim.attributeOf q f = some v) : evalAll E L [.var 2, .prim .attribute [.var 3, .lit (.field f)]] σ = .ok [.record d, v] σ := by
  have h₁ : Machine.eval E L (.var 2) σ = .ok (.record d) σ := by show readLocal (local? L 2) σ = _; rw [h2]; rfl
  have h₂ : Machine.eval E L (.prim .attribute [.var 3, .lit (.field f)]) σ = .ok v σ := by
    show runPrim .attribute E (prependTo (local? L 3) (.ok [.enum f] σ)) = _
    rw [h3]
    show (match Prim.propertyOf σ o k.val with | some p => (match Prim.attributeOf p f with | some v => Prim.pure v σ | none => .fail (.stuck f) σ) | none => .fail (.stuck n%"no such property") σ) = _
    rw [property_of, hq]
    simp only
    rw [hv]; rfl
  unfold evalAll
  rw [h₁]
  show prependTo (Val.record d) (evalAll E L [_] σ) = _
  unfold evalAll
  rw [h₂]
  rfl

omit s in
theorem two {vs : List (Value M)} (h : vs.length = 2) : ∃ v w, vs = [v, w] := by
  rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨_, _⟩⟩⟩ <;> first | exact ⟨_, _, rfl⟩ | cases h

/-- A Property Descriptor that is new since `σ₀`, with these fields. -/
structure Made (σ₀ σ : M.Store) (d : Ref) (fs : List (Name × Value M)) : Prop where
  since : Since σ₀ σ d
  kind : M.kind σ d = some n%"Property Descriptor"
  fields : M.fields σ d = fs

omit s in
theorem Made.put {d : Ref} {fs : List (Name × Value M)} (h : Made σ₀ σ d fs) (f : Name) (v : Value M) : Made σ₀ (M.setField σ d f v) d (setIn f v fs) := by
  have hc := (M.laws.setField_eq σ d f v h.since.kind d).trans (ite_eq_left rfl)
  exact ⟨h.since.setField f v, (congrArg Contents.kind hc).trans h.kind, (congrArg Contents.fields hc).trans (by rw [h.fields])⟩

omit s in
theorem Made.field {d : Ref} {fs : List (Name × Value M)} (h : Made σ₀ σ d fs) (f : Name) : M.field σ d f = (find? f fs).getD .absent := by rw [M.laws.fields_eq, h.fields]

omit s in
theorem Made.prop {d : Ref} {fs : List (Name × Value M)} (h : Made σ₀ σ d fs) {o : Ref} {k : Key M.toSorts} {q : Property M.toSorts} (hq : M.prop σ₀ o k = some q) : M.prop σ o k = some q := by
  have there : There σ₀ o := fun hn => by rw [show M.prop σ₀ o k = (Contents.none M.toSorts).prop k from congrFun (congrArg Contents.prop hn) k] at hq; cases hq
  exact (Properties.kept_prop h.since.keeps.keeps there k).trans hq

omit s in
/-- The fields that were set one after the other, each once, for what it has to say of a property. -/
theorem find?_put (f g : Name) {v : Value M} (fs : List (Name × Value M)) : (find? f (setIn g v fs)).getD .absent = if Nat.beq f g then v else (find? f fs).getD .absent := by
  rw [find?_setIn]
  by_cases h : f = g
  · subst h; rw [ite_eq_left rfl, Nat.beq_refl]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun e => h (Nat.eq_of_beq_eq_true e))]

/-- OrdinaryGetOwnProperty (§10.1.5.1): a description of the property that is there, which is new. -/
theorem ordinaryGetOwnProperty_returns (hl : PassesOn P H (specs P) n%"OrdinaryGetOwnProperty") : ReturnsWell P H (specs P) n%"OrdinaryGetOwnProperty" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"OrdinaryGetOwnProperty") (by decide)
  by_cases hv : ∃ (o : Ref) (k : Key M.toSorts), v = .obj o ∧ w = k.val
  case neg =>
    exact .anything fun r σ' => s.post (a := n%"OrdinaryGetOwnProperty") (by decide) rfl rfl fun o k e => absurd ⟨o, k, (List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1⟩ hv
  obtain ⟨o, k, rfl, rfl⟩ := hv
  have show_ {r : Value M} {σ' : M.Store} (h : tellsOf M.prop σ₀ o k r σ') : (specs P).post n%"OrdinaryGetOwnProperty" (initialLocals [.obj o, k.val] 4) σ₀ r σ' :=
    s.post (a := n%"OrdinaryGetOwnProperty") (by decide) rfl rfl fun o' k' e => by
      injection e with e₁ e₂
      injection e₁ with e₁
      injection e₂ with e₂ _
      obtain rfl : k = k' := by have := congrArg Val.key? e₂; rw [key_key, key_key] at this; exact Option.some.inj this
      subst e₁; exact h
  -- whether it has the property
  have has_ (E : Env M) : test E (initialLocals [.obj o, k.val] 4) (.not (.pred .hasOwnProperty [.var 0, .var 1])) σ₀ = .ok (!(M.prop σ₀ o k).isSome) σ₀ := by
    show negate (aboutAll (fun vs σ => predicate E σ .hasOwnProperty vs) (evalAll E _ [.var 0, .var 1] σ₀)) = _
    have : evalAll E (initialLocals [.obj o, k.val] 4) [.var 0, .var 1] σ₀ = .ok [.obj o, k.val] σ₀ := by
      unfold evalAll
      show prependTo (Val.obj o) (evalAll E _ [.var 1] σ₀) = _
      unfold evalAll
      have : Machine.eval E (initialLocals [.obj o, k.val] 4) (.var 1) σ₀ = .ok k.val σ₀ := by cases k <;> rfl
      rw [this]; rfl
    rw [this]
    show negate (Res.ofExcept σ₀ (match k.val.key? with | some k => .ok (M.prop σ₀ o k).isSome | none => badTest)) = _
    rw [key_key]; rfl
  cases hq : M.prop σ₀ o k with
  | none =>
    refine .yes s.answers (at_ 0) (fun E _ => by rw [has_ E, hq]; rfl) (.gives (at_ 1) rfl fun _ _ _ he _ _ => ?_)
    cases he
    exact show_ ⟨.refl _, .inl ⟨hq, rfl⟩, .inr rfl⟩
  | some q =>
    refine .no s.answers (at_ 0) (fun E _ => by rw [has_ E, hq]; rfl) ?_
    have there : There σ₀ o := fun hn => by rw [show M.prop σ₀ o k = (Contents.none M.toSorts).prop k from congrFun (congrArg Contents.prop hn) k] at hq; cases hq
    -- a new Record
    let d := (M.alloc σ₀ n%"Property Descriptor" []).1
    let σ₁ := (M.alloc σ₀ n%"Property Descriptor" []).2
    have made₁ : Made σ₀ σ₁ d [] :=
      ⟨.alloc (.refl _) rfl, (alloc_fresh rfl).2, congrArg Contents.fields ((M.laws.alloc_contents σ₀ n%"Property Descriptor" [] _).trans (ite_eq_left rfl))⟩
    refine .evals s.answers (at_ 2) (v := .record d) (σ₁ := σ₁) (fun E _ => rfl) (.evals s.answers (at_ 3) (v := .prop o k.val) (σ₁ := σ₁) (fun E _ => by cases k <;> rfl) ?_)
    -- each field is written, and the next step goes on from there
    have field {n pc : Nat} {σ : M.Store} {p : Notation.StepPath} {f : Name} {v : Value M} {fs : List (Name × Value M)} {b : M.Store}
        (hf : Machine.fetch P n%"OrdinaryGetOwnProperty" pc = some ⟨p, .setField (.var 2) f (.prim .attribute [.var 3, .lit (.field f)])⟩) (hm : Made σ₀ σ d fs) (hv : Prim.attributeOf q f = some v)
        (next : Made σ₀ (M.setField σ d f v) d (setIn f v fs) → FineFor P H (specs P) n%"OrdinaryGetOwnProperty" False (initialLocals [.obj o, k.val] 4) σ₀ n b (pc + 1)
          (setLocal (setLocal (initialLocals [.obj o, k.val] 4) 2 (.record d)) 3 (.prop o k.val)) (M.setField σ d f v)) :
        FineFor P H (specs P) n%"OrdinaryGetOwnProperty" False (initialLocals [.obj o, k.val] 4) σ₀ n b pc (setLocal (setLocal (initialLocals [.obj o, k.val] 4) 2 (.record d)) 3 (.prop o k.val)) σ :=
      .puts s.answers hf (fun E _ => attribute_of (hm.prop hq) rfl rfl hv) False.elim (next (hm.put f v))
    -- which kind of property it is
    have kind_ (E : Env M) (t : Notation.Pred) (g : Property M.toSorts → Bool) (ht : ∀ vs, predicate E σ₁ t vs = propertyIs g vs σ₁) :
        test E (setLocal (setLocal (initialLocals [.obj o, k.val] 4) 2 (.record d)) 3 (.prop o k.val)) (.pred t [.var 3]) σ₁ = .ok (g q) σ₁ := by
      show aboutAll (fun vs σ => predicate E σ t vs) (.ok [.prop o k.val] σ₁) = _
      show Res.ofExcept σ₁ (predicate E σ₁ t [.prop o k.val]) = _
      rw [ht]
      show Res.ofExcept σ₁ (match Prim.propertyOf σ₁ o k.val with | some p => .ok (g p) | none => .error (.stuck n%"no such property")) = _
      rw [property_of, made₁.prop hq]; rfl
    cases q with
    | data v w e c =>
      refine .yes s.answers (at_ 4) (fun E _ => kind_ E .isDataProperty _ fun vs => rfl) ?_
      refine field (at_ 5) made₁ rfl fun m₂ => field (at_ 6) m₂ rfl fun m₃ => .jump (at_ 7) (field (at_ 11) m₃ rfl fun m₄ => field (at_ 12) m₄ rfl fun m₅ => ?_)
      refine .gives (at_ 13) rfl fun _ _ _ he _ _ => ?_
      cases he
      refine show_ ⟨.of_keeps m₅.since.keeps.keeps, .inr ⟨_, _, d, hq, .inl rfl, rfl, m₅.kind, fun f hf => ?_, ?_⟩, .inl there⟩
      · rw [m₅.field]
        simp only [find?_put]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [m₅.field]
        simp only [find?_put]; rfl
    | accessor g t e c =>
      refine .no s.answers (at_ 4) (fun E _ => kind_ E .isDataProperty _ fun vs => rfl) ?_
      refine .sure s.answers (at_ 8) rfl fun _ _ _ => ?_
      refine field (at_ 9) made₁ rfl fun m₂ => field (at_ 10) m₂ rfl fun m₃ => field (at_ 11) m₃ rfl fun m₄ => field (at_ 12) m₄ rfl fun m₅ => ?_
      refine .gives (at_ 13) rfl fun _ _ _ he _ _ => ?_
      cases he
      refine show_ ⟨.of_keeps m₅.since.keeps.keeps, .inr ⟨_, _, d, hq, .inl rfl, rfl, m₅.kind, fun f hf => ?_, ?_⟩, .inl there⟩
      · rw [m₅.field]
        simp only [find?_put]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [m₅.field]
        simp only [find?_put]; rfl

omit s in
/-- A description of a property, or *undefined*, is no Completion Record. -/
theorem Tells.plain {q : Option (Property M.toSorts)} {v u r : Value M} {x : Name} (h : Tells σ q v) : v ≠ .completion x u r := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩ <;> exact nofun

/-- The [[GetOwnProperty]] of ordinary objects (§10.1.5). -/
theorem getOwnProperty_method_returns (hl : PassesOn P H (specs P) n%"ordinary object.[[GetOwnProperty]]") : ReturnsWell P H (specs P) n%"ordinary object.[[GetOwnProperty]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  clear hlen
  have at_ := s.has.fetch (a := n%"ordinary object.[[GetOwnProperty]]") (by decide)
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [v, w]) (fun E => rfl) fun r σ' b' _ _ h => ?_
  rcases h with ⟨_, h⟩ | h
  · cases h
  refine .gives (at_ 1) rfl fun E c _ he _ _ => s.post (by decide) rfl rfl ?_
  rintro c' x rfl o k e
  have h : tellsOf M.prop σ₀ o k r σ' := h o k e
  rcases completion_ok he rfl with ⟨_, t, u, x', e₁⟩ | ⟨e₁, _⟩
  · exact absurd e₁ h.2.1.plain
  · injection e₁ with _ e₁ _
    rw [e₁]; exact h

end

end EcmaEngine.Invariants
