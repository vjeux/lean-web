import EcmaEngine.Define

/-!
# What a run finds that a key is as a Number (§7.1.21)

What CanonicalNumericIndexString returns for a text is what some steps that only calculate (`Steady`) come to (`Canonical`), whatever runs beside it and whatever the store has. For each text that is one value
(`canonical_one`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-- Steps that only calculate add to the store, and change nothing in it. -/
theorem Ran.grows (ha : Answers M) {v : Value M} (h : Ran P σ a pc L v σ') : Grows σ σ' := by
  induction h with
  | @own σ a pc L v σ' p i pc' L' σ₁ _ h _ ih =>
    refine .trans ?_ ih
    obtain ⟨E, _, h⟩ := h
    cases i with
    | eval d e => obtain ⟨_, h, _⟩ := h; exact grows_ok (eval_adds ha _ _ _ _) h
    | branch t skip => obtain ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ := h <;> exact grows_ok (test_adds ha _ _ _ _) h
    | assert t => exact grows_ok (test_adds ha _ _ _ _) h.1
    | jump => obtain ⟨_, _, rfl⟩ := h; exact .refl _
    | _ => exact h.elim
  | ret _ _ h => exact grows_ok (eval_adds ha _ _ _ _) h
  | call _ _ he _ _ hb _ _ ih₁ ih₂ => exact ((grows_ok (evalArgs_adds ha _ _ _ _) he).trans (grows_ok (bindArgs_adds _ _ _) hb)).trans (ih₁.trans ih₂)

section
variable (s : Setting M P H)
include s

/-- A call of what only calculates: what comes back is what its steps came to. -/
theorem Setting.steadily {full : Prop} {p : Notation.StepPath} {d : Nat} {f : Callee} {args : List Exp} {vs : List (Value M)} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩)
    (hn : ∀ g, f = .alg g → isOnlyNamed g = false) (hargs : ∀ E : Env M, evalArgs E L args σ = .ok vs σ) (hs : ∀ (E : Env M) t, E.prog = P → resolve E σ f vs = .ok t → Steady P t.alg ∧ t.lenient = false)
    (hm : ∀ cx, tooMuch σ cx f vs = none)
    (next : ∀ v σ' b' (E : Env M) t q us σ₂, E.prog = P → resolve E σ f vs = .ok t → P.def? t.alg = some (.proc q) → bindArgs false q.params t.args σ = .ok us σ₂ → Ran P σ₂ q.id 0 (initialLocals us q.size) v σ' →
      Grows σ σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') : FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  refine .calls s.answers s.host s.checked s.fit hf (by rintro rfl; exact absurd (hn _ rfl) (by decide)) (fun _ E vs₁ σ₁ q L₁ σ₂ hE _ hb => hb.free s.host s.checked s.fit hE hn)
    fun E vs₁ σ₁ v σ' b' hE he _ _ hc => ?_
  rw [hargs E] at he; cases he
  rcases hc with ⟨q, L₁, σ₂, ⟨t, ws, ht, rfl, hb⟩, _, hg⟩ | ⟨t, ht, hd⟩ | ⟨w, hw⟩
  · obtain ⟨hst, hl⟩ := hs E t hE ht
    have hst' := hst
    obtain ⟨S, hS, hin, hlim⟩ := hst'
    rcases hb with ⟨hd, hb⟩ | ⟨hd, _⟩
    · have hid := (hS.ids _ _ hin hd).1
      rcases hg with ⟨_, q', hq', hth⟩ | hg
      · rw [hid, hd] at hq'; cases hq'; exact absurd hth (hlim _ _ hin hd)
      · have hr := hg.2.2 (by rw [hid]; exact hst)
        rw [hl] at hb
        exact next v σ' b' E t q ws σ₂ hE ht hd hb hr ((grows_ok (bindArgs_adds _ _ _) hb).trans (hr.grows s.answers))
    · obtain ⟨_, hd'⟩ := hS.there _ hin
      rw [hd'] at hd; cases hd
  · obtain ⟨S, hS, hin, _⟩ := (hs E t hE ht).1
    obtain ⟨_, hd'⟩ := hS.there _ hin
    rw [hd'] at hd; cases hd
  · rw [hm] at hw; cases hw

/-- What a call gives that has steps known to the end. -/
theorem Setting.swiftly {full : Prop} {p : Notation.StepPath} {d : Nat} {g : AlgId} {args : List Exp} {vs : List (Value M)} {Q : Value M → M.Store → Prop} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg g) args⟩)
    (hn : isOnlyNamed g = false) (hargs : ∀ E : Env M, evalArgs E L args σ = .ok vs σ) (hq : YieldsIn P σ g vs Q) (hs : Silent P g)
    (next : ∀ v σ' b', Stays P σ σ' → Q v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') : FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  obtain ⟨q, hd, _, hb, w, τ, hst, hw⟩ := hq
  refine .calls s.answers s.host s.checked s.fit hf (by intro e; injection e with e; subst e; cases hn) (fun _ E vs₁ σ₁ q L₁ σ₂ hE _ hb => hb.free s.host s.checked s.fit hE fun _ e => by injection e with e; exact e ▸ hn)
    fun E vs₁ σ₁ v σ' b' hE he _ h₁ hc => ?_
  rw [hargs E] at he; cases he
  rcases hc with ⟨q', L₁, σ₂, hb', _, hg⟩ | ⟨t, ht, hd'⟩ | ⟨w, hw⟩
  · obtain ⟨rfl, ws, hb₂, rfl⟩ := canBegin_alg hd hb'
    rw [hb] at hb₂; cases hb₂
    have silent := hs _ hd
    rcases hg with ⟨_, h⟩ | hg
    · exact absurd h silent.1
    · rcases hg.2.1 w τ hst with ⟨rfl, rfl⟩ | ⟨_, h⟩
      · exact next _ _ b' h₁ hw
      · exact absurd h silent.2
  · cases ht; rw [hd] at hd'; cases hd'
  · cases hw

/-- ToString (§7.1.17) of a Number. -/
theorem toString_returns (hl : PassesOn P H (specs P) n%"ToString") : ReturnsWell P H (specs P) n%"ToString" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ToString") (by decide)
  by_cases hv : ReadsNumbers P ∧ ∃ x, v = .num x
  case neg => exact .anything fun r σ' => s.post (a := n%"ToString") (by decide) rfl rfl fun _ _ _ hr x e => absurd ⟨hr, x, (List.cons.inj e).1⟩ hv
  obtain ⟨hr, x, rfl⟩ := hv
  refine .no s.answers (at_ 0) (fun E _ => rfl) (.no s.answers (at_ 2) (fun E _ => rfl) (.no s.answers (at_ 4) (fun E _ => rfl) (.no s.answers (at_ 6) (fun E _ => rfl)
    (.no s.answers (at_ 8) (fun E _ => rfl) (.no s.answers (at_ 10) (fun E _ => rfl) (.yes s.answers (at_ 12) (fun E _ => rfl) ?_))))))
  refine s.steadily (at_ 13) (vs := [.num x, Prim.int 10]) (fun _ e => by cases e; rfl) (fun E => rfl) (fun E t _ ht => ?_) (fun _ => rfl) fun w σ' b' E t q us σ₂ _ ht hd hb hran hg => ?_
  · cases ht; exact ⟨hr.steady _ (.head _), rfl⟩
  cases ht
  have hq := s.has.def? (a := n%"Number::toString") (by decide) rfl
  rw [hq] at hd; cases hd
  obtain ⟨rfl, rfl⟩ := bind_required rfl rfl hb
  refine .gives (at_ 14) rfl fun E u _ he _ _ => s.post (by decide) rfl rfl fun c y e _ x' e' => ?_
  cases e'
  subst e
  have hw : Writes P (.num x) w := ⟨_, _, _, hq, hran⟩
  obtain ⟨txt, rfl⟩ := writes_text hr.settled hw
  rcases completion_ok he rfl with ⟨_, _, _, _, e⟩ | ⟨e, _⟩
  · cases e
  · cases e; exact ⟨hw, hg.keeps⟩

/-- ParseText (§11.1.6) for a |StringNumericLiteral|. -/
theorem parseText_returns (hl : PassesOn P H (specs P) n%"ParseText") : ReturnsWell P H (specs P) n%"ParseText" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"ParseText") (by decide)
  by_cases hv : ReadsNumbers P ∧ ∃ t, v = .str t ∧ w = .enum n%"StringNumericLiteral"
  case neg => exact .anything fun r σ' => s.post (a := n%"ParseText") (by decide) rfl rfl fun hr t e => absurd ⟨hr, t, (List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1⟩ hv
  obtain ⟨hr, t, rfl, rfl⟩ := hv
  have post_ {r : Value M} {σ' : M.Store} (h : parsesNumber P t r σ') (hg : Keeps σ₀ σ') : (specs P).post n%"ParseText" (initialLocals [.str t, .enum n%"StringNumericLiteral"] 8) σ₀ r σ' :=
    s.post (a := n%"ParseText") (by decide) rfl rfl fun _ t' e => by cases e; exact ⟨h, hg⟩
  refine .yes s.answers (at_ 0) (fun E _ => rfl) ?_
  refine s.swiftly (at_ 1) (vs := [.str t]) rfl (fun E => rfl) (Points.points_of hr.points t) (silent_of (hr.points _ (by decide)) (by decide +kernel)) fun u σ₁ b₁ hst ⟨hk, l, e, _, hl⟩ => ?_
  subst e
  have hl : M.elems σ₁ l = (Prim.codePointsOf (M.strUnits t)).map Prim.nat := congrArg Contents.elems hl
  -- the text is parsed
  refine .eval s.answers (at_ 2) fun E v σ₂ hE he => ?_
  have g₂ := hk.trans (grows_ok (eval_adds s.answers _ _ _ _) he).keeps
  have he : (match isUnitPattern n%"StringNumericLiteral" || Prim.codePointsOf (Prim.encode (Prim.codePointsOf (M.strUnits t))) == Prim.codePointsOf (M.strUnits t) with
      | true => parseText E (sourceOf t) n%"StringNumericLiteral" σ₁
      | false => .fail (.unsupported n%"surrogate code points") σ₁) = .ok v σ₂ := by
    rw [← he]
    show _ = (match Prim.codePointsVal σ₁ (.list l) with
      | some cps => match isUnitPattern n%"StringNumericLiteral" || Prim.codePointsOf (Prim.encode cps) == cps with
        | true => parseText E (M.strOfUnits (Prim.encode cps)) n%"StringNumericLiteral" σ₁
        | false => _
      | none => _)
    rw [show Prim.codePointsVal σ₁ (.list l) = some (Prim.codePointsOf (M.strUnits t)) from (congrArg Prim.unitsOfVals hl).trans (unitsOfVals_nat _)]
    rfl
  split at he
  case h_2 => cases he
  unfold parseText at he
  have hp : E.prog.parser.parse (Prim.goalOf n%"StringNumericLiteral").1 (Prim.goalOf n%"StringNumericLiteral").2 (isStrictText E.prog E.callers n%"StringNumericLiteral") (M.strUnits (sourceOf t)) = parsedNumber P t := by
    rw [hE]; rfl
  rw [hp] at he
  cases hpar : parsedNumber P t with
  | error why =>
    rw [hpar] at he
    cases why with
    | syntaxError at' =>
      cases he
      have post_ {r : Ref} {σ' : M.Store} (hg : Keeps σ₀ σ') : (specs P).post n%"ParseText" (initialLocals [.str t, .enum n%"StringNumericLiteral"] 8) σ₀ (.list r) σ' := post_ (by unfold parsesNumber; rw [hpar]; exact ⟨r, rfl⟩) hg
      refine .yes s.answers (at_ 3) (fun E _ => rfl) (.eval s.answers (at_ 4) fun E v σ₃ _ he => ?_)
      have g₃ := g₂.trans (grows_ok (eval_adds s.answers _ _ _ _) he).keeps
      obtain ⟨r, rfl⟩ : ∃ r, v = .list r := by
        have he : makeList (evalAll E _ [.prim .newError [.lit (.enum n%"SyntaxError")]] σ₁) = .ok v σ₃ := he
        cases hx : evalAll E _ [.prim .newError [.lit (.enum n%"SyntaxError")]] σ₁ with
        | fail _ _ => rw [hx] at he; cases he
        | ok vs σ₄ =>
          rw [hx] at he
          obtain ⟨r, σ₅, h, _⟩ := newList_makes σ₄ vs
          have he : Prim.newList vs σ₄ = .ok v σ₃ := he
          rw [h] at he; cases he; exact ⟨r, rfl⟩
      refine .jump (at_ 5) (.read s.answers (at_ 16) rfl fun E v _ he => ?_)
      obtain ⟨rfl, _⟩ := eval_var_ok he
      refine .ask s.answers (at_ 17) rfl (fun _ _ _ => ?_) fun _ _ _ => ?_
      · exact .gives (at_ 18) rfl fun _ r' _ he _ _ => by obtain ⟨rfl, _⟩ := eval_var_ok he; exact post_ g₃
      · exact .gives (at_ 19) rfl fun _ r' _ he _ _ => by obtain ⟨rfl, _⟩ := eval_var_ok he; exact post_ g₃
    | _ => cases he
  | ok root =>
    rw [hpar] at he
    -- the tree, in a Record of the text
    let u := (M.alloc σ₁ n%"Source Text" [(n%"Text", .text (sourceOf t))]).1
    let σ' := (M.alloc σ₁ n%"Source Text" [(n%"Text", .text (sourceOf t))]).2
    obtain ⟨rfl, rfl⟩ : v = .node u root ∧ σ₂ = M.setField σ' u n%"Root" (.node u root) := by
      have he : Res.ok (.node u root) (M.setField σ' u n%"Root" (.node u root)) = .ok v σ₂ := he
      cases he; exact ⟨rfl, rfl⟩
    have made : M.contents σ' u = { Contents.none M.toSorts with kind := some n%"Source Text", fields := present [(n%"Text", .text (sourceOf t))] } := (M.laws.alloc_contents ..).trans (ite_eq_left rfl)
    have hc := (M.laws.setField_eq σ' u n%"Root" (.node u root) (by rw [show M.kind σ' u = _ from congrArg Contents.kind made]; exact nofun) u).trans (ite_eq_left rfl)
    have there : There (M.setField σ' u n%"Root" (.node u root)) u := there_of_kind (by rw [show M.kind (M.setField σ' u n%"Root" (.node u root)) u = some n%"Source Text" from (congrArg Contents.kind hc).trans (congrArg Contents.kind made)]; exact nofun)
    have text : M.field (M.setField σ' u n%"Root" (.node u root)) u n%"Text" = .text (sourceOf t) := by
      rw [M.laws.fields_eq, show M.fields _ u = _ from congrArg Contents.fields hc, find?_setIn, ite_eq_right (by decide), show M.fields σ' u = _ from congrArg Contents.fields made]; rfl
    generalize M.setField σ' u n%"Root" (.node u root) = σ₂ at g₂ there text ⊢
    refine .no s.answers (at_ 3) (fun E _ => rfl) (.evals s.answers (at_ 6) (v := .rest []) (σ₁ := σ₂) (fun E hE => ?_) (.eval s.answers (at_ 7) fun E w σ₃ _ hw => ?_))
    · show Res.ok (Val.rest (earlyErrorClosures E.prog u (root.earlyErrorNodes false []))) σ₂ = _
      rw [hE, hr.early t root u hpar]
    obtain ⟨r, σ₄, h₄, l₄⟩ := newList_makes σ₂ ([] : List (Value M))
    obtain ⟨rfl, rfl⟩ : w = .list r ∧ σ₃ = σ₄ := by
      have hw : Prim.newList [] σ₂ = .ok w σ₃ := hw
      rw [h₄] at hw; cases hw; exact ⟨rfl, rfl⟩
    refine .next (at_ 8) (fun v rest hv => by cases hv) fun _ => .yes s.answers (at_ 13) (fun E _ => ?_) (.jump (at_ 14) (.evals s.answers (at_ 16) (v := .node u root) (σ₁ := σ₃) (fun E _ => rfl) (.yes s.answers (at_ 17) (fun E _ => rfl) ?_)))
    · show Res.ok (Nat.beq (M.length σ₃ r) 0) σ₃ = _
      rw [M.laws.length_eq, (IsList.of l₄).2]; rfl
    · refine .gives (at_ 18) rfl fun _ r' _ he _ _ => ?_
      obtain ⟨rfl, _⟩ := eval_var_ok he
      refine post_ ?_ (g₂.trans (Keeps.list l₄))
      unfold parsesNumber
      rw [hpar]
      exact ⟨u, rfl, by unfold There; rw [(Keeps.list l₄) u there]; exact there, (Properties.kept_field (Keeps.list l₄) there _).trans text⟩

omit s in
/-- What a syntax-directed operation other than Evaluation runs for a node: the rule that there is for it. -/
theorem resolve_sdo {op : Name} {v : Value M} {t : Target M} (hE : E.prog = P) (hop : Nat.beq op n%"Evaluation" = false) (h : resolve E σ (.sdo op) [v] = .ok t) :
    ∃ u n table r n', v = .node u n ∧ P.sdos.find? op = some table ∧ findRule table n = some (r, n') ∧ t = ⟨r.proc, .node u n' :: kidArgs u n'.kids r.kids ++ [], false⟩ := by
  cases v with
  | node u n =>
    have h : (match E.prog.sdos.find? op with
      | some table => match findRule table n with
        | some (r, n) => Except.ok (ruleTarget σ op u [] r n)
        | none => .error (Fault.unsupported op)
      | none => .error (Fault.unsupported op)) = .ok t := h
    rw [hE] at h
    split at h
    · next table ht =>
      split at h
      · next r n' hr =>
        refine ⟨u, n, table, r, n', rfl, ht, hr, ?_⟩
        unfold ruleTarget at h
        rw [hop] at h
        cases h; rfl
      · cases h
    · cases h
  | _ => cases h

/-- StringToNumber (§7.1.4.1.1). -/
theorem stringToNumber_returns (hl : PassesOn P H (specs P) n%"StringToNumber") : ReturnsWell P H (specs P) n%"StringToNumber" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"StringToNumber") (by decide)
  by_cases hv : ReadsNumbers P ∧ ∃ t, v = .str t
  case neg => exact .anything fun r σ' => s.post (a := n%"StringToNumber") (by decide) rfl rfl fun hr t e => absurd ⟨hr, t, (List.cons.inj e).1⟩ hv
  obtain ⟨hr, t, rfl⟩ := hv
  have post_ {r : Value M} {σ' : M.Store} (h : Reads P t r) (hg : Keeps σ₀ σ') : (specs P).post n%"StringToNumber" (initialLocals [.str t] 3) σ₀ r σ' :=
    s.post (a := n%"StringToNumber") (by decide) rfl rfl fun _ t' e => by cases e; exact ⟨h, hg⟩
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.str t, .enum n%"StringNumericLiteral"]) (fun E => rfl) fun u σ₁ b₁ _ _ h => ?_
  obtain ⟨hp, hk⟩ : parsesNumber P t u σ₁ ∧ Keeps σ₀ σ₁ := h.elim (fun h => nomatch h.2) fun h => h hr t rfl
  unfold parsesNumber at hp
  cases hpar : parsedNumber P t with
  | error why =>
    rw [hpar] at hp
    cases why with
    | syntaxError at' =>
      obtain ⟨l, rfl⟩ := hp
      refine .ask s.answers (at_ 1) rfl (fun _ _ _ => ?_) fun _ _ _ => ?_
      · exact .gives (at_ 2) rfl fun _ r _ he _ _ => by cases he; exact post_ (by unfold Reads; rw [hpar]) hk
      · -- nothing evaluates a List
        have none_ {E : Env M} {t : Target M} (hE : E.prog = P) (ht : resolve E σ₁ (.sdo n%"StringNumericValue") [.list l] = .ok t) : False := by
          obtain ⟨_, _, _, _, _, e, _⟩ := resolve_sdo hE rfl ht; cases e
        exact s.steadily (at_ 3) (vs := [.list l]) (fun _ e => by cases e) (fun E => rfl) (fun E t hE ht => (none_ hE ht).elim) (fun _ => rfl) fun _ _ _ E t _ _ _ hE ht _ _ _ _ => (none_ hE ht).elim
    | _ => exact hp.elim
  | ok root =>
    rw [hpar] at hp
    obtain ⟨x, rfl, there, text⟩ := hp
    refine .no s.answers (at_ 1) (fun E _ => rfl) ?_
    refine s.steadily (at_ 3) (vs := [.node x root]) (fun _ e => by cases e) (fun E => rfl) (fun E t hE ht => ?_) (fun _ => rfl) fun w σ' b' E t' q us σ₂ hE ht hd hb hran hg => ?_
    · obtain ⟨_, _, table, r, n', e, htab, hru, rfl⟩ := resolve_sdo hE rfl ht
      cases e
      exact ⟨hr.rules _ _ _ _ htab hru, rfl⟩
    · obtain ⟨_, _, table, r, n', e, htab, hru, rfl⟩ := resolve_sdo hE rfl ht
      cases e
      refine .gives (at_ 4) rfl fun _ r' _ he _ _ => ?_
      obtain ⟨rfl, _⟩ := eval_var_ok he
      refine post_ ?_ (hk.trans hg.keeps)
      unfold Reads
      rw [hpar]
      exact ⟨σ₁, x, table, r, n', q, us, σ₂, σ', there, text, htab, hru, hd, hb, hran⟩

/-- ToNumber (§7.1.4) of a Number or a String. -/
theorem toNumber_returns (hl : PassesOn P H (specs P) n%"ToNumber") : ReturnsWell P H (specs P) n%"ToNumber" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ToNumber") (by decide)
  by_cases hn : ∃ x, v = .num x
  · obtain ⟨x, rfl⟩ := hn
    refine .yes s.answers (at_ 0) (fun E _ => rfl) (.gives (at_ 1) rfl fun _ r _ he _ _ => s.post (a := n%"ToNumber") (by decide) rfl rfl fun c y e => ?_)
    subst e
    rcases completion_ok he rfl with ⟨_, _, _, _, e⟩ | ⟨e, _⟩
    · cases e
    · cases e; exact ⟨fun x' e => by cases e; exact ⟨rfl, rfl⟩, fun _ t e => by cases e⟩
  by_cases hv : ReadsNumbers P ∧ ∃ t, v = .str t
  case neg => exact .anything fun r σ' => s.post (a := n%"ToNumber") (by decide) rfl rfl fun _ _ _ => ⟨fun x e => absurd ⟨x, (List.cons.inj e).1⟩ hn, fun hr t e => absurd ⟨hr, t, (List.cons.inj e).1⟩ hv⟩
  obtain ⟨hr, t, rfl⟩ := hv
  refine .no s.answers (at_ 0) (fun E _ => rfl) (.no s.answers (at_ 2) (fun E _ => rfl) (.no s.answers (at_ 4) (fun E _ => rfl) (.no s.answers (at_ 6) (fun E _ => rfl)
    (.no s.answers (at_ 8) (fun E _ => rfl) (.yes s.answers (at_ 10) (fun E _ => rfl) ?_)))))
  refine s.named (at_ 11) (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => rfl) fun u σ₁ b₁ _ _ h => ?_
  obtain ⟨hp, hk⟩ : Reads P t u ∧ Keeps σ₀ σ₁ := h.elim (fun h => nomatch h.2) fun h => h hr t rfl
  refine .gives (at_ 12) rfl fun E w _ he _ _ => s.post (by decide) rfl rfl fun c y e => ⟨fun x e' => (by cases e'), fun _ t' e' => ?_⟩
  cases e'
  subst e
  obtain ⟨x, rfl⟩ := reads_number hr.settled hp
  rcases completion_ok he rfl with ⟨_, _, _, _, e⟩ | ⟨e, _⟩
  · cases e
  · cases e; exact ⟨hp, hk⟩

/-- CanonicalNumericIndexString (§7.1.21). -/
theorem canonicalNumericIndexString_returns (hl : PassesOn P H (specs P) n%"CanonicalNumericIndexString") : ReturnsWell P H (specs P) n%"CanonicalNumericIndexString" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"CanonicalNumericIndexString") (by decide)
  by_cases hv : ReadsNumbers P ∧ ∃ t, v = .str t
  case neg => exact .anything fun r σ' => s.post (a := n%"CanonicalNumericIndexString") (by decide) rfl rfl fun hr t e => absurd ⟨hr, t, (List.cons.inj e).1⟩ hv
  obtain ⟨hr, t, rfl⟩ := hv
  have post_ {r : Value M} {σ' : M.Store} (h : Canonical P t r) (hg : Keeps σ₀ σ') : (specs P).post n%"CanonicalNumericIndexString" (initialLocals [.str t] 3) σ₀ r σ' :=
    s.post (a := n%"CanonicalNumericIndexString") (by decide) rfl rfl fun _ t' e => by cases e; exact ⟨h, hg⟩
  have test_ (E : Env M) : test E (initialLocals [.str t] 3) (.is (.var 0) (.lit (.string u%"-0"))) σ₀ = .ok (M.strIs t (M.strLit u%"-0")) σ₀ := rfl
  cases hm : M.strIs t (M.strLit u%"-0") with
  | true =>
    refine .yes s.answers (at_ 0) (fun E _ => by rw [test_, hm]) (.gives (at_ 1) rfl fun _ r _ he _ _ => ?_)
    cases he
    exact post_ (by unfold Canonical; rw [hm]) (.refl _)
  | false =>
    refine .no s.answers (at_ 0) (fun E _ => by rw [test_, hm]) ?_
    refine s.named (at_ 2) (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => rfl) fun u σ₁ b₁ _ _ h => ?_
    refine .surely s.answers (at_ 3) (v := u) rfl fun c y e => ?_
    subst e
    obtain ⟨hx, hk₁⟩ : Reads P t c ∧ Keeps σ₀ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => (show numbers P _ _ _ _ from h c y rfl).2 hr t rfl
    obtain ⟨x, rfl⟩ := reads_number hr.settled hx
    refine s.named (at_ 4) (by decide) rfl rfl rfl rfl (vs := [.num x]) (fun E => rfl) fun u σ₂ b₂ _ _ h => ?_
    refine .surely s.answers (at_ 5) (v := u) rfl fun c y e => ?_
    subst e
    obtain ⟨hs, hk₂⟩ : Writes P (.num x) c ∧ Keeps σ₁ σ₂ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl hr x rfl
    obtain ⟨txt, rfl⟩ := writes_text hr.settled hs
    have whole {r : Value M} (h : r = bif isSame (.str txt) (.str t) then .num x else .undefined) : Canonical P t r := by unfold Canonical; rw [hm]; exact ⟨_, _, hx, hs, h⟩
    cases he : isSame (.str txt : Value M) (.str t) with
    | true => exact .yes s.answers (at_ 6) (fun E _ => by show Res.ok (isSame (.str txt : Value M) (.str t)) σ₂ = _; rw [he]) (.gives (at_ 7) rfl fun _ r _ h _ _ => by cases h; exact post_ (whole (by rw [he]; rfl)) (hk₁.trans hk₂))
    | false => exact .no s.answers (at_ 6) (fun E _ => by show Res.ok (isSame (.str txt : Value M) (.str t)) σ₂ = _; rw [he]) (.gives (at_ 8) rfl fun _ r _ h _ _ => by cases h; exact post_ (whole (by rw [he]; rfl)) (hk₁.trans hk₂))

end

end EcmaEngine.Invariants
