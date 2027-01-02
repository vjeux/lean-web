import EcmaEngine.StringKeys

/-!
# Arrays (§10.4.2)

An array has the properties of an ordinary object, and a [[DefineOwnProperty]] of its own. That one makes a Number of the value for `length` before it looks at the object: this can run a program,
which can do anything to the array. So what is asked of the property is found at the end, in the descriptor that ArraySetLength has made for itself. Nobody else has written to it (`Claims`).
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L₀ L L' : Locals M} {σ₀ b b' σ σ₁ σ₂ σ' : M.Store} {pc pc' n m : Nat} {E : Env M}

/-- The Number of an integer isn't *-0*. -/
theorem int_number {i : Int} (h : i.natAbs ≤ 2 ^ 53) : M.numIs (M.numOf (.int i)) M.numNegZero = false := by
  rw [← Bool.not_eq_true, M.laws.numIs_iff, Dates.view_int h, M.laws.numView_negZero]; exact nofun

/-- What a value of an operation is, if it has one. -/
theorem defined_ok {m : Option Math} {v : Value M} (h : Prim.defined m σ = .ok v σ') : ∃ x, m = some x ∧ v = .math x ∧ σ' = σ := by
  cases m with
  | none => cases h
  | some x => cases h; exact ⟨x, rfl, rfl, rfl⟩

/-! ## The end of a run of steps that returns only such values -/

/-- From one of these lines on, an algorithm returns nothing but what is known of it, whatever its steps do. `G` is a set of lines that no step leaves, and `returns` what each of their returns gives.
-/
theorem FineFor.rest {S : Specs M} (G : Nat → Prop) (next : ∀ pc p i, G pc → Machine.fetch P a pc = some ⟨p, i⟩ → ∀ pc' ∈ nexts pc i, G pc')
    (returns : ∀ pc p e, G pc → Machine.fetch P a pc = some ⟨p, .ret e⟩ → ∀ (E : Env M) L σ v σ', E.prog = P → Machine.eval E L e σ = .ok v σ' → S.post a L₀ σ₀ v σ')
    (abrupt : ∀ pc p d e, G pc → Machine.fetch P a pc ≠ some ⟨p, .returnIfAbrupt d e⟩) : ∀ {n : Nat} {b : M.Store} {pc : Nat} {L : Locals M} {σ : M.Store}, G pc → FineFor P H S a False L₀ σ₀ n b pc L σ
  | 0, _, _, _, _, _ => trivial
  | n + 1, b, pc, L, σ, hG => fun _ _ p i hf => by
    refine ⟨⟨False.elim, fun hi hE he => ?_, fun hi _ _ _ => ?_⟩, fun b' pc' L' σ' hafter => ⟨False.elim, fun _ => .rest G next returns abrupt (next _ _ _ hG hf _ ?_)⟩⟩
    · subst hi; exact returns _ _ _ hG hf _ _ _ _ _ hE he
    · subst hi; exact absurd hf (abrupt _ _ _ _ hG)
    · cases hafter with
      | own ho => exact own_nexts ho
      | call hi => subst hi; exact .head _
      | part hi => subst hi; exact .head _
      | wait hi => rcases hi with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact .head _

section
variable (s : Setting M P H)
include s

/-- ToUint32 (§7.1.7) of a Number, and of a String. -/
theorem toUint32_returns (hl : PassesOn P H (specs P) n%"ToUint32") : ReturnsWell P H (specs P) n%"ToUint32" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  have at_ := s.has.fetch (a := n%"ToUint32") (by decide)
  by_cases hn : 64 ≤ M.limits.bigIntBits ∧ ∃ x, v = .num x
  · obtain ⟨bits, x, rfl⟩ := hn
    have post_ {r : Value M} {σ' : M.Store} (hk : Keeps σ₀ σ') (h : ∀ c y, r = .completion n%"normal" c y → ∃ u, c = .num u ∧ M.numIs u M.numNegZero = false) :
        (specs P).post n%"ToUint32" (initialLocals [.num x] 5) σ₀ r σ' := s.post (a := n%"ToUint32") (by decide) rfl rfl fun c y e => ⟨fun _ _ _ => ⟨h c y e, hk⟩, fun _ t e' => (by cases e')⟩
    refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.num x]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
    refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c y e => ?_) fun t u x e ht => .inr (s.post (a := n%"ToUint32") (by decide) rfl rfl fun x' y' e' => by rw [e] at e'; injection e' with e' _ _; exact absurd e' ht)
    subst e
    obtain ⟨rfl, rfl⟩ : c = .num x ∧ σ₁ = σ₀ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => (show numbers P _ _ _ _ from h c y rfl).1 _ rfl
    refine .branch s.answers (at_ 2) (fun E σ₂ _ ht => ?_) fun E σ₂ _ ht => ?_ <;> have hk := (grows_ok (test_adds s.answers _ _ _ _) ht).keeps
    · refine .gives (at_ 3) rfl fun _ r _ he _ _ => post_ hk fun c y e => ?_
      subst e
      have he : toCompletion (.ok (.num (M.numOf (.int 0))) σ₂) = .ok (.completion n%"normal" c y) σ₂ := he
      cases he
      exact ⟨_, rfl, int_number (by decide)⟩
    · refine .eval s.answers (at_ 4) fun E w σ₃ _ he => ?_
      have hk := hk.trans (grows_ok (eval_adds s.answers _ _ _ _) he).keeps
      -- its integral part
      obtain ⟨i, rfl⟩ : ∃ i : Int, w = Dates.int i := by
        obtain ⟨vs, σ₄, h₁, h₂⟩ := eval_prim_ok he
        obtain ⟨v, σ₅, ws, hv, hw, rfl⟩ := evalArgs_cons_ok h₁
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hw
        rcases hv with ⟨_, e, _⟩ | ⟨_, hv⟩
        · cases e
        obtain ⟨vs, σ₆, h₃, h₄⟩ := eval_prim_ok hv
        obtain ⟨ws, hw, rfl⟩ := evalArgs_var_ok h₃
        obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hw
        have h₄ : Prim.defined (M.numMath x) σ₆ = .ok v σ₄ := h₄
        obtain ⟨m, _, rfl, rfl⟩ := defined_ok h₄
        have h₂ : Prim.defined (m.truncate.map .int) σ₄ = .ok w σ₃ := h₂
        obtain ⟨m', hm, rfl, _⟩ := defined_ok h₂
        obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.1 hm
        exact ⟨i, rfl⟩
      refine .evals s.answers (at_ 5) (v := Dates.int (i % 4294967296)) (σ₁ := σ₃) (fun E _ => Dates.eval_modulo (a := i) (b := 4294967296) (by decide) rfl (Dates.eval_pow (a := 2) (n := 32) (by decide) bits rfl rfl))
        (.ret (at_ 6) fun E r σ₄ _ he _ _ => ?_)
      have he : toCompletion (.ok (.num (M.numOf (.int (i % 4294967296)))) σ₃) = .ok r σ₄ := he
      cases he
      have h₁ := Int.emod_nonneg i (b := 4294967296) (by decide)
      have h₂ := Int.emod_lt_of_pos i (b := 4294967296) (by decide)
      exact post_ hk fun c y e => by cases e; exact ⟨_, rfl, int_number (by omega)⟩
  by_cases hv : ReadsNumbers P ∧ ∃ t, v = .str t
  case neg => exact .anything fun r σ' => s.post (a := n%"ToUint32") (by decide) rfl rfl fun _ _ _ =>
    ⟨fun x e bits => absurd ⟨bits, x, (List.cons.inj e).1⟩ hn, fun hr t e => absurd ⟨hr, t, (List.cons.inj e).1⟩ hv⟩
  obtain ⟨hr, t, rfl⟩ := hv
  have post_ {r : Value M} {σ' : M.Store} (hk : Keeps σ₀ σ') : (specs P).post n%"ToUint32" (initialLocals [.str t] 5) σ₀ r σ' := s.post (a := n%"ToUint32") (by decide) rfl rfl fun _ _ _ =>
    ⟨fun x e => (by cases e), fun _ _ _ => hk⟩
  refine s.named (at_ 0) (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
  refine .unwrap s.answers (at_ 1) (v := r) rfl (fun c y e => ?_) fun t' u x e ht => .inr (s.post (a := n%"ToUint32") (by decide) rfl rfl fun x' y' e' => by rw [e] at e'; injection e' with e' _ _; exact absurd e' ht)
  subst e
  obtain ⟨_, hk⟩ : Reads P t c ∧ Keeps σ₀ σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => (show numbers P _ _ _ _ from h c y rfl).2 hr t rfl
  refine .branch s.answers (at_ 2) (fun E σ₂ _ ht => ?_) fun E σ₂ _ ht => ?_ <;> have hk := hk.trans (grows_ok (test_adds s.answers _ _ _ _) ht).keeps
  · exact .gives (at_ 3) rfl fun _ r _ _ _ _ => post_ hk
  · refine .eval s.answers (at_ 4) fun E v σ₃ _ he => ?_
    have hk := hk.trans (grows_ok (eval_adds s.answers _ _ _ _) he).keeps
    refine .eval s.answers (at_ 5) fun E v σ₄ _ he => ?_
    have hk := hk.trans (grows_ok (eval_adds s.answers _ _ _ _) he).keeps
    exact .ret (at_ 6) fun E r σ₅ _ he _ _ => post_ (hk.trans (grows_ok (eval_adds s.answers _ _ _ _) he).keeps)

end

/-! ## Asking backwards -/

/-- What a descriptor asks for of a property now, it asked for of what the property was. -/
theorem Permits.before {d : Ref} {free : Prop} {p q : Property M.toSorts} (h : Permits σ d free q) (hs : IsStill p q) : Permits σ d free p := by
  cases p with
  | data v w e c =>
    cases q with
    | accessor => exact hs.elim
    | data v' w' e' c' =>
      obtain ⟨he, _, hw⟩ := hs
      cases w with
      | true => exact .inl rfl
      | false =>
        obtain ⟨hw, hv⟩ := hw rfl
        rcases h with h | ⟨h₁, h₂, h₃, h₄, h₅⟩
        · exact absurd (hw.symm.trans h) nofun
        · subst he; exact .inr ⟨h₁, h₂, h₃, h₄, h₅.imp id fun h => h.imp id fun h => h.trans hv.symm⟩
  | accessor g s e c =>
    cases q with
    | data => exact hs.elim
    | accessor g' s' e' c' =>
      obtain ⟨hg, hst, he, _⟩ := hs
      rcases h with h | ⟨h₁, h₂, h₃, h₄, h₅⟩
      · cases h
      · subst he; exact .inr ⟨h₁, h₂, h₃, h₄.imp id fun h => h.trans hg.symm, h₅.imp id fun h => h.trans hst.symm⟩

/-- What [[DefineOwnProperty]] may say of a property now, it might have said before: an object in the store `σ` has become what it is in `σ'`. -/
theorem permitted_before {o : Ref} {k : Key M.toSorts} {d : Ref} (hs : Stays P σ σ') (ho : IsObject σ o) (hp : IsPlain P σ o) (hg : M.field σ o n%"GetOwnProperty" = .absent)
    (closed : IsClosed σ' o → M.prop σ' o k ≠ none) (ask : ∀ q, M.prop σ' o k = some q → isFixed q = true → Permits σ d (converts σ o k (M.field σ d n%"Value") = true) q) : permitted P σ o k d := by
  refine ⟨fun hc hn => closed (hs.closed o ho hc) ?_, fun p hp' hf => ?_⟩
  · rw [own_ordinary hg] at hn
    exact hs.absent o k ho hp (.inl hc) hn
  · rw [own_ordinary hg] at hp'
    obtain ⟨q, hq, hst⟩ := hs.fixed o k p ho hp hp' hf
    exact (ask q hq hst.fixed).before hst

/-- The `length` of an array is converted wherever it is asked for, whatever has run. -/
theorem converts_length {o : Ref} {v : Value M} (h : M.field σ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]") : converts σ o lengthKey v = !isNumber v := by
  unfold converts
  rw [h]
  simp only [Nat.beq_refl, Bool.true_and]
  rw [key_refl lengthKey, Bool.true_and]

/-! ## The descriptor that ArraySetLength makes for itself -/

/-- A copy of a Record: it has the same fields, and nothing was at its place. -/
theorem copy_ok {x : Nat} {d : Ref} {v : Value M} (hx : local? L x = .record d) (h : Machine.eval E L (.prim .copy [.var x]) σ = .ok v σ') :
    There σ d ∧ ∃ r, v = .record r ∧ ¬There σ r ∧ There σ' r ∧ Keeps σ σ' ∧ M.fields σ' r = present (M.fields σ d) := by
  obtain ⟨vs, σ₁, h₁, h₂⟩ := eval_prim_ok h
  obtain ⟨ws, hw, rfl⟩ := evalArgs_var_ok h₁
  obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hw
  rw [hx] at h₂
  have h₂ : (match M.kind σ₁ d with
    | some k => match M.alloc σ₁ k (M.fields σ₁ d) with | (r', σ) => Res.ok (Val.record r') σ
    | none => Machine.Prim.badArgs σ₁) = .ok v σ' := h₂
  split at h₂
  · next k hk =>
    cases h₂
    have hn := Since.alloc (M := M) (.refl σ₁) (k := k) (fs := M.fields σ₁ d) rfl
    refine ⟨there_of_kind (by rw [hk]; exact nofun), _, rfl, fun h => h hn.new, there_of_kind hn.kind, hn.keeps.keeps, ?_⟩
    exact congrArg Contents.fields ((M.laws.alloc_contents σ₁ k (M.fields σ₁ d) (M.alloc σ₁ k (M.fields σ₁ d)).1).trans (ite_eq_left rfl))
  · cases h₂

/-- What the fields of a Record say, when one that is there is found in the copy. -/
theorem present_finds : ∀ {fs : List (Name × Value M)} {f : Name} {v : Value M}, find? f fs = some v → v ≠ .absent → find? f (present fs) = some v
  | [], _, _, h, _ => by cases h
  | (g, w) :: fs, f, v, h, hv => by
    unfold find? at h
    unfold present
    split at h
    · next e =>
      cases h
      have : w.isAbsent = false := by revert hv; cases w <;> first | exact fun _ => rfl | exact fun h => absurd rfl h
      rw [this]; unfold find?; rw [e]
    · next e =>
      have := present_finds h hv
      split
      · exact this
      · unfold find?; rw [e]; exact this

theorem present_has : ∀ {fs : List (Name × Value M)} {f : Name} {v : Value M}, find? f (present fs) = some v → v ≠ .absent
  | [], _, _, h => by cases h
  | (g, w) :: fs, f, v, h => by
    unfold present at h
    split at h
    · exact present_has h
    · next hw =>
      unfold find? at h
      split at h
      · cases h; intro e; rw [e] at hw; cases hw
      · exact present_has h

/-- What a Record with these fields has, when each of them was set once. -/
theorem copied_field {d r : Ref} {f : Name} (h : M.fields σ' r = present (M.fields σ d)) (hv : M.field σ d f ≠ .absent) : M.field σ' r f = M.field σ d f := by
  rw [M.laws.fields_eq] at hv ⊢
  rw [h, M.laws.fields_eq]
  cases hf : find? f (M.fields σ d) with
  | none => rw [hf] at hv; exact absurd rfl hv
  | some v => rw [hf] at hv; rw [present_finds hf hv]

/-- What is asked of a property by a descriptor `d'` that has a [[Value]] and what `d` had, but perhaps for that. -/
theorem Obeys.asked {d d' : Ref} {free : Prop} {p : Property M.toSorts} (h : Obeys σ' d' p) (has : M.field σ' d' n%"Value" ≠ .absent)
    (same : ∀ f ∈ [n%"Writable", n%"Enumerable", n%"Configurable"], M.field σ d f ≠ .absent → M.field σ' d' f = M.field σ d f) (there : ∀ f ∈ [n%"Get", n%"Set"], M.field σ d f ≠ .absent → M.field σ' d' f ≠ .absent)
    (value : free ∨ Same (M.field σ d n%"Value") (M.field σ' d' n%"Value")) : Permits σ d free p := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases p with
  | accessor g s e c => exact absurd (.inl has) h₃.1
  | data v w e c =>
    cases w with
    | true => exact .inl rfl
    | false =>
      obtain ⟨h₃, h₄⟩ := h₃
      obtain ⟨h₄, h₅⟩ := h₄ rfl
      refine .inr ⟨fun hc => h₁ ?_, ?_, fun ha => h₃ (ha.imp (there _ (by decide)) (there _ (by decide))), fun hw => h₄ ?_, ?_⟩
      · rw [same _ (by decide) (by rw [hc]; exact nofun)]; exact hc
      · by_cases hn : M.field σ d n%"Enumerable" = .absent
        · exact .inl hn
        · rw [same _ (by decide) hn] at h₂; exact h₂
      · rw [same _ (by decide) (by rw [hw]; exact nofun)]; exact hw
      · exact value.imp id fun hv => .inr (hv.trans (h₅.resolve_left has))

/-- Two locals, evaluated. -/
theorem vars_ok {i j : Nat} {v w : Value M} (h : evalAll E L [.var i, .var j] σ = .ok [v, w] σ') : local? L i = v ∧ local? L j = w ∧ w ≠ .absent ∧ σ' = σ := by
  obtain ⟨v', σ₁, ws, h₁, h₂, e⟩ := evalAll_cons_ok h
  obtain ⟨w', σ₂, ws', h₃, h₄, rfl⟩ := evalAll_cons_ok h₂
  obtain ⟨rfl, rfl⟩ := evalAll_nil_ok h₄
  obtain ⟨e₁, rfl⟩ := eval_var_ok h₁
  have h₅ : readLocal (local? L j) σ₁ = .ok w' σ' := h₃
  obtain ⟨e₂, rfl⟩ := eval_var_ok h₃
  injection e with e₃ e
  injection e with e₄ _
  subst e₃ e₄
  refine ⟨e₁, e₂, fun hn => ?_, rfl⟩
  rw [e₂, hn] at h₅; cases h₅

section
variable (s : Setting M P H)
include s

/-- A call of an algorithm by its name: what it gives is known, and the description at `r` that the activation has alone is what it was. `vs` are the values that the arguments have if they have any. -/
theorem Setting.named_as {full : Prop} {p : Notation.StepPath} {d : Nat} {g : AlgId} {q : Proc} {args : List Exp} {vs : List (Value M)} {r : Ref} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg g) args⟩)
    (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : isOnlyNamed g = false) (hp : q.params.all (· == .required) = true) (hl : vs.length = q.params.length)
    (hargs : ∀ (E : Env M) ws σ₁, evalArgs E L args σ = .ok ws σ₁ → ws = vs ∧ σ₁ = σ) (hr : There σ r) (hc : claimOf a (pc + 1) L = some r)
    (next : ∀ v σ' b', Stays P σ σ' → There σ' r → Holds r σ σ' → (IsLimit v ∧ q.onLimit = .throws) ∨ says P g vs σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ := by
  have hq' := s.has.def? hg hq
  refine .calls_alone s.answers s.host s.checked s.fit hf (by intro e; injection e with e; subst e; cases hn) (fun _ E vs₁ σ₁ q₁ L₁ σ₂ hE he hb => ?_) fun E vs₁ σ₁ v σ' b' hE he h₀ h₁ hh hcomes => ?_
  · obtain ⟨rfl, _⟩ := canBegin_alg hq' hb
    have hid := s.checked.ids _ _ hq'
    exact s.fit.free _ _ _ (by intro e; rw [hid] at e; subst e; cases hn) (by intro e; rw [hid] at e; subst e; cases hn) (hb.begins s.checked.ids)
  · obtain ⟨rfl, rfl⟩ := hargs E _ _ he
    have kind : M.kind σ₁ r ≠ none := fun hn => hr (M.laws.contents_none σ₁ r hn)
    have h₁ : Stays P σ₁ σ' := h₁
    exact next v σ' b' h₁ (there_of_kind (by rw [h₁.kind r kind]; exact kind)) (hh r hr hc) (hcomes.named (q := { q with shortcut := none }) s.checked hq' hp hl)

/-- The same when they have them. -/
theorem Setting.named_alone {full : Prop} {p : Notation.StepPath} {d : Nat} {g : AlgId} {q : Proc} {args : List Exp} {vs : List (Value M)} {r : Ref} (hf : Machine.fetch P a pc = some ⟨p, .call d (.alg g) args⟩)
    (hg : g ∈ writing ++ keeping) (hq : Es2026.def? g = some (.proc q)) (hn : isOnlyNamed g = false) (hp : q.params.all (· == .required) = true) (hl : vs.length = q.params.length)
    (hargs : ∀ E : Env M, evalArgs E L args σ = .ok vs σ) (hr : There σ r) (hc : claimOf a (pc + 1) L = some r)
    (next : ∀ v σ' b', Stays P σ σ' → There σ' r → Holds r σ σ' → (IsLimit v ∧ q.onLimit = .throws) ∨ says P g vs σ v σ' → FineFor P H (specs P) a full L₀ σ₀ n b' (pc + 1) (setLocal L d v) σ') :
    FineFor P H (specs P) a full L₀ σ₀ n b pc L σ :=
  s.named_as hf hg hq hn hp hl (fun E ws σ₁ he => by rw [hargs E] at he; cases he; exact ⟨rfl, rfl⟩) hr hc next

/-! ## ArraySetLength -/

omit s in
/-- Whether an instruction returns nothing, or a truth value. -/
def tellsOnly : Instr → Bool
  | .ret (.asCompletion (.lit (.bool _))) => true
  | .ret _ | .returnIfAbrupt _ _ => false
  | _ => true

omit s in
/-- Whether none of these lines leads to another one, or returns anything but a truth value. -/
def onlyTells (first last : Nat) (pc : Nat) (i : Instr) : Bool := Nat.blt pc first || Nat.blt last pc || (nexts pc i).all (fun pc => Nat.ble first pc && Nat.ble pc last) && tellsOnly i

omit s in
/-- So it is enough there that the answer *true* would be right. -/
theorem FineFor.tells {S : Specs M} {q : Proc} {first last : Nat} (hq : P.def? a = some (.proc q)) (h : everyLine (onlyTells first last) 0 q.code.toList = true)
    (post : ∀ t σ', S.post a L₀ σ₀ (.normal (.bool t)) σ') (hp : first ≤ pc ∧ pc ≤ last) : FineFor P H S a False L₀ σ₀ n b pc L σ := by
  have at_ {pc : Nat} {p : Notation.StepPath} {i : Instr} (hp : first ≤ pc ∧ pc ≤ last) (hf : Machine.fetch P a pc = some ⟨p, i⟩) :
      (∀ pc' ∈ nexts pc i, first ≤ pc' ∧ pc' ≤ last) ∧ tellsOnly i = true := by
    have h := everyLine_at (n := 0) h (fetch_line hq hf)
    unfold onlyTells at h
    rw [Nat.zero_add, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | h
    · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt (Nat.lt_succ_of_le hp.1))
    · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt (Nat.lt_succ_of_le hp.2))
    · exact ⟨fun pc' hn => by
        have := List.all_eq_true.1 h.1 _ hn
        rw [Bool.and_eq_true] at this
        exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩, h.2⟩
  refine .rest (fun pc => first ≤ pc ∧ pc ≤ last) (fun pc p i hp hf => (at_ hp hf).1) (fun pc p e hp hf E L σ v σ' _ he => ?_) (fun pc p d e hp hf => nomatch (at_ hp hf).2) hp
  have h := (at_ hp hf).2
  unfold tellsOnly at h
  split at h
  · next t e => cases e; cases he; exact post t _
  · cases h
  · cases h
  · next _ h₂ _ => exact (h₂ _ rfl).elim

/-- ArraySetLength (§10.4.2.4). Where it may say *true*, nothing was asked for that is not permitted: without a [[Value]] the descriptor is the caller's own; with one that is no less than the old
length it is the copy, which has what the caller's had; and with a smaller one the `length` can be written. -/
theorem arraySetLength_returns (hl : PassesOn P H (specs P) n%"ArraySetLength") : ReturnsWell P H (specs P) n%"ArraySetLength" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, rfl⟩ := two hlen
  have at_ := s.has.fetch (a := n%"ArraySetLength") (by decide)
  have hq := s.has.def? (a := n%"ArraySetLength") (by decide) rfl
  by_cases hv : 64 ≤ M.limits.bigIntBits ∧ ∃ (o d : Ref), v = .obj o ∧ w = .record d ∧ IsObject σ₀ o ∧ IsPlain P σ₀ o ∧ M.field σ₀ o n%"GetOwnProperty" = .absent ∧
      M.field σ₀ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]"
  case neg =>
    refine .anything fun r σ' => s.post (a := n%"ArraySetLength") (by decide) rfl rfl fun _ _ _ bits o d e h₁ h₂ h₃ h₄ => ?_
    exact absurd ⟨bits, o, d, (List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1, h₁, h₂, h₃, h₄⟩ hv
  obtain ⟨bits, o, d, rfl, rfl, ho, hp, hg, harr⟩ := hv
  -- what is returned of a truth value
  have post_ {r : Value M} {σ' : M.Store} (ht : ∃ t, r = .bool t) (h : r = .bool true → permitted P σ₀ o lengthKey d) {w : Value M} {σ : M.Store} (hw : toCompletion (.ok r σ') = .ok w σ) :
      (specs P).post n%"ArraySetLength" (initialLocals [.obj o, .record d] 13) σ₀ w σ := by
    refine s.post (a := n%"ArraySetLength") (by decide) rfl rfl fun x y e _ o' d' e' _ _ _ _ => ?_
    cases e'
    subst e
    obtain ⟨t, rfl⟩ := ht
    cases hw
    exact ⟨⟨t, rfl⟩, h⟩
  have abrupt {u x : Value M} {y : Name} {σ' : M.Store} (ht : y ≠ n%"normal") : (specs P).post n%"ArraySetLength" (initialLocals [.obj o, .record d] 13) σ₀ (.completion y u x) σ' :=
    s.post (a := n%"ArraySetLength") (by decide) rfl rfl fun _ _ e => by injection e with e _ _; exact absurd e ht
  have args {L : Locals M} {σ : M.Store} {x : Nat} {r : Ref} (h0 : local? L 0 = .obj o) (hx : local? L x = .record r) (E : Env M) :
      evalArgs E L [.var 0, .lit (.string u%"length"), .var x] σ = .ok [.obj o, lengthKey.val, .record r] σ := by
    show prependTo (local? L 0) (prependTo (Val.str (M.strLit u%"length")) (prependTo (local? L x) (.ok [] σ))) = _
    rw [h0, hx]; rfl
  refine .ask s.answers (at_ 0) rfl (fun _ _ ht => ?_) fun _ _ ht => ?_
  · -- "If _Desc_ does not have a [[Value]] field"
    refine s.named (at_ 1) (by decide) rfl rfl rfl rfl (args rfl rfl) fun r σ₁ b₁ _ hst h => ?_
    refine .surely s.answers (at_ 2) (v := r) rfl fun c y e => ?_
    subst e
    obtain ⟨hb, h⟩ : defines P [.obj o, lengthKey.val, .record d] σ₀ c σ₁ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl
    refine .ret (at_ 3) fun E w σ₃ _ he _ _ => ?_
    exact post_ hb (fun e => (h o lengthKey d rfl ho hp e).permitted) (σ' := σ₁) (by obtain ⟨t, rfl⟩ := hb; exact he)
  have hval : M.field σ₀ d n%"Value" ≠ .absent := (hasField_ok (x := 1) (d := d) rfl (not_ok ht)).1 rfl
  refine .eval s.answers (at_ 4) fun E r σ₁ _ he => ?_
  obtain ⟨hd, r, rfl, hnew, hr, hk₁, hcopy⟩ := copy_ok (x := 1) rfl he
  have hst₁ : Stays P σ₀ σ₁ := .of_grows (grows_ok (eval_adds s.answers _ _ _ _) he)
  have copied {f : Name} (hf : M.field σ₀ d f ≠ .absent) : M.field σ₁ r f = M.field σ₀ d f := copied_field hcopy hf
  have hval₁ : M.field σ₁ d n%"Value" = M.field σ₀ d n%"Value" := Properties.kept_field hk₁ hd _
  have field {x : Nat} {L : Locals M} {σ : M.Store} {y : Ref} {f : Name} {w : Value M} (hx : local? L x = .record y) (hf : M.field σ y f = w) (hw : w ≠ .absent) (E : Env M) : evalArgs E L [.field (.var x) f] σ = .ok [w] σ := by
    refine Dates.evalArgs_one (v := w) (σ' := σ) ?_ rfl
    show getField E f (readLocal (local? L x) σ) = _
    rw [hx]
    show Prim.fieldOf σ y f = _
    unfold Prim.fieldOf
    rw [hf]
    revert hw
    cases w <;> first | exact fun _ => rfl | exact fun h => absurd rfl h
  have claim {pc : Nat} (hp : 5 ≤ pc) {L : Locals M} (h2 : local? L 2 = .record r) : claimOf n%"ArraySetLength" pc L = some r := by
    have : claimVar n%"ArraySetLength" pc = some 2 := by
      show (if Nat.ble 5 pc then some 2 else none) = _
      exact ite_eq_left (Nat.ble_eq_true_of_le hp)
    unfold claimOf; rw [this]; show recordIn (local? L 2) = _; rw [h2]; rfl
  -- ToUint32 and ToNumber of the value
  refine s.named_alone (at_ 5) (by decide) rfl rfl rfl rfl (vs := [M.field σ₀ d n%"Value"]) (field rfl hval₁ hval) hr (claim (Nat.le_refl _) rfl) fun u σ₂ b₂ hst₂ hr₂ hh₂ h => ?_
  refine .unwrap s.answers (at_ 6) (v := u) rfl (fun len x e => ?_) fun t u' x e ht => by subst e; exact .inr (abrupt ht)
  subst e
  have huint : uint32 P [M.field σ₀ d n%"Value"] σ₁ len σ₂ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h len x rfl
  refine s.named_as (at_ 7) (by decide) rfl rfl rfl rfl (vs := [M.field σ₂ d n%"Value"]) (fun E ws σ' he => ?_) hr₂ (claim (by decide) rfl) fun u₃ σ₃ b₃ hst₃ hr₃ hh₃ h => ?_
  · obtain ⟨v, σ₄, ws, hv, hw, rfl⟩ := evalArgs_cons_ok he
    obtain ⟨rfl, rfl⟩ := evalArgs_nil_ok hw
    rcases hv with ⟨_, e, _⟩ | ⟨_, hv⟩
    · cases e
    · obtain rfl := eval_same (by rfl) hv
      obtain ⟨rfl, _⟩ := field_ok (x := 1) (d := d) rfl hv
      exact ⟨rfl, rfl⟩
  refine .unwrap s.answers (at_ 8) (v := u₃) rfl (fun number x₃ e => ?_) fun t u' x e ht => by subst e; exact .inr (abrupt ht)
  subst e
  have hnum : ∀ x, M.field σ₂ d n%"Value" = .num x → number = .num x := fun x hx =>
    ((show numbers P _ _ _ _ from h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h number x₃ rfl).1 x (by rw [hx])).1
  refine .ask s.answers (at_ 9) rfl (fun _ _ _ => .ret (at_ 10) fun E w σ' _ he _ _ => ?_) fun E _ hsame => ?_
  · obtain ⟨_, _, rfl⟩ := completion_record_ok (by rfl) he; exact abrupt (by decide)
  -- "If SameValueZero(_newLen_, _numberLen_) is *false*, throw": a Number that isn't -0 is the same one
  have hconv : isNumber (M.field σ₀ d n%"Value") = true → Same (M.field σ₀ d n%"Value") len := by
    intro hl
    cases hv : M.field σ₀ d n%"Value" with
    | num x =>
      rw [hv] at huint hl
      have hl : M.numIs x M.numNegZero = false := by simpa [isNumber] using hl
      obtain ⟨⟨u, rfl, hu⟩, hk⟩ := huint.1 x rfl bits
      have hx : M.field σ₂ d n%"Value" = .num x := ((Properties.kept_field hk (fun hn => hd ((hk₁ d hd).symm.trans hn)) _).trans hval₁).trans hv
      obtain rfl := hnum x hx
      obtain ⟨v₁, v₂, h₁, h₂, h₃⟩ := is_ok rfl rfl hsame
      cases h₂
      obtain ⟨v₃, v₄, h₄, h₅, rfl⟩ := same_ok rfl rfl h₁
      obtain ⟨rfl, _⟩ := eval_var_ok h₄
      obtain ⟨rfl, _⟩ := eval_var_ok h₅
      have h₃ : (M.numIs u x || (isZero u && isZero x)) = true := by
        have h₃ : false = isSame (Val.bool (M.numIs u x || (isZero u && isZero x)) : Value M) (.bool false) := h₃
        cases hc : (M.numIs u x || (isZero u && isZero x)) with
        | true => rfl
        | false => rw [hc] at h₃; cases h₃
      rw [Bool.or_eq_true, Bool.and_eq_true] at h₃
      refine h₃.elim (fun h => (Same.symm h : Same (.num x) (.num u))) fun ⟨h₁, h₂⟩ => ?_
      unfold isZero at h₁ h₂
      rw [hu, Bool.or_false] at h₁
      rw [hl, Bool.or_false] at h₂
      exact (M.laws.numIs_iff _ _).2 (((M.laws.numIs_iff _ _).1 h₂).trans ((M.laws.numIs_iff _ _).1 h₁).symm)
    | _ => rw [hv] at hl; cases hl
  -- "Set _newLenDesc_.[[Value]] to _newLen_"
  refine .put s.answers (at_ 11) fun E w x₄ σ' _ he _ => ⟨False.elim, ?_⟩
  obtain ⟨rfl, rfl, hlen, rfl⟩ : x₄ = r ∧ w = len ∧ len ≠ .absent ∧ σ' = σ₃ := by
    rcases he with he | ⟨he, _⟩ <;> obtain ⟨h₁, h₂, h₃, h₄⟩ := vars_ok he
    · cases h₁; cases h₂; exact ⟨rfl, rfl, h₃, h₄⟩
    · cases h₁
  have kind₃ : M.kind σ' x₄ ≠ none := fun hn => hr₃ (M.laws.contents_none σ' x₄ hn)
  have hst₄ : Stays P σ' (M.setField σ' x₄ n%"Value" w) := setField_stays (by rfl)
  have hh₄ := (spares_written.put σ' x₄ n%"Value" w).2 x₄ hr₃
  have hr₄ : There (M.setField σ' x₄ n%"Value" w) x₄ := there_field hr₃
  have hval₄ : M.field (M.setField σ' x₄ n%"Value" w) x₄ n%"Value" = w := by rw [field_set]; exact ite_eq_left ⟨rfl, rfl, kind₃⟩
  generalize M.setField σ' x₄ n%"Value" w = σ₄ at hst₄ hh₄ hr₄ hval₄ ⊢
  -- the property as it is now
  refine s.named_alone (at_ 12) (by decide) rfl rfl rfl rfl (vs := [.obj o, lengthKey.val]) (fun E => rfl) hr₄ (claim (by decide) rfl) fun v₅ σ₅ b₅ hst₅ hr₅ hh₅ h => ?_
  obtain ⟨hk₅, htells, _⟩ : tellsOf M.prop σ₄ o lengthKey v₅ σ₅ := h.elim (fun h => nomatch h.2) fun h => h o lengthKey rfl
  refine .sure s.answers (at_ 13) rfl fun _ _ ht => ?_
  obtain ⟨p, p', c, hprop, hnear, rfl, hdesc⟩ := htells.resolve_left fun h => nomatch (is_undefined_ok (not_ok ht)).2 h.2
  refine s.asks (at_ 14) (by decide) rfl rfl rfl rfl (by decide) (Q := isData) rfl (fun E => rfl) fun t b₆ _ => ?_
  refine .sure s.answers (at_ 15) rfl fun _ _ _ => .sure s.answers (at_ 16) rfl fun _ _ _ => .read s.answers (at_ 17) rfl fun _ old _ _ => ?_
  have hst : Stays P σ₀ σ₄ := ((hst₁.trans hst₂).trans hst₃).trans hst₄
  refine .branch s.answers (at_ 18) (fun E σ₆ _ ht => ?_) fun E σ₆ _ ht => ?_ <;> have hk₆ := (grows_ok (test_adds s.answers _ _ _ _) ht)
  · -- "If _newLen_ ≥ _oldLen_"
    have hst₆ : Stays P σ₀ σ₆ := (hst.trans hst₅).trans (.of_grows hk₆)
    have hh : Holds x₄ σ₁ σ₆ := (((hh₂.trans hh₃).trans hh₄).trans hh₅).trans (.of_keeps hk₆.keeps hr₅)
    have hval₆ : M.field σ₆ x₄ n%"Value" = w := (Properties.kept_field hk₆.keeps hr₅ _).trans ((Properties.kept_field hk₅ hr₄ _).trans hval₄)
    refine s.named (at_ 19) (by decide) rfl rfl rfl rfl (args rfl rfl) fun u₇ σ₇ b₇ _ _ h => ?_
    refine .surely s.answers (at_ 20) (v := u₇) rfl fun c y e => ?_
    subst e
    obtain ⟨hb, h⟩ : defines P [.obj o, lengthKey.val, .record x₄] σ₆ c σ₇ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl
    refine .ret (at_ 21) fun E w' σ₈ _ he _ _ => post_ hb (fun e => ?_) (σ' := σ₇) (by obtain ⟨t, rfl⟩ := hb; exact he)
    obtain ⟨h₁, h₂⟩ := h o lengthKey x₄ rfl (hst₆.object ho) (hst₆.plain ho hp) e
    have hg₆ : M.field σ₆ o n%"GetOwnProperty" = .absent := (hst₆.method o _ ho (by decide) (by decide) (by decide)).trans hg
    rw [own_ordinary hg₆] at h₁ h₂
    refine permitted_before hst₆ ho hp hg h₁ fun q hq hf => (h₂ q hq hf).asked (by rw [hval₆]; exact hlen) (fun f hf hn => ?_) (fun f hf hn => ?_) ?_
    · exact (hh.same f hf (by rw [copied hn]; exact hn)).trans (copied hn)
    · exact hh.there f hf (by rw [copied hn]; exact hn)
    · rw [converts_length harr, hval₆]
      cases hl : isNumber (M.field σ₀ d n%"Value") with
      | false => exact .inl rfl
      | true => exact .inr (hconv hl)
  · refine .ask s.answers (at_ 22) rfl (fun _ _ _ => .gives (at_ 23) rfl fun _ w' _ he _ _ => post_ ⟨false, rfl⟩ nofun (σ' := σ₆) he) fun _ _ hw => ?_
    -- the property can be written, so nothing is fixed of its value, and every attribute is found to be as it was before the end
    have hwr : isWritable p = true := by
      have hc : M.field σ₆ c n%"Writable" = M.field σ₅ c n%"Writable" := Properties.kept_field hk₆.keeps (there_of_kind (by rw [hdesc.kind]; exact nofun)) _
      have hne := (field_is_ok (x := 5) (d := c) rfl hw).2 rfl
      obtain ⟨v', w', h₁, _, _⟩ := is_ok rfl rfl hw
      obtain ⟨rfl, hn⟩ := field_ok (x := 5) (d := c) rfl h₁
      rw [hc] at hne hn
      cases p' with
      | accessor g s e f => exact absurd (hdesc.at n%"Writable") hn
      | data v w e f =>
        have hw : M.field σ₅ c n%"Writable" = .bool w := hdesc.at _
        cases w with
        | false => exact absurd hw hne
        | true => rcases hnear with rfl | ⟨_, _, _, _, rfl, _⟩ <;> rfl
    have may : permitted P σ₀ o lengthKey d := permitted_before hst ho hp hg (fun _ hn => by rw [hn] at hprop; cases hprop) fun q hq _ => by rw [hq] at hprop; cases hprop; exact .inl hwr
    exact .tells hq (first := 24) (last := 55) (by rfl) (fun t σ' => post_ (σ' := σ') (σ := σ') ⟨t, rfl⟩ (fun _ => may) rfl) (by decide)
end

/-! ## The [[DefineOwnProperty]] of an array -/

/-- A key that is an array index is a String, and not `length`. -/
theorem key_length {k : Key M.toSorts} {σ : M.Store} {L : Locals M} {x : Nat} (hx : local? L x = k.val) {r : Bool} (h : test E L (.is (.var x) (.lit (.string u%"length"))) σ = .ok r σ') : r = true ↔ k = lengthKey := by
  obtain ⟨v, w, h₁, h₂, rfl⟩ := is_ok rfl rfl h
  obtain ⟨rfl, _⟩ := eval_var_ok h₁
  cases h₂
  rw [hx]
  cases k with
  | str t =>
    show M.strIs t (M.strLit u%"length") = true ↔ _
    exact ⟨fun h => congrArg Key.str (M.laws.strUnits_inj _ _ ((M.laws.strIs_iff _ _).1 h)), fun h => by cases h; exact (M.laws.strIs_iff _ _).2 rfl⟩
  | sym t => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

section
variable (s : Setting M P H)
include s

/-- The [[DefineOwnProperty]] of an array (§10.4.2.1): `length` is ArraySetLength's, and every other key is defined as in an ordinary object. Before that only the key is read as a Number, which runs
no program. -/
theorem arrayDefineOwnProperty_returns (hl : PassesOn P H (specs P) n%"Array exotic object.[[DefineOwnProperty]]") : ReturnsWell P H (specs P) n%"Array exotic object.[[DefineOwnProperty]]" := by
  refine s.returns (by decide) rfl hl fun ws σ₀ hlen n => ?_
  obtain ⟨v, w, d, rfl⟩ : ∃ v w d, ws = [v, w, d] := by
    rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | cases hlen
  have at_ := s.has.fetch (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide)
  have hq := s.has.def? (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide) rfl
  by_cases hv : ReadsNumbers P ∧ 64 ≤ M.limits.bigIntBits ∧ ∃ (o : Ref) (k : Key M.toSorts) (d' : Ref), v = .obj o ∧ w = k.val ∧ d = .record d' ∧ IsObject σ₀ o ∧ IsPlain P σ₀ o ∧
      M.field σ₀ o n%"GetOwnProperty" = .absent ∧ M.field σ₀ o n%"DefineOwnProperty" = .alg n%"Array exotic object.[[DefineOwnProperty]]"
  case neg =>
    refine .anything fun r σ' => s.post (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide) rfl rfl fun _ _ _ hr bits o k d' e h₁ h₂ h₃ h₄ => ?_
    injection e with e₁ e
    injection e with e₂ e
    injection e with e₃ _
    exact absurd ⟨hr, bits, o, k, d', e₁, e₂, e₃, h₁, h₂, h₃, h₄⟩ hv
  obtain ⟨hr, bits, o, k, d, rfl, rfl, rfl, ho, hp, hg, harr⟩ := hv
  have there := ho.there
  -- what is returned of a truth value
  have post_ {r : Value M} {σ' : M.Store} (ht : ∃ t, r = .bool t) (h : r = .bool true → permitted P σ₀ o k d) {w : Value M} {σ : M.Store} (hw : toCompletion (.ok r σ') = .ok w σ) :
      (specs P).post n%"Array exotic object.[[DefineOwnProperty]]" (initialLocals [.obj o, k.val, .record d] 8) σ₀ w σ := by
    refine s.post (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide) rfl rfl fun x y e _ _ o' k' d' e' _ _ _ _ => ?_
    obtain ⟨rfl, rfl, same⟩ := same_call e'
    injection same with same _
    injection same with same
    subst same
    subst e
    obtain ⟨t, rfl⟩ := ht
    cases hw
    exact ⟨⟨t, rfl⟩, h⟩
  have abrupt {u x : Value M} {y : Name} {σ' : M.Store} (ht : y ≠ n%"normal") : (specs P).post n%"Array exotic object.[[DefineOwnProperty]]" (initialLocals [.obj o, k.val, .record d] 8) σ₀ (.completion y u x) σ' :=
    s.post (a := n%"Array exotic object.[[DefineOwnProperty]]") (by decide) rfl rfl fun _ _ e => by injection e with e _ _; exact absurd e ht
  have h1 (L : Locals M) (hL : L = initialLocals [.obj o, k.val, .record d] 8) : local? L 1 = k.val := by subst hL; cases k <;> rfl
  refine .ask s.answers (at_ 0) rfl (fun _ _ ht => ?_) fun _ _ ht => ?_ <;> have hk := key_length (h1 _ rfl) ht
  · -- `length`
    obtain rfl := hk.1 rfl
    refine s.named (at_ 1) (by decide) rfl rfl rfl rfl (vs := [.obj o, .record d]) (fun E => rfl) fun r σ₁ b₁ _ _ h => ?_
    refine .unwrap s.answers (at_ 2) (v := r) rfl (fun c y e => ?_) fun t u x e ht => by subst e; exact .inr (abrupt ht)
    subst e
    obtain ⟨hb, h⟩ : (∃ t, c = .bool t) ∧ (c = .bool true → permitted P σ₀ o lengthKey d) := h.elim (fun h => absurd rfl (not_limit h.1)) fun h =>
      (show definesLength P _ _ _ _ from h c y rfl) bits o d rfl ho hp hg harr
    exact .ret (at_ 3) fun E w' σ₂ _ he _ _ => post_ hb h (σ' := σ₁) (by obtain ⟨t, rfl⟩ := hb; exact he)
  have hne : k ≠ lengthKey := fun e => nomatch hk.2 e
  -- what OrdinaryDefineOwnProperty says of it in a store that has only grown
  have ordinary {σ σ' : M.Store} {c : Value M} (hk : Keeps σ₀ σ) (hst : Stays P σ₀ σ) (h : defines P [.obj o, k.val, .record d] σ c σ') : (∃ t, c = .bool t) ∧ (c = .bool true → permitted P σ₀ o k d) := by
    refine ⟨h.1, fun e => ?_⟩
    obtain ⟨h₁, h₂⟩ := h.2 o k d rfl (hst.object ho) (hst.plain ho hp) e
    have hsame : own P σ o k = own P σ₀ o k := own_kept hk there k
    exact ⟨fun hc => by rw [← hsame]; exact h₁ ((Properties.kept_field hk there _).trans hc), fun q hq hf => (Obeys.before hk (h₂ q (hsame.trans hq) hf)).permits⟩
  have args {L : Locals M} {σ : M.Store} (h0 : local? L 0 = .obj o) (h1 : local? L 1 = k.val) (h2 : local? L 2 = .record d) (E : Env M) : evalArgs E L [.var 0, .var 1, .var 2] σ = .ok [.obj o, k.val, .record d] σ := by
    show prependTo (local? L 0) (prependTo (local? L 1) (prependTo (local? L 2) (.ok [] σ))) = _
    rw [h0, h1, h2]; rfl
  refine .branch s.answers (at_ 4) (fun E σ₁ _ ht => ?_) fun E σ₁ _ ht => ?_ <;> have hk₁ := (grows_ok (test_adds s.answers _ _ _ _) ht)
  · -- an array index
    obtain ⟨t, rfl⟩ : ∃ t, k = .str t := by
      cases k with
      | str t => exact ⟨t, rfl⟩
      | sym x => cases ht
    have hst₁ : Stays P σ₀ σ₁ := .of_grows hk₁
    refine s.named (at_ 5) (by decide) rfl rfl rfl rfl (vs := [.obj o, lengthKey.val]) (fun E => rfl) fun v₂ σ₂ b₂ _ hst₂ h => ?_
    obtain ⟨hk₂, _, _⟩ : tellsOf M.prop σ₁ o lengthKey v₂ σ₂ := h.elim (fun h => nomatch h.2) fun h => h o lengthKey rfl
    refine .sure s.answers (at_ 6) rfl fun _ _ _ => ?_
    refine s.named (at_ 7) (by decide) rfl rfl rfl rfl (vs := [v₂]) (fun E => rfl) fun r σ₃ b₃ _ hst₃ h => ?_
    obtain rfl : σ₃ = σ₂ := h.elim (fun h => nomatch h.2) fun h => h.1
    refine .sure s.answers (at_ 8) rfl fun _ _ _ => .sure s.answers (at_ 9) rfl fun _ _ _ => .read s.answers (at_ 10) rfl fun _ old _ _ => ?_
    refine .assert s.answers (at_ 11) fun E σ₄ _ ht => ?_
    have hk₄ := grows_ok (test_adds s.answers _ _ _ _) ht
    refine s.named (at_ 12) (by decide) rfl rfl rfl rfl (vs := [.str t]) (fun E => rfl) fun r σ₅ b₅ _ hst₅ h => ?_
    refine .surely s.answers (at_ 13) (v := r) rfl fun index y e => ?_
    subst e
    have hk₅ : Keeps σ₄ σ₅ := h.elim (fun h => absurd rfl (not_limit h.1)) fun h => (show uint32 P _ _ _ _ from h index y rfl).2 hr t rfl
    have hst₅ : Stays P σ₀ σ₅ := (((hst₁.trans hst₂).trans (.of_grows hk₄))).trans hst₅
    have hk : Keeps σ₀ σ₅ := ((hk₁.keeps.trans hk₂).trans hk₄.keeps).trans hk₅
    refine .branch s.answers (at_ 14) (fun E σ₆ _ _ => .gives (at_ 15) rfl fun _ w' _ he _ _ => post_ ⟨false, rfl⟩ nofun (σ' := σ₆) he) fun E σ₆ _ ht => ?_
    have hk₆ := grows_ok (test_adds s.answers _ _ _ _) ht
    refine s.named (at_ 16) (by decide) rfl rfl rfl rfl (args rfl rfl rfl) fun r σ₇ b₇ _ _ h => ?_
    refine .surely s.answers (at_ 17) (v := r) rfl fun c y e => ?_
    subst e
    obtain ⟨hb, h⟩ := ordinary (hk.trans hk₆.keeps) (hst₅.trans (.of_grows hk₆)) (h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl)
    obtain ⟨t', rfl⟩ := hb
    refine .ask s.answers (at_ 18) rfl (fun _ _ _ => .gives (at_ 19) rfl fun _ w' _ he _ _ => post_ ⟨false, rfl⟩ nofun (σ' := σ₇) he) fun _ _ ht => ?_
    have := test_bool_ok (x := 6) rfl ht
    obtain rfl : t' = true := by cases t' <;> first | rfl | cases this
    exact .tells hq (first := 20) (last := 25) (by rfl) (fun t σ' => post_ (σ' := σ') (σ := σ') ⟨t, rfl⟩ (fun _ => h rfl) rfl) (by decide)
  · refine s.named (at_ 26) (by decide) rfl rfl rfl rfl (args rfl (h1 _ rfl) rfl) fun r σ₂ b₂ _ _ h => ?_
    refine .unwrap s.answers (at_ 27) (v := r) rfl (fun c y e => ?_) fun t u x e ht => by subst e; exact .inr (abrupt ht)
    subst e
    obtain ⟨hb, h⟩ := ordinary hk₁.keeps (.of_grows hk₁) (h.elim (fun h => absurd rfl (not_limit h.1)) fun h => h c y rfl)
    exact .ret (at_ 28) fun E w' σ₃ _ he _ _ => post_ hb h (σ' := σ₂) (by obtain ⟨t, rfl⟩ := hb; exact he)
end

end EcmaEngine.Invariants
