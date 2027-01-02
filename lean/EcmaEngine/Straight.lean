import EcmaEngine.Ends

/-!
# Algorithms whose steps are known to the end

`Straight P σ a pc L v σ'` says that the steps of `a`, from the instruction `pc`, the locals `L` and the store `σ` on, return `v` and leave the store `σ'`, wherever the activation is: each of these
steps does one thing only, whatever called the algorithm and whatever the host answers. It is made from what the instructions evaluate to, and says nothing of a run. In a run, that is what such a call
returns, but for an error at a limit (`Swift`). So what was proved of the steps of an algorithm holds of each of its calls.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M} {P : Machine.Program} {a : AlgId} {L : Locals M} {σ σ' : M.Store}

/-- A throw completion for a limit of the implementation: an activation can return it in the place of what it would return. -/
def IsLimit (v : Value M) : Prop := ∃ which e, v = thrownAt which e

/-- Whether an algorithm returns such a completion: those that pass it on never do. -/
def Throws (P : Machine.Program) (a : AlgId) : Prop := ∃ q, P.def? a = some (.proc q) ∧ q.onLimit = .throws

theorem eval_var_ok {E : Env M} {i : Nat} {v : Value M} (h : eval E L (.var i) σ = .ok v σ') : local? L i = v ∧ σ' = σ := by
  have h : readLocal (local? L i) σ = .ok v σ' := h
  unfold readLocal at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-- What an instruction does that stays in its activation, in every environment with this program. -/
def Moves (P : Machine.Program) (i : Instr) (pc : Nat) (L : Locals M) (σ : M.Store) (pc' : Nat) (L' : Locals M) (σ' : M.Store) : Prop :=
  match i with
  | .eval d e => ∃ v, (∀ E : Env M, E.prog = P → eval E L e σ = .ok v σ') ∧ pc' = pc + 1 ∧ L' = setLocal L d v
  | .returnIfAbrupt d e | .mustBeNormal d e => ∃ v w, (∀ E : Env M, E.prog = P → eval E L e σ = .ok (.completion n%"normal" v w) σ') ∧ pc' = pc + 1 ∧ L' = setLocal L d v
  | .act x args => x ≠ .setResumption ∧ ∃ vs σ₁, (∀ E : Env M, E.prog = P → evalArgs E L args σ = .ok vs σ₁) ∧ (∀ (E : Env M) cx, E.prog = P → Act.run x E vs σ₁ cx = .ok σ' cx) ∧ pc' = pc + 1 ∧ L' = L
  | .jump skip => pc' = pc + 1 + skip ∧ L' = L ∧ σ' = σ
  | .loop back => pc' = pc - back ∧ L' = L ∧ σ' = σ
  | .branch t skip => L' = L ∧ ∃ r, (∀ E : Env M, E.prog = P → test E L t σ = .ok r σ') ∧ pc' = bif r then pc + 1 else pc + 1 + skip
  | .assert t => (∀ E : Env M, E.prog = P → test E L t σ = .ok true σ') ∧ pc' = pc + 1 ∧ L' = L
  | .next x r skip => σ' = σ ∧ ((∃ v rest, (local? L r).visit = some (some (v, rest)) ∧ pc' = pc + 1 ∧ L' = setLocal (setLocal L r rest) x v) ∨
      (local? L r).visit = some none ∧ pc' = pc + 1 + skip ∧ L' = L)
  | _ => False

/-- `?` or `!` of the value in a local. -/
def Unwraps (P : Machine.Program) (a : AlgId) (pc d : Nat) : Prop := ∃ p d', Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d' (.var d)⟩ ∨ Machine.fetch P a pc = some ⟨p, .mustBeNormal d' (.var d)⟩

/-- An algorithm with a `?`, which can hand an error on. -/
def HandsOn (P : Machine.Program) (a : AlgId) : Prop := ∃ pc p d e, Machine.fetch P a pc = some ⟨p, .returnIfAbrupt d e⟩

/-- An algorithm that no error at a limit comes out of: it is not one that such an error is thrown at, and it has no `?`. -/
def IsSilent (P : Machine.Program) (q : Proc) : Prop := ¬Throws P q.id ∧ ¬HandsOn P q.id

/-- What the steps from here on return, and the store that they leave. -/
inductive Straight (P : Machine.Program) : M.Store → AlgId → Nat → Locals M → Value M → M.Store → Prop where
  | goes {σ a pc L v τ p i pc' L' σ'} (hf : Machine.fetch P a pc = some ⟨p, i⟩) (h : Moves P i pc L σ pc' L' σ') (next : Straight P σ' a pc' L' v τ) : Straight P σ a pc L v τ
  | ret {σ a pc L v τ p e} (hf : Machine.fetch P a pc = some ⟨p, .ret e⟩) (h : ∀ E : Env M, E.prog = P → eval E L e σ = .ok v τ) : Straight P σ a pc L v τ
  | call {σ a pc L v τ p d f args vs σ₁ g ws q us σ₂ w σ₃} (hf : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (he : ∀ E : Env M, E.prog = P → evalArgs E L args σ = .ok vs σ₁)
      (hm : ∀ cx, tooMuch σ₁ cx f vs = none) (hr : ∀ E : Env M, E.prog = P → resolve E σ₁ f vs = .ok ⟨g, ws, false⟩) (hd : P.def? g = some (.proc q)) (hs : q.shortcut = none)
      (hb : bindArgs false q.params ws σ₁ = .ok us σ₂) (inner : Straight P σ₂ q.id 0 (initialLocals us q.size) w σ₃) (quiet : IsSilent P q ∨ Unwraps P a (pc + 1) d ∧ d < L.size)
      (next : Straight P σ₃ a (pc + 1) (setLocal L d w) v τ) : Straight P σ a pc L v τ

/-- What is known of every algorithm: where its steps lead to an end, that is what it returns, but for an error at a limit. -/
def Swift (P : Machine.Program) (a : AlgId) (L₀ : Locals M) (σ₀ : M.Store) (v : Value M) (σ : M.Store) : Prop := ∀ w τ, Straight P σ₀ a 0 L₀ w τ → v = w ∧ σ = τ ∨ IsLimit v ∧ HandsOn P a

/-! ## The same of every run that begins with the call -/

/-- From there every run comes to the caller, with that value and that store. -/
theorem Straight.goesTo {v : Value M} {τ : M.Store} {pc : Nat} (h : Straight P σ a pc L v τ) : ∀ cx ag dst a' pc' L' dst' below, ∃ k,
    GoesTo P H cx ag k (.alg a pc L dst :: .alg a' pc' L' dst' :: below) σ (.alg a' pc' (setLocal L' dst v) dst' :: below) τ := by
  induction h with
  | @goes σ a pc L v τ p i pc₁ L₁ σ₁ hf h _ ih =>
    intro cx ag dst a' pc' L' dst' below
    obtain ⟨k, hk⟩ := ih cx ag dst a' pc' L' dst' below
    refine ⟨1 + k, GoesTo.trans ?_ hk⟩
    cases i with
    | eval d e => obtain ⟨w, he, rfl, rfl⟩ := h; exact goes_eval hf (he _ rfl)
    | returnIfAbrupt d e => obtain ⟨w, u, he, rfl, rfl⟩ := h; exact goes_unwrap hf (he _ rfl)
    | mustBeNormal d e => obtain ⟨w, u, he, rfl, rfl⟩ := h; exact goes_must hf (he _ rfl)
    | act x args => obtain ⟨_, vs, σ₂, he, hx, rfl, rfl⟩ := h; exact goes_act hf (he _ rfl) (hx _ _ rfl)
    | jump skip => obtain ⟨rfl, rfl, rfl⟩ := h; exact goes_jump hf
    | loop back => obtain ⟨rfl, rfl, rfl⟩ := h; exact goes_loop hf
    | branch t skip =>
      obtain ⟨rfl, r, ht, rfl⟩ := h
      cases r with
      | true => exact goes_yes hf (ht _ rfl)
      | false => exact goes_no hf (ht _ rfl)
    | assert t => obtain ⟨ht, rfl, rfl⟩ := h; exact goes_assert hf (ht _ rfl)
    | next x r skip =>
      obtain ⟨rfl, ⟨w, t, hv, rfl, rfl⟩ | ⟨hv, rfl, rfl⟩⟩ := h
      · exact goes_next hf hv
      · exact goes_past hf hv
    | _ => exact h.elim
  | ret hf h => intro cx ag dst a' pc' L' dst' below; exact ⟨1, goes_ret hf (h _ rfl)⟩
  | @call σ a pc L v τ p d f args vs σ₁ g ws q us σ₂ w σ₃ hf he hm hr hd hs hb _ _ _ ih₁ ih₂ =>
    intro cx ag dst a' pc' L' dst' below
    obtain ⟨j, hj⟩ := ih₁ cx ag d a (pc + 1) L dst (.alg a' pc' L' dst' :: below)
    obtain ⟨k, hk⟩ := ih₂ cx ag dst a' pc' L' dst' below
    exact ⟨1 + j + k, ((goes_to hf (he _ rfl) (hm cx) (hr _ rfl) hd hb (known_plain hs ..)).trans hj).trans hk⟩

/-! ## The rules, in the form of those for `Ends` -/

/-- The steps from here on return something that `Q` is so of. -/
def Yields (P : Machine.Program) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) (Q : Value M → M.Store → Prop) : Prop := ∃ v τ, Straight P σ a pc L v τ ∧ Q v τ

/-- What a call of the algorithm `a` with these values of its parameters returns: it has steps, and takes the arguments as they are. -/
def YieldsIn (P : Machine.Program) (σ : M.Store) (a : AlgId) (vs : List (Value M)) (Q : Value M → M.Store → Prop) : Prop :=
  ∃ q, P.def? a = some (.proc q) ∧ q.shortcut = none ∧ bindArgs false q.params vs σ = .ok vs σ ∧ Yields P σ q.id 0 (initialLocals vs q.size) Q

/-- What a syntax-directed operation returns for a node. Its rule hands no error on. -/
def YieldsFor (P : Machine.Program) (σ : M.Store) (op : Name) (t : Ref) (n : ParseNode) (Q : Value M → M.Store → Prop) : Prop :=
  Nat.beq op n%"Evaluation" = false ∧ ∃ table r n' q vs, P.sdos.find? op = some table ∧ findRule table n = some (r, n') ∧ P.def? r.proc = some (.proc q) ∧ q.shortcut = none ∧ IsSilent P q ∧
    bindArgs false q.params (.node t n' :: kidArgs t n'.kids r.kids ++ []) σ = .ok vs σ ∧ Yields P σ q.id 0 (initialLocals vs q.size) Q

/-- No error at a limit comes out of this algorithm. -/
def Silent (P : Machine.Program) (f : AlgId) : Prop := ∀ q, P.def? f = some (.proc q) → IsSilent P q

variable {σ₁ : M.Store} {pc : Nat} {p : Notation.StepPath} {Q Q₁ : Value M → M.Store → Prop}

theorem Yields.ends (h : Yields P σ a pc L Q) {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop} : Ends P H cx ag K σ a pc L Q := fun dst a' pc' L' dst' below _ => by
  obtain ⟨v, τ, h, hq⟩ := h
  obtain ⟨k, hk⟩ := h.goesTo (H := H) cx ag dst a' pc' L' dst' below
  exact ⟨k, v, τ, hk, hq⟩

theorem YieldsIn.endsIn {vs : List (Value M)} (h : YieldsIn P σ a vs Q) {cx : List Ref} {ag : Ref} : EndsIn P H cx ag σ a vs Q := by
  obtain ⟨q, hd, hs, hb, h⟩ := h
  exact ⟨q, hd, hs, hb, h.ends⟩

theorem Yields.imp (h : Yields P σ a pc L Q₁) (hq : ∀ v τ, Q₁ v τ → Q v τ) : Yields P σ a pc L Q := by
  obtain ⟨v, τ, h, h₁⟩ := h; exact ⟨v, τ, h, hq _ _ h₁⟩

theorem YieldsIn.imp {vs : List (Value M)} (h : YieldsIn P σ a vs Q₁) (hq : ∀ v τ, Q₁ v τ → Q v τ) : YieldsIn P σ a vs Q := by
  obtain ⟨q, hd, hs, hb, h⟩ := h; exact ⟨q, hd, hs, hb, h.imp hq⟩

theorem Yields.goes {i : Instr} {pc' : Nat} {L' : Locals M} (hf : fetch P a pc = some ⟨p, i⟩) (h : Moves P i pc L σ pc' L' σ₁) (next : Yields P σ₁ a pc' L' Q) : Yields P σ a pc L Q := by
  obtain ⟨v, τ, hs, hq⟩ := next; exact ⟨v, τ, .goes hf h hs, hq⟩

theorem Yields.ret {e : Exp} {v : Value M} (hf : fetch P a pc = some ⟨p, .ret e⟩) (he : ∀ E : Env M, E.prog = P → Machine.eval E L e σ = .ok v σ') (hq : Q v σ') : Yields P σ a pc L Q := ⟨v, σ', .ret hf he, hq⟩

theorem Yields.eval {d : Nat} {e : Exp} {v : Value M} (hf : fetch P a pc = some ⟨p, .eval d e⟩) (he : ∀ E : Env M, E.prog = P → Machine.eval E L e σ = .ok v σ')
    (next : Yields P σ' a (pc + 1) (setLocal L d v) Q) : Yields P σ a pc L Q := .goes hf ⟨v, he, rfl, rfl⟩ next

theorem Yields.yes {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, E.prog = P → test E L t σ = .ok true σ) (next : Yields P σ a (pc + 1) L Q) :
    Yields P σ a pc L Q := .goes hf ⟨rfl, true, ht, rfl⟩ next

theorem Yields.no {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, E.prog = P → test E L t σ = .ok false σ) (next : Yields P σ a (pc + 1 + skip) L Q) :
    Yields P σ a pc L Q := .goes hf ⟨rfl, false, ht, rfl⟩ next

/-- A condition, with what it is. -/
theorem Yields.branch {t : Test} {skip : Nat} {b : Bool} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E : Env M, E.prog = P → test E L t σ = .ok b σ)
    (yes : b = true → Yields P σ a (pc + 1) L Q) (no : b = false → Yields P σ a (pc + 1 + skip) L Q) : Yields P σ a pc L Q := by
  cases b with
  | true => exact .yes hf ht (yes rfl)
  | false => exact .no hf ht (no rfl)

theorem Yields.assert {t : Test} (hf : fetch P a pc = some ⟨p, .assert t⟩) (ht : ∀ E : Env M, E.prog = P → test E L t σ = .ok true σ) (next : Yields P σ a (pc + 1) L Q) : Yields P σ a pc L Q :=
  .goes hf ⟨ht, rfl, rfl⟩ next

theorem Yields.jump {skip : Nat} (hf : fetch P a pc = some ⟨p, .jump skip⟩) (next : Yields P σ a (pc + 1 + skip) L Q) : Yields P σ a pc L Q := .goes hf ⟨rfl, rfl, rfl⟩ next

theorem Yields.loop {back : Nat} (hf : fetch P a pc = some ⟨p, .loop back⟩) (next : Yields P σ a (pc - back) L Q) : Yields P σ a pc L Q := .goes hf ⟨rfl, rfl, rfl⟩ next

theorem Yields.past {x r skip : Nat} (hf : fetch P a pc = some ⟨p, .next x r skip⟩) (hr : (local? L r).visit = some none) (next : Yields P σ a (pc + 1 + skip) L Q) : Yields P σ a pc L Q :=
  .goes hf ⟨rfl, .inr ⟨hr, rfl, rfl⟩⟩ next

/-- `?` and `!` of a normal completion in a local -/
theorem Yields.unwrap {d x : Nat} {v : Value M} (hf : fetch P a pc = some ⟨p, .returnIfAbrupt d (.var x)⟩) (hx : local? L x = .normal v) (next : Yields P σ a (pc + 1) (setLocal L d v) Q) :
    Yields P σ a pc L Q := .goes hf ⟨v, _, fun _ _ => by show readLocal (local? L x) σ = _; rw [hx]; rfl, rfl, rfl⟩ next

theorem Yields.must {d x : Nat} {v : Value M} (hf : fetch P a pc = some ⟨p, .mustBeNormal d (.var x)⟩) (hx : local? L x = .normal v) (next : Yields P σ a (pc + 1) (setLocal L d v) Q) :
    Yields P σ a pc L Q := .goes hf ⟨v, _, fun _ _ => by show readLocal (local? L x) σ = _; rw [hx]; rfl, rfl, rfl⟩ next

/-- A step that changes the store, and not the execution context stack. -/
theorem Yields.act {act : Notation.Action} {args : List Exp} {vs : List (Value M)} (hf : fetch P a pc = some ⟨p, .act act args⟩) (hx : act ≠ .setResumption)
    (he : ∀ E : Env M, E.prog = P → evalArgs E L args σ = .ok vs σ) (ha : ∀ (E : Env M) cx, E.prog = P → Act.run act E vs σ cx = .ok σ' cx) (next : Yields P σ' a (pc + 1) L Q) : Yields P σ a pc L Q :=
  .goes hf ⟨hx, vs, σ, he, ha, rfl, rfl⟩ next

/-- A call of an algorithm by its name. Errors at a limit don't come out of it, or the next step takes them for what they are. -/
theorem Yields.gives {d : Nat} {f : AlgId} {args : List Exp} {vs : List (Value M)} (hf : fetch P a pc = some ⟨p, .call d (.alg f) args⟩) (quiet : Silent P f ∨ Unwraps P a (pc + 1) d ∧ d < L.size)
    (he : ∀ E : Env M, E.prog = P → evalArgs E L args σ = .ok vs σ) (inner : YieldsIn P σ f vs Q₁) (next : ∀ v σ', Q₁ v σ' → Yields P σ' a (pc + 1) (setLocal L d v) Q) : Yields P σ a pc L Q := by
  obtain ⟨q, hd, hs, hb, w, σ₃, hi, hw⟩ := inner
  obtain ⟨v, τ, hn, hq⟩ := next w σ₃ hw
  exact ⟨v, τ, .call hf he (fun _ => rfl) (fun _ _ => rfl) hd hs hb hi (quiet.imp (fun h => h q hd) id) hn, hq⟩

/-- A call of a syntax-directed operation for a node in a local. -/
theorem Yields.sdo {d x : Nat} {op : Name} {t : Ref} {n : ParseNode} (hf : fetch P a pc = some ⟨p, .call d (.sdo op) [.var x]⟩) (hn : local? L x = .node t n) (inner : YieldsFor P σ op t n Q₁)
    (next : ∀ v σ', Q₁ v σ' → Yields P σ' a (pc + 1) (setLocal L d v) Q) : Yields P σ a pc L Q := by
  obtain ⟨he, table, r, n', q, vs, ht, hr, hd, hs, hq, hb, w, σ₃, hi, hw⟩ := inner
  obtain ⟨v, τ, hn', hQ⟩ := next w σ₃ hw
  refine ⟨v, τ, .call (vs := [.node t n]) (g := r.proc) (ws := .node t n' :: kidArgs t n'.kids r.kids ++ []) hf (fun E _ => ?_) (fun _ => rfl) (fun E hE => ?_) hd hs hb hi (.inl hq) hn', hQ⟩
  · show prependTo (local? L x) (.ok [] σ) = _
    rw [hn]; rfl
  · show (match E.prog.sdos.find? op with
      | some table => match findRule table n with
        | some (r, n) => Except.ok (ruleTarget σ op t [] r n)
        | none => _
      | none => _) = _
    rw [hE, ht]
    simp only [hr]
    unfold ruleTarget
    rw [he]

/-- What a syntax-directed operation does in every run is what its steps lead to, when they are known to the end. -/
theorem YieldsFor.imp {op : Name} {t : Ref} {n : ParseNode} (h : YieldsFor P σ op t n Q₁) (hq : ∀ v τ, Q₁ v τ → Q v τ) : YieldsFor P σ op t n Q := by
  obtain ⟨he, table, r, n', q, vs, ht, hr, hd, hs, hk, hb, h⟩ := h
  exact ⟨he, table, r, n', q, vs, ht, hr, hd, hs, hk, hb, h.imp hq⟩

/-! ## Which algorithms hand no error on -/

/-- Whether an algorithm is one that no error at a limit comes out of. -/
def isSilentIn (f : AlgId) : Option Def → Bool
  | some (.proc q) => Nat.beq q.id f && (match q.onLimit with | .passes => true | _ => false) && q.code.toList.all fun l => match l.instr with | .returnIfAbrupt _ _ => false | _ => true
  | _ => false

theorem nth?_mem {α : Type} {x : α} : ∀ {xs : List α} {n : Nat}, nth? xs n = some x → x ∈ xs
  | [], n, h => by cases n <;> cases h
  | y :: xs, 0, h => by cases h; exact List.mem_cons_self
  | y :: xs, n + 1, h => List.mem_cons_of_mem _ (nth?_mem (xs := xs) (n := n) h)

theorem silent_of {f : AlgId} {d : Option Def} (h : P.def? f = d.map Def.plain) (hs : isSilentIn f d = true) : Silent P f := by
  intro q hq
  rw [h] at hq
  cases d with
  | none => cases hq
  | some d =>
    cases d with
    | host => cases hq
    | proc q₀ =>
      cases hq
      unfold isSilentIn at hs
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs
      obtain ⟨⟨hid, hp⟩, hc⟩ := hs
      obtain rfl := Nat.eq_of_beq_eq_true hid
      have hd : P.def? q₀.id = some (.proc { q₀ with shortcut := none }) := h
      refine ⟨fun ⟨q', hq', ht⟩ => ?_, fun ⟨pc, p, d, e, hf⟩ => ?_⟩
      · have hq' : P.def? q₀.id = some (.proc q') := hq'
        rw [hd] at hq'; cases hq'
        have ht : q₀.onLimit = .throws := ht
        rw [ht] at hp; cases hp
      · have hf : Machine.fetch P q₀.id pc = some ⟨p, .returnIfAbrupt d e⟩ := hf
        unfold Machine.fetch at hf
        rw [hd] at hf
        have := List.all_eq_true.1 hc _ (nth?_mem (show nth? q₀.code.toList pc = _ from hf))
        cases this

end EcmaEngine.ShortcutCorrect
