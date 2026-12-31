import EcmaEngine.KernelProgram
import EcmaEngine.ListCorrect
import EcmaEngine.SaySame

/-!
# What an activation returns

For proofs that go through the steps of an algorithm: `Returns` says what an activation returns to whatever called it, in every model, with every host and store, and
that everything that was in the store is there unchanged. What the steps make on the way is in the store afterwards, and nothing that was there leads to it (`SaySame.nobody`).
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine KernelTest
open EcmaEngine.ListCorrect (MakesList makesList_of concatenates)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store}

/-! ## What stays in the store -/

theorem Keeps.list {r : Ref} {vs : List (Value M)} (h : MakesList σ σ' r vs) : Keeps σ σ' := fun r' hr' => by
  have ne : r' ≠ r := by rintro rfl; exact hr' h.1
  rw [h.2 r', ite_eq_right ne]

theorem there_of_field {r : Ref} {f : Name} (h : M.field σ r f ≠ .absent) : M.contents σ r ≠ .none M.toSorts := fun e => by
  apply h
  rw [M.laws.fields_eq, show M.fields σ r = [] from congrArg Contents.fields e]
  rfl

theorem Keeps.field (h : Keeps σ σ') {r : Ref} {f : Name} {v : Value M} (hv : M.field σ r f = v) (ha : v ≠ .absent) : M.field σ' r f = v := by
  have there := there_of_field (σ := σ) (r := r) (f := f) (by rw [hv]; exact ha)
  rw [M.laws.fields_eq, show M.fields σ' r = M.fields σ r from congrArg Contents.fields (h r there), ← M.laws.fields_eq]
  exact hv

/-- A List that is in the store, with its elements. -/
def IsList (σ : M.Store) (r : Ref) (vs : List (Value M)) : Prop := M.contents σ r ≠ .none M.toSorts ∧ M.elems σ r = vs

theorem IsList.of {r : Ref} {vs : List (Value M)} (h : MakesList σ σ' r vs) : IsList σ' r vs := by
  have he := h.2 r
  rw [ite_eq_left rfl] at he
  exact ⟨fun e => by rw [e] at he; exact absurd (congrArg Contents.kind he) nofun, congrArg Contents.elems he⟩

theorem IsList.keeps {r : Ref} {vs : List (Value M)} (h : IsList σ r vs) (hk : Keeps σ σ') : IsList σ' r vs :=
  ⟨by rw [hk r h.1]; exact h.1, (congrArg Contents.elems (hk r h.1)).trans h.2⟩

theorem newList_makes (σ : M.Store) (vs : List (Value M)) : ∃ r σ', Prim.newList vs σ = .ok (.list r) σ' ∧ MakesList σ σ' r vs :=
  ⟨_, _, rfl, makesList_of (M.laws.setElems_eq _ _ vs)⟩

/-! ## What an activation returns -/

/-- The activation of `a` at the instruction `pc`, with the locals `L`, returns a value to whatever called it. Everything that was in the store is there,
and `Q` says of the value and the store what else is known. -/
def Returns (P : Machine.Program) (H : HostOps M) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) (Q : Value M → M.Store → Prop) : Prop :=
  ∀ cx ag dst a' pc' L' dst' below, ∃ k v σ',
    GoesTo P H cx ag k (.alg a pc L dst :: .alg a' pc' L' dst' :: below) σ (.alg a' pc' (setLocal L' dst v) dst' :: below) σ' ∧ Keeps σ σ' ∧ Q v σ'

section
variable {a : AlgId} {pc : Nat} {p : Notation.StepPath} {L : Locals M} {Q Q₁ : Value M → M.Store → Prop}

theorem Returns.imp (h : Returns P H σ a pc L Q₁) (hq : ∀ v σ', Q₁ v σ' → Q v σ') : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨k, v, σ', hg, hk, h⟩ := h cx ag dst a' pc' L' dst' below
    exact ⟨k, v, σ', hg, hk, hq v σ' h⟩

theorem Returns.ret {e : Exp} {v : Value M} (hf : fetch P a pc = some ⟨p, .ret e⟩) (he : ∀ E, Machine.eval E L e σ = .ok v σ') (hk : Keeps σ σ')
    (hq : Q v σ') : Returns P H σ a pc L Q :=
  fun _ _ _ _ _ _ _ _ => ⟨1, v, σ', goes_ret hf (he _), hk, hq⟩

/-- The same, where what is evaluated can depend on what called this. -/
theorem Returns.ret' {e : Exp} (hf : fetch P a pc = some ⟨p, .ret e⟩)
    (he : ∀ E, ∃ v σ', Machine.eval E L e σ = .ok v σ' ∧ Keeps σ σ' ∧ Q v σ') : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨v, σ', h, hq⟩ := he ⟨P, .alg a' pc' L' dst' :: below, cx, ag⟩
    exact ⟨1, v, σ', goes_ret hf h, hq⟩

theorem Returns.eval {d : Nat} {e : Exp} {v : Value M} (hf : fetch P a pc = some ⟨p, .eval d e⟩) (he : ∀ E, Machine.eval E L e σ = .ok v σ')
    (hk : Keeps σ σ') (next : Returns P H σ' a (pc + 1) (setLocal L d v) Q) : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨k, w, σ'', hg, hk', hq⟩ := next cx ag dst a' pc' L' dst' below
    exact ⟨1 + k, w, σ'', (goes_eval hf (he _)).trans hg, hk.trans hk', hq⟩

theorem Returns.yes {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, test E L t σ = .ok true σ)
    (next : Returns P H σ a (pc + 1) L Q) : Returns P H σ a pc L Q := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, w, σ'', (goes_yes hf (ht _)).trans hg, hq⟩

theorem Returns.no {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, test E L t σ = .ok false σ)
    (next : Returns P H σ a (pc + 1 + skip) L Q) : Returns P H σ a pc L Q := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, w, σ'', (goes_no hf (ht _)).trans hg, hq⟩

/-- The same, where the condition makes something: « … » is a List. -/
theorem Returns.yes' {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, test E L t σ = .ok true σ') (hk : Keeps σ σ')
    (next : Returns P H σ' a (pc + 1) L Q) : Returns P H σ a pc L Q := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, w, σ'', hg, hk', hq⟩ := next cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, w, σ'', (goes_yes hf (ht _)).trans hg, hk.trans hk', hq⟩

theorem Returns.no' {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, test E L t σ = .ok false σ') (hk : Keeps σ σ')
    (next : Returns P H σ' a (pc + 1 + skip) L Q) : Returns P H σ a pc L Q := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, w, σ'', hg, hk', hq⟩ := next cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, w, σ'', (goes_no hf (ht _)).trans hg, hk.trans hk', hq⟩

theorem Returns.assert {t : Test} (hf : fetch P a pc = some ⟨p, .assert t⟩) (ht : ∀ E, test E L t σ = .ok true σ)
    (next : Returns P H σ a (pc + 1) L Q) : Returns P H σ a pc L Q := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, w, σ'', (goes_assert hf (ht _)).trans hg, hq⟩

theorem Returns.next {x r skip : Nat} {v w : Value M} (hf : fetch P a pc = some ⟨p, .next x r skip⟩) (hr : (local? L r).visit = some (some (v, w)))
    (next : Returns P H σ a (pc + 1) (setLocal (setLocal L r w) x v) Q) : Returns P H σ a pc L Q := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, w, σ'', (goes_next hf hr).trans hg, hq⟩

theorem Returns.past {x r skip : Nat} (hf : fetch P a pc = some ⟨p, .next x r skip⟩) (hr : (local? L r).visit = some none)
    (next : Returns P H σ a (pc + 1 + skip) L Q) : Returns P H σ a pc L Q := fun cx ag dst a' pc' L' dst' below => by
  obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
  exact ⟨1 + k, w, σ'', (goes_past hf hr).trans hg, hq⟩

theorem Returns.loop {back : Nat} (hf : fetch P a pc = some ⟨p, .loop back⟩) (next : Returns P H σ a (pc - back) L Q) : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨k, w, σ'', hg, hq⟩ := next cx ag dst a' pc' L' dst' below
    exact ⟨1 + k, w, σ'', (goes_loop hf).trans hg, hq⟩

/-- What a call of `q` with these values of its parameters returns. -/
def Calls (P : Machine.Program) (H : HostOps M) (σ : M.Store) (q : Proc) (vs : List (Value M)) (Q : Value M → M.Store → Prop) : Prop :=
  q.shortcut = none ∧ Returns P H σ q.id 0 (initialLocals vs q.size) Q

theorem Returns.call {d : Nat} {f : AlgId} {args : List Exp} {vs vs' : List (Value M)} {q : Proc} (hf : fetch P a pc = some ⟨p, .call d (.alg f) args⟩)
    (ha : ∀ E, evalArgs E L args σ = .ok vs σ) (hd : P.def? f = some (.proc q)) (hb : bindArgs false q.params vs σ = .ok vs' σ)
    (inner : Calls P H σ q vs' Q₁) (next : ∀ v σ', Keeps σ σ' → Q₁ v σ' → Returns P H σ' a (pc + 1) (setLocal L d v) Q) : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨j, v, σ₁, hj, hk₁, hq₁⟩ := inner.2 cx ag d a (pc + 1) L dst (.alg a' pc' L' dst' :: below)
    obtain ⟨k, w, σ₂, hk, hk₂, hq⟩ := next v σ₁ hk₁ hq₁ cx ag dst a' pc' L' dst' below
    exact ⟨1 + j + k, w, σ₂, ((goes_call hf (ha _) hd hb (known_plain inner.1 ..)).trans hj).trans hk, hk₁.trans hk₂, hq⟩

/-- What a syntax-directed operation returns for a node, when it is called with these arguments. -/
def DoesWith (P : Machine.Program) (H : HostOps M) (σ : M.Store) (op : Name) (t : Ref) (n : ParseNode) (args : List (Value M)) (Q : Value M → M.Store → Prop) : Prop :=
  Nat.beq op n%"Evaluation" = false ∧ ∃ table r n' q vs, P.sdos.find? op = some table ∧ findRule table n = some (r, n') ∧ P.def? r.proc = some (.proc q) ∧
    bindArgs false q.params (.node t n' :: kidArgs t n'.kids r.kids ++ args) σ = .ok vs σ ∧ Calls P H σ q vs Q

/-- The same without arguments. -/
abbrev Does (P : Machine.Program) (H : HostOps M) (σ : M.Store) (op : Name) (t : Ref) (n : ParseNode) (Q : Value M → M.Store → Prop) : Prop :=
  DoesWith P H σ op t n [] Q

theorem Returns.ask {d : Nat} {op : Name} {args : List Exp} {t : Ref} {n : ParseNode} {more : List (Value M)} (hf : fetch P a pc = some ⟨p, .call d (.sdo op) args⟩)
    (ha : ∀ E, evalArgs E L args σ = .ok (.node t n :: more) σ) (inner : DoesWith P H σ op t n more Q₁)
    (next : ∀ v σ', Keeps σ σ' → Q₁ v σ' → Returns P H σ' a (pc + 1) (setLocal L d v) Q) : Returns P H σ a pc L Q :=
  fun cx ag dst a' pc' L' dst' below => by
    obtain ⟨he, table, r, n', q, vs, ht, hr, hd, hb, hs, inner⟩ := inner
    obtain ⟨j, v, σ₁, hj, hk₁, hq₁⟩ := inner cx ag d a (pc + 1) L dst (.alg a' pc' L' dst' :: below)
    obtain ⟨k, w, σ₂, hk, hk₂, hq⟩ := next v σ₁ hk₁ hq₁ cx ag dst a' pc' L' dst' below
    exact ⟨1 + j + k, w, σ₂, ((goes_sdo hf (ha _) ht hr he hd hb (known_plain hs ..)).trans hj).trans hk, hk₁.trans hk₂, hq⟩

theorem Returns.sdo {d x : Nat} {op : Name} {t : Ref} {n : ParseNode} (hf : fetch P a pc = some ⟨p, .call d (.sdo op) [.var x]⟩)
    (hn : local? L x = .node t n) (inner : Does P H σ op t n Q₁)
    (next : ∀ v σ', Keeps σ σ' → Q₁ v σ' → Returns P H σ' a (pc + 1) (setLocal L d v) Q) : Returns P H σ a pc L Q :=
  .ask hf (fun E => by show prependTo (local? L x) (.ok [] σ) = _; rw [hn]; rfl) inner next

end

/-! ## The rule for a node -/

/-- The rule for a node, when its alternative has one for all optional symbols. -/
theorem findRule_own {table : SdoTable} {r : Rule} {i a p x y : Nat} {s : Bool} {ks cs : List ParseNode} (h : table.rules.find? a = some [r])
    (ho : r.optionals = []) : findRule table (.node i a p s x y ks cs) = some (r, .node i a p s x y ks cs) := by
  have : ruleOf table a ks = some r := by
    unfold ruleOf; rw [h]; simp only [ruleFor, ho, presentAs]
  unfold findRule; rw [this]

/-- The rule for a node whose alternative has none, and which has one child that is an instance of a nonterminal: that of the child (§5.2.3). -/
theorem findRule_only {table : SdoTable} {i a p x y : Nat} {s : Bool} {ks cs : List ParseNode} (h : table.rules.find? a = none)
    (ho : table.otherwise = none) (hc : countNodes ks = 1) : findRule table (.node i a p s x y ks cs) = findOnly table ks := by
  have : ruleOf table a ks = none := by unfold ruleOf; rw [h]
  unfold findRule; rw [this, ho, hc]

theorem findOnly_first {table : SdoTable} {k : ParseNode} {ks : List ParseNode} {r : Rule × ParseNode} (h : findRule table k = some r) :
    findOnly table (k :: ks) = some r := by unfold findOnly; rw [h]

theorem findOnly_term {table : SdoTable} {u v : Nat} {ks : List ParseNode} : findOnly table (.term u v :: ks) = findOnly table ks := by
  conv => lhs; unfold findOnly
  have : findRule table (.term u v) = none := by unfold findRule; rfl
  rw [this]

/-! ## What lowering puts in place of the steps -/

/-- What is around an activation in the execution context stack `cx`, for the agent `ag`: `K` is so of the activations that called it. An expression there can read them (`Env`). -/
structure In (P : Machine.Program) (cx : List Ref) (ag : Ref) (K : List (Frame M.toSorts) → Prop) (E : Env M) : Prop where
  prog : E.prog = P
  context : E.context = cx
  agent : E.agent = ag
  callers : K E.callers

/-- The activation of `a` at the instruction `pc`, with the locals `L`, in the execution context stack `cx` and for the agent `ag`, returns a value to whatever called it, if `K` is so of
the activations below it. `Q` says of the value and the store what is known. -/
def Ends (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (K : List (Frame M.toSorts) → Prop) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M)
    (Q : Value M → M.Store → Prop) : Prop :=
  ∀ dst a' pc' L' dst' below, K (.alg a' pc' L' dst' :: below) → ∃ k v σ',
    GoesTo P H cx ag k (.alg a pc L dst :: .alg a' pc' L' dst' :: below) σ (.alg a' pc' (setLocal L' dst v) dst' :: below) σ' ∧ Q v σ'

theorem Ends.imp {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop} {a : AlgId} {pc : Nat} {L : Locals M} {Q Q₁ : Value M → M.Store → Prop} (h : Ends P H cx ag K σ a pc L Q₁)
    (hq : ∀ v σ', Q₁ v σ' → Q v σ') : Ends P H cx ag K σ a pc L Q := fun dst a' pc' L' dst' below hK => by
  obtain ⟨k, v, σ', hg, h⟩ := h dst a' pc' L' dst' below hK
  exact ⟨k, v, σ', hg, hq v σ' h⟩

/-- Wherever the call comes from. -/
abbrev anywhere : List (Frame M.toSorts) → Prop := fun _ => True

theorem Returns.ends {a : AlgId} {pc : Nat} {L : Locals M} {Q : Value M → M.Store → Prop} (h : Returns P H σ a pc L Q) (cx : List Ref) (ag : Ref) (K : List (Frame M.toSorts) → Prop) :
    Ends P H cx ag K σ a pc L fun v σ' => Keeps σ σ' ∧ Q v σ' := fun dst a' pc' L' dst' below _ => h cx ag dst a' pc' L' dst' below

/-- The steps of `P` for the algorithm `a` return what `v` in the store `σ'` says, for these values of its parameters and wherever the call comes from. `cx` is the execution
context stack, and `ag` the Agent Record. They are the steps alone: none of them has an answer in their place. -/
def StepsGive (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store) (a : AlgId) (vs : List (Value M)) (v : Value M) (σ' : M.Store) : Prop :=
  ∃ q, P.def? a = some (.proc q) ∧ q.shortcut = none ∧ Ends P H cx ag anywhere σ q.id 0 (initialLocals vs q.size) (SaySame σ vs v σ')

/-! ## A program without shortcuts -/

theorem find?_mapWith {α β : Type} (f : Name → α → β) (x : Name) : ∀ (m : Notation.NameMap α), (m.mapWith f).find? x = (m.find? x).map (f x)
  | .leaf => rfl
  | .node k v l r => by
    unfold Notation.NameMap.mapWith Notation.NameMap.find?
    cases h : Nat.beq x k with
    | true => obtain rfl := Nat.eq_of_beq_eq_true h; rfl
    | false => cases Nat.ble x k with
      | true => exact find?_mapWith f x l
      | false => exact find?_mapWith f x r

theorem find?_plain (x : Name) : ∀ (ds : List (AlgId × Def)), find? x (ds.map fun (id, d) => (id, d.plain)) = (find? x ds).map Def.plain
  | [] => rfl
  | (id, d) :: ds => by
    show (match Nat.beq x id with | true => some d.plain | false => find? x (ds.map fun (id, d) => (id, d.plain))) =
      (match Nat.beq x id with | true => some d | false => find? x ds).map Def.plain
    cases Nat.beq x id with
    | true => rfl
    | false => exact find?_plain x ds

/-- A program without what has the results has the steps of the program. -/
theorem def?_plain (P : Machine.Program) (a : AlgId) : P.plain.def? a = (P.def? a).map Def.plain := by
  show defIn (P.defs.mapWith _) a = (defIn P.defs a).map Def.plain
  unfold defIn
  rw [find?_mapWith]
  cases P.defs.find? (ownerOf 8 a) with
  | none => rfl
  | some ds => exact find?_plain a ds

/-- The steps are the same when the definitions are, but for their shortcuts. -/
theorem fetch_same {P P' : Machine.Program} {a : AlgId} (h : P.def? a = (P'.def? a).map Def.plain) (pc : Nat) : fetch P a pc = fetch P' a pc := by
  unfold fetch
  rw [h]
  cases P'.def? a with
  | none => rfl
  | some d => cases d <;> rfl

end EcmaEngine.ShortcutCorrect
