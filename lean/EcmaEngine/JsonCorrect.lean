import Ecma.Machine.JsonValue
import EcmaEngine.PropertyCorrect

/-!
# The value in a part of a JSON text is the one that the steps find

ShallowestContainedJSONValue (§25.5.1.1.2) looks for a literal level by level, and asks Contains for seven nonterminals at each node. `Ecma.Machine.shallowestValue` asks one question about the tree in place
of these. Here the steps are run, in every model, with every host and store: Contains says of a node without a rule of its own whether a node below it is an instance of the nonterminal, and then each
turn of the two loops does what the function does.
-/

namespace EcmaEngine.ShortcutCorrect.Json

open Ecma Ecma.Machine KernelTest Dates
open Ecma.ParseNode (anyNode anyNodeIn anyNodeIn_any)
open EcmaEngine.ListCorrect (MakesList makesList_of concatenates)
open Properties (test_pred test_isA)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-- A program has the steps of ES2026 for these operations. -/
def HasJson (P : Machine.Program) : Prop := ∀ a ∈ reviving, P.def? a = (Es2026.def? a).map Def.plain

theorem HasJson.fetch (has : HasJson P) {a : AlgId} (ha : a ∈ reviving) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has a ha) pc

/-! ## Contains (§8.5.1) -/

section
variable (has : HasJson P) {table : SdoTable} (ht : P.sdos.find? n%"Contains" = some table) (hd : hasDefault table = true)
include has ht hd

set_option linter.unusedSectionVars false in
mutual
/-- Contains of a node, where neither that nor one below it has a rule of its own. -/
theorem contains_node {nt : Name} (hnt : Nat.beq 0 nt = false) (t : Ref) : ∀ (n : ParseNode), (∃ i b p st x y ks cs, n = .node i b p st x y ks cs) → anyNode (hasRule table) n = false →
    DoesWith P H σ n%"Contains" t n [.enum nt] fun v σ' => v = .bool (anyNodeIn (·.isInstance nt) n.kids) ∧ σ' = σ
  | .node i b p st x y ks cs, _, hn => by
    rw [ParseNode.anyNode, Bool.or_eq_false_iff] at hn
    obtain ⟨hr, hk⟩ := hn
    have hr : ruleOf table b ks = none := Option.isSome_eq_false_iff.1 hr |> Option.isNone_iff_eq_none.1
    unfold hasDefault at hd
    split at hd
    case h_2 => cases hd
    next r ho =>
    rw [Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff] at hd
    obtain ⟨hp, hkids⟩ := hd
    have at_ := has.fetch (a := n%"Contains@otherwise") (by decide)
    refine ⟨rfl, table, r, .node i b p st x y ks cs, _, [.node t (.node i b p st x y ks cs), .enum nt], ht, ?_, (by rw [hp]; exact has n%"Contains@otherwise" (by decide)), (by rw [hkids]; rfl), rfl, ?_⟩
    · unfold findRule; rw [hr, ho]
    · refine .eval (at_ 0) (v := .rest (Prim.presentKids t ks)) (σ' := σ) (fun E => rfl) (.refl _) ?_
      exact contains_kids hnt t ks hk _ rfl rfl rfl
  | .absent, h, _ => by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; cases h
  | .term _ _, h, _ => by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; cases h
/-- The loop over the children. -/
theorem contains_kids {nt : Name} (hnt : Nat.beq 0 nt = false) (t : Ref) : ∀ (ks : List ParseNode), anyNodeIn (hasRule table) ks = false → ∀ (L : Locals M), L.size = 6 → local? L 1 = .enum nt →
    local? L 4 = .rest (Prim.presentKids t ks) → Returns P H σ n%"Contains@otherwise" 1 L fun v σ' => v = .bool (anyNodeIn (·.isInstance nt) ks) ∧ σ' = σ
  | [], _, L, hs, h1, h4 => by
    have at_ := has.fetch (a := n%"Contains@otherwise") (by decide)
    exact .past (at_ 1) (by rw [h4]; rfl) (.ret (at_ 9) (fun E => rfl) (.refl _) ⟨rfl, rfl⟩)
  | k :: ks, hn, L, hs, h1, h4 => by
    have at_ := has.fetch (a := n%"Contains@otherwise") (by decide)
    rw [ParseNode.anyNodeIn, Bool.or_eq_false_iff] at hn
    obtain ⟨hk, hks⟩ := hn
    -- the locals with the next child
    have size (w v : Value M) : (setLocal (setLocal L 4 w) 2 v).size = 6 := by rw [size_setLocal, size_setLocal, hs]
    have l1 (w v : Value M) : local? (setLocal (setLocal L 4 w) 2 v) 1 = .enum nt := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h1)
    have l2 (w v : Value M) : local? (setLocal (setLocal L 4 w) 2 v) 2 = v := local?_same _ (by rw [size_setLocal, hs]; decide)
    have l4 (w v : Value M) : local? (setLocal (setLocal L 4 w) 2 v) 4 = w := (local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide))
    cases k with
    | absent => exact contains_kids hnt t ks hks L hs h1 h4
    | term u v =>
      refine .next (at_ 1) (v := .node t (.term u v)) (w := .rest (Prim.presentKids t ks)) (by rw [h4]; rfl) ?_
      refine .no (at_ 2) (fun E => test_pred (evalAll_two (eval_var (l2 ..) nofun) (eval_var (l1 ..) nofun)) (congrArg Except.ok hnt)) ?_
      refine .no (at_ 4) (fun E => test_isA (eval_var (l2 ..) nofun) rfl) (.loop (at_ 8) ?_)
      exact contains_kids hnt t ks hks _ (size ..) (l1 ..) (l4 ..)
    | node i b p st x y ks' cs' =>
      refine .next (at_ 1) (v := .node t (.node i b p st x y ks' cs')) (w := .rest (Prim.presentKids t ks)) (by rw [h4]; rfl) ?_
      have asks (E : Env M) := test_pred (σ := σ) (E := E) (p := .isInstanceOf) (evalAll_two (eval_var (l2 (.rest (Prim.presentKids t ks)) (.node t (.node i b p st x y ks' cs'))) nofun)
        (eval_var (l1 (.rest (Prim.presentKids t ks)) (.node t (.node i b p st x y ks' cs'))) nofun)) (b := (ParseNode.node i b p st x y ks' cs').isInstance nt) rfl
      have all : anyNodeIn (·.isInstance nt) (.node i b p st x y ks' cs' :: ks) =
          ((ParseNode.node i b p st x y ks' cs').isInstance nt || anyNodeIn (·.isInstance nt) ks' || anyNodeIn (·.isInstance nt) ks) := by rw [ParseNode.anyNodeIn, ParseNode.anyNode]
      cases hi : (ParseNode.node i b p st x y ks' cs').isInstance nt with
      | true => exact .yes (at_ 2) (fun E => (asks E).trans (by rw [hi])) (.ret (at_ 3) (fun E => rfl) (.refl _) ⟨by rw [all, hi]; rfl, rfl⟩)
      | false =>
        refine .no (at_ 2) (fun E => (asks E).trans (by rw [hi])) (.yes (at_ 4) (fun E => test_isA (eval_var (l2 ..) nofun) rfl) ?_)
        refine .ask (at_ 5) (more := [.enum nt]) (fun E => evalArgs_two (eval_var (l2 ..) nofun) (eval_var (l1 ..) nofun)) (contains_node hnt t (.node i b p st x y ks' cs') ⟨_, _, _, _, _, _, _, _, rfl⟩ hk)
          fun v σ' _ ⟨e, e'⟩ => ?_
        have e' := e'.symm
        subst e; subst e'
        have l3 (w : Value M) : local? (setLocal (setLocal (setLocal L 4 (.rest (Prim.presentKids t ks))) 2 (.node t (.node i b p st x y ks' cs'))) 3 w) 3 = w := local?_same _ (by rw [size]; decide)
        cases hb : anyNodeIn (·.isInstance nt) ks' with
        | true => exact .yes (at_ 6) (fun E => by rw [← hb]; exact (test_bool (l3 _)).trans (by rw [ParseNode.kids, hb]; rfl)) (.ret (at_ 7) (fun E => rfl) (.refl _) ⟨by rw [all, hi, hb]; rfl, rfl⟩)
        | false =>
          refine .no (at_ 6) (fun E => (test_bool (l3 _)).trans (by rw [ParseNode.kids, hb]; rfl)) (.loop (at_ 8) ?_)
          refine (contains_kids hnt t ks hks _ (by rw [size_setLocal, size]) ((local?_apart _ (by decide)).trans (l1 ..)) ((local?_apart _ (by decide)).trans (l4 ..))).imp fun v τ ⟨e, e'⟩ => ⟨?_, e'⟩
          rw [e, all, hi, hb]; rfl
end
end

/-! ## The queue -/

theorem presentKids_eq (t : Ref) : ∀ ks : List ParseNode, Prim.presentKids (M := M) t ks = (ks.filter (·.present)).map (.node t)
  | [] => rfl
  | k :: ks => by
    rw [Prim.presentKids, List.filter_cons, presentKids_eq t ks]
    cases k.present <;> rfl

/-- What is so of no node in a tree is so of none in a child. -/
theorem no_kid {p : ParseNode → Bool} {c : ParseNode} (h : anyNode p c = false) : ∀ k ∈ c.kids, anyNode p k = false := by
  have all : ∀ ks : List ParseNode, anyNodeIn p ks = false → ∀ k ∈ ks, anyNode p k = false := fun ks => by
    induction ks with
    | nil => exact fun _ _ => nofun
    | cons k ks ih =>
      intro h k' hk'
      rw [ParseNode.anyNodeIn, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact h.1
      · exact ih h.2 k' hk'
  cases c with
  | node i b q st x y ks cs => rw [ParseNode.anyNode, Bool.or_eq_false_iff] at h; exact all ks h.2
  | absent => exact nofun
  | term => exact nofun

/-- What was new later is new now. -/
theorem new_before {r : Ref} (hk : Keeps σ σ') (h : M.contents σ' r = .none M.toSorts) : M.contents σ r = .none M.toSorts := by
  by_cases hr : M.contents σ r = .none M.toSorts
  · exact hr
  · exact (hk r hr).symm.trans h

theorem list_there {r : Ref} {vs : List (Value M)} (h : M.contents σ r = listOf vs) : M.contents σ r ≠ .none M.toSorts := fun e => by
  have := congrArg Contents.kind (h.symm.trans e)
  cases this

/-- What the tree says is around a node stays. -/
theorem around_keeps {t : Ref} {c : ParseNode} {ns : List ParseNode} (hk : Keeps σ σ') (h : Prim.around σ t c = some ns) : Prim.around σ' t c = some ns := by
  unfold Prim.around at h ⊢
  split at h
  · next hr => rw [hk.field hr nofun]; exact h
  · cases h

/-- The nodes in the queue while `c` is looked at: its children come last, once something that is asked for was below it. -/
def queueOf (rest : List ParseNode) (c : ParseNode) : (queued : Bool) → List ParseNode
  | true => rest ++ c.kids.filter (·.present)
  | false => rest

/-- The locals of ShallowestContainedJSONValue before it looks at the next node: the nonterminals that it asks for, _unaryExpression_, and the queue, which is a List of its own. `σ₀` is the store that it began with. -/
structure Outer (t : Ref) (σ₀ σ : M.Store) (types : Ref) (unary : Option ParseNode) (queue : List ParseNode) (L : Locals M) : Prop where
  size : L.size = 12
  keeps : Keeps σ₀ σ
  types_ : local? L 2 = .list types
  those : M.contents σ types = listOf (jsonTypes.map .enum)
  unary_ : local? L 3 = unaryValue t unary
  queue_ : ∃ q, local? L 4 = .list q ∧ M.contents σ₀ q = .none M.toSorts ∧ M.contents σ q = listOf (queue.map (.node t))

/-- Its locals while it asks for the nonterminals, when those in `left` are still to come. -/
structure Inner (t : Ref) (σ₀ σ : M.Store) (types : Ref) (unary : Option ParseNode) (c : ParseNode) (rest : List ParseNode) (queued : Bool) (left : List Name) (L : Locals M) : Prop
    extends Outer t σ₀ σ types unary (queueOf rest c queued) L where
  node : local? L 5 = .node t c
  flag : local? L 6 = .bool queued
  left_ : local? L 9 = .rest (left.map .enum)

section
variable {t types : Ref} {σ₀ : M.Store} {unary : Option ParseNode} {c : ParseNode} {rest queue : List ParseNode} {queued : Bool} {left : List Name} {nt : Name} {L : Locals M}

theorem Inner.set (h : Inner t σ₀ σ types unary c rest queued left L) {i : Nat} (hi : i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 9) (v : Value M) :
    Inner t σ₀ σ types unary c rest queued left (setLocal L i v) where
  size := by rw [size_setLocal, h.size]
  keeps := h.keeps
  types_ := (local?_apart _ hi.1).trans h.types_
  those := h.those
  unary_ := (local?_apart _ hi.2.1).trans h.unary_
  queue_ := by obtain ⟨q, h4, hq⟩ := h.queue_; exact ⟨q, (local?_apart _ hi.2.2.1).trans h4, hq⟩
  node := (local?_apart _ hi.2.2.2.1).trans h.node
  flag := (local?_apart _ hi.2.2.2.2.1).trans h.flag
  left_ := (local?_apart _ hi.2.2.2.2.2).trans h.left_

/-- The next nonterminal is in its local. -/
theorem Inner.next (h : Inner t σ₀ σ types unary c rest queued (nt :: left) L) :
    Inner t σ₀ σ types unary c rest queued left (setLocal (setLocal L 9 (.rest (left.map .enum))) 7 (.enum nt)) := by
  have : Inner t σ₀ σ types unary c rest queued left (setLocal L 9 (.rest (left.map .enum))) := {
    size := by rw [size_setLocal, h.size]
    keeps := h.keeps
    types_ := (local?_apart _ (by decide)).trans h.types_
    those := h.those
    unary_ := (local?_apart _ (by decide)).trans h.unary_
    queue_ := by obtain ⟨q, h4, hq⟩ := h.queue_; exact ⟨q, (local?_apart _ (by decide)).trans h4, hq⟩
    node := (local?_apart _ (by decide)).trans h.node
    flag := (local?_apart _ (by decide)).trans h.flag
    left_ := local?_same _ (by rw [h.size]; decide) }
  exact this.set (by decide) _

theorem Inner.type (h : Inner t σ₀ σ types unary c rest queued (nt :: left) L) : local? (setLocal (setLocal L 9 (.rest (left.map .enum))) 7 (.enum nt)) 7 = (.enum nt : Value M) :=
  local?_same _ (by rw [size_setLocal, h.size]; decide)

/-- _unaryExpression_ is this node from now on. -/
theorem Inner.isUnary (h : Inner t σ₀ σ types unary c rest queued left L) : Inner t σ₀ σ types (some c) c rest queued left (setLocal L 3 (.node t c)) where
  size := by rw [size_setLocal, h.size]
  keeps := h.keeps
  types_ := (local?_apart _ (by decide)).trans h.types_
  those := h.those
  unary_ := local?_same _ (by rw [h.size]; decide)
  queue_ := by obtain ⟨q, h4, hq⟩ := h.queue_; exact ⟨q, (local?_apart _ (by decide)).trans h4, hq⟩
  node := (local?_apart _ (by decide)).trans h.node
  flag := (local?_apart _ (by decide)).trans h.flag
  left_ := (local?_apart _ (by decide)).trans h.left_

section
variable (has : HasJson P) {table : SdoTable} (ht : P.sdos.find? n%"Contains" = some table) (hd : hasDefault table = true) {Q : Value M → M.Store → Prop}
include has ht hd

/-- "If _queuedChildren_ is *false*, _candidate_ is an instance of a nonterminal, and _candidate_ Contains _type_ is *true*": then its children come into the queue. -/
theorem asks (h : Inner t σ₀ σ types unary c rest queued left L) (h7 : local? L 7 = .enum nt) (hnt : Nat.beq 0 nt = false) (hc : anyNode (hasRule table) c = false)
    (next : ∀ σ' L', Inner t σ₀ σ' types unary c rest (queued || anyNodeIn (·.isInstance nt) c.kids) left L' → Ends P H cx ag K σ' n%"ShallowestContainedJSONValue" 9 L' Q) :
    Ends P H cx ag K σ n%"ShallowestContainedJSONValue" 19 L Q := by
  have at_ := has.fetch (a := n%"ShallowestContainedJSONValue") (by decide)
  -- where the queue stays as it is
  have no (L' : Locals M) (h' : Inner t σ₀ σ types unary c rest queued left L') (hq : (queued || anyNodeIn (·.isInstance nt) c.kids) = queued) :
      Ends P H cx ag K σ n%"ShallowestContainedJSONValue" 30 (setLocal L' 11 (.bool false)) Q :=
    .no (at_ 30) (fun E _ => test_bool (b := false) (c := true) (local?_same _ (by rw [h'.size]; decide))) (.loop (at_ 34) (next σ _ (by rw [hq]; exact h'.set (by decide) _)))
  cases queued with
  | true => exact .no (at_ 19) (fun E _ => test_bool (c := false) h.flag) (.eval (at_ 29) (v := .bool false) (σ' := σ) (fun E _ => rfl) (no L h rfl))
  | false =>
    refine .yes (at_ 19) (fun E _ => test_bool (c := false) h.flag) ?_
    cases c with
    | absent => exact .no (at_ 20) (fun E _ => test_isA (eval_var h.node nofun) rfl) (.eval (at_ 27) (v := .bool false) (σ' := σ) (fun E _ => rfl) (.jump (at_ 28) (no L h rfl)))
    | term u v => exact .no (at_ 20) (fun E _ => test_isA (eval_var h.node nofun) rfl) (.eval (at_ 27) (v := .bool false) (σ' := σ) (fun E _ => rfl) (.jump (at_ 28) (no L h rfl)))
    | node i b p st x y ks cs =>
      refine .yes (at_ 20) (fun E _ => test_isA (eval_var h.node nofun) rfl) ?_
      refine .ask (at_ 21) (more := [.enum nt]) (fun E _ => evalArgs_two (eval_var h.node nofun) (eval_var h7 nofun)) (contains_node has ht hd hnt t _ ⟨_, _, _, _, _, _, _, _, rfl⟩ hc) fun v σ' _ ⟨e, e'⟩ => ?_
      have e' := e'.symm
      subst e; subst e'
      have h' := h.set (i := 10) (by decide) (.bool (anyNodeIn (·.isInstance nt) (ParseNode.node i b p st x y ks cs).kids))
      have h10 : local? (setLocal L 10 (.bool (anyNodeIn (·.isInstance nt) (ParseNode.node i b p st x y ks cs).kids))) 10 = (.bool (anyNodeIn (·.isInstance nt) (ParseNode.node i b p st x y ks cs).kids) : Value M) :=
        local?_same _ (by rw [h.size]; decide)
      generalize hL : setLocal L 10 (.bool (anyNodeIn (·.isInstance nt) (ParseNode.node i b p st x y ks cs).kids)) = L' at h' h10
      generalize hk : anyNodeIn (·.isInstance nt) (ParseNode.node i b p st x y ks cs).kids = below at h10 no next
      cases below with
      | false => exact .no (at_ 22) (fun E _ => test_bool (c := true) h10) (.eval (at_ 25) (v := .bool false) (σ' := σ) (fun E _ => rfl) (.jump (at_ 26) (.jump (at_ 28) (no L' h' rfl))))
      | true =>
        refine .yes (at_ 22) (fun E _ => test_bool (c := true) h10) (.eval (at_ 23) (v := .bool true) (σ' := σ) (fun E _ => rfl) (.jump (at_ 24) (.jump (at_ 26) (.jump (at_ 28)
          (.yes (at_ 30) (fun E _ => test_bool (b := true) (c := true) (local?_same _ (by rw [h'.size]; decide))) ?_)))))
        have h'' := h'.set (i := 11) (by decide) (.bool true)
        generalize setLocal L' 11 (.bool true) = L'' at h''
        obtain ⟨q, h4, hq₀, hq⟩ := h''.queue_
        obtain ⟨r₁, σ₁, e₁, m₁⟩ := newList_makes σ (Prim.presentKids (M := M) t (ParseNode.node i b p st x y ks cs).kids)
        obtain ⟨r₂, σ₂, e₂, m₂⟩ := concatenates ⟨P, [], cx, ag⟩ σ₁ [q, r₁]
        have k₁ := Keeps.list m₁
        have k₂ := Keeps.list m₂
        refine .eval (at_ 31) (v := .list r₁) (σ' := σ₁) (fun E _ => (eval_prim (vs := [.node t (.node i b p st x y ks cs)]) (evalArgs_one (eval_var h''.node nofun) rfl)).trans e₁) ?_
        refine .eval (at_ 32) (v := .list r₂) (σ' := σ₂) (fun E _ => ?_) (.eval (at_ 33) (v := .bool true) (σ' := σ₂) (fun E _ => rfl) (.loop (at_ 34) (next σ₂ _ ?_)))
        · refine (eval_prim (vs := [.list q, .list r₁]) (evalArgs_two (eval_var ((local?_apart _ (by decide)).trans h4) nofun) (eval_var (local?_same _ (by rw [h''.size]; decide)) nofun))).trans e₂
        have hq₁ : M.elems σ₁ q = rest.map (.node t) := congrArg Contents.elems ((k₁ q (list_there hq)).trans hq)
        have hr₁ : M.elems σ₁ r₁ = Prim.presentKids t (ParseNode.node i b p st x y ks cs).kids := by
          have := congrArg Contents.elems (m₁.2 r₁)
          rw [ite_eq_left rfl] at this
          exact this
        exact {
          size := by rw [size_setLocal, size_setLocal, size_setLocal, h''.size]
          keeps := (h''.keeps.trans k₁).trans k₂
          types_ := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h''.types_))
          those := ((k₁.trans k₂) types (list_there h''.those)).trans h''.those
          unary_ := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h''.unary_))
          queue_ := ⟨r₂, (local?_apart _ (by decide)).trans (local?_same _ (by rw [size_setLocal, h''.size]; decide)), new_before (h''.keeps.trans k₁) m₂.1, by
            rw [m₂.2 r₂, ite_eq_left rfl]
            show listOf _ = listOf _
            refine congrArg listOf ?_
            show M.elems σ₁ q ++ (M.elems σ₁ r₁ ++ []) = _
            rw [hq₁, hr₁, List.append_nil, presentKids_eq, ← List.map_append]; rfl⟩
          node := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h''.node))
          flag := local?_same _ (by rw [size_setLocal, size_setLocal, h''.size]; decide)
          left_ := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h''.left_)) }

/-- The nonterminals that the node is no instance of. -/
theorem over (hc : anyNode (hasRule table) c = false) : ∀ (pre : List Name) (queued : Bool) (σ : M.Store) (L : Locals M), (∀ nt ∈ pre, c.isInstance nt = false ∧ Nat.beq 0 nt = false) →
    Inner t σ₀ σ types unary c rest queued (pre ++ left) L →
    (∀ σ' L', Inner t σ₀ σ' types unary c rest (queued || pre.any fun nt => anyNodeIn (·.isInstance nt) c.kids) left L' → Ends P H cx ag K σ' n%"ShallowestContainedJSONValue" 9 L' Q) →
    Ends P H cx ag K σ n%"ShallowestContainedJSONValue" 9 L Q
  | [], _, σ, L, _, h, next => next σ L (by rw [List.any_nil, Bool.or_false]; exact h)
  | nt :: pre, _, σ, L, hp, h, next => by
    have at_ := has.fetch (a := n%"ShallowestContainedJSONValue") (by decide)
    obtain ⟨hi, hnt⟩ := hp nt (.head _)
    have h : Inner t σ₀ σ types unary c rest _ (nt :: (pre ++ left)) L := h
    refine .next (at_ 9) (v := .enum nt) (w := .rest ((pre ++ left).map .enum)) (by rw [h.left_]; rfl) ?_
    refine .no (at_ 10) (fun E _ => test_pred (evalAll_two (eval_var h.next.node nofun) (eval_var h.type nofun)) (congrArg Except.ok hi)) ?_
    exact asks has ht hd h.next h.type hnt hc fun σ' L' h' => over hc pre _ σ' L' (fun nt h => hp nt (.tail _ h)) h' fun σ'' L'' h'' =>
      next σ'' L'' (by rw [List.any_cons, ← Bool.or_assoc]; exact h'')

omit ht hd in
/-- The node is an instance of the nonterminal. -/
theorem is_one (h : Inner t σ₀ σ types unary c rest queued (nt :: left) L) (hi : c.isInstance nt = true)
    (next : ∀ L', Inner t σ₀ σ types unary c rest queued left L' → local? L' 7 = .enum nt → Ends P H cx ag K σ n%"ShallowestContainedJSONValue" 11 L' Q) :
    Ends P H cx ag K σ n%"ShallowestContainedJSONValue" 9 L Q := by
  have at_ := has.fetch (a := n%"ShallowestContainedJSONValue") (by decide)
  refine .next (at_ 9) (v := .enum nt) (w := .rest (left.map .enum)) (by rw [h.left_]; rfl) ?_
  exact .yes (at_ 10) (fun E _ => test_pred (evalAll_two (eval_var h.next.node nofun) (eval_var h.type nofun)) (congrArg Except.ok hi)) (next _ h.next h.type)
end

theorem first_of {c : ParseNode} : ∀ (ts : List Name), c.nonterminal ∈ ts → ∃ pre post, ts = pre ++ c.nonterminal :: post ∧ ∀ x ∈ pre, c.isInstance x = false
  | [], h => absurd h List.not_mem_nil
  | x :: ts, h => by
    cases hx : c.isInstance x with
    | true => exact ⟨[], ts, by rw [show c.nonterminal = x from Nat.eq_of_beq_eq_true hx]; rfl, nofun⟩
    | false =>
      have : c.nonterminal ∈ ts := by
        rcases List.mem_cons.1 h with e | h
        · unfold ParseNode.isInstance at hx; rw [e, Nat.beq_refl] at hx; cases hx
        · exact h
      obtain ⟨pre, post, e, hp⟩ := first_of ts this
      refine ⟨x :: pre, post, by rw [e]; rfl, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hp y hy

theorem types_there : ∀ nt ∈ jsonTypes, Nat.beq 0 nt = false := by decide

theorem test_type {E : Env M} {x : Nat} {nt : Name} (hx : local? L x = .enum nt) (m : Name) : test E L (.is (.var x) (.lit (.nonterminal m))) σ = .ok (Nat.beq nt m) σ :=
  test_is (v := .enum nt) (w := .enum m) (eval_var hx nofun) rfl

/-- The steps after the queue has been filled, from the top of the loop on. -/
theorem turns (has : HasJson P) {table : SdoTable} (ht : P.sdos.find? n%"Contains" = some table) (hd : hasDefault table = true) {found : Option ParseNode} :
    ∀ (fuel : Nat) (unary : Option ParseNode) (queue : List ParseNode) (σ : M.Store) (L : Locals M), Outer t σ₀ σ types unary queue L → (∀ n ∈ queue, anyNode (hasRule table) n = false) →
      shallowestFrom σ₀ t fuel unary queue = some found → Ends P H cx ag K σ n%"ShallowestContainedJSONValue" 4 L fun v σ' => Keeps σ₀ σ' ∧ v = unaryValue t found
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, unary, [], σ, L, hL, _, h => by
    have at_ := has.fetch (a := n%"ShallowestContainedJSONValue") (by decide)
    cases h
    obtain ⟨q, h4, _, hq⟩ := hL.queue_
    refine .no (at_ 4) (fun E _ => test_not (b := true) (test_pred (vs := [.list q]) (evalAll_cons (eval_var h4 nofun) rfl) ?_)) (.ret (at_ 36) (fun E _ => rfl) ⟨hL.keeps, rfl⟩)
    show Except.ok (Nat.beq (M.length σ q) 0) = _
    rw [M.laws.length_eq, show M.elems σ q = [] from congrArg Contents.elems hq]; rfl
  | fuel + 1, unary, c :: rest, σ, L, hL, hn, h => by
    have at_ := has.fetch (a := n%"ShallowestContainedJSONValue") (by decide)
    have hc := hn c (.head _)
    obtain ⟨q, h4, hq₀, hq⟩ := hL.queue_
    have elems : M.elems σ q = .node t c :: rest.map (.node t) := congrArg Contents.elems hq
    refine .yes (at_ 4) (fun E _ => test_not (b := false) (test_pred (vs := [.list q]) (evalAll_cons (eval_var h4 nofun) rfl) ?_)) ?_
    · show Except.ok (Nat.beq (M.length σ q) 0) = _
      rw [M.laws.length_eq, elems]; rfl
    have taken := M.laws.removeFirst_eq σ q (by rw [show M.kind σ q = _ from congrArg Contents.kind hq]; exact nofun)
    have apart : types ≠ q := by
      rintro rfl
      have := congrArg Contents.elems (hL.those.symm.trans hq)
      cases this
    refine .eval (at_ 5) (v := .node t c) (σ' := σ) (fun E _ => ?_) (.act (at_ 6) (vs := [.list q]) (σ' := M.removeFirst σ q) (fun E _ => evalArgs_one (eval_var ((local?_apart _ (by decide)).trans h4) nofun) rfl) (fun E _ => ?_) ?_)
    · refine (eval_prim (evalArgs_one (eval_var h4 nofun) rfl)).trans ((ListCorrect.first_and_last E σ q).1.trans ?_)
      rw [elems]; rfl
    · show (match M.elem σ q 0 with | some _ => _ | none => _) = _
      rw [M.laws.elem_eq, elems]; rfl
    have those : M.contents (M.removeFirst σ q) types = listOf (jsonTypes.map .enum) := by rw [taken types, ite_eq_right apart]; exact hL.those
    refine .eval (at_ 7) (v := .bool false) (σ' := M.removeFirst σ q) (fun E _ => rfl) (.eval (at_ 8) (v := .rest (jsonTypes.map .enum)) (σ' := M.removeFirst σ q) (fun E _ => ?_) ?_)
    · show elementsOf (eval E _ (.var 2) _) = _
      rw [eval_var ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans hL.types_)) nofun]
      show Res.ok (Val.rest (M.elems (M.removeFirst σ q) types)) _ = _
      rw [show M.elems (M.removeFirst σ q) types = _ from congrArg Contents.elems those]; rfl
    have start : Inner t σ₀ (M.removeFirst σ q) types unary c rest false jsonTypes (setLocal (setLocal (setLocal L 5 (.node t c)) 6 (.bool false)) 9 (.rest (jsonTypes.map .enum))) := {
      size := by rw [size_setLocal, size_setLocal, size_setLocal, hL.size]
      keeps := fun r hr => by
        rw [taken r, ite_eq_right (by rintro rfl; exact hr hq₀)]
        exact hL.keeps r hr
      types_ := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans hL.types_))
      those := those
      unary_ := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans hL.unary_))
      queue_ := ⟨q, (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans h4)), hq₀, by
        rw [taken q, ite_eq_left rfl, elems, hq]; rfl⟩
      node := (local?_apart _ (by decide)).trans ((local?_apart _ (by decide)).trans (local?_same _ (by rw [hL.size]; decide)))
      flag := (local?_apart _ (by decide)).trans (local?_same _ (by rw [size_setLocal, hL.size]; decide))
      left_ := local?_same _ (by rw [size_setLocal, size_setLocal, hL.size]; decide) }
    generalize setLocal (setLocal (setLocal L 5 (.node t c)) 6 (.bool false)) 9 (.rest (jsonTypes.map .enum)) = L₁ at start
    generalize M.removeFirst σ q = σ₁ at start
    -- once all have been asked for, the next node comes
    have rest_ {unary' : Option ParseNode} {queued : Bool} (hq : queued = anyNodeIn isJsonType c.kids)
        (h : (match anyNodeIn isJsonType c.kids with | true => shallowestFrom σ₀ t fuel unary' (rest ++ c.kids.filter (·.present)) | false => shallowestFrom σ₀ t fuel unary' rest) = some found)
        (σ' : M.Store) (L' : Locals M) (h' : Inner t σ₀ σ' types unary' c rest queued [] L') :
        Ends P H cx ag K σ' n%"ShallowestContainedJSONValue" 9 L' fun v σ' => Keeps σ₀ σ' ∧ v = unaryValue t found := by
      refine .past (at_ 9) (by rw [h'.left_]; rfl) (.loop (at_ 35) (turns has ht hd fuel unary' (queueOf rest c queued) σ' L' h'.toOuter ?_ ?_))
      · intro n hn'
        cases queued with
        | false => exact hn n (.tail _ hn')
        | true =>
          rcases List.mem_append.1 hn' with h | h
          · exact hn n (.tail _ h)
          · exact no_kid hc n (List.mem_filter.1 h).1
      · rw [← hq] at h
        cases queued <;> exact h
    unfold shallowestFrom at h
    simp only at h
    split at h
    · -- a literal that isn't a number
      next hl =>
      cases h
      have mem : c.nonterminal ∈ [n%"NullLiteral", n%"BooleanLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral"] := by
        obtain ⟨x, hx, e⟩ := List.any_eq_true.1 hl
        rw [show c.nonterminal = x from Nat.eq_of_beq_eq_true e]; exact hx
      have other : Nat.beq c.nonterminal n%"UnaryExpression" = false ∧ Nat.beq c.nonterminal n%"NumericLiteral" = false ∧ c.nonterminal ∈ jsonTypes := by
        generalize c.nonterminal = nt at mem
        revert mem; revert nt; decide
      obtain ⟨pre, post, e, hp⟩ := first_of jsonTypes other.2.2
      rw [e] at start
      refine over has ht hd hc pre _ _ _ (fun nt h => ⟨hp nt h, types_there nt (by rw [e]; exact List.mem_append_left _ h)⟩) start fun σ' L' h' => is_one has h' (Nat.beq_refl _) fun L'' h'' h7 => ?_
      refine .no (at_ 11) (fun E _ => (test_type h7 _).trans (by rw [other.1])) (.no (at_ 15) (fun E _ => (test_type h7 _).trans (by rw [other.2.1])) (.ret (at_ 18) (fun E _ => eval_var h''.node nofun) ⟨h''.keeps, rfl⟩))
    · next hl =>
      split at h
      · -- a number
        next hnum =>
        cases h
        have e := Nat.eq_of_beq_eq_true hnum
        refine over has ht hd hc [n%"NullLiteral", n%"BooleanLiteral"] _ _ _ (fun nt h => ⟨?_, types_there nt (by revert h; revert nt; decide)⟩) start fun σ' L' h' => is_one has h' hnum fun L'' h'' h7 => ?_
        · unfold ParseNode.isInstance; rw [e]; revert h; revert nt; decide
        · refine .no (at_ 11) (fun E _ => test_type h7 _) (.yes (at_ 15) (fun E _ => test_type h7 _) (.ret (at_ 16) (fun E _ => eval_var h''.unary_ ?_) ⟨h''.keeps, rfl⟩))
          cases found <;> exact nofun
      · next hnum =>
        have six : ∀ nt ∈ [n%"NullLiteral", n%"BooleanLiteral", n%"NumericLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral"], c.isInstance nt = false := by
          have hl' : ∀ nt ∈ [n%"NullLiteral", n%"BooleanLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral"], Nat.beq c.nonterminal nt = false := fun nt hm => by
            rw [← Bool.not_eq_true]; exact List.any_eq_false.1 hl nt hm
          intro nt hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hl' _ (by decide)
          · exact hl' _ (by decide)
          · exact hnum
          · exact hl' _ (by decide)
          · exact hl' _ (by decide)
          · exact hl' _ (by decide)
        have every : (false || jsonTypes.any fun nt => anyNodeIn (·.isInstance nt) c.kids) = anyNodeIn isJsonType c.kids := (anyNodeIn_any c.kids jsonTypes).symm
        split at h
        · cases h
        next unary' hu =>
        unfold unaryAfter at hu
        cases hi : c.isInstance n%"UnaryExpression" with
        | false =>
          rw [hi] at hu
          cases hu
          refine over has ht hd hc (left := []) jsonTypes _ _ _ (fun nt h => ⟨?_, types_there nt h⟩) start (rest_ every h)
          rcases List.mem_append.1 (show nt ∈ [n%"NullLiteral", n%"BooleanLiteral", n%"NumericLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral"] ++ [n%"UnaryExpression"] from h) with h | h
          · exact six nt h
          · rw [List.mem_singleton.1 h]; exact hi
        | true =>
          rw [hi] at hu
          refine over has ht hd hc (left := [n%"UnaryExpression"]) [n%"NullLiteral", n%"BooleanLiteral", n%"NumericLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral"] _ _ _
            (fun nt h => ⟨six nt h, types_there nt (List.mem_append_left [n%"UnaryExpression"] h)⟩) start fun σ' L' h' => is_one has h' hi fun L'' h'' h7 => ?_
          refine .yes (at_ 11) (fun E _ => test_type h7 _) ?_
          have last (L₃ : Locals M) (h₃ : Inner t σ₀ σ' types unary' c rest (false || [n%"NullLiteral", n%"BooleanLiteral", n%"NumericLiteral", n%"StringLiteral", n%"ArrayLiteral", n%"ObjectLiteral"].any fun nt =>
              anyNodeIn (·.isInstance nt) c.kids) [] L₃) (h7 : local? L₃ 7 = .enum n%"UnaryExpression") :
              Ends P H cx ag K σ' n%"ShallowestContainedJSONValue" 19 L₃ fun v σ' => Keeps σ₀ σ' ∧ v = unaryValue t found := by
            refine asks has ht hd h₃ h7 rfl hc (rest_ ?_ h)
            rw [← every]
            simp only [jsonTypes, List.any_cons, List.any_nil, Bool.false_or, Bool.or_false, Bool.or_assoc]
          -- whether the node around it is one, too
          have asked {b : Bool} {v : Value M} (hv : Prim.parent ⟨P, [], cx, ag⟩ [.node t c] σ' = .ok v σ') (hb : ∀ E : Env M, predicate E σ' .isInstanceOf [v, .enum n%"UnaryExpression"] = .ok b) (E : Env M) :
              test E L'' (.not (.pred .isInstanceOf [.prim .parent [.var 5], .lit (.nonterminal n%"UnaryExpression")])) σ' = .ok (!b) σ' :=
            test_not (test_pred (vs := [v, .enum n%"UnaryExpression"]) (evalAll_two ((eval_prim (vs := [.node t c]) (evalArgs_one (eval_var h''.node nofun) rfl)).trans hv) rfl) (hb E))
          simp only at hu
          split at hu
          · cases hu
          · next p ns ha =>
            have ha := around_keeps h''.keeps ha
            have hv : Prim.parent ⟨P, [], cx, ag⟩ [.node t c] σ' = .ok (.node t p) σ' := by unfold Prim.parent; simp only [ha]; rfl
            split at hu
            · next hp => cases hu; exact .no (at_ 12) (fun E _ => asked hv (b := true) (fun _ => congrArg Except.ok hp) E) (.jump (at_ 14) (last L'' h'' h7))
            · next hp =>
              cases hu
              exact .yes (at_ 12) (fun E _ => asked hv (b := false) (fun _ => congrArg Except.ok hp) E) (.eval (at_ 13) (v := .node t c) (σ' := σ') (fun E _ => eval_var h''.node nofun)
                (.jump (at_ 14) (last _ h''.isUnary ((local?_apart _ (by decide)).trans h7))))
          · next ha =>
            cases hu
            have ha := around_keeps h''.keeps ha
            have hv : Prim.parent ⟨P, [], cx, ag⟩ [.node t c] σ' = .ok Prim.empty σ' := by unfold Prim.parent; simp only [ha]; rfl
            exact .yes (at_ 12) (fun E _ => asked hv (b := false) (fun _ => rfl) E) (.eval (at_ 13) (v := .node t c) (σ' := σ') (fun E _ => eval_var h''.node nofun)
              (.jump (at_ 14) (last _ h''.isUnary ((local?_apart _ (by decide)).trans h7))))
end

/-! ## The whole operation -/

/-- spec 011 FR4, spec 002 FR3 (§25.5.1.1.2): ShallowestContainedJSONValue returns the node that `shallowestValue` finds, for every tree and in every store. -/
theorem values_are_the_steps (has : HasJson P) {P' : Machine.Program} (hP : P'.sdos = P.sdos) {vs : List (Value M)} {v : Value M} (ha : Shortcut.jsonValue.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"ShallowestContainedJSONValue" vs v σ' := by
  have at_ := has.fetch (a := n%"ShallowestContainedJSONValue") (by decide)
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  case h_2 => cases ha
  next t root context others =>
  obtain ⟨hv, rfl⟩ := Prod.mk.inj ha
  unfold shallowestValue at hv
  split at hv
  case h_2 => cases hv
  next table ht =>
  rw [hP] at ht
  split at hv
  case h_2 => cases hv
  next hb =>
  split at hv
  case h_2 => cases hv
  next found hf =>
  cases hv
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨hfun, hd⟩, hn⟩ := hb
  obtain ⟨f, hF, there⟩ : ∃ f, M.field σ context n%"Function" = f ∧ f ≠ .absent := ⟨_, rfl, fun e => by rw [e] at hfun; cases hfun⟩
  obtain ⟨types, σ₁, e₁, m₁⟩ := newList_makes σ (jsonTypes.map (.enum (S := M.toSorts)))
  obtain ⟨q, σ₂, e₂, m₂⟩ := newList_makes σ₁ [(.node t root : Value M)]
  have k₁ := Keeps.list m₁
  have k₂ := Keeps.list m₂
  have those₁ : M.contents σ₁ types = listOf (jsonTypes.map .enum) := by rw [m₁.2 types, ite_eq_left rfl]; rfl
  refine EndsIn.steps ⟨_, has n%"ShallowestContainedJSONValue" (by decide), rfl, rfl, ?_⟩
  refine .eval (at_ 0) (v := f) (σ' := σ) (fun E hE => ?_) (.eval (at_ 1) (v := .list types) (σ' := σ₁) (fun E _ => e₁) (.eval (at_ 2) (v := Prim.empty) (σ' := σ₁) (fun E _ => rfl)
    (.eval (at_ 3) (v := .list q) (σ' := σ₂) (fun E _ => e₂) ((turns (σ₀ := σ) (types := types) has ht hd 1000 none [root] σ₂ _ ?_ ?_ hf).imp fun w τ ⟨hk, e⟩ => ?_))))
  · show Prim.activeFunction E [] σ = _
    unfold Prim.activeFunction
    rw [hE.context]
    show Prim.fieldOf σ context n%"Function" = _
    unfold Prim.fieldOf
    rw [hF]
    split
    · exact absurd rfl there
    · rfl
  · exact {
      size := rfl
      keeps := k₁.trans k₂
      types_ := rfl
      those := (k₂ types (list_there those₁)).trans those₁
      unary_ := rfl
      queue_ := ⟨q, rfl, new_before k₁ m₂.1, by rw [m₂.2 q, ite_eq_left rfl]; rfl⟩ }
  · intro n h
    rw [List.mem_singleton.1 h]; exact hn
  · subst e
    cases found with
    | none => exact .alone rfl hk
    | some n => exact .unchanged (fun s hs => .argument (v := .node t root) (.head _) hs) hk

end EcmaEngine.ShortcutCorrect.Json
