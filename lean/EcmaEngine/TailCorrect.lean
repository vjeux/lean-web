import EcmaEngine.Returns

/-!
# Whether a call is in tail position is what the steps return

`Ecma.Machine.isInTailPosition` asks the rules of HasCallInTailPosition by the form of their steps. Here each form is run as steps: whatever text the rules are from, what
the function reads of them is what an activation of them returns, in every model, with every host and store.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store}

/-! ## The locals of a rule -/

/-- The arguments of an operation: the one that it has, or none. -/
def argOf (hasArgument : Bool) (v : Value M) : List (Value M) :=
  match hasArgument with
  | true => [v]
  | false => []

theorem kidArgs_length (t : Ref) (kids : List ParseNode) (is : List Nat) : (kidArgs (M := M) t kids is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => show _ + 1 = _ + 1; rw [ih]

/-- The value of the parameter that has the child number `x`, counted from 0. -/
def kidArg (t : Ref) (kids : List ParseNode) (i : Nat) : Value M :=
  match nth .absent kids i with
  | .absent => .absent
  | k => .node t k

theorem kidArgs_nth (t : Ref) (kids : List ParseNode) : ∀ (is : List Nat) (x : Nat) (rest : List (Value M)), x < is.length →
    nth .absent (kidArgs t kids is ++ rest) x = kidArg t kids (nth 0 is x)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: is, x + 1, rest, h => kidArgs_nth t kids is x rest (Nat.lt_of_succ_lt_succ h)

theorem kidArg_present {t : Ref} {kids : List ParseNode} {i : Nat} (h : (nth .absent kids i).present = true) : kidArg (M := M) t kids i = .node t (nth .absent kids i) := by
  unfold kidArg; split
  · next he => rw [he] at h; cases h
  · rfl

theorem kidArg_absent {t : Ref} {kids : List ParseNode} {i : Nat} (h : (nth .absent kids i).present = false) : kidArg (M := M) t kids i = .absent := by
  unfold kidArg; split
  · rfl
  · next hne => cases hn : nth .absent kids i with
    | absent => exact absurd hn hne
    | _ => rw [hn] at h; cases h

theorem nth_pad : ∀ (vs : List (Value M)) (n x : Nat), nth .absent (initialLocals.pad vs n) x = nth .absent vs x
  | [], n, x => by
    show nth .absent (List.replicate n (Val.absent : Value M)) x = _
    rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | v :: vs, n, 0 => rfl
  | v :: vs, n, x + 1 => nth_pad vs (n - 1) x

theorem le_pad : ∀ (vs : List (Value M)) (n : Nat), n ≤ (initialLocals.pad vs n).length
  | [], n => by simp [initialLocals.pad]
  | v :: vs, n => by
    show n ≤ (initialLocals.pad vs (n - 1)).length + 1
    have := le_pad vs (n - 1); omega

theorem local?_start (vs : List (Value M)) (n x : Nat) : local? (initialLocals vs n) x = nth .absent vs x := nth_pad vs n x

theorem nth_append_length (vs : List (Value M)) (w : Value M) (rest : List (Value M)) : nth .absent (vs ++ w :: rest) vs.length = w := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ih

theorem bind_optional : ∀ (vs : List (Value M)) (ps : List Notation.ParamMode) (rest : List (Value M)) (σ : M.Store), bindArgs false ps rest σ = .ok rest σ →
    bindArgs false (List.replicate vs.length .optional ++ ps) (vs ++ rest) σ = .ok (vs ++ rest) σ
  | [], _, _, _, h => h
  | v :: vs, ps, rest, σ, h => by
    show prependTo v (bindArgs false (List.replicate vs.length .optional ++ ps) (vs ++ rest) σ) = _
    rw [bind_optional vs ps rest σ h]; rfl

/-- A rule takes the node, its children and the argument as they are. -/
theorem bind_rule (t : Ref) (n : ParseNode) (is : List Nat) (b : Bool) (v : Value M) (size : Nat) (σ : M.Store) :
    bindArgs false (Places.params ⟨is.length, b, size⟩) (.node t n :: kidArgs t n.kids is ++ argOf b v) σ = .ok (.node t n :: kidArgs t n.kids is ++ argOf b v) σ := by
  have on : ∀ ps rest, bindArgs false ps rest σ = .ok rest σ →
      bindArgs false (.required :: (List.replicate is.length .optional ++ ps)) (.node t n :: (kidArgs t n.kids is ++ rest)) σ =
        .ok (.node t n :: (kidArgs t n.kids is ++ rest)) σ := by
    intro ps rest h
    have := bind_optional (kidArgs (M := M) t n.kids is) ps rest σ h
    rw [kidArgs_length] at this
    exact congrArg (prependTo (.node t n)) this
  cases b with
  | true => exact on [.required] [v] rfl
  | false => exact on [] [] rfl

/-- The locals of a rule that is asked about a node. The others can have anything. -/
structure At (p : Places) (t : Ref) (n : ParseNode) (is : List Nat) (v : Value M) (L : Locals M) : Prop where
  size : p.size ≤ L.size
  node : local? L 0 = .node t n
  child : ∀ x, 1 ≤ x → x ≤ p.kids → local? L x = kidArg t n.kids (nth 0 is (x - 1))
  argument : p.hasArgument = true → local? L p.argument = v

theorem At.start (t : Ref) (n : ParseNode) (is : List Nat) (b : Bool) (v : Value M) (size : Nat) :
    At ⟨is.length, b, size⟩ t n is v (initialLocals (.node t n :: kidArgs t n.kids is ++ argOf b v) size) where
  size := le_pad _ size
  node := rfl
  child x h1 h2 := by
    rw [local?_start]
    match x, h1 with
    | x + 1, _ => exact kidArgs_nth t n.kids is x _ h2
  argument h := by
    rw [local?_start]
    cases h
    show nth .absent (kidArgs t n.kids is ++ [v]) is.length = v
    have := nth_append_length (kidArgs t n.kids is) v []
    rwa [kidArgs_length] at this

section
variable {p : Places} {t : Ref} {n : ParseNode} {is : List Nat} {v : Value M} {L : Locals M}

theorem isFree_iff {x : Nat} (h : p.isFree x = true) : x < p.size ∧ p.kids < x ∧ (p.hasArgument = true → p.argument ≠ x) := by
  unfold Places.isFree at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold Places.argument at *
  split at h2
  · rw [Nat.blt_eq] at h2; exact ⟨h1, by omega, fun _ => by omega⟩
  · next hb => rw [Nat.ble_eq] at h2; exact ⟨h1, by omega, fun h => by rw [hb] at h; cases h⟩

/-- A local without a value at the start can get one. -/
theorem At.set (h : At p t n is v L) {x : Nat} (hx : p.isFree x = true) (w : Value M) : At p t n is v (setLocal L x w) := by
  obtain ⟨h1, h2, h3⟩ := isFree_iff hx
  exact ⟨by rw [size_setLocal]; exact h.size, (local?_apart _ (by omega)).trans h.node, fun y a b => (local?_apart _ (by omega)).trans (h.child y a b),
    fun ha => (local?_apart _ (fun e => h3 ha e.symm)).trans (h.argument ha)⟩

theorem At.get (h : At p t n is v L) {x : Nat} (hx : p.isFree x = true) (w : Value M) : local? (setLocal L x w) x = w :=
  local?_same _ (Nat.lt_of_lt_of_le (isFree_iff hx).1 h.size)
end

/-! ## Asking -/

/-- What an operation that answers yes or no says of a node. `v` is its argument, if it has one. -/
def Says (P : Machine.Program) (H : HostOps M) (t : Ref) (v : Value M) (op : Name) (hasArgument : Bool) (n : ParseNode) (b : Bool) : Prop :=
  ∀ σ : M.Store, DoesWith P H σ op t n (argOf hasArgument v) fun w _ => w = .bool b

/-- What a function knows of some nodes is what operations say of them. -/
def Right (P : Machine.Program) (H : HostOps M) (t : Ref) (v : Value M) (asks : Name → Bool → ParseNode → Option Bool) : Prop :=
  ∀ op hasArgument n b, asks op hasArgument n = some b → Says P H t v op hasArgument n b

theorem Says.isNode {t : Ref} {v : Value M} {op : Name} {b c : Bool} {n : ParseNode} (h : Says P H t v op b n c) : n.present = true := by
  obtain ⟨_, table, r, n', q, vs, _, hf, _⟩ := h M.empty
  cases n with
  | node => rfl
  | absent => unfold findRule at hf; cases hf
  | term => unfold findRule at hf; cases hf

section
variable {p : Places} {t : Ref} {n : ParseNode} {is : List Nat} {v : Value M} {L : Locals M} {a : AlgId} {pc : Nat} {at_ : Notation.StepPath} {Q : Value M → M.Store → Prop}

theorem question_child {op : Name} {args : List Exp} {q : Question} (h : p.question op args = some q) :
    1 ≤ q.child ∧ q.child ≤ p.kids ∧ q.op = op ∧ q.optional = false := by
  unfold Places.question at h
  split at h
  · split at h
    · next hb => cases h; simp only [Bool.and_eq_true, Nat.ble_eq] at hb; exact ⟨hb.1, hb.2, rfl, rfl⟩
    · cases h
  · split at h
    · next hb => cases h; simp only [Bool.and_eq_true, Nat.ble_eq] at hb; exact ⟨hb.1.1.1, hb.1.1.2, rfl, rfl⟩
    · cases h
  · cases h

/-- The arguments of a call are the child that it is about, and the argument of the rule. -/
theorem question_args {op : Name} {args : List Exp} {q : Question} (h : p.question op args = some q) (hL : At p t n is v L) (E : Env M) {k : ParseNode}
    (hk : kidArg (M := M) t n.kids (nth 0 is (q.child - 1)) = .node t k) : evalArgs E L args σ = .ok (.node t k :: argOf q.passes v) σ := by
  unfold Places.question at h
  split at h
  · split at h
    · next hb =>
      cases h
      simp only [Bool.and_eq_true, Nat.ble_eq] at hb
      show prependTo (local? L _) (.ok [] σ) = _
      rw [hL.child _ hb.1 hb.2, hk]; rfl
    · cases h
  · split at h
    · next hb =>
      cases h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hb
      obtain ⟨⟨⟨h1, h2⟩, rfl⟩, ha⟩ := hb
      show prependTo (local? L _) (prependTo (local? L p.argument) (.ok [] σ)) = _
      rw [hL.child _ h1 h2, hk, hL.argument ha]; rfl
    · cases h
  · cases h

/-- A step that asks a question of a child that is there: its answer is in the local `d`. -/
theorem Returns.question {d : Nat} {op : Name} {args : List Exp} {q : Question} {b : Bool} (hf : fetch P a pc = some ⟨at_, .call d (.sdo op) args⟩)
    (hq : p.question op args = some q) (hL : At p t n is v L) (hs : Says P H t v q.op q.passes (nth .absent n.kids (nth 0 is (q.child - 1))) b)
    (next : ∀ σ', Keeps σ σ' → Returns P H σ' a (pc + 1) (setLocal L d (.bool b)) Q) : Returns P H σ a pc L Q := by
  have hk := kidArg_present (M := M) (t := t) (kids := n.kids) (i := nth 0 is (q.child - 1)) hs.isNode
  obtain ⟨_, _, rfl, _⟩ := question_child hq
  exact .ask hf (fun E => question_args hq hL E hk) (hs σ) fun w σ' hσ e => by subst e; exact next σ' hσ

/-- "If _x_ is *true*", of a local that has a truth value. -/
theorem isTrue {x : Nat} {b : Bool} (h : local? L x = .bool b) (E : Env M) : test E L (.is (.var x) (.lit (.bool true))) σ = .ok b σ := by
  show aboutAll areSame (andThen _ (readLocal (local? L x) σ)) = _
  rw [h]
  show Res.ok (b == true) σ = _
  cases b <;> rfl

theorem says_ret {b : Bool} (hf : fetch P a pc = some ⟨at_, .ret (.lit (.bool b))⟩) : Returns P H σ a pc L fun w _ => w = .bool b :=
  .ret hf (fun _ => rfl) (.refl _) rfl

/-- "If _x_ is *true*, return `r`", when it is. -/
theorem Returns.stops {x : Nat} {r : Bool} {at' : Notation.StepPath} (hf : fetch P a pc = some ⟨at_, .branch (.is (.var x) (.lit (.bool true))) 1⟩)
    (hr : fetch P a (pc + 1) = some ⟨at', .ret (.lit (.bool r))⟩) (h : local? L x = .bool true) : Returns P H σ a pc L fun w _ => w = .bool r :=
  .yes hf (isTrue h) (says_ret hr)

theorem Returns.goesOn {x : Nat} (hf : fetch P a pc = some ⟨at_, .branch (.is (.var x) (.lit (.bool true))) 1⟩) (h : local? L x = .bool false)
    (next : Returns P H σ a (pc + 2) L Q) : Returns P H σ a pc L Q := .no hf (isTrue h) next

theorem retLocal {x : Nat} {b : Bool} (hf : fetch P a pc = some ⟨at_, .ret (.var x)⟩) (h : local? L x = .bool b) : Returns P H σ a pc L fun w _ => w = .bool b :=
  .ret hf (fun E => by show readLocal (local? L x) σ = _; rw [h]; rfl) (.refl _) rfl

/-- "If |X| is present". -/
theorem isThere_child (hL : At p t n is v L) {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ p.kids) (E : Env M) :
    test E L (.isPresent (.var x)) σ = .ok (nth .absent n.kids (nth 0 is (x - 1))).present σ := by
  show aboutAll onePresent (prependTo (local? L x) (.ok [] σ)) = _
  rw [hL.child x h1 h2]
  cases hp : (nth .absent n.kids (nth 0 is (x - 1))).present with
  | true => rw [kidArg_present hp]; show Res.ok _ σ = _; rw [show isPresent (.node t (nth .absent n.kids (nth 0 is (x - 1))) : Value M) = true from hp]
  | false => rw [kidArg_absent hp]; rfl
end

/-! ## What each form says -/

/-- The child that a question is about, when a rule has the children `is`. -/
def childAt (n : ParseNode) (is : List Nat) (q : Question) : ParseNode := nth .absent n.kids (nth 0 is (q.child - 1))

/-- The answer to one question of a rule. One about a child that isn't there is no, when the child may be missing. -/
def Answered (P : Machine.Program) (H : HostOps M) (t : Ref) (v : Value M) (is : List Nat) (n : ParseNode) (q : Question) (b : Bool) : Prop :=
  (q.optional = true ∧ (childAt n is q).present = false ∧ b = false) ∨ Says P H t v q.op q.passes (childAt n is q) b

/-- One question after the other, up to the first that is so. -/
def AnyIs (answered : Question → Bool → Prop) : List Question → Bool → Prop
  | [], b => b = false
  | q :: qs, b => (answered q true ∧ b = true) ∨ (answered q false ∧ AnyIs answered qs b)

/-- What a rule of some form says of a node: `b`. -/
def _root_.Ecma.Machine.Form.Is (P : Machine.Program) (H : HostOps M) (t : Ref) (v : Value M) (is : List Nat) (n : ParseNode) : Form → Bool → Prop
  | .says c, b => b = c
  | .isArgument, b => b = isSame (.node t n) v
  | .any qs, b => AnyIs (Answered P H t v is n) qs b
  | .unless q stop q', b =>
    (Says P H t v q.op q.passes (childAt n is q) true ∧ b = true) ∨
      (Says P H t v q.op q.passes (childAt n is q) false ∧
        ((Says P H t v stop false (childAt n is q) true ∧ b = false) ∨
          (Says P H t v stop false (childAt n is q) false ∧ Answered P H t v is n q' b)))
  | .covered nt op, b => ∃ m, (nth .absent n.kids (nth 0 is 0)).covered? nt = some m ∧ Says P H t v op true m b

section
variable {p : Places} {t : Ref} {n : ParseNode} {is : List Nat} {v : Value M} {L : Locals M} {a : AlgId}

theorem Answered.says {q : Question} {b : Bool} (h : Answered P H t v is n q b) (ho : q.optional = false) : Says P H t v q.op q.passes (childAt n is q) b := by
  rcases h with ⟨h, _⟩ | h
  · rw [ho] at h; cases h
  · exact h

/-- The steps `code` stand at `a`. -/
def Stands (P : Machine.Program) (a : AlgId) (code : List Instr) : Prop := ∀ i ins, code[i]? = some ins → ∃ at_, fetch P a i = some ⟨at_, ins⟩

/-- Steps of a form return what the form says. -/
theorem form_returns {code : List Instr} {f : Form} (hc : Stands P a code) (hf : p.form code = some f) (hL : At p t n is v L)
    (hv : ∀ σ : M.Store, readLocal v σ = .ok v σ) {b : Bool} (h : f.Is P H t v is n b) : Returns P H σ a 0 L fun w _ => w = .bool b := by
  unfold Places.form at hf
  split at hf
  -- "Return *false*"
  · next c =>
    cases hf
    obtain ⟨_, h0⟩ := hc 0 _ rfl
    cases (h : b = c)
    exact says_ret h0
  -- "If this is _call_, return *true*. Return *false*."
  · split at hf
    · next hb =>
      cases hf
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩ := hb
      obtain ⟨_, h0⟩ := hc 0 _ rfl
      obtain ⟨_, h1⟩ := hc 1 _ rfl
      obtain ⟨_, h2⟩ := hc 2 _ rfl
      have ht (E : Env M) : test E L (.is (.var 0) (.var p.argument)) σ = .ok (isSame (.node t n) v) σ := by
        show aboutAll areSame (andThen (fun σ => andThen (fun σ => .ok [] σ) (readLocal (local? L p.argument) σ)) (readLocal (local? L 0) σ)) = _
        rw [hL.node, hL.argument ha]
        show aboutAll areSame (prependTo _ (andThen _ (readLocal v σ))) = _
        rw [hv]; rfl
      cases (h : b = _)
      cases hs : isSame (.node t n) v with
      | true => exact .yes h0 (fun E => by rw [ht, hs]) (says_ret h1)
      | false => exact .no h0 (fun E => by rw [ht, hs]) (says_ret h2)
    · cases hf
  -- "Return `op` of |X|."
  · split at hf
    · next q hq hb =>
      cases hf
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨hx, rfl⟩ := hb
      obtain ⟨_, h0⟩ := hc 0 _ rfl
      obtain ⟨_, h1⟩ := hc 1 _ rfl
      have ho := (question_child hq).2.2.2
      have hs : Says P H t v q.op q.passes (childAt n is q) b := by
        rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact h.says ho
        · exact h.says ho
      exact .question h0 hq hL hs fun σ' _ => retLocal h1 (hL.get hx _)
    · cases hf
  -- "If |X| is present, return `op` of |X|. Return *false*."
  · split at hf
    · next q hq =>
      split at hf
      · next hb =>
        cases hf
        simp only [Bool.and_eq_true, Nat.beq_eq] at hb
        obtain ⟨⟨⟨hx, rfl⟩, rfl⟩, rfl⟩ := hb
        obtain ⟨_, h0⟩ := hc 0 _ rfl
        obtain ⟨_, h1⟩ := hc 1 _ rfl
        obtain ⟨_, h2⟩ := hc 2 _ rfl
        obtain ⟨_, h3⟩ := hc 3 _ rfl
        obtain ⟨c1, c2, _, _⟩ := question_child hq
        have h : Answered P H t v is n { q with optional := true } b := by
          rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact h
        rcases h with ⟨_, hn, rfl⟩ | hs
        · exact .no h0 (fun E => by rw [isThere_child hL c1 c2]; exact congrArg (Res.ok · σ) hn) (says_ret h3)
        · refine .yes h0 (fun E => by rw [isThere_child hL c1 c2]; exact congrArg (Res.ok · σ) hs.isNode) ?_
          exact .question h1 hq hL hs fun σ' _ => retLocal h2 (hL.get hx _)
      · cases hf
    · cases hf
  -- "Let _expr_ be the |ParenthesizedExpression| that is covered by |X|. Return `op` of _expr_."
  · split at hf
    · next hb =>
      cases hf
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, rfl⟩, hk⟩, rfl⟩, rfl⟩, ha⟩, rfl⟩ := hb
      obtain ⟨_, h0⟩ := hc 0 _ rfl
      obtain ⟨_, h1⟩ := hc 1 _ rfl
      obtain ⟨_, h2⟩ := hc 2 _ rfl
      obtain ⟨m, hm, hs⟩ := h
      have there : (nth .absent n.kids (nth 0 is 0)).present = true := by
        cases hn : nth .absent n.kids (nth 0 is 0) with
        | absent => rw [hn] at hm; cases hm
        | _ => rfl
      refine .eval h0 (v := .node t m) (fun E => ?_) (.refl _) ?_
      · show runPrim .covered E (andThen _ (.ok (.enum _) σ)) = _
        show runPrim .covered E (prependTo _ (prependTo (local? L 1) (.ok [] σ))) = _
        rw [hL.child 1 (Nat.le_refl 1) hk, kidArg_present there]
        show (match (nth .absent n.kids (nth 0 is 0)).covered? _ with | some n => Prim.pure (.node t n) σ | none => _) = _
        rw [hm]; rfl
      · refine .ask h1 (n := m) (more := argOf true v) (fun E => ?_) (hs σ) fun w σ' _ e => ?_
        · show prependTo (local? _ _) (prependTo (local? _ p.argument) (.ok [] σ)) = _
          rw [hL.get hx, (hL.set hx _).argument ha]; rfl
        · subst e; exact retLocal h2 ((hL.set hx _).get hy _)
    · cases hf
  -- "If `op` of |X| is *true*, return *true*. Return `op` of |Y|."
  · split at hf
    · next q r hq hr hb =>
      cases hf
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨hx, hy⟩, rfl⟩, rfl⟩, rfl⟩ := hb
      obtain ⟨_, h0⟩ := hc 0 _ rfl
      obtain ⟨_, h1⟩ := hc 1 _ rfl
      obtain ⟨_, h2⟩ := hc 2 _ rfl
      obtain ⟨_, h3⟩ := hc 3 _ rfl
      obtain ⟨_, h4⟩ := hc 4 _ rfl
      have oq := (question_child hq).2.2.2
      have or := (question_child hr).2.2.2
      rcases h with ⟨h, rfl⟩ | ⟨h, h'⟩
      · exact .question h0 hq hL (h.says oq) fun σ' _ => .stops h1 h2 (hL.get hx _)
      · have hs : Says P H t v r.op r.passes (childAt n is r) b := by
          rcases h' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact h.says or
        refine .question h0 hq hL (h.says oq) fun σ' _ => .goesOn h1 (hL.get hx _) ?_
        exact .question h3 hr (hL.set hx _) hs fun σ'' _ => retLocal h4 ((hL.set hx _).get hy _)
    · cases hf
  -- the same with "Return *false*." at the end
  · split at hf
    · next q r hq hr hb =>
      cases hf
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨⟨hx, hy⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
      obtain ⟨_, h0⟩ := hc 0 _ rfl
      obtain ⟨_, h1⟩ := hc 1 _ rfl
      obtain ⟨_, h2⟩ := hc 2 _ rfl
      obtain ⟨_, h3⟩ := hc 3 _ rfl
      obtain ⟨_, h4⟩ := hc 4 _ rfl
      obtain ⟨_, h5⟩ := hc 5 _ rfl
      obtain ⟨_, h6⟩ := hc 6 _ rfl
      have oq := (question_child hq).2.2.2
      have or := (question_child hr).2.2.2
      rcases h with ⟨h, rfl⟩ | ⟨h, h'⟩
      · exact .question h0 hq hL (h.says oq) fun σ' _ => .stops h1 h2 (hL.get hx _)
      · refine .question h0 hq hL (h.says oq) fun σ' _ => .goesOn h1 (hL.get hx _) ?_
        rcases h' with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact .question h3 hr (hL.set hx _) (h.says or) fun σ'' _ => .stops h4 h5 ((hL.set hx _).get hy _)
        · exact .question h3 hr (hL.set hx _) (h.says or) fun σ'' _ => .goesOn h4 ((hL.set hx _).get hy _) (says_ret h6)
    · cases hf
  -- the same with "If `stop` of |X| is *true*, return *false*." between them
  · split at hf
    · next q r hq hr =>
      split at hf
      · next hb =>
        cases hf
        simp only [Bool.and_eq_true, Nat.beq_eq] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
        obtain ⟨_, h0⟩ := hc 0 _ rfl
        obtain ⟨_, h1⟩ := hc 1 _ rfl
        obtain ⟨_, h2⟩ := hc 2 _ rfl
        obtain ⟨_, h3⟩ := hc 3 _ rfl
        obtain ⟨_, h4⟩ := hc 4 _ rfl
        obtain ⟨_, h5⟩ := hc 5 _ rfl
        obtain ⟨_, h6⟩ := hc 6 _ rfl
        obtain ⟨_, h7⟩ := hc 7 _ rfl
        obtain ⟨c1, c2, _, _⟩ := question_child hq
        have or := (question_child hr).2.2.2
        rcases h with ⟨h, rfl⟩ | ⟨h, h'⟩
        · exact .question h0 hq hL h fun σ' _ => .stops h1 h2 (hL.get hx _)
        · refine .question h0 hq hL h fun σ' _ => .goesOn h1 (hL.get hx _) ?_
          have hL' := hL.set hx (.bool false)
          have hk := kidArg_present (M := M) (t := t) (kids := n.kids) (i := nth 0 is (q.child - 1)) h.isNode
          have args {L' : Locals M} (hL' : At p t n is v L') (E : Env M) : evalArgs E L' [.var q.child] σ' = .ok (.node t (childAt n is q) :: argOf false v) σ' := by
            show prependTo (local? L' q.child) (.ok [] σ') = _
            rw [hL'.child _ c1 c2]; exact congrArg (prependTo · (.ok [] σ')) hk
          rcases h' with ⟨h, rfl⟩ | ⟨h, h'⟩
          · exact .ask h3 (args hL') (h σ') fun w σ'' _ e => by subst e; exact .stops h4 h5 (hL'.get hy _)
          · refine .ask h3 (args hL') (h σ') fun w σ'' _ e => ?_
            subst e
            refine .goesOn h4 (hL'.get hy _) ?_
            exact .question h6 hr (hL'.set hy _) (h'.says or) fun σ₃ _ => retLocal h7 ((hL'.set hy _).get hz _)
      · cases hf
    · cases hf
  -- "Let _has_ be *false*. If the first |X| is present, set _has_ to `op` of the first |X|. …"
  · split at hf
    · next q r w hq hr hw =>
      split at hf
      · next hb =>
        cases hf
        simp only [Bool.and_eq_true, Nat.beq_eq] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
        obtain ⟨_, h0⟩ := hc 0 _ rfl
        obtain ⟨_, h1⟩ := hc 1 _ rfl
        obtain ⟨_, h2⟩ := hc 2 _ rfl
        obtain ⟨_, h3⟩ := hc 3 _ rfl
        obtain ⟨_, h4⟩ := hc 4 _ rfl
        obtain ⟨_, h5⟩ := hc 5 _ rfl
        obtain ⟨_, h6⟩ := hc 6 _ rfl
        obtain ⟨_, h7⟩ := hc 7 _ rfl
        obtain ⟨_, h8⟩ := hc 8 _ rfl
        obtain ⟨_, h9⟩ := hc 9 _ rfl
        obtain ⟨_, h10⟩ := hc 10 _ rfl
        obtain ⟨c1, c2, _, _⟩ := question_child hq
        obtain ⟨d1, d2, _, _⟩ := question_child hw
        have or := (question_child hr).2.2.2
        refine .eval h0 (v := .bool false) (fun E => rfl) (.refl _) ?_
        have hL' := hL.set hx (.bool false)
        -- what comes after the first question
        have second {L' : Locals M} {σ' : M.Store} (hL' : At p t n is v L')
            (hs : ∀ x, p.isFree x = true → (∃ at_, fetch P a 3 = some ⟨at_, .branch (.is (.var x) (.lit (.bool true))) 1⟩) → local? L' x = .bool false) {b : Bool}
            (h : AnyIs (Answered P H t v is n) [r, { w with optional := true }] b) : Returns P H σ' a 3 L' fun w _ => w = .bool b := by
          refine .goesOn h3 (hs _ hx ⟨_, h3⟩) ?_
          rcases h with ⟨h, rfl⟩ | ⟨h, h'⟩
          · exact .question h5 hr hL' (h.says or) fun σ'' _ => .stops h6 h7 (hL'.get hx _)
          · refine .question h5 hr hL' (h.says or) fun σ'' _ => .goesOn h6 (hL'.get hx _) ?_
            have hL₂ := hL'.set hx (.bool false)
            have h' : Answered P H t v is n { w with optional := true } b := by
              rcases h' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact h
            rcases h' with ⟨_, hn, rfl⟩ | hs
            · exact .no h8 (fun E => by rw [isThere_child hL₂ d1 d2]; exact congrArg (Res.ok · σ'') hn) (retLocal h10 (hL'.get hx _))
            · refine .yes h8 (fun E => by rw [isThere_child hL₂ d1 d2]; exact congrArg (Res.ok · σ'') hs.isNode) ?_
              exact .question h9 hw hL₂ hs fun σ₃ _ => retLocal h10 (hL₂.get hx _)
        rcases h with ⟨h, rfl⟩ | ⟨h, h'⟩
        · rcases h with ⟨_, _, h⟩ | hs
          · cases h
          · refine .yes h1 (fun E => by rw [isThere_child hL' c1 c2]; exact congrArg (Res.ok · σ) hs.isNode) ?_
            exact .question h2 hq hL' hs fun σ' _ => .stops h3 h4 (hL'.get hx _)
        · rcases h with ⟨_, hn, _⟩ | hs
          · exact .no h1 (fun E => by rw [isThere_child hL' c1 c2]; exact congrArg (Res.ok · σ) hn)
              (second hL' (fun x _ ⟨_, e⟩ => by rw [h3] at e; cases e; exact hL.get hx _) h')
          · refine .yes h1 (fun E => by rw [isThere_child hL' c1 c2]; exact congrArg (Res.ok · σ) hs.isNode) ?_
            exact .question h2 hq hL' hs fun σ' _ => second (hL'.set hx _) (fun x _ ⟨_, e⟩ => by rw [h3] at e; cases e; exact hL'.get hx _) h'
      · cases hf
    · cases hf
  · cases hf
end

/-! ## What the function reads -/

theorem stands_of {q : Proc} {a : AlgId} (hd : P.def? a = some (.proc q)) : Stands P a (q.code.toList.map (·.instr)) := fun i ins h => by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨at_, ins'⟩, hl, rfl⟩ := h
  refine ⟨at_, ?_⟩
  unfold fetch
  rw [hd]
  show nth? q.code.toList i = _
  rw [nth?_eq, hl]

/-- What the function reads in `P₀` is in `P`: the same rules, and the same steps where they are read. A program with shortcuts and the one without them are such a pair. -/
structure Reads (P₀ P : Machine.Program) : Prop where
  sdos : P.sdos = P₀.sdos
  defs : ∀ a q, P₀.def? a = some (.proc q) → q.shortcut = none → P.def? a = some (.proc q)

theorem reads_plain (P : Machine.Program) : Reads P P.plain where
  sdos := rfl
  defs a q h hs := by
    rw [def?_plain, h]
    show some (Def.proc { q with shortcut := none }) = _
    rw [← hs]

section
variable {P₀ : Machine.Program} (reads : Reads P₀ P)
include reads

/-- A rule whose form is known does what the form says. -/
theorem rule_says {op : Name} {hasArgument : Bool} {n n' : ParseNode} {table : SdoTable} {r : Rule} {f : Form} {t : Ref} {v : Value M} {b : Bool}
    (he : Nat.beq op n%"Evaluation" = false) (ht : P₀.sdos.find? op = some table) (hr : findRule table n = some (r, n')) (hf : formOf P₀ r hasArgument = some f)
    (hv : ∀ σ : M.Store, readLocal v σ = .ok v σ) (h : f.Is P H t v r.kids n' b) : Says P H t v op hasArgument n b := by
  unfold formOf at hf
  split at hf
  · next q hd =>
    simp only at hf
    split at hf
    · next hb =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Option.isNone_iff_eq_none, beq_iff_eq] at hb
      obtain ⟨⟨hs, hp⟩, hid⟩ := hb
      intro σ
      have hd := reads.defs _ _ hd hs
      refine ⟨he, table, r, n', q, .node t n' :: kidArgs t n'.kids r.kids ++ argOf hasArgument v, by rw [reads.sdos]; exact ht, hr, hd, ?_, hs, ?_⟩
      · rw [hp]; exact bind_rule t n' r.kids hasArgument v q.size σ
      · rw [hid]
        exact form_returns (stands_of hd) hf (At.start t n' r.kids hasArgument v q.size) hv h
    · cases hf
  · cases hf
end

/-- An operation that says something of a node is not Evaluation. -/
theorem Says.notEvaluation {t : Ref} {v : Value M} {op : Name} {b c : Bool} {n : ParseNode} (h : Says P H t v op b n c) : Nat.beq op n%"Evaluation" = false := (h M.empty).1

section
variable {t : Ref} {v : Value M} {asks : Name → Bool → ParseNode → Option Bool} (ha : Right P H t v asks)
include ha

theorem answer_is {q : Question} {r : Rule} {n : ParseNode} {b : Bool} (h : q.answer asks r n.kids = some b) : Answered P H t v r.kids n q b := by
  unfold Question.answer at h
  simp only at h
  split at h
  · next hb =>
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact .inl ⟨hb.1, hb.2, rfl⟩
  · exact .inr (ha _ _ _ _ h)

theorem any_is {r : Rule} {n : ParseNode} : ∀ {qs : List Question} {b : Bool}, anyIsSo (Question.answer asks r n.kids) qs = some b → AnyIs (Answered P H t v r.kids n) qs b
  | [], b, h => by cases h; rfl
  | q :: qs, b, h => by
    unfold anyIsSo at h
    split at h
    · next hq => cases h; exact .inl ⟨answer_is ha hq, rfl⟩
    · next hq => exact .inr ⟨answer_is ha hq, any_is h⟩
    · cases h

/-- What is known of a list of statements is so. -/
def BothAre (P : Machine.Program) (H : HostOps M) (t : Ref) (v : Value M) (op stop : Name) (n : ParseNode) : OfList → Prop
  | .yes => Says P H t v op true n true
  | .stops => Says P H t v op true n false ∧ Says P H t v stop false n true
  | .no => Says P H t v op true n false ∧ Says P H t v stop false n false

theorem apart_is {op stop : Name} {n : ParseNode} {o : OfList} (h : bothApart asks op stop n = some o) : BothAre P H t v op stop n o := by
  unfold bothApart at h
  split at h
  · next h1 => cases h; exact ha _ _ _ _ h1
  · next h1 =>
    split at h
    · next h2 => cases h; exact ⟨ha _ _ _ _ h1, ha _ _ _ _ h2⟩
    · next h2 => cases h; exact ⟨ha _ _ _ _ h1, ha _ _ _ _ h2⟩
    · cases h
  · cases h

/-- §15.10.2, §14.2.1: the two questions of a list of statements, asked together, are what the two rules return. -/
theorem list_is {P₀ : Machine.Program} (reads : Reads P₀ P) {op stop : Name} (hv : ∀ σ : M.Store, readLocal v σ = .ok v σ) :
    ∀ (fuel : Nat) (n : ParseNode) (o : OfList), bothOfList P₀ asks op stop fuel n = some o → BothAre P H t v op stop n o
  | 0, _, _, h => by unfold bothOfList at h; cases h
  | fuel + 1, .node i a p s x y ks cs, o, h => by
    unfold bothOfList at h
    split at h
    · next r q q' r' s' hs =>
      unfold sameList at hs
      split at hs
      · next table table' ht ht' =>
        split at hs
        · next r₀ r₀' hr hr' =>
          split at hs
          · next q₀ stop' q₀' u u' hf hf' =>
            split at hs
            · next hb =>
              cases hs
              simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hb
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hb
              have found : findRule table (.node i a p s x y ks cs) = some (r, .node i a p s x y ks cs) := by unfold findRule; rw [hr]
              have found' : findRule table' (.node i a p s x y ks cs) = some (r', .node i a p s x y ks cs) := by unfold findRule; rw [hr']
              have same : childAt (.node i a p s x y ks cs) r'.kids u = childAt (.node i a p s x y ks cs) r.kids q := by unfold childAt; rw [h12]
              have own (he : Nat.beq op n%"Evaluation" = false) {b : Bool} (h : Form.Is P H t v r.kids (.node i a p s x y ks cs) (.unless q stop' q') b) :
                  Says P H t v op true (.node i a p s x y ks cs) b :=
                rule_says reads he ht found hf hv h
              have other (he' : Nat.beq stop n%"Evaluation" = false) {b : Bool} (h : Form.Is P H t v r'.kids (.node i a p s x y ks cs) (.any [u, s']) b) :
                  Says P H t v stop false (.node i a p s x y ks cs) b :=
                rule_says reads he' ht' found' hf' hv h
              -- what is known of the list in front of the last item
              have front : ∀ {o}, bothOfList P₀ asks op stop fuel (q.childOf r ks) = some o → BothAre P H t v op stop (childAt (.node i a p s x y ks cs) r.kids q) o :=
                fun h => list_is reads hv fuel _ _ h
              split at h
              · next hq =>
                obtain ⟨f1, f2⟩ := front hq
                have no1 : Says P H t v q.op q.passes (childAt (.node i a p s x y ks cs) r.kids q) false := by rw [h1, h2]; exact f1
                have no2 : Says P H t v stop' false (childAt (.node i a p s x y ks cs) r.kids q) false := by rw [h4]; exact f2
                have no3 : Answered P H t v r'.kids (.node i a p s x y ks cs) u false := .inr (by rw [h7, h8, same]; exact f2)
                split at h
                · next hl =>
                  cases h
                  exact own f1.notEvaluation (.inr ⟨no1, .inr ⟨no2, .inr (by rw [h5]; exact ha _ _ _ _ hl)⟩⟩)
                · next hl =>
                  have first := own f1.notEvaluation (b := false) (.inr ⟨no1, .inr ⟨no2, .inr (by rw [h5]; exact ha _ _ _ _ hl)⟩⟩)
                  split at h
                  · next hl' => cases h; exact ⟨first, other f2.notEvaluation (.inr ⟨no3, .inl ⟨.inr (by rw [h10]; exact ha _ _ _ _ hl'), rfl⟩⟩)⟩
                  · next hl' => cases h; exact ⟨first, other f2.notEvaluation (.inr ⟨no3, .inr ⟨.inr (by rw [h10]; exact ha _ _ _ _ hl'), rfl⟩⟩)⟩
                  · cases h
                · cases h
              · next hq =>
                cases h
                obtain ⟨f1, f2⟩ := front hq
                exact ⟨own f1.notEvaluation (.inr ⟨by rw [h1, h2]; exact f1, .inl ⟨by rw [h4]; exact f2, rfl⟩⟩),
                  other f2.notEvaluation (.inl ⟨.inr (by rw [h7, h8, same]; exact f2), rfl⟩)⟩
              · next hq =>
                cases h
                have f := front hq
                exact own f.notEvaluation (.inl ⟨by rw [h1, h2]; exact f, rfl⟩)
              · cases h
            · cases hs
          · cases hs
        · cases hs
      · cases hs
    · exact apart_is ha h
  | _ + 1, .absent, _, h | _ + 1, .term _ _, _, h => by unfold bothOfList at h; cases h
end

/-- §15.10.2: what `saysOf` has is what the rules of the operation return. -/
theorem saysOf_right {P₀ : Machine.Program} (reads : Reads P₀ P) (t t' : Ref) (is : ParseNode) (hsame : t' = t) :
    ∀ (fuel : Nat), Right P H t (.node t' is) (saysOf P₀ is.id fuel)
  | 0 => fun _ _ _ _ h => by unfold saysOf at h; cases h
  | fuel + 1 => fun op hasArgument n b h => by
    have ih := saysOf_right reads t t' is hsame fuel
    have hv : ∀ σ : M.Store, readLocal (.node t' is) σ = .ok (.node t' is) σ := fun _ => rfl
    unfold saysOf at h
    split at h
    · next table he ht =>
      split at h
      · next r n' hr =>
        split at h
        · next hf => cases h; exact rule_says reads he ht hr hf hv rfl
        · next hf =>
          cases h
          refine rule_says reads he ht hr hf hv ?_
          show Nat.beq n'.id is.id = (Nat.beq t t' && Nat.beq n'.id is.id)
          rw [hsame, Nat.beq_refl]; rfl
        · next hf => exact rule_says reads he ht hr hf hv (any_is ih h)
        · next q stop q' hf =>
          split at h
          · next hb =>
            rw [Bool.and_eq_true, Bool.not_eq_true'] at hb
            split at h
            · next hl => cases h; exact rule_says reads he ht hr hf hv (.inl ⟨by rw [hb.1]; exact (list_is ih reads hv fuel _ _ hl : BothAre ..), rfl⟩)
            · next hl =>
              cases h
              obtain ⟨h1, h2⟩ : _ ∧ _ := list_is ih reads hv fuel _ _ hl
              exact rule_says reads he ht hr hf hv (.inr ⟨by rw [hb.1]; exact h1, .inl ⟨h2, rfl⟩⟩)
            · next hl =>
              obtain ⟨h1, h2⟩ : _ ∧ _ := list_is ih reads hv fuel _ _ hl
              exact rule_says reads he ht hr hf hv (.inr ⟨by rw [hb.1]; exact h1, .inr ⟨h2, answer_is ih h⟩⟩)
            · cases h
          · cases h
        · next nt op' hf =>
          split at h
          · next m hm => exact rule_says reads he ht hr hf hv ⟨m, hm, ih _ _ _ _ h⟩
          · cases h
        · cases h
      · cases h
    · cases h

/-! ## IsInTailPosition (§15.10.1) -/

/-- A program has the steps of ES2026 for IsInTailPosition and IsStrict, and no shortcut for them. HasCallInTailPosition can be that of another text. -/
def HasTails (P : Machine.Program) : Prop := ∀ a ∈ tailing, P.def? a = (Es2026.def? a).map Def.plain

theorem newNames {nts : List Name} {vs : List (Value M)} (h : vs = nts.map .enum) (σ : M.Store) :
    ∃ r σ', Prim.newList vs σ = .ok (.list r) σ' ∧ Keeps σ σ' ∧ Prim.names (M.elems σ' r) = some nts := by
  obtain ⟨r, σ', he, hl⟩ := newList_makes σ vs
  refine ⟨r, σ', he, .list hl, ?_⟩
  rw [(IsList.of hl).2, h]
  have : ∀ nts : List Name, Prim.names (nts.map (Val.enum : Name → Value M)) = some nts := by
    intro nts
    induction nts with
    | nil => rfl
    | cons x xs ih => show (match Prim.names (xs.map Val.enum) with | some xs => some (x :: xs) | none => none) = _; rw [ih]
  exact this nts

theorem around_keeps {t : Ref} {n : ParseNode} {ns : List ParseNode} (h : Prim.around σ t n = some ns) (hk : Keeps σ σ') : Prim.around σ' t n = some ns := by
  unfold Prim.around at h ⊢
  split at h
  · next hr => rw [hk.field hr nofun]; exact h
  · cases h

section
variable {t : Ref} {n : ParseNode}

/-- The List of |FunctionBody|, |ConciseBody| and |AsyncConciseBody| that two of the steps make. -/
def bodyList : Exp := .list [.lit (.nonterminal n%"FunctionBody"), .lit (.nonterminal n%"ConciseBody"), .lit (.nonterminal n%"AsyncConciseBody")]

theorem bodies_made (σ : M.Store) : ∃ r σ', (∀ (E : Env M) (L : Locals M), eval E L bodyList σ = .ok (.list r) σ') ∧ Keeps σ σ' ∧
    Prim.names (M.elems σ' r) = some bodies := by
  obtain ⟨r, σ', he, hk, hn⟩ := newNames (M := M) (nts := bodies) rfl σ
  exact ⟨r, σ', fun E L => he, hk, hn⟩

/-- "If _call_ is not contained within a |FunctionBody|, a |ConciseBody|, or an |AsyncConciseBody|". -/
theorem isContained {L : Locals M} {x : Nat} {ns : List ParseNode} (hx : local? L x = .node t n) (ha : Prim.around σ t n = some ns) :
    ∃ σ', Keeps σ σ' ∧ ∀ E : Env M, test E L (.not (.pred .isContainedWithin [.var x, bodyList])) σ = .ok (!ns.any (·.isInstanceOfAny bodies)) σ' := by
  obtain ⟨r, σ', he, hk, hn⟩ := bodies_made (M := M) σ
  refine ⟨σ', hk, fun E => ?_⟩
  show negate (aboutAll (fun vs σ => predicate E σ .isContainedWithin vs) (andThen (fun σ => andThen (fun σ => .ok [] σ) (eval E L bodyList σ))
    (readLocal (local? L x) σ))) = _
  rw [hx]
  show negate (aboutAll _ (prependTo _ (andThen (fun σ => .ok [] σ) (eval E L bodyList σ)))) = _
  rw [he E L]
  show negate (Res.ofExcept σ' (aroundIsAny σ' t n r fun nts ns => ns.any (·.isInstanceOfAny nts))) = _
  unfold aroundIsAny aroundIs
  rw [hn, around_keeps ha hk]; rfl

/-- "Let _body_ be the |FunctionBody|, |ConciseBody|, or |AsyncConciseBody| that most closely contains _call_." -/
theorem closest_is {L : Locals M} {x : Nat} {ns : List ParseNode} {body : ParseNode} (hx : local? L x = .node t n) (ha : Prim.around σ t n = some ns)
    (hb : ns.find? (·.isInstanceOfAny bodies) = some body) :
    ∃ σ', Keeps σ σ' ∧ ∀ E : Env M, eval E L (.prim .closest [bodyList, .var x]) σ = .ok (.node t body) σ' := by
  obtain ⟨r, σ', he, hk, hn⟩ := bodies_made (M := M) σ
  refine ⟨σ', hk, fun E => ?_⟩
  show runPrim .closest E (andThen (fun σ => prependTo (local? L x) (.ok [] σ)) (eval E L bodyList σ)) = _
  rw [he E L, hx]
  show (match Prim.names (M.elems σ' r) with | some nts => Prim.closestOf nts t n σ' | none => _) = _
  rw [hn]
  show Prim.closestOf bodies t n σ' = _
  unfold Prim.closestOf
  rw [around_keeps ha hk]
  show (match ns.find? (·.isInstanceOfAny bodies) with | some k => Prim.pure (.node t k) σ' | none => _) = _
  rw [hb]; rfl

/-- "If _body_ is the |FunctionBody| of a |GeneratorBody|". -/
theorem isBody {L : Locals M} {x : Nat} {outer : List ParseNode} (hx : local? L x = .node t n) (ha : Prim.around σ t n = some outer) (nt : Name) (E : Env M) :
    test E L (.pred .isBodyOf [.var x, .lit (.nonterminal nt)]) σ = .ok (isBodyOf outer nt) σ := by
  show aboutAll (fun vs σ => predicate E σ .isBodyOf vs) (andThen (fun σ => andThen (fun σ => .ok [] σ) (.ok (.enum nt) σ)) (readLocal (local? L x) σ)) = _
  rw [hx]
  show Res.ofExcept σ (aroundIs σ t n _) = _
  unfold aroundIs
  rw [ha]
  cases outer <;> rfl
end

theorem any_of_find {ns : List ParseNode} {f : ParseNode → Bool} : ns.any f = (ns.find? f).isSome := by
  induction ns with
  | nil => rfl
  | cons a as ih =>
    rw [List.any_cons, List.find?_cons, ih]
    cases f a <;> rfl

section
variable (has : HasTails P)
include has

/-- §11.2.2: IsStrict. -/
theorem strict_is (t : Ref) (n : ParseNode) (σ : M.Store) :
    ∃ q, P.def? n%"IsStrict" = some (.proc q) ∧ q.params = [.required] ∧ Calls P H σ q [.node t n] fun w _ => w = .bool n.strict := by
  refine ⟨_, has n%"IsStrict" (by decide), rfl, rfl, ?_⟩
  have at_ := fetch_same (has n%"IsStrict" (by decide))
  cases hs : n.strict with
  | true => exact .yes (at_ 0) (fun E => congrArg (Res.ok · σ) hs) (.ret (at_ 1) (fun E => rfl) (.refl _) rfl)
  | false => exact .no (at_ 0) (fun E => congrArg (Res.ok · σ) hs) (.ret (at_ 2) (fun E => rfl) (.refl _) rfl)

/-- §15.10.1: IsInTailPosition. -/
theorem tail_is {P₀ : Machine.Program} (reads : Reads P₀ P) {σ : M.Store} {t : Ref} {n : ParseNode} {b : Bool} (h : isInTailPosition P₀ σ t n = some b) :
    Returns P H σ n%"IsInTailPosition" 0 (initialLocals [.node t n] 3) fun w _ => w = .bool b := by
  have at_ := fetch_same (has n%"IsInTailPosition" (by decide))
  have no {L : Locals M} {σ : M.Store} {i : Nat} {p : Notation.StepPath} (hf : fetch P n%"IsInTailPosition" i = some ⟨p, .ret (.lit (.bool false))⟩) :
      Returns P H σ n%"IsInTailPosition" i L fun w _ => w = .bool false := .ret hf (fun E => rfl) (.refl _) rfl
  unfold isInTailPosition at h
  obtain ⟨q, hd, hp, strict⟩ := strict_is (H := H) has t n σ
  refine .call (at_ 0) (vs := [.node t n]) (vs' := [.node t n]) (fun E => rfl) hd (by rw [hp]; rfl) strict fun v σ₁ hk₁ e => ?_
  subst e
  split at h
  · next hs => cases h; rw [hs]; exact .yes (at_ 1) (fun E => rfl) (no (at_ 2))
  · next hs =>
    rw [hs]
    refine .no (at_ 1) (fun E => rfl) ?_
    split at h
    · cases h
    · next ns hn =>
      have hn₁ := around_keeps hn hk₁
      obtain ⟨σ₂, hk₂, ht⟩ := isContained (L := setLocal (initialLocals [.node t n] 3) 2 (.bool true)) (x := 0) rfl hn₁
      split at h
      · next hf =>
        cases h
        exact .yes' (at_ 3) (fun E => (ht E).trans (by rw [any_of_find, hf]; rfl)) hk₂ (no (at_ 4))
      · next body hf =>
        refine .no' (at_ 3) (σ' := σ₂) (fun E => (ht E).trans (by rw [any_of_find, hf]; rfl)) hk₂ ?_
        have hn₂ := around_keeps hn₁ hk₂
        obtain ⟨σ₃, hk₃, hc⟩ := closest_is (L := setLocal (initialLocals [.node t n] 3) 2 (.bool true)) (x := 0) rfl hn₂ hf
        refine .eval (at_ 5) (fun E => hc E) hk₃ ?_
        split at h
        · cases h
        · next outer ho =>
          have ho₃ := around_keeps (around_keeps (around_keeps ho hk₁) hk₂) hk₃
          split at h
          · next hb =>
            cases h
            simp only [Bool.or_eq_true] at hb
            cases h1 : isBodyOf outer n%"GeneratorBody" with
            | true => exact .yes (at_ 6) (fun E => by rw [isBody rfl ho₃, h1]) (no (at_ 7))
            | false =>
              refine .no (at_ 6) (fun E => by rw [isBody rfl ho₃, h1]) ?_
              cases h2 : isBodyOf outer n%"AsyncFunctionBody" with
              | true => exact .yes (at_ 8) (fun E => by rw [isBody rfl ho₃, h2]) (no (at_ 9))
              | false =>
                refine .no (at_ 8) (fun E => by rw [isBody rfl ho₃, h2]) ?_
                cases h3 : isBodyOf outer n%"AsyncGeneratorBody" with
                | true => exact .yes (at_ 10) (fun E => by rw [isBody rfl ho₃, h3]) (no (at_ 11))
                | false =>
                  refine .no (at_ 10) (fun E => by rw [isBody rfl ho₃, h3]) ?_
                  rw [h1, h2, h3] at hb
                  have h4 : (body.as? n%"AsyncConciseBody").isSome = true := by simpa using hb
                  exact .yes (at_ 12) (fun E => congrArg (Res.ok · σ₃) h4) (no (at_ 13))
          · next hb =>
            simp only [Bool.or_eq_false_iff] at hb
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
            refine .no (at_ 6) (fun E => by rw [isBody rfl ho₃, h1]) ?_
            refine .no (at_ 8) (fun E => by rw [isBody rfl ho₃, h2]) ?_
            refine .no (at_ 10) (fun E => by rw [isBody rfl ho₃, h3]) ?_
            refine .no (at_ 12) (fun E => congrArg (Res.ok · σ₃) h4) ?_
            refine .ask (at_ 14) (t := t) (n := body) (more := [.node t n]) (fun E => rfl) (saysOf_right (H := H) reads t t n rfl _ _ _ _ _ h σ₃) fun v σ₄ _ e => ?_
            subst e
            exact .ret (at_ 15) (fun E => rfl) (.refl _) rfl
end

/-- spec 011 FR4, spec 002 FR3 (§15.10): where IsInTailPosition has an answer without its steps, the steps return it, whatever the rules of
HasCallInTailPosition are: those of ES2026, or of a later text that asks of a list of statements, too, whether it has a declaration with `using`. -/
theorem tails_are_the_steps {P₀ : Machine.Program} (reads : Reads P₀ P) (has : HasTails P) {cx : List Ref} {ag : Ref} {vs : List (Value M)} (hv : vs.length = 1) {σ σ' : M.Store}
    {v : Value M} (ha : Shortcut.tailPosition.answer P₀ cx ag vs σ = (some v, σ')) : StepsGive P H cx ag σ n%"IsInTailPosition" vs v σ' := by
  match vs, hv with
  | [w], _ =>
    cases w with
    | node t n =>
      have ha : (match isInTailPosition P₀ σ t n with | some b => (some (Val.bool b), σ) | none => (none, σ)) = (some v, σ') := ha
      split at ha
      · next b hb =>
        cases ha
        exact ⟨_, has n%"IsInTailPosition" (by decide), rfl, .imp ((tail_is has reads hb).ends _ _ _) fun w _ ⟨k, e⟩ => by rw [e]; exact .alone rfl k⟩
      · cases ha
    | _ => cases ha

end EcmaEngine.ShortcutCorrect
