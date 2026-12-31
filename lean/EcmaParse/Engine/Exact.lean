import EcmaParse.Engine.Run

/-!
# The engine keeps the right items

`St.Right` says that a state holds exactly the items of `Item`, and `init_right` and `feed_right`
that the engine's states are right. The theorems at the end of the file are what the rest of the
parser uses: a tree the engine returns is the only derivation of its nonterminal over the input so
far (`St.Right.result`), a derivation that exists is returned (`St.Right.result_of_der`), and
`permits` answers what the grammar permits (`St.Right.permits_iff`).
-/

namespace EcmaParse
namespace Engine
theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem mem_pastN {A : Nat} {t : Kid} {θ' : Thread} : ∀ {θs acc : List Thread},
    θ' ∈ pastN A t θs acc ↔
      θ' ∈ acc ∨ ∃ θ ∈ θs, ∃ rest, θ.rest = .n A :: rest ∧ θ' = θ.step rest t := by
  intro θs
  induction θs with
  | nil => simp [pastN]
  | cons θ θs ih =>
    intro acc
    unfold pastN
    split
    · rename_i B rest hr
      by_cases h : A = B
      · subst h
        simp only [Nat.beq_refl, ih, List.mem_cons, exists_eq_or_imp, hr,
          List.cons.injEq, true_and, exists_eq_left']
        grind
      · have : Nat.beq A B = false := beq_false h
        simp only [this, ih, List.mem_cons, exists_eq_or_imp, hr,
          List.cons.injEq, Sym.n.injEq]
        grind
    · rename_i hr
      rw [ih]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | ⟨rest, h, _⟩ | h)
        · exact .inl h
        · exact absurd h (hr A rest)
        · exact .inr h

theorem mem_pastT {a : Nat} {t : Kid} {θ' : Thread} : ∀ {θs acc : List Thread},
    θ' ∈ pastT a t θs acc ↔
      θ' ∈ acc ∨ ∃ θ ∈ θs, ∃ rest, θ.rest = .t a :: rest ∧ θ' = θ.step rest t := by
  intro θs
  induction θs with
  | nil => simp [pastT]
  | cons θ θs ih =>
    intro acc
    unfold pastT
    split
    · rename_i B rest hr
      by_cases h : a = B
      · subst h
        simp only [Nat.beq_refl, ih, List.mem_cons, exists_eq_or_imp, hr,
          List.cons.injEq, true_and, exists_eq_left']
        grind
      · have : Nat.beq a B = false := beq_false h
        simp only [this, ih, List.mem_cons, exists_eq_or_imp, hr,
          List.cons.injEq, Sym.t.injEq]
        grind
    · rename_i hr
      rw [ih]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | ⟨rest, h, _⟩ | h)
        · exact .inl h
        · exact absurd h (hr a rest)
        · exact .inr h

theorem mem_pastFirst {mask org : Nat} {t : Kid} {θ' : Thread} :
    ∀ {qs : List Prod} {acc : List Thread}, θ' ∈ pastFirst mask org t qs acc ↔
      θ' ∈ acc ∨ ∃ q ∈ qs, mask.testBit q.lhs = true ∧
        θ' = (fresh q q.lhs org).step q.rhs.tail t := by
  intro qs
  induction qs with
  | nil => simp [pastFirst]
  | cons q qs ih =>
    intro acc
    unfold pastFirst
    rw [hasBit_eq]
    cases h : mask.testBit q.lhs with
    | true => simp only [ih, h, List.mem_cons, exists_eq_or_imp, true_and]; grind
    | false => simp only [ih, h, Bool.false_eq_true, List.mem_cons, exists_eq_or_imp, false_and, false_or]

theorem mem_start {old i : Nat} {θ' : Thread} :
    ∀ {qs : List Prod} {acc : List Thread}, θ' ∈ start old i qs acc ↔
      θ' ∈ acc ∨ ∃ q ∈ qs, old.testBit q.lhs = false ∧ θ' = fresh q q.lhs i := by
  intro qs
  induction qs with
  | nil => simp [start]
  | cons q qs ih =>
    intro acc
    unfold start
    rw [hasBit_eq]
    cases h : old.testBit q.lhs with
    | true => simp only [ih, h, List.mem_cons, exists_eq_or_imp, Bool.true_eq_false, false_and, false_or]
    | false => simp only [ih, h, List.mem_cons, exists_eq_or_imp, true_and]; grind

theorem mem_startInto {θ θ' : Thread} : ∀ {qs : List Prod} {acc : List Thread},
    θ' ∈ startInto θ qs acc ↔ θ' ∈ acc ∨ ∃ q ∈ qs, θ' = θ.into q := by
  intro qs
  induction qs with
  | nil => simp [startInto]
  | cons q qs ih => intro acc; unfold startInto; rw [ih]; simp only [List.mem_cons]; grind

/-- `mark` refuses an instance that is there already, and only that. -/
theorem mark_none {org A : Nat} : ∀ {ss : Seen},
    mark org A ss = none ↔ (seenAt org ss).testBit A = true := by
  intro ss
  induction ss with
  | nil => simp [mark, seenAt]
  | cons s ss ih =>
    obtain ⟨o, m⟩ := s
    simp only [mark, seenAt, hasBit_eq]
    cases Nat.beq org o with
    | true => cases m.testBit A <;> simp
    | false => simp only [← ih]; cases mark org A ss <;> simp

/-- `mark` adds one instance to those that are there. -/
theorem mark_some {org A : Nat} : ∀ {ss ss' : Seen}, mark org A ss = some ss' → ∀ o B,
    (seenAt o ss').testBit B = true ↔ (seenAt o ss).testBit B = true ∨ (o = org ∧ B = A) := by
  have one : ∀ B, (1 <<< A).testBit B = true ↔ B = A := by
    intro B; rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [eq_comm]
  intro ss
  induction ss with
  | nil =>
    intro ss' h o B
    cases h
    simp only [seenAt]
    by_cases ho : o = org
    · subst ho; simp only [Nat.beq_refl, one, Nat.zero_testBit, Bool.false_eq_true, false_or, true_and]
    · simp [beq_false ho, ho]
  | cons s ss ih =>
    obtain ⟨o₁, m⟩ := s
    intro ss' h o B
    simp only [mark, hasBit_eq] at h
    split at h
    · rename_i hb
      obtain rfl := Nat.eq_of_beq_eq_true hb
      split at h
      · cases h
      · cases h
        simp only [seenAt]
        by_cases ho : o = org
        · subst ho; simp only [Nat.beq_refl, Nat.testBit_or, Bool.or_eq_true, one, true_and]
        · simp [beq_false ho, ho]
    · rename_i hb
      have hb : org ≠ o₁ := by rintro rfl; simp at hb
      split at h
      · cases h
      · rename_i ss₁ hs
        cases h
        simp only [seenAt]
        by_cases ho : o = o₁
        · subst ho; simp [Ne.symm hb]
        · simp only [beq_false ho]; exact ih hs o B

/-- The item of a predicted production of which nothing is matched yet. These are not kept: `mask`
stands for them. -/
def Plain (C : CG) (i mask : Nat) (θ : Thread) : Prop :=
  ∃ q, mask.testBit q.lhs = true ∧ q ∈ C.prodsOf q.lhs ∧ CG.plain q = true ∧
    θ = fresh q q.lhs i

variable {C : CG} {I : Input} {goals : List Nat}

/-- `c` holds exactly the items at boundary `i` that wait for a nonterminal. -/
structure ColRight (C : CG) (I : Input) (goals : List Nat) (i : Nat) (c : Col) : Prop where
  wait : ∀ θ ∈ c.wait, Item C I goals i θ ∧
    ∃ A rest, θ.rest = .n A :: rest ∧ θ.isTail C A rest = false
  mask : ∀ A, c.mask.testBit A = true → ∀ q ∈ C.prodsOf A, Item C I goals i (fresh q A i)
  all : ∀ θ A rest, Item C I goals i θ → θ.rest = .n A :: rest → θ.isTail C A rest = false →
    θ ∈ c.wait ∨ Plain C i c.mask θ

/-- `s` holds exactly the items at boundary `i`, and at most one complete instance of each
nonterminal over each span. -/
structure CurRight (C : CG) (I : Input) (goals : List Nat) (i : Nat) (s : Cur) : Prop where
  col : ColRight C I goals i s.toCol
  scan : ∀ θ ∈ s.scan, Item C I goals i θ ∧ ∃ a rest, θ.rest = .t a :: rest
  scan_all : ∀ θ a rest, Item C I goals i θ → θ.rest = .t a :: rest →
    θ ∈ s.scan ∨ Plain C i s.mask θ
  done : ∀ d ∈ s.done, ∃ θ, Item C I goals i θ ∧ θ.rest = [] ∧ d = ⟨θ.org, θ.nt, θ.tree⟩
  done_all : ∀ θ, Item C I goals i θ → θ.rest = [] → ⟨θ.org, θ.nt, θ.tree⟩ ∈ s.done
  uniq : ∀ d ∈ s.done, ∀ d' ∈ s.done, d.org = d'.org → d.nt = d'.nt → d = d'
  seen : ∀ o A, (seenAt o s.seen).testBit A = true ↔ ∃ d ∈ s.done, d.org = o ∧ d.nt = A

/-- The columns of the boundaries that a complete item at `i` goes back to are there and right. -/
def ColsRight (C : CG) (I : Input) (goals : List Nat) (i : Nat) (cols : Tab Col) : Prop :=
  ∀ θ, Item C I goals i θ → θ.rest = [] → ∃ c, cols.get? θ.org = some c ∧ ColRight C I goals θ.org c

/-- Boundary `j` is there with its column, and so is each one where something that waits there began: whoever goes back to `j` can go on from
there. -/
inductive Kept (C : CG) (I : Input) (goals : List Nat) (cols : Tab Col) : Nat → Prop where
  | mk {j : Nat} {c : Col} : cols.get? j = some c → ColRight C I goals j c →
      (∀ θ ∈ c.wait, θ.org < j → Kept C I goals cols θ.org) → Kept C I goals cols j

/-- An item that something is still to come for: it reads an input element, or waits for a nonterminal. -/
def Goes (C : CG) (θ : Thread) : Prop :=
  (∃ a rest, θ.rest = .t a :: rest) ∨ ∃ A rest, θ.rest = .n A :: rest ∧ θ.isTail C A rest = false

/-- The state of `close`: `P` are the items worked off so far. -/
structure Inv (C : CG) (I : Input) (goals : List Nat) (cols : Tab Col) (i : Nat)
    (P : Thread → Prop) (todo : List Thread) (s : Cur) : Prop where
  item : ∀ θ, P θ ∨ θ ∈ todo → Item C I goals i θ
  mask : ∀ A, s.mask.testBit A = true → ∀ q ∈ C.prodsOf A, Item C I goals i (fresh q A i)
  wait : ∀ θ, θ ∈ s.wait ↔ P θ ∧ ∃ A rest, θ.rest = .n A :: rest ∧ θ.isTail C A rest = false
  scan : ∀ θ, θ ∈ s.scan ↔ P θ ∧ ∃ a rest, θ.rest = .t a :: rest
  done : ∀ d, d ∈ s.done ↔ ∃ θ, P θ ∧ θ.rest = [] ∧ d = ⟨θ.org, θ.nt, θ.tree⟩
  uniq : ∀ d ∈ s.done, ∀ d' ∈ s.done, d.org = d'.org → d.nt = d'.nt → d = d'
  seen : ∀ o A, (seenAt o s.seen).testBit A = true ↔ ∃ d ∈ s.done, d.org = o ∧ d.nt = A
  e : ∀ θ, P θ → ∀ r rest, θ.rest = .e r :: rest →
    P (θ.step rest (.raw r)) ∨ θ.step rest (.raw r) ∈ todo
  z : ∀ θ, P θ → ∀ c rest, θ.rest = .z c :: rest → I.zw i c (θ.kids.map Kid.full) →
    P (θ.skip rest) ∨ θ.skip rest ∈ todo
  into : ∀ θ, P θ → ∀ A rest, θ.rest = .n A :: rest → θ.isTail C A rest = true →
    ∀ q ∈ C.prodsOf A, P (θ.into q) ∨ θ.into q ∈ todo
  call : ∀ θ, P θ → ∀ A rest, θ.rest = .n A :: rest → θ.isTail C A rest = false →
    s.mask.testBit A = true
  ret : ∀ θ, P θ → θ.rest = [] → ∀ θ' ∈ returns C cols θ.org θ.nt θ.tree [], P θ' ∨ θ' ∈ todo
  closed : ∀ A, s.mask.testBit A = true → ∀ q ∈ C.prodsOf A, ∀ D,
    CG.firstN q = some D → s.mask.testBit D = true
  spec : ∀ A, s.mask.testBit A = true → ∀ q ∈ C.prodsOf A, CG.plain q = false →
    P (fresh q A i) ∨ fresh q A i ∈ todo

/-- Matching something moves on: a derivation never ends before it starts, and one that matches an
input element ends after it. -/
theorem Ders.le {rest : List Sym} {j i : Nat} {ks ks' : List Raw} (hC : C.Ok)
    (h : Ders C I rest j i ks ks') : j ≤ i ∧ (rest.any Sym.eats = true → j < i) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | t _ _ ih => exact ⟨by omega, fun _ => by omega⟩
  | n hq _ _ ih₁ ih₂ =>
    have := ih₁.2 (hC.eats _ _ hq)
    exact ⟨by omega, fun _ => by omega⟩
  | z _ _ ih => simpa [Sym.eats] using ih
  | e _ ih => simpa [Sym.eats] using ih

theorem Der.lt {A j i : Nat} {t : Raw} (hC : C.Ok) (h : Der C I A j i t) : j < i := by
  obtain ⟨q, hq, ks, hd, _⟩ := h
  exact (Ders.le hC hd).2 (hC.eats _ _ hq)

theorem Item.org_lt {i : Nat} {θ : Thread} (hC : C.Ok) (h : Item C I goals i θ)
    (hr : θ.rest = []) : θ.org < i := Der.lt hC (h.der hr)

/-- An item begins at its boundary or before it. -/
theorem Item.org_le {i : Nat} {θ : Thread} (hC : C.Ok) (h : Item C I goals i θ) : θ.org ≤ i := by
  induction h with
  | goal => exact Nat.le_refl _
  | t _ _ _ ih => exact Nat.le_succ_of_le ih
  | e _ _ ih => exact ih
  | z _ _ _ ih => exact ih
  | call => exact Nat.le_refl _
  | tcall _ _ _ _ ih => exact ih
  | ret h hr _ _ _ _ ih' => exact Nat.le_trans ih' (Nat.le_of_lt (Item.org_lt hC h hr))

/-- What is kept stays so when the column of a later boundary is stored. -/
theorem Kept.set {cols : Tab Col} {i : Nat} {c : Col} (fit : i + 1 < 2 ^ Tab.depth) {j : Nat} (h : Kept C I goals cols j) :
    j < i → Kept C I goals (cols.set i c) j := by
  induction h with
  | @mk j c' hc right _ ih =>
    intro hj
    exact .mk (by rw [Tab.get?_set _ _ _ _ fit]; simp [Nat.ne_of_lt hj, hc]) right
      fun θ hθ hlt => ih θ hθ hlt (Nat.lt_trans hlt hj)

/-- With the current column stored, everything is there that an item at the next boundary can go back to. -/
theorem kept_step (hC : C.Ok) {cols : Tab Col} {i : Nat} {c : Col} (fit : i + 1 < 2 ^ Tab.depth) (right : ColRight C I goals i c)
    (h : ∀ θ, Item C I goals i θ → Goes C θ → θ.org < i → Kept C I goals cols θ.org) :
    ∀ θ, Item C I goals (i + 1) θ → θ.org < i + 1 → Kept C I goals (cols.set i c) θ.org := by
  have old : ∀ θ, Item C I goals i θ → Goes C θ → θ.org < i → Kept C I goals (cols.set i c) θ.org :=
    fun θ hi hg hlt => (h θ hi hg hlt).set fit hlt
  have own : Kept C I goals (cols.set i c) i :=
    .mk (by rw [Tab.get?_set _ _ _ _ fit]; simp) right fun θ hθ hlt => old θ (right.wait θ hθ).1 (.inr (right.wait θ hθ).2) hlt
  suffices key : ∀ n θ, Item C I goals n θ → n = i + 1 → θ.org < i + 1 → Kept C I goals (cols.set i c) θ.org from
    fun θ hi => key _ θ hi rfl
  intro n θ hi
  induction hi with
  | goal => intro e; omega
  | @t n θ a r rest hi hr _ _ =>
    intro e _
    obtain rfl : n = i := by omega
    rcases Nat.lt_or_eq_of_le (Item.org_le hC hi) with hlt | he
    · exact old θ hi (.inl ⟨a, rest, hr⟩) hlt
    · show Kept C I goals _ θ.org; rw [he]; exact own
  | e _ _ ih => exact ih
  | z _ _ _ ih => exact ih
  | call => intro e hlt; exact absurd (e ▸ hlt) (Nat.lt_irrefl _)
  | tcall _ _ _ _ ih => exact ih
  | @ret n θ θ' rest hi hr hi' hr' ht ih _ =>
    intro e _
    have hlt : θ.org < i + 1 := e ▸ Item.org_lt hC hi hr
    cases ih e hlt with
    | @mk _ c' hc right' kept =>
      rcases Nat.lt_or_eq_of_le (Item.org_le hC hi') with hlt' | he
      · rcases right'.all θ' _ rest hi' hr' ht with hw | ⟨q, _, _, _, rfl⟩
        · exact kept θ' hw hlt'
        · exact absurd hlt' (Nat.lt_irrefl _)
      · show Kept C I goals _ θ'.org; rw [he]; exact .mk hc right' kept

/-- `close` finds what it needs. -/
theorem colsRight_of_kept (hC : C.Ok) {cols : Tab Col} {i : Nat}
    (h : ∀ θ, Item C I goals i θ → θ.org < i → Kept C I goals cols θ.org) : ColsRight C I goals i cols := by
  intro θ hi hr
  cases h θ hi (Item.org_lt hC hi hr) with
  | mk hc right _ => exact ⟨_, hc, right⟩

theorem mem_orgs {i j : Nat} : ∀ {θs : List Thread} {acc : List Nat}, j ∈ orgs i θs acc ↔ j ∈ acc ∨ ∃ θ ∈ θs, θ.org ≠ i ∧ θ.org = j := by
  intro θs
  induction θs with
  | nil => simp [orgs]
  | cons θ θs ih =>
    intro acc
    unfold orgs
    split
    · rename_i h
      have := Nat.eq_of_beq_eq_true h
      rw [ih]; simp [this]
    · rename_i h
      have : θ.org ≠ i := fun e => by rw [e, Nat.beq_refl] at h; cases h
      rw [ih]; simp only [List.mem_cons, exists_eq_or_imp, this, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ((rfl | h) | h)
        · exact .inr (.inl rfl)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr h

/-- What `keep` gives is some of what there was: the boundaries that it was asked for, and with each one those where what waits there began. -/
theorem keep_spec {cols : Tab Col} : ∀ {f : Nat} {todo : List Nat} {kept kept' : Tab Col} {n n' : Nat},
    keep cols f todo kept n = some (kept', n') →
    (∀ j c, kept.get? j = some c → cols.get? j = some c) →
    (∀ j c, kept.get? j = some c → ∀ θ ∈ c.wait, θ.org ≠ j → (∃ c', kept.get? θ.org = some c') ∨ θ.org ∈ todo) →
    (∀ j c, kept'.get? j = some c → cols.get? j = some c) ∧
    (∀ j c, kept'.get? j = some c → ∀ θ ∈ c.wait, θ.org ≠ j → ∃ c', kept'.get? θ.org = some c') ∧
    (∀ j, (∃ c, kept.get? j = some c) ∨ j ∈ todo → ∃ c, kept'.get? j = some c) := by
  intro f
  induction f with
  | zero =>
    intro todo kept kept' n n' h sub closed
    cases todo with
    | nil =>
      simp only [keep, Option.some.injEq] at h
      cases h
      exact ⟨sub, fun j c hj θ hθ hn => (closed j c hj θ hθ hn).resolve_right (by simp), fun j hj => hj.resolve_right (by simp)⟩
    | cons j todo => simp [keep] at h
  | succ f ih =>
    intro todo kept kept' n n' h sub closed
    cases todo with
    | nil =>
      simp only [keep, Option.some.injEq] at h
      cases h
      exact ⟨sub, fun j c hj θ hθ hn => (closed j c hj θ hθ hn).resolve_right (by simp), fun j hj => hj.resolve_right (by simp)⟩
    | cons j todo =>
      simp only [keep] at h
      split at h
      · rename_i c hc
        obtain ⟨h₁, h₂, h₃⟩ := ih h sub fun j' c' hj' θ hθ hn => by
          rcases closed j' c' hj' θ hθ hn with h | h
          · exact .inl h
          · rcases List.mem_cons.mp h with h | h
            · exact .inl ⟨c, by rw [h]; exact hc⟩
            · exact .inr h
        refine ⟨h₁, h₂, fun j' hj' => h₃ j' ?_⟩
        rcases hj' with h | h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl ⟨c, hc⟩
          · exact .inr h
      · split at h
        · rename_i c hfit hc
          have fit : j + 1 < 2 ^ Tab.depth := by
            simp only [Tab.fits, Nat.blt_eq] at hfit; simp only [Tab.depth]; omega
          have get : ∀ m, (kept.set j c).get? m = if m = j then some c else kept.get? m := fun m => Tab.get?_set _ _ _ _ fit
          obtain ⟨h₁, h₂, h₃⟩ := ih h (fun j' c' hj' => by
            rw [get] at hj'
            split at hj'
            · rename_i e; cases hj'; rw [e]; exact hc
            · exact sub j' c' hj') (fun j' c' hj' θ hθ hn => by
            rw [get] at hj'
            split at hj'
            · rename_i e; cases hj'; subst e
              exact .inr (mem_orgs.mpr (.inr ⟨θ, hθ, hn, rfl⟩))
            · by_cases e : θ.org = j
              · exact .inl ⟨c, by rw [get, e]; simp⟩
              · rcases closed j' c' hj' θ hθ hn with ⟨c'', h⟩ | h
                · exact .inl ⟨c'', by rw [get]; simp [e, h]⟩
                · exact .inr (mem_orgs.mpr (.inl ((List.mem_cons.mp h).resolve_left e))))
          refine ⟨h₁, h₂, fun j' hj' => h₃ j' ?_⟩
          by_cases e : j' = j
          · exact .inl ⟨c, by rw [get, e]; simp⟩
          · rcases hj' with ⟨c', h⟩ | h
            · exact .inl ⟨c', by rw [get]; simp [e, h]⟩
            · exact .inr (mem_orgs.mpr (.inl ((List.mem_cons.mp h).resolve_left e)))
        · cases h

/-- What was there and is still there with all that it needs, is kept. -/
theorem Kept.of_keep {cols kept : Tab Col} (sub : ∀ j c, kept.get? j = some c → cols.get? j = some c)
    (closed : ∀ j c, kept.get? j = some c → ∀ θ ∈ c.wait, θ.org ≠ j → ∃ c', kept.get? θ.org = some c') {j : Nat}
    (h : Kept C I goals cols j) : (∃ c, kept.get? j = some c) → Kept C I goals kept j := by
  induction h with
  | @mk j c hc right _ ih =>
    rintro ⟨c', hc'⟩
    have := sub j c' hc'
    rw [hc] at this; cases this
    exact .mk hc' right fun θ hθ hlt => ih θ hθ hlt (closed j c hc' θ hθ (Nat.ne_of_lt hlt))

theorem firstN_iff {q : Prod} {A : Nat} : CG.firstN q = some A ↔ ∃ rest, q.rhs = .n A :: rest := by
  unfold CG.firstN
  split
  · rename_i B rest hr; rw [hr]; simp
  · rename_i hn; simp only [reduceCtorEq, false_iff, not_exists]; exact hn A

theorem plain_rest {q : Prod} (h : CG.plain q = true) :
    (∃ a rest, q.rhs = .t a :: rest) ∨ (∃ A rest, q.rhs = .n A :: rest) := by
  simp only [CG.plain, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [CG.firstT] at h
    split at h
    · rename_i a rest hr; exact .inl ⟨a, rest, hr⟩
    · simp at h
  · obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp h
    exact .inr ⟨A, firstN_iff.mp hA⟩

theorem mem_returns {cols : Tab Col} {org A : Nat} {t : Kid} {acc : List Thread} {θ' : Thread} :
    θ' ∈ returns C cols org A t acc ↔ θ' ∈ acc ∨ θ' ∈ returns C cols org A t [] := by
  unfold returns
  cases cols.get? org with
  | none => simp
  | some c =>
    simp only [mem_pastN, mem_pastFirst, List.not_mem_nil, false_or]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h

/-- What `returns` gives are items. -/
theorem returns_item (hC : C.Ok) {cols : Tab Col} {i : Nat} (hcols : ColsRight C I goals i cols)
    {θ θ' : Thread} (h : Item C I goals i θ) (hr : θ.rest = [])
    (hm : θ' ∈ returns C cols θ.org θ.nt θ.tree []) : Item C I goals i θ' := by
  obtain ⟨c, hc, right⟩ := hcols θ h hr
  simp only [returns, hc, mem_pastN, mem_pastFirst, List.not_mem_nil, false_or] at hm
  rcases hm with ⟨q, hq, hb, rfl⟩ | ⟨θ'', hw, rest, hr', rfl⟩
  · obtain ⟨hq, hf⟩ := (hC.startN _ _).mp hq
    obtain ⟨rest, hrhs⟩ := firstN_iff.mp hf
    have := Item.ret h hr (right.mask _ hb q hq) (θ' := fresh q q.lhs θ.org) hrhs fresh_isTail
    rw [hrhs]; exact this
  · obtain ⟨hi, A, rest', hr'', ht⟩ := right.wait θ'' hw
    rw [hr'] at hr''; cases hr''
    exact .ret h hr hi hr' ht

/-- What waits for a complete instance is among what `returns` gives. -/
theorem returns_all (hC : C.Ok) {cols : Tab Col} {i : Nat} (hcols : ColsRight C I goals i cols)
    {θ θ' : Thread} {rest : List Sym} (h : Item C I goals i θ) (hr : θ.rest = [])
    (h' : Item C I goals θ.org θ') (hr' : θ'.rest = .n θ.nt :: rest)
    (ht : θ'.isTail C θ.nt rest = false) :
    θ'.step rest θ.tree ∈ returns C cols θ.org θ.nt θ.tree [] := by
  obtain ⟨c, hc, right⟩ := hcols θ h hr
  simp only [returns, hc, mem_pastN, mem_pastFirst, List.not_mem_nil, false_or]
  rcases right.all θ' _ rest h' hr' ht with hw | ⟨q, hb, hq, _, rfl⟩
  · exact .inr ⟨θ', hw, rest, hr', rfl⟩
  · have hr' : q.rhs = .n θ.nt :: rest := hr'
    refine .inl ⟨q, (hC.startN _ _).mpr ⟨hq, firstN_iff.mpr ⟨_, hr'⟩⟩, hb, ?_⟩
    rw [hr']; rfl

/-- Working off one item `θ`: what has to be shown for `Inv` to hold again. -/
theorem Inv.work {cols : Tab Col} {i : Nat} {P : Thread → Prop} {θ : Thread} {todo todo' : List Thread}
    {s s₁ : Cur} (inv : Inv C I goals cols i P (θ :: todo) s)
    (sub : ∀ x ∈ todo, x ∈ todo') (new : ∀ x ∈ todo', x ∈ todo ∨ Item C I goals i x)
    (mono : ∀ A, s.mask.testBit A = true → s₁.mask.testBit A = true)
    (mask : ∀ A, s₁.mask.testBit A = true → ∀ q ∈ C.prodsOf A, Item C I goals i (fresh q A i))
    (wait : ∀ x, x ∈ s₁.wait ↔ x ∈ s.wait ∨
      (x = θ ∧ ∃ A rest, θ.rest = .n A :: rest ∧ θ.isTail C A rest = false))
    (scan : ∀ x, x ∈ s₁.scan ↔ x ∈ s.scan ∨ (x = θ ∧ ∃ a rest, θ.rest = .t a :: rest))
    (done : ∀ d, d ∈ s₁.done ↔ d ∈ s.done ∨ (θ.rest = [] ∧ d = ⟨θ.org, θ.nt, θ.tree⟩))
    (uniq : ∀ d ∈ s₁.done, ∀ d' ∈ s₁.done, d.org = d'.org → d.nt = d'.nt → d = d')
    (seen : ∀ o A, (seenAt o s₁.seen).testBit A = true ↔ ∃ d ∈ s₁.done, d.org = o ∧ d.nt = A)
    (e : ∀ r rest, θ.rest = .e r :: rest → θ.step rest (.raw r) ∈ todo')
    (z : ∀ c rest, θ.rest = .z c :: rest → I.zw i c (θ.kids.map Kid.full) → θ.skip rest ∈ todo')
    (into : ∀ A rest, θ.rest = .n A :: rest → θ.isTail C A rest = true →
      ∀ q ∈ C.prodsOf A, θ.into q ∈ todo')
    (call : ∀ A rest, θ.rest = .n A :: rest → θ.isTail C A rest = false → s₁.mask.testBit A = true)
    (ret : θ.rest = [] → ∀ θ' ∈ returns C cols θ.org θ.nt θ.tree [], θ' ∈ todo')
    (closed : ∀ A, s₁.mask.testBit A = true → ∀ q ∈ C.prodsOf A, ∀ D,
      CG.firstN q = some D → s₁.mask.testBit D = true)
    (spec : ∀ A, s₁.mask.testBit A = true → s.mask.testBit A = false → ∀ q ∈ C.prodsOf A,
      CG.plain q = false → fresh q A i ∈ todo') :
    Inv C I goals cols i (fun x => P x ∨ x = θ) todo' s₁ := by
  have k : ∀ {x : Thread}, P x ∨ x ∈ θ :: todo → (P x ∨ x = θ) ∨ x ∈ todo' := by
    intro x hx
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (.inr rfl)
      · exact .inr (sub x hx)
  exact {
    item := by
      rintro x ((hx | rfl) | hx)
      · exact inv.item x (.inl hx)
      · exact inv.item x (.inr List.mem_cons_self)
      · rcases new x hx with hx | hx
        · exact inv.item x (.inr (List.mem_cons_of_mem _ hx))
        · exact hx
    mask, uniq, seen, closed
    wait := fun x => by
      rw [wait x, inv.wait x]
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨rfl, h⟩)
        · exact ⟨.inl h₁, h₂⟩
        · exact ⟨.inr rfl, h⟩
      · rintro ⟨h₁ | rfl, h₂⟩
        · exact .inl ⟨h₁, h₂⟩
        · exact .inr ⟨rfl, h₂⟩
    scan := fun x => by
      rw [scan x, inv.scan x]
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨rfl, h⟩)
        · exact ⟨.inl h₁, h₂⟩
        · exact ⟨.inr rfl, h⟩
      · rintro ⟨h₁ | rfl, h₂⟩
        · exact .inl ⟨h₁, h₂⟩
        · exact .inr ⟨rfl, h₂⟩
    done := fun d => by
      rw [done d, inv.done d]
      constructor
      · rintro (⟨x, hx, h⟩ | ⟨hr, h⟩)
        · exact ⟨x, .inl hx, h⟩
        · exact ⟨θ, .inr rfl, hr, h⟩
      · rintro ⟨x, hx | rfl, h⟩
        · exact .inl ⟨x, hx, h⟩
        · exact .inr h
    e := by
      rintro x (hx | rfl) r rest h
      · exact k (inv.e x hx r rest h)
      · exact .inr (e r rest h)
    z := by
      rintro x (hx | rfl) c rest h hz
      · exact k (inv.z x hx c rest h hz)
      · exact .inr (z c rest h hz)
    into := by
      rintro x (hx | rfl) A rest h ht q hq
      · exact k (inv.into x hx A rest h ht q hq)
      · exact .inr (into A rest h ht q hq)
    call := by
      rintro x (hx | rfl) A rest h ht
      · exact mono A (inv.call x hx A rest h ht)
      · exact call A rest h ht
    ret := by
      rintro x (hx | rfl) h y hy
      · exact k (inv.ret x hx h y hy)
      · exact .inr (ret h y hy)
    spec := fun A hA q hq hp => by
      by_cases hs : s.mask.testBit A = true
      · exact k (inv.spec A hs q hq hp)
      · exact .inr (spec A hA (by simpa using hs) q hq hp) }

/-- Everything that `preOf` predicts for a nonterminal is an item where one waits for it. -/
theorem called_items (hC : C.Ok) {i A : Nat} {θ : Thread} {rest : List Sym} (hθ : Item C I goals i θ) (hr : θ.rest = .n A :: rest)
    (ht : θ.isTail C A rest = false) : ∀ B, (C.preOf A).testBit B = true → ∀ q ∈ C.prodsOf B, Item C I goals i (fresh q B i) := by
  refine hC.pre_ind A (fun B => ∀ q ∈ C.prodsOf B, Item C I goals i (fresh q B i)) (fun q hq => .call hθ hr ht hq) ?_
  intro B hB q hq D hD q' hq'
  obtain ⟨rest', hrhs⟩ := firstN_iff.mp hD
  exact .call (hB q hq) hrhs fresh_isTail hq'

/-- `close` keeps the invariant and works everything off. -/
theorem close_inv (hC : C.Ok) {cols : Tab Col} {i : Nat} (hcols : ColsRight C I goals i cols)
    {zw : Nat → List Kid → Bool} (hzw : ∀ c ks, zw c ks = true ↔ I.zw i c (ks.map Kid.full)) :
    ∀ (f : Nat) (todo : List Thread) (s s' : Cur) (P : Thread → Prop),
      Inv C I goals cols i P todo s → close C cols zw i f todo s = .ok s' →
      ∃ P', Inv C I goals cols i P' [] s' ∧ (∀ θ, P θ ∨ θ ∈ todo → P' θ) ∧
        (∀ A, s.mask.testBit A = true → s'.mask.testBit A = true) := by
  intro f
  induction f with
  | zero => intro todo s s' P _ h; simp [close] at h
  | succ f ih =>
    intro todo s s' P inv h
    cases todo with
    | nil =>
      simp only [close, Res.ok.injEq] at h; subst h
      exact ⟨P, inv, fun θ h => h.resolve_right (by simp), fun _ h => h⟩
    | cons θ todo =>
      have hθ : Item C I goals i θ := inv.item θ (.inr List.mem_cons_self)
      have finish : ∀ (todo' : List Thread) (s₁ : Cur),
          close C cols zw i f todo' s₁ = .ok s' →
          (∀ x ∈ todo, x ∈ todo') → (∀ A, s.mask.testBit A = true → s₁.mask.testBit A = true) →
          Inv C I goals cols i (fun x => P x ∨ x = θ) todo' s₁ →
          ∃ P', Inv C I goals cols i P' [] s' ∧ (∀ x, P x ∨ x ∈ θ :: todo → P' x) ∧
            (∀ A, s.mask.testBit A = true → s'.mask.testBit A = true) := by
        intro todo' s₁ hc ht hm hi
        obtain ⟨P', h₁, h₂, h₃⟩ := ih todo' s₁ s' _ hi hc
        refine ⟨P', h₁, fun x hx => ?_, fun A hA => h₃ A (hm A hA)⟩
        rcases hx with hx | hx
        · exact h₂ x (.inl (.inl hx))
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact h₂ x (.inl (.inr rfl))
          · exact h₂ x (.inr (ht x hx))
      have same : ∀ {A}, s.mask.testBit A = true → s.mask.testBit A = false → False := by
        intro A h h'; rw [h] at h'; cases h'
      cases hr : θ.rest with
      | nil =>
        simp only [close, hr] at h
        split at h
        · cases h
        · rename_i seen hm
          have sub : ∀ x ∈ todo, x ∈ returns C cols θ.org θ.nt θ.tree todo :=
            fun x hx => mem_returns.mpr (.inl hx)
          have hd : ∀ d ∈ s.done, d.org = θ.org → d.nt = θ.nt → False := fun d hd h₁ h₂ => by
            rw [mark_none.mpr ((inv.seen _ _).mpr ⟨d, hd, h₁, h₂⟩)] at hm; cases hm
          refine finish _ _ h sub (fun _ h => h) (inv.work sub ?_ (fun _ h => h) inv.mask ?_ ?_ ?_ ?_
            ?_ ?_ ?_ ?_ ?_ ?_ inv.closed ?_)
          · intro x hx
            rcases mem_returns.mp hx with hx | hx
            · exact .inl hx
            · exact .inr (returns_item hC hcols hθ hr hx)
          · intro x; simp [hr]
          · intro x; simp [hr]
          · intro d; simp only [List.mem_cons, hr, true_and]; exact Or.comm
          · intro d hd₁ d' hd₂ h₁ h₂
            rcases List.mem_cons.mp hd₁ with rfl | hd₁ <;> rcases List.mem_cons.mp hd₂ with rfl | hd₂
            · rfl
            · exact (hd d' hd₂ h₁.symm h₂.symm).elim
            · exact (hd d hd₁ h₁ h₂).elim
            · exact inv.uniq d hd₁ d' hd₂ h₁ h₂
          · intro o A
            simp only [mark_some hm, inv.seen, List.mem_cons, exists_eq_or_imp]
            constructor
            · rintro (h | ⟨rfl, rfl⟩)
              · exact .inr h
              · exact .inl ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | h)
              · exact .inr ⟨rfl, rfl⟩
              · exact .inl h
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro _ y hy; exact mem_returns.mpr (.inr hy)
          · intro A h h'; exact (same h h').elim
      | cons sym rest =>
        cases sym with
        | t a =>
          simp only [close, hr] at h
          refine finish _ _ h (fun _ h => h) (fun _ h => h) (inv.work (fun _ h => h)
            (fun _ h => .inl h) (fun _ h => h) inv.mask ?_ ?_ ?_ inv.uniq inv.seen ?_ ?_ ?_ ?_ ?_ inv.closed ?_)
          · intro x; simp [hr]
          · intro x
            simp only [List.mem_cons, hr, List.cons.injEq, Sym.t.injEq, exists_and_left,
              exists_eq', and_true]
            exact Or.comm
          · intro x; simp [hr]
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro h; rw [hr] at h; cases h
          · intro A h h'; exact (same h h').elim
        | e r =>
          simp only [close, hr] at h
          refine finish _ _ h (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) (inv.work
            (fun _ h => List.mem_cons_of_mem _ h) ?_ (fun _ h => h) inv.mask ?_ ?_ ?_ inv.uniq inv.seen
            ?_ ?_ ?_ ?_ ?_ inv.closed ?_)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact .inr (.e hθ hr)
            · exact .inl hx
          · intro x; simp [hr]
          · intro x; simp [hr]
          · intro x; simp [hr]
          · intro r' rest' h; rw [hr] at h; cases h; exact List.mem_cons_self
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro h; rw [hr] at h; cases h
          · intro A h h'; exact (same h h').elim
        | z c =>
          simp only [close, hr] at h
          have h : close C cols zw i f (if zw c θ.kids then θ.skip rest :: todo else todo) s = .ok s' := by
            cases hz : zw c θ.kids <;> simpa only [hz, Bool.false_eq_true, ite_true, ite_false] using h
          have sub : ∀ x ∈ todo, x ∈ (if zw c θ.kids then θ.skip rest :: todo else todo) := by
            intro x hx; split
            · exact List.mem_cons_of_mem _ hx
            · exact hx
          refine finish _ _ h sub (fun _ h => h) (inv.work sub ?_ (fun _ h => h) inv.mask ?_ ?_ ?_
            inv.uniq inv.seen ?_ ?_ ?_ ?_ ?_ inv.closed ?_)
          · intro x hx
            split at hx
            · rename_i hz
              rcases List.mem_cons.mp hx with rfl | hx
              · exact .inr (.z hθ hr ((hzw _ _).mp hz))
              · exact .inl hx
            · exact .inl hx
          · intro x; simp [hr]
          · intro x; simp [hr]
          · intro x; simp [hr]
          · intro r rest h; rw [hr] at h; cases h
          · intro c' rest' h hz
            rw [hr] at h; cases h
            simp [(hzw _ _).mpr hz]
          · intro r rest h; rw [hr] at h; cases h
          · intro r rest h; rw [hr] at h; cases h
          · intro h; rw [hr] at h; cases h
          · intro A h h'; exact (same h h').elim
        | n A =>
          simp only [close, hr] at h
          by_cases ht : θ.isTail C A rest = true
          · simp only [ht] at h
            have sub : ∀ x ∈ todo, x ∈ startInto θ (C.prodsOf A) todo :=
              fun x hx => mem_startInto.mpr (.inl hx)
            refine finish _ _ h sub (fun _ h => h) (inv.work sub ?_ (fun _ h => h) inv.mask ?_ ?_ ?_
              inv.uniq inv.seen ?_ ?_ ?_ ?_ ?_ inv.closed ?_)
            · intro x hx
              rcases mem_startInto.mp hx with hx | ⟨q, hq, rfl⟩
              · exact .inl hx
              · exact .inr (.tcall hθ hr ht hq)
            · intro x
              constructor
              · intro h; exact .inl h
              · rintro (h | ⟨_, B, rest', h, h'⟩)
                · exact h
                · rw [hr] at h; cases h; rw [ht] at h'; cases h'
            · intro x; simp [hr]
            · intro x; simp [hr]
            · intro r rest h; rw [hr] at h; cases h
            · intro r rest h; rw [hr] at h; cases h
            · intro B rest' h _ q hq
              rw [hr] at h; cases h
              exact mem_startInto.mpr (.inr ⟨q, hq, rfl⟩)
            · intro B rest' h h'; rw [hr] at h; cases h; rw [ht] at h'; cases h'
            · intro h; rw [hr] at h; cases h
            · intro A h h'; exact (same h h').elim
          · have ht : θ.isTail C A rest = false := by simpa using ht
            simp only [ht] at h
            have sub : ∀ x ∈ todo, x ∈ start s.mask i (C.specOf A) todo :=
              fun x hx => mem_start.mpr (.inl hx)
            have bit : ∀ B, (s.mask ||| C.preOf A).testBit B = true ↔
                s.mask.testBit B = true ∨ (C.preOf A).testBit B = true := by
              intro B; rw [Nat.testBit_or, Bool.or_eq_true]
            have pre := called_items hC hθ hr ht
            refine finish _ _ h sub (fun B hB => (bit B).mpr (.inl hB)) (inv.work sub ?_
              (fun B hB => (bit B).mpr (.inl hB)) ?_ ?_ ?_ ?_ inv.uniq inv.seen ?_ ?_ ?_ ?_ ?_ ?_ ?_)
            · intro x hx
              rcases mem_start.mp hx with hx | ⟨q, hq, _, rfl⟩
              · exact .inl hx
              · obtain ⟨h₁, h₂, _⟩ := (hC.spec _ _).mp hq
                exact .inr (pre _ h₁ q h₂)
            · intro B hB
              rcases (bit B).mp hB with hB | hB
              · exact inv.mask B hB
              · exact pre B hB
            · intro x
              simp only [List.mem_cons, hr, List.cons.injEq, Sym.n.injEq]
              constructor
              · rintro (rfl | h)
                · exact .inr ⟨rfl, A, rest, ⟨rfl, rfl⟩, ht⟩
                · exact .inl h
              · rintro (h | ⟨rfl, _⟩)
                · exact .inr h
                · exact .inl rfl
            · intro x; simp [hr]
            · intro x; simp [hr]
            · intro r rest h; rw [hr] at h; cases h
            · intro r rest h; rw [hr] at h; cases h
            · intro B rest' h h'; rw [hr] at h; cases h; rw [ht] at h'; cases h'
            · intro B rest' h _; rw [hr] at h; cases h
              exact (bit _).mpr (.inr (hC.pre_self _))
            · intro h; rw [hr] at h; cases h
            · intro B hB q hq D hD
              rcases (bit B).mp hB with hB | hB
              · exact (bit D).mpr (.inl (inv.closed B hB q hq D hD))
              · exact (bit D).mpr (.inr (hC.pre_step A B hB q hq D hD))
            · intro B hB hs q hq hp
              rcases (bit B).mp hB with hB | hB
              · exact (same hB hs).elim
              · have hl := hC.lhs B q hq
                refine mem_start.mpr (.inr ⟨q, (hC.spec _ _).mpr ⟨?_, ?_, hp⟩, ?_, ?_⟩)
                · rw [hl]; exact hB
                · rw [hl]; exact hq
                · rw [hl]; exact hs
                · rw [hl]

/-- An item about to match a symbol is not one that `mask` stands for unless its production starts
with that symbol. -/
theorem plain_nonempty {i mask : Nat} {θ : Thread} (h : Plain C i mask θ) : θ.rest ≠ [] := by
  obtain ⟨q, _, _, hp, rfl⟩ := h
  rcases plain_rest hp with ⟨a, rest, hr⟩ | ⟨A, rest, hr⟩ <;>
    (show q.rhs ≠ []; rw [hr]; simp)

/-- When everything is worked off, every item is there: worked off, or one that `mask` stands for.
`first` is the same claim for the items that the last input element leads to. -/
theorem Inv.all (hC : C.Ok) {cols : Tab Col} {i : Nat} (hcols : ColsRight C I goals i cols)
    {P : Thread → Prop} {s : Cur} (inv : Inv C I goals cols i P [] s)
    (init : i = 0 → ∀ A ∈ goals, s.mask.testBit A = true)
    (shifted : ∀ j θ a r rest, i = j + 1 → Item C I goals j θ → θ.rest = .t a :: rest →
      I.term j a r → P (θ.step rest (.raw r))) :
    ∀ θ, Item C I goals i θ → P θ ∨ Plain C i s.mask θ := by
  -- the first item of a production of a predicted nonterminal
  have first : ∀ A, s.mask.testBit A = true → ∀ q ∈ C.prodsOf A,
      P (fresh q A i) ∨ Plain C i s.mask (fresh q A i) := by
    intro A hA q hq
    cases hp : CG.plain q with
    | true =>
      have hl := hC.lhs A q hq
      exact .inr ⟨q, by rw [hl]; exact hA, by rw [hl]; exact hq, hp, by rw [hl]⟩
    | false => exact .inl ((inv.spec A hA q hq hp).resolve_right (by simp))
  -- a nonterminal that an item waits for is predicted
  have called : ∀ θ A rest, P θ ∨ Plain C i s.mask θ → θ.rest = .n A :: rest →
      θ.isTail C A rest = false → s.mask.testBit A = true := by
    rintro θ A rest (h | ⟨q, hb, hq, hp, rfl⟩) hr ht
    · exact inv.call θ h A rest hr ht
    · exact inv.closed _ hb q hq A (firstN_iff.mpr ⟨_, hr⟩)
  suffices key : ∀ j θ, Item C I goals j θ → j = i → P θ ∨ Plain C i s.mask θ from
    fun θ h => key i θ h rfl
  intro j θ h
  induction h with
  | goal hA hq => intro e; subst e; exact first _ (init rfl _ hA) _ hq
  | t h hr hk _ => intro e; exact .inl (shifted _ _ _ _ _ e.symm h hr hk)
  | e _ hr ih =>
    intro e; subst e
    rcases ih rfl with h | ⟨q, _, _, hp, rfl⟩
    · exact .inl ((inv.e _ h _ _ hr).resolve_right (by simp))
    · exfalso
      have hr : q.rhs = _ := hr
      rcases plain_rest hp with ⟨_, _, hr'⟩ | ⟨_, _, hr'⟩ <;> rw [hr'] at hr <;> cases hr
  | z _ hr hz ih =>
    intro e; subst e
    rcases ih rfl with h | ⟨q, _, _, hp, rfl⟩
    · exact .inl ((inv.z _ h _ _ hr hz).resolve_right (by simp))
    · exfalso
      have hr : q.rhs = _ := hr
      rcases plain_rest hp with ⟨_, _, hr'⟩ | ⟨_, _, hr'⟩ <;> rw [hr'] at hr <;> cases hr
  | call _ hr ht hq ih => intro e; subst e; exact first _ (called _ _ _ (ih rfl) hr ht) _ hq
  | tcall _ hr ht hq ih =>
    intro e; subst e
    rcases ih rfl with h | ⟨q, _, _, hp, rfl⟩
    · exact .inl ((inv.into _ h _ _ hr ht _ hq).resolve_right (by simp))
    · rw [fresh_isTail] at ht; cases ht
  | ret h hr h' hr' ht ih _ =>
    intro e; subst e
    rcases ih rfl with hp | hp
    · exact .inl ((inv.ret _ hp hr _ (returns_all hC hcols h hr h' hr' ht)).resolve_right (by simp))
    · exact absurd hr (plain_nonempty hp)

/-- When everything is worked off, the state is right. -/
theorem Inv.right (hC : C.Ok) {cols : Tab Col} {i : Nat} (hcols : ColsRight C I goals i cols)
    {P : Thread → Prop} {s : Cur} (inv : Inv C I goals cols i P [] s)
    (init : i = 0 → ∀ A ∈ goals, s.mask.testBit A = true)
    (shifted : ∀ j θ a r rest, i = j + 1 → Item C I goals j θ → θ.rest = .t a :: rest →
      I.term j a r → P (θ.step rest (.raw r))) :
    CurRight C I goals i s := by
  have all := inv.all hC hcols init shifted
  refine ⟨⟨fun θ h => ?_, inv.mask, fun θ A rest h hr ht => ?_⟩, fun θ h => ?_,
    fun θ a rest h hr => ?_, fun d h => ?_, fun θ h hr => ?_, inv.uniq, inv.seen⟩
  · obtain ⟨hp, h⟩ := (inv.wait θ).mp h; exact ⟨inv.item θ (.inl hp), h⟩
  · rcases all θ h with hp | hp
    · exact .inl ((inv.wait θ).mpr ⟨hp, A, rest, hr, ht⟩)
    · exact .inr hp
  · obtain ⟨hp, h⟩ := (inv.scan θ).mp h; exact ⟨inv.item θ (.inl hp), h⟩
  · rcases all θ h with hp | hp
    · exact .inl ((inv.scan θ).mpr ⟨hp, a, rest, hr⟩)
    · exact .inr hp
  · obtain ⟨θ, hp, h⟩ := (inv.done d).mp h; exact ⟨θ, inv.item θ (.inl hp), h⟩
  · rcases all θ h with hp | hp
    · exact (inv.done _).mpr ⟨θ, hp, hr, rfl⟩
    · exact absurd hr (plain_nonempty hp)

theorem mem_shift {i : Nat} {s : Cur} {θ' : Thread} : ∀ {ts : List (Nat × Raw)},
    θ' ∈ shift C i s ts ↔ ∃ a t, (a, t) ∈ ts ∧
      ((∃ θ ∈ s.scan, ∃ rest, θ.rest = .t a :: rest ∧ θ' = θ.step rest (.raw t)) ∨
       (∃ q ∈ C.startsT a, s.mask.testBit q.lhs = true ∧
          θ' = (fresh q q.lhs i).step q.rhs.tail (.raw t))) := by
  intro ts
  induction ts with
  | nil => simp [shift]
  | cons at' ts ih =>
    obtain ⟨a, t⟩ := at'
    simp only [shift, mem_pastT, mem_pastFirst, ih, List.mem_cons]
    constructor
    · rintro ((⟨a', t', h, h'⟩ | h) | h)
      · exact ⟨a', t', .inr h, h'⟩
      · exact ⟨a, t, .inl rfl, .inr h⟩
      · exact ⟨a, t, .inl rfl, .inl h⟩
    · rintro ⟨a', t', h | h, h'⟩
      · cases h
        rcases h' with h' | h'
        · exact .inr h'
        · exact .inl (.inr h')
      · exact .inl (.inl ⟨a', t', h, h'⟩)

/-- A production that starts with the terminal `a`. -/
theorem firstT_eq {q : Prod} {a : Nat} (h : CG.firstT q = some a) : ∃ rest, q.rhs = .t a :: rest := by
  simp only [CG.firstT] at h
  split at h
  · rename_i b rest hr; cases h; exact ⟨rest, hr⟩
  · simp at h

/-- `k` gives the input element after boundary `i`: terminals that it is, and at least all of those
that may come next. -/
structure Gives (C : CG) (I : Input) (goals : List Nat) (i : Nat) (k : Tok) : Prop where
  sound : ∀ a t, (a, t) ∈ k.terms → I.term i a t
  all : ∀ a t, I.term i a t → Permits C I goals i a → (a, t) ∈ k.terms

/-- `shift` gives the items past the next input element, and all of them. -/
theorem shift_item (hC : C.Ok) {i : Nat} {s : Cur} (right : CurRight C I goals i s) {k : Tok}
    (hk : Gives C I goals i k) {θ' : Thread} (h : θ' ∈ shift C i s k.terms) :
    Item C I goals (i + 1) θ' := by
  obtain ⟨a, t, hm, ⟨θ, hs, rest, hr, rfl⟩ | ⟨q, hq, hb, rfl⟩⟩ := mem_shift.mp h
  · exact .t (right.scan θ hs).1 hr (hk.sound a t hm)
  · obtain ⟨hq, hf⟩ := (hC.startT _ _).mp hq
    obtain ⟨rest, hr⟩ := firstT_eq hf
    rw [hr]
    exact .t (right.col.mask _ hb q hq) hr (hk.sound a t hm)

theorem shift_all (hC : C.Ok) {i : Nat} {s : Cur} (right : CurRight C I goals i s) {k : Tok}
    {θ : Thread} {a : Nat} {t : Raw} {rest : List Sym} (h : Item C I goals i θ)
    (hr : θ.rest = .t a :: rest) (hm : (a, t) ∈ k.terms) :
    θ.step rest (.raw t) ∈ shift C i s k.terms := by
  refine mem_shift.mpr ⟨a, t, hm, ?_⟩
  rcases right.scan_all θ a rest h hr with hs | ⟨q, hb, hq, _, rfl⟩
  · exact .inl ⟨θ, hs, rest, hr, rfl⟩
  · have hr : q.rhs = .t a :: rest := hr
    refine .inr ⟨q, (hC.startT _ _).mpr ⟨hq, by simp [CG.firstT, hr]⟩, hb, ?_⟩
    rw [hr]; rfl

/-- Before any input or any item, `close` starts from nothing worked off. -/
theorem Inv.start {cols : Tab Col} {i : Nat} {todo : List Thread} {mask : Nat}
    (item : ∀ θ ∈ todo, Item C I goals i θ)
    (hmask : ∀ A, mask.testBit A = true → ∀ q ∈ C.prodsOf A, Item C I goals i (fresh q A i))
    (closed : ∀ A, mask.testBit A = true → ∀ q ∈ C.prodsOf A, ∀ D,
      CG.firstN q = some D → mask.testBit D = true)
    (spec : ∀ A, mask.testBit A = true → ∀ q ∈ C.prodsOf A, CG.plain q = false →
      fresh q A i ∈ todo) :
    Inv C I goals cols i (fun _ => False) todo (.start mask) where
  item := fun θ h => item θ (h.resolve_left id)
  mask := hmask
  wait := by simp [Cur.start]
  scan := by simp [Cur.start]
  done := by simp [Cur.start]
  uniq := by simp [Cur.start]
  seen := by simp [Cur.start, seenAt]
  e := fun _ h => h.elim
  z := fun _ h => h.elim
  into := fun _ h => h.elim
  call := fun _ h => h.elim
  ret := fun _ h => h.elim
  closed := closed
  spec := fun A hA q hq hp => .inr (spec A hA q hq hp)

theorem goals_spec (hC : C.Ok) : ∀ (As : List Nat),
    (∀ B, (St.goals C As).2.testBit B = true ↔ ∃ A ∈ As, (C.preOf A).testBit B = true) ∧
    (∀ θ ∈ (St.goals C As).1, ∃ A ∈ As, ∃ q ∈ C.specOf A, θ = fresh q q.lhs 0) ∧
    (∀ B, (St.goals C As).2.testBit B = true → ∀ q ∈ C.prodsOf B, CG.plain q = false →
      fresh q B 0 ∈ (St.goals C As).1) := by
  intro As
  induction As with
  | nil => simp [St.goals]
  | cons A As ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨fun B => ?_, fun θ h => ?_, fun B hB q hq hp => ?_⟩
    · simp only [St.goals, Nat.testBit_or, Bool.or_eq_true, h₁, List.mem_cons, exists_eq_or_imp]
      exact Or.comm
    · rcases mem_start.mp h with h | ⟨q, hq, _, rfl⟩
      · obtain ⟨A', hA, h⟩ := h₂ θ h; exact ⟨A', List.mem_cons_of_mem _ hA, h⟩
      · exact ⟨A, List.mem_cons_self, q, hq, rfl⟩
    · by_cases hs : (St.goals C As).2.testBit B = true
      · exact mem_start.mpr (.inl (h₃ B hs q hq hp))
      · have hl := hC.lhs B q hq
        simp only [St.goals, Nat.testBit_or, Bool.or_eq_true] at hB
        refine mem_start.mpr (.inr ⟨q, (hC.spec _ _).mpr ⟨?_, ?_, hp⟩, ?_, ?_⟩)
        · rw [hl]; exact hB.resolve_left hs
        · rw [hl]; exact hq
        · rw [hl]; simpa using hs
        · rw [hl]

end Engine

namespace St
open Engine
variable {C : CG} {I : Input} {goals : List Nat}

/-- The state is right: it holds exactly the items after the input up to its boundary. -/
structure Right (C : CG) (I : Input) (goals : List Nat) (s : St) : Prop where
  cols : ∀ θ, Item C I goals s.i θ → Goes C θ → θ.org < s.i → Kept C I goals s.cols θ.org
  cur  : CurRight C I goals s.i s.cur
  load : sumTo (weight C s.cols) s.i ≤ s.load

/-- What the goals predict are items. -/
theorem goal_items (hC : C.Ok) {A : Nat} (hA : A ∈ goals) : ∀ B, (C.preOf A).testBit B = true → ∀ q ∈ C.prodsOf B,
    Item C I goals 0 (fresh q B 0) := by
  refine hC.pre_ind A (fun B => ∀ q ∈ C.prodsOf B, Item C I goals 0 (fresh q B 0)) (fun q hq => .goal hA hq) ?_
  intro B hB q hq D hD q' hq'
  obtain ⟨rest', hrhs⟩ := firstN_iff.mp hD
  exact .call (hB q hq) hrhs fresh_isTail hq'

/-- The columns with the current one stored are right. -/
theorem Right.cols_set (hC : C.Ok) {s : St} (right : s.Right C I goals) (fit : s.i + 1 < 2 ^ Tab.depth) :
    ColsRight C I goals (s.i + 1) (s.cols.set s.i s.cur.toCol) :=
  colsRight_of_kept hC (kept_step hC fit right.cur.col right.cols)

/-- The sum of the weights with the current boundary. -/
theorem Right.load_set {s : St} (right : s.Right C I goals) (fit : s.i + 1 < 2 ^ Tab.depth) :
    sumTo (weight C (s.cols.set s.i s.cur.toCol)) (s.i + 1) ≤ s.load + (s.cur.wait.length + C.most) := by
  -- those of the boundaries before are as they were
  have old : ∀ n, n ≤ s.i → sumTo (weight C (s.cols.set s.i s.cur.toCol)) n = sumTo (weight C s.cols) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [sumTo, ih (by omega), weight, Tab.get?_set _ _ _ _ fit, show n ≠ s.i by omega, ite_false]
  have := right.load
  simp only [sumTo, old _ (Nat.le_refl _), weight, Tab.get?_set _ _ _ _ fit, ite_true]
  exact Nat.add_le_add_right this _

/-- The sum of the weights of some of the boundaries is not larger. -/
theorem _root_.EcmaParse.Engine.sumTo_weight_le {cols kept : Tab Col} (sub : ∀ j c, kept.get? j = some c → cols.get? j = some c) :
    ∀ n, sumTo (weight C kept) n ≤ sumTo (weight C cols) n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    refine Nat.add_le_add ih ?_
    simp only [weight]
    split
    · exact Nat.zero_le _
    · rename_i c hc; rw [sub n c hc]; exact Nat.le_refl _

/-- spec 015 FR17: dropping what no item can go back to keeps the state right, at the same boundary: `tidy` changes nothing that a parse gives. -/
theorem tidy_right {s : St} (right : s.Right C I goals) : (tidy s).Right C I goals ∧ (tidy s).i = s.i := by
  -- an item that began before and still goes on is one that reads or waits
  have asked : ∀ θ, Item C I goals s.i θ → Goes C θ → θ.org < s.i → θ.org ∈ orgs s.i s.cur.scan (orgs s.i s.cur.wait []) := by
    intro θ hi hg hlt
    have late : ∀ {mask : Nat}, ¬ Plain C s.i mask θ := by
      rintro mask ⟨q, _, _, _, rfl⟩; exact Nat.lt_irrefl _ hlt
    rcases hg with ⟨a, rest, hr⟩ | ⟨A, rest, hr, ht⟩
    · exact mem_orgs.mpr (.inr ⟨θ, (right.cur.scan_all θ a rest hi hr).resolve_right late, Nat.ne_of_lt hlt, rfl⟩)
    · exact mem_orgs.mpr (.inl (mem_orgs.mpr (.inr ⟨θ, (right.cur.col.all θ A rest hi hr ht).resolve_right late, Nat.ne_of_lt hlt, rfl⟩)))
  simp only [tidy]
  split
  · exact ⟨right, rfl⟩
  · split
    · rename_i cols n hk
      obtain ⟨sub, closed, all⟩ := keep_spec hk (fun j c h => by rw [Tab.get?_nil] at h; cases h) (fun j c h => by rw [Tab.get?_nil] at h; cases h)
      exact ⟨⟨fun θ hi hg hlt => (right.cols θ hi hg hlt).of_keep sub closed (all θ.org (.inr (asked θ hi hg hlt))), right.cur,
        Nat.le_trans (sumTo_weight_le sub s.i) right.load⟩, rfl⟩
    · exact ⟨⟨right.cols, right.cur, right.load⟩, rfl⟩

/-- The first state is right. -/
theorem init_right (hC : C.Ok) {zw : Nat → List Kid → Bool}
    (hzw : ∀ c ks, zw c ks = true ↔ I.zw 0 c (ks.map Kid.full))
    {s : St} (h : init C goals zw = .ok s) : s.Right C I goals ∧ s.i = 0 := by
  simp only [init, initFrom] at h
  split at h
  · rename_i cur hc
    cases h
    have hcols : ColsRight C I goals 0 .nil := fun θ hi hr => absurd (Item.org_lt hC hi hr) (Nat.not_lt_zero _)
    obtain ⟨g₁, g₂, g₃⟩ := goals_spec hC goals
    have pre : ∀ A ∈ goals, _ := fun A hA => goal_items (I := I) hC hA
    have inv : Inv C I goals .nil 0 (fun _ => False) (St.goals C goals).1
        (.start (St.goals C goals).2) := by
      refine Inv.start (fun θ h => ?_) (fun B hB => ?_) (fun B hB q hq D hD => ?_) g₃
      · obtain ⟨A, hA, q, hq, rfl⟩ := g₂ θ h
        obtain ⟨h₁, h₂, _⟩ := (hC.spec _ _).mp hq
        exact pre A hA _ h₁ q h₂
      · obtain ⟨A, hA, hB⟩ := (g₁ B).mp hB; exact pre A hA B hB
      · obtain ⟨A, hA, hB⟩ := (g₁ B).mp hB
        exact (g₁ D).mpr ⟨A, hA, hC.pre_step A B hB q hq D hD⟩
    obtain ⟨P, inv', _, hm⟩ := close_inv hC hcols hzw _ _ _ _ _ inv hc
    refine ⟨⟨fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _), inv'.right hC hcols (fun _ A hA => ?_) (fun j _ _ _ _ e => by omega),
      Nat.le_refl _⟩, rfl⟩
    exact hm A ((g₁ A).mpr ⟨A, hA, hC.pre_self A⟩)
  · cases h
  · cases h

/-- Reading an input element keeps the state right. -/
theorem feed_right (hC : C.Ok) {s s' : St} (right : s.Right C I goals) {k : Tok}
    (hk : Gives C I goals s.i k) {zw : Nat → List Kid → Bool}
    (hzw : ∀ c ks, zw c ks = true ↔ I.zw (s.i + 1) c (ks.map Kid.full)) (h : feed C s k zw = some (.ok s')) :
    s'.Right C I goals ∧ s'.i = s.i + 1 := by
  simp only [feed] at h
  split at h
  · cases h
  · rename_i θ θs hs
    split at h
    · rename_i hfit
      split at h
      · rename_i cur hc
        cases h
        have fit : s.i + 1 < 2 ^ Tab.depth := by
          simp only [Tab.fits, Nat.blt_eq] at hfit; simp only [Tab.depth]; omega
        have hcols := right.cols_set hC fit
        have inv : Inv C I goals (s.cols.set s.i s.cur.toCol) (s.i + 1) (fun _ => False) (θ :: θs)
            (.start 0) := by
          rw [← hs]
          exact Inv.start (fun θ h => shift_item hC right.cur hk h) (by simp) (by simp) (by simp)
        obtain ⟨P, inv', hP, _⟩ := close_inv hC hcols hzw _ _ _ _ _ inv hc
        refine tidy_right ⟨fun θ hi _ hlt => kept_step hC fit right.cur.col right.cols θ hi hlt, inv'.right hC hcols (fun e => by omega) ?_,
          right.load_set fit⟩
        intro j θ' a r rest e hi hr hm
        obtain rfl : j = s.i := by omega
        have := hk.all a r hm (EcmaParse.permits_iff.mpr ⟨θ', rest, hi, hr⟩)
        exact hP _ (.inr (by rw [← hs]; exact shift_all hC right.cur hi hr this))
      · cases h
      · cases h
    · cases h

/-- `permits` answers what the grammar permits. -/
theorem Right.permits_iff (hC : C.Ok) {s : St} (right : s.Right C I goals) (a : Nat) :
    s.permits C a = true ↔ Permits C I goals s.i a := by
  rw [EcmaParse.permits_iff]
  simp only [permits, Bool.or_eq_true, List.any_eq_true, hasBit_eq]
  constructor
  · rintro (⟨θ, hs, h⟩ | ⟨q, hq, hb⟩)
    · split at h
      · rename_i b rest hr
        obtain rfl := Nat.eq_of_beq_eq_true h
        exact ⟨θ, rest, (right.cur.scan θ hs).1, hr⟩
      · cases h
    · obtain ⟨hq, hf⟩ := (hC.startT _ _).mp hq
      obtain ⟨rest, hr⟩ := firstT_eq hf
      exact ⟨_, rest, right.cur.col.mask _ hb q hq, hr⟩
  · rintro ⟨θ, rest, h, hr⟩
    rcases right.cur.scan_all θ a rest h hr with hs | ⟨q, hb, hq, _, rfl⟩
    · exact .inl ⟨θ, hs, by simp [hr]⟩
    · have hr : q.rhs = .t a :: rest := hr
      exact .inr ⟨q, (hC.startT _ _).mpr ⟨hq, by simp [CG.firstT, hr]⟩, hb⟩

/-- An input element is refused exactly when nothing that it is, is permitted. -/
theorem Right.feed_none (hC : C.Ok) {s : St} (right : s.Right C I goals) {k : Tok}
    {zw : Nat → List Kid → Bool} :
    feed C s k zw = none ↔ ∀ a t, (a, t) ∈ k.terms → ¬ Permits C I goals s.i a := by
  have key : feed C s k zw = none ↔ shift C s.i s.cur k.terms = [] := by
    simp only [feed]
    split
    · simp_all
    · split
      · split <;> simp_all
      · simp_all
  rw [key]
  constructor
  · intro h a t hm hp
    obtain ⟨θ, rest, hi, hr⟩ := EcmaParse.permits_iff.mp hp
    have := shift_all hC right.cur hi hr hm
    rw [h] at this; cases this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro θ' hθ
    obtain ⟨a, t, hm, ⟨θ, hs, rest, hr, _⟩ | ⟨q, hq, hb, _⟩⟩ := mem_shift.mp hθ
    · exact h a t hm (EcmaParse.permits_iff.mpr ⟨θ, rest, (right.cur.scan θ hs).1, hr⟩)
    · obtain ⟨hq, hf⟩ := (hC.startT _ _).mp hq
      obtain ⟨rest, hr⟩ := firstT_eq hf
      exact h a t hm (EcmaParse.permits_iff.mpr
        ⟨_, rest, right.cur.col.mask _ hb q hq, hr⟩)

theorem find_some {A : Nat} {t : Raw} : ∀ {ds : List Done}, result.find A ds = some t →
    ∃ k, ⟨0, A, k⟩ ∈ ds ∧ k.full = t := by
  intro ds
  induction ds with
  | nil => intro h; cases h
  | cons d ds ih =>
    intro h
    simp only [result.find] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true, Nat.beq_eq] at hd
      cases h
      obtain ⟨h₁, h₂⟩ := hd
      have : d = ⟨0, A, d.tree⟩ := by cases d; simp_all
      exact ⟨d.tree, by rw [← this]; exact List.mem_cons_self, rfl⟩
    · obtain ⟨k, hk, h⟩ := ih h; exact ⟨k, List.mem_cons_of_mem _ hk, h⟩

theorem find_none {A : Nat} : ∀ {ds : List Done}, result.find A ds = none →
    ∀ t, ⟨0, A, t⟩ ∉ ds := by
  intro ds
  induction ds with
  | nil => intro _ t h; cases h
  | cons d ds ih =>
    intro h t hm
    simp only [result.find] at h
    split at h
    · cases h
    · rename_i hd
      rcases List.mem_cons.mp hm with rfl | hm
      · simp at hd
      · exact ih h t hm

/-- A tree that the engine returns is a derivation. -/
theorem Right.result_der {s : St} (right : s.Right C I goals) {A : Nat} {t : Raw}
    (h : s.result A = some t) : Der C I A 0 s.i t := by
  obtain ⟨k, hm, rfl⟩ := find_some h
  obtain ⟨θ, hi, hr, hd⟩ := right.cur.done _ hm
  simp only [Done.mk.injEq] at hd
  obtain ⟨ho, hn, ht⟩ := hd
  rw [ho, hn, ht]; exact hi.der hr

/-- A tree that the engine returns is a derivation, and the only one. -/
theorem Right.result_sound {s : St} (right : s.Right C I goals) {A : Nat} (hA : A ∈ goals)
    {t : Raw} (h : s.result A = some t) :
    Der C I A 0 s.i t ∧ ∀ t', Der C I A 0 s.i t' → t' = t := by
  refine ⟨right.result_der h, fun t' h' => ?_⟩
  obtain ⟨k, hm, rfl⟩ := find_some h
  obtain ⟨θ', hi', hr', ho, hn, rfl⟩ := Item.of_der hA h'
  have hm' := right.cur.done_all θ' hi' hr'
  have := right.cur.uniq _ hm _ hm' ho.symm hn.symm
  simp only [Done.mk.injEq] at this
  rw [this.2.2]

/-- A derivation that exists is returned. -/
theorem Right.result_complete {s : St} (right : s.Right C I goals) {A : Nat} (hA : A ∈ goals)
    {t : Raw} (h : Der C I A 0 s.i t) : s.result A = some t := by
  obtain ⟨θ, hi, hr, ho, hn, ht⟩ := Item.of_der hA h
  have hm := right.cur.done_all θ hi hr
  rw [ho, hn] at hm
  cases hf : s.result A with
  | none => exact absurd hm (find_none hf _)
  | some t' => exact congrArg some ((right.result_sound hA hf).2 t h).symm

/-- `has` tells whether there is a tree. -/
theorem Right.has_iff {s : St} (right : s.Right C I goals) {A : Nat} :
    s.has A = true ↔ ∃ t, s.result A = some t := by
  rw [has, hasBit_eq, right.cur.seen]
  constructor
  · rintro ⟨⟨_, _, k⟩, hd, rfl, rfl⟩
    cases hf : s.result _ with
    | none => exact absurd hd (find_none hf k)
    | some t => exact ⟨t, rfl⟩
  · rintro ⟨t, h⟩
    obtain ⟨k, hk, _⟩ := find_some h
    exact ⟨_, hk, rfl, rfl⟩

/-- An item after some input came through every boundary before it. -/
theorem _root_.EcmaParse.Item.through {i : Nat} {θ : Thread} (h : Item C I goals i θ) :
    ∀ j, j < i → ∃ a t, Permits C I goals j a ∧ I.term j a t := by
  induction h with
  | goal => intro j hj; omega
  | @t i θ a r rest h hr hk ih =>
    intro j hj
    by_cases e : j = i
    · subst e; exact ⟨a, r, EcmaParse.permits_iff.mpr ⟨θ, rest, h, hr⟩, hk⟩
    · exact ih j (by omega)
  | e _ _ ih => exact ih
  | z _ _ _ ih => exact ih
  | call _ _ _ _ ih => exact ih
  | tcall _ _ _ _ ih => exact ih
  | ret _ _ _ _ _ ih _ => exact ih

/-- When the next input element is not permitted, or there is none, nothing that a goal derives
reaches past here. -/
theorem _root_.EcmaParse.Der.stuck {A i j : Nat} {t : Raw} (hA : A ∈ goals) (h : Der C I A 0 i t)
    (hn : ∀ a t, I.term j a t → ¬ Permits C I goals j a) : i ≤ j := by
  obtain ⟨θ, hi, _⟩ := Item.of_der hA h
  by_cases hlt : j < i
  · obtain ⟨a, t', hp, hk⟩ := hi.through j hlt
    exact absurd hp (hn a t' hk)
  · omega

/-- An input element that `feed` refuses is not permitted. -/
theorem Right.refused (hC : C.Ok) {s : St} (right : s.Right C I goals) {k : Tok}
    (hk : Gives C I goals s.i k) {zw : Nat → List Kid → Bool} (h : feed C s k zw = none) :
    ∀ a t, I.term s.i a t → ¬ Permits C I goals s.i a :=
  fun a t ht hp => (right.feed_none hC).mp h a t (hk.all a t ht hp) hp

/-- Items depend only on the input before them and on the checks up to their boundary. -/
theorem _root_.EcmaParse.Item.congr (hC : C.Ok) {I' : Input} {n i : Nat} {θ : Thread}
    (ht : ∀ j, j < n → ∀ a t, I.term j a t → I'.term j a t)
    (hz : ∀ j, j ≤ n → ∀ c ks, I.zw j c ks → I'.zw j c ks)
    (h : Item C I goals i θ) : i ≤ n → Item C I' goals i θ := by
  induction h with
  | goal hA hq => intro _; exact .goal hA hq
  | t _ hr hk ih => intro hi; exact .t (ih (by omega)) hr (ht _ (by omega) _ _ hk)
  | e _ hr ih => intro hi; exact .e (ih hi) hr
  | z _ hr hc ih => intro hi; exact .z (ih hi) hr (hz _ hi _ _ hc)
  | call _ hr hn hq ih => intro hi; exact .call (ih hi) hr hn hq
  | tcall _ hr hn hq ih => intro hi; exact .tcall (ih hi) hr hn hq
  | ret h hr _ hr' hn ih ih' =>
    intro hi
    have := Engine.Item.org_lt hC h hr
    exact .ret (ih hi) hr (ih' (by omega)) hr' hn

/-- A right state stays right when input is added after it. -/
theorem Right.congr (hC : C.Ok) {I' : Input} {s : St} (right : s.Right C I goals)
    (ht : ∀ j, j < s.i → ∀ a t, I.term j a t ↔ I'.term j a t)
    (hz : ∀ j, j ≤ s.i → ∀ c ks, I.zw j c ks ↔ I'.zw j c ks) : s.Right C I' goals := by
  have to : ∀ {i θ}, i ≤ s.i → (Item C I goals i θ ↔ Item C I' goals i θ) := fun hi =>
    ⟨fun h => h.congr hC (fun j hj a t => (ht j hj a t).mp) (fun j hj c ks => (hz j hj c ks).mp) hi,
      fun h => h.congr hC (fun j hj a t => (ht j hj a t).mpr) (fun j hj c ks => (hz j hj c ks).mpr) hi⟩
  have col : ∀ {i c}, i ≤ s.i → ColRight C I goals i c → ColRight C I' goals i c := fun hi h => {
    wait := fun θ hθ => ⟨(to hi).mp (h.wait θ hθ).1, (h.wait θ hθ).2⟩
    mask := fun A hA q hq => (to hi).mp (h.mask A hA q hq)
    all := fun θ A rest hθ => h.all θ A rest ((to hi).mpr hθ) }
  have kept : ∀ {j}, Kept C I goals s.cols j → j ≤ s.i → Kept C I' goals s.cols j := fun h => by
    induction h with
    | mk hc right _ ih => intro hj; exact .mk hc (col hj right) fun θ hθ hlt => ih θ hθ hlt (Nat.le_trans (Nat.le_of_lt hlt) hj)
  have le := Nat.le_refl s.i
  exact {
    load := right.load
    cols := fun θ hi hg hlt => kept (right.cols θ ((to le).mpr hi) hg hlt) (Nat.le_of_lt hlt)
    cur := {
      col := col le right.cur.col
      scan := fun θ hθ => ⟨(to le).mp (right.cur.scan θ hθ).1, (right.cur.scan θ hθ).2⟩
      scan_all := fun θ a rest hθ => right.cur.scan_all θ a rest ((to le).mpr hθ)
      done := fun d hd => by
        obtain ⟨θ, hθ, h⟩ := right.cur.done d hd; exact ⟨θ, (to le).mp hθ, h⟩
      done_all := fun θ hθ => right.cur.done_all θ ((to le).mpr hθ)
      uniq := right.cur.uniq
      seen := right.cur.seen } }

end St
end EcmaParse
