import EcmaParse.Engine.Exact

/-!
# The work at a boundary has an end

`close` works off the items at a boundary one by one, with fuel. `Engine.fuel` is always enough (`close_ends`): each instance is
complete once, each nonterminal is predicted once, and `CG.cost` says how many steps one item leads to by itself. So the engine stops
only when its tables cannot index any more input (`St.init_ends`, `St.feed_ends`).
-/

namespace EcmaParse
namespace Engine

/-! ## Counting -/

theorem sumTo_le {f g : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → f j ≤ g j) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumTo_le fun j hj => h j (by omega)) (h n (by omega))

/-- One of the numbers is less by `d`. -/
theorem sumTo_drop {f g : Nat → Nat} {o d : Nat} : ∀ {n : Nat}, (∀ j, j < n → f j ≤ g j) → o < n → f o + d ≤ g o →
    sumTo f n + d ≤ sumTo g n
  | 0, _, ho, _ => by omega
  | n + 1, h, ho, hd => by
    simp only [sumTo]
    by_cases e : o = n
    · subst e
      have := sumTo_le fun j (hj : j < o) => h j (by omega)
      omega
    · have := sumTo_drop (n := n) (fun j hj => h j (by omega)) (by omega) hd
      have := h n (by omega)
      omega

/-- How many of the numbers below `N` are not in the set `m`. -/
def free (N m : Nat) : Nat := sumTo (fun A => (!m.testBit A).toNat) N

theorem free_le {N m m' : Nat} (h : ∀ A, m.testBit A = true → m'.testBit A = true) : free N m' ≤ free N m := by
  refine sumTo_le fun A _ => ?_
  cases hm : m.testBit A with
  | true => rw [h A hm]; exact Nat.le_refl _
  | false => cases m'.testBit A <;> decide

theorem free_lt {N m m' A : Nat} (h : ∀ A, m.testBit A = true → m'.testBit A = true) (hA : A < N) (h₀ : m.testBit A = false)
    (h₁ : m'.testBit A = true) : free N m' + 1 ≤ free N m := by
  refine sumTo_drop (fun B _ => ?_) hA (by rw [h₀, h₁]; decide)
  cases hm : m.testBit B with
  | true => rw [h B hm]; exact Nat.le_refl _
  | false => cases m'.testBit B <;> decide

theorem free_le_size (N m : Nat) : free N m ≤ N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    have : (!m.testBit N).toNat ≤ 1 := by cases m.testBit N <;> decide
    simp only [free, sumTo] at ih ⊢; omega

end Engine

namespace Engine
variable {C : CG}

/-! ## The steps of an item -/

theorem sumSome_mono {f g : Prod → Option Nat} : ∀ {qs : List Prod} {n : Nat}, (∀ q ∈ qs, ∀ k, f q = some k → g q = some k) →
    CG.sumSome (qs.map f) = some n → CG.sumSome (qs.map g) = some n
  | [], _, _, h => h
  | q :: qs, n, hfg, h => by
    simp only [List.map_cons] at h ⊢
    cases hq : f q with
    | none => rw [hq] at h; cases h
    | some k =>
      rw [hq] at h
      rw [hfg q List.mem_cons_self k hq]
      simp only [CG.sumSome, Option.map_eq_some_iff] at h ⊢
      obtain ⟨m, hm, rfl⟩ := h
      exact ⟨m, sumSome_mono (fun q hq => hfg q (List.mem_cons_of_mem _ hq)) hm, rfl⟩

/-- More nesting changes no cost. -/
theorem cost_succ : ∀ {f : Nat} {ss : List Sym} {k : Nat}, C.cost f ss = some k → C.cost (f + 1) ss = some k
  | 0, _, _, h => by cases h
  | _ + 1, [], _, h => h
  | _ + 1, .t _ :: _, _, h => h
  | f + 1, .e _ :: rest, k, h => by
    simp only [CG.cost, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    simp only [CG.cost.eq_4]; rw [cost_succ hm]; rfl
  | f + 1, .z _ :: rest, k, h => by
    simp only [CG.cost, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    simp only [CG.cost.eq_5]; rw [cost_succ hm]; rfl
  | f + 1, .n A :: rest, k, h => by
    unfold CG.cost at h ⊢
    cases ht : C.mayTail A rest with
    | false => rw [ht] at h; exact h
    | true =>
      rw [ht] at h
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨m, hm, rfl⟩ := h
      exact ⟨m, sumSome_mono (fun q _ k hk => cost_succ hk) hm, rfl⟩

theorem cost_pos : ∀ {f : Nat} {ss : List Sym} {k : Nat}, C.cost f ss = some k → 1 ≤ k
  | 0, _, _, h => by cases h
  | _ + 1, [], _, h => by cases h; exact Nat.le_refl _
  | _ + 1, .t _ :: _, _, h => by cases h; exact Nat.le_refl _
  | f + 1, .e _ :: rest, k, h => by
    simp only [CG.cost, Option.map_eq_some_iff] at h; obtain ⟨m, _, rfl⟩ := h; omega
  | f + 1, .z _ :: rest, k, h => by
    simp only [CG.cost, Option.map_eq_some_iff] at h; obtain ⟨m, _, rfl⟩ := h; omega
  | f + 1, .n A :: rest, k, h => by
    unfold CG.cost at h
    split at h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨m, _, rfl⟩ := h; omega
    · cases h; exact Nat.le_refl _

/-- The steps for an item. -/
def steps (C : CG) (θ : Thread) : Nat := (C.cost CG.nesting θ.rest).getD 0

/-- The steps for a list of items. -/
def total (C : CG) : List Thread → Nat
  | [] => 0
  | θ :: θs => steps C θ + total C θs

/-- The item is one of a grammar whose numbers are right. -/
structure Tame (C : CG) (θ : Thread) : Prop where
  nt : θ.nt < C.size
  cost : ∀ s, s <:+ θ.rest → ∃ k, C.cost CG.nesting s = some k ∧ k ≤ C.most

theorem Tame.steps_le {θ : Thread} (h : Tame C θ) : steps C θ ≤ C.most := by
  obtain ⟨k, hk, hm⟩ := h.cost _ (List.suffix_refl _)
  simp only [steps, hk, Option.getD_some]; exact hm

theorem Tame.steps_pos {θ : Thread} (h : Tame C θ) : 1 ≤ steps C θ := by
  obtain ⟨k, hk, _⟩ := h.cost _ (List.suffix_refl _)
  simp only [steps, hk, Option.getD_some]; exact cost_pos hk

/-- Past its first symbol. -/
theorem Tame.tail {θ θ' : Thread} {x : Sym} {rest : List Sym} (h : Tame C θ) (hr : θ.rest = x :: rest) (hn : θ'.nt = θ.nt)
    (hr' : θ'.rest = rest) : Tame C θ' :=
  ⟨by rw [hn]; exact h.nt, fun s hs => h.cost s (by rw [hr]; rw [hr'] at hs; exact hs.trans (List.suffix_cons _ _))⟩

theorem _root_.EcmaParse.CG.Tame.fresh (tame : C.Tame) {A i : Nat} {q : Prod} (h : q ∈ C.prodsOf A) : Tame C (fresh q A i) :=
  ⟨tame.small A q h, tame.cost A q h⟩

/-! ## What the lists add -/

theorem pastN_tame {A : Nat} {t : Kid} : ∀ {θs acc : List Thread}, (∀ θ ∈ θs, Tame C θ) →
    total C (pastN A t θs acc) ≤ total C acc + C.most * θs.length
  | [], acc, _ => by simp [pastN]
  | θ :: θs, acc, h => by
    have hθ := h θ List.mem_cons_self
    have hs : ∀ θ ∈ θs, Tame C θ := fun θ hm => h θ (List.mem_cons_of_mem _ hm)
    simp only [pastN, List.length_cons, Nat.mul_succ]
    split
    · rename_i B rest hr
      split
      · refine Nat.le_trans (pastN_tame hs) ?_
        have := (hθ.tail (θ' := θ.step rest t) hr rfl rfl).steps_le
        simp only [total]; omega
      · exact Nat.le_trans (pastN_tame hs) (by omega)
    · exact Nat.le_trans (pastN_tame hs) (by omega)

theorem pastFirst_tame (tame : C.Tame) {mask org : Nat} {t : Kid} : ∀ {qs : List Prod} {acc : List Thread},
    (∀ q ∈ qs, q ∈ C.prodsOf q.lhs) → total C (pastFirst mask org t qs acc) ≤ total C acc + C.most * qs.length
  | [], acc, _ => by simp [pastFirst]
  | q :: qs, acc, h => by
    have hq := h q List.mem_cons_self
    have hs : ∀ q ∈ qs, q ∈ C.prodsOf q.lhs := fun q hm => h q (List.mem_cons_of_mem _ hm)
    simp only [pastFirst, List.length_cons, Nat.mul_succ]
    split
    · refine Nat.le_trans (pastFirst_tame tame hs) ?_
      have := (step_first tame hq (org := org) (t := t)).steps_le
      simp only [total]; omega
    · exact Nat.le_trans (pastFirst_tame tame hs) (by omega)
where
  step_first (tame : C.Tame) {q : Prod} {org : Nat} {t : Kid} (h : q ∈ C.prodsOf q.lhs) :
      Tame C ((fresh q q.lhs org).step q.rhs.tail t) :=
    ⟨tame.small _ q h, fun s hs => tame.cost _ q h s (hs.trans (List.tail_suffix _))⟩

theorem start_tame (tame : C.Tame) {old i : Nat} : ∀ {qs : List Prod} {acc : List Thread},
    (∀ q ∈ qs, q ∈ C.prodsOf q.lhs) → total C (start old i qs acc) ≤ total C acc + C.most * qs.length
  | [], acc, _ => by simp [start]
  | q :: qs, acc, h => by
    have hq := h q List.mem_cons_self
    have hs : ∀ q ∈ qs, q ∈ C.prodsOf q.lhs := fun q hm => h q (List.mem_cons_of_mem _ hm)
    simp only [start, List.length_cons, Nat.mul_succ]
    split
    · exact Nat.le_trans (start_tame tame hs) (by omega)
    · refine Nat.le_trans (start_tame tame hs) ?_
      have := (CG.Tame.fresh tame hq (i := i)).steps_le
      simp only [total]; omega

/-- Nothing is added for nonterminals that are predicted already. -/
theorem start_old {old i : Nat} : ∀ {qs : List Prod} {acc : List Thread}, (∀ q ∈ qs, old.testBit q.lhs = true) →
    start old i qs acc = acc
  | [], _, _ => rfl
  | q :: qs, acc, h => by
    simp only [start, hasBit_eq, h q List.mem_cons_self]
    exact start_old fun q hm => h q (List.mem_cons_of_mem _ hm)

/-- The productions of a tail call take what its cost says. -/
theorem startInto_total {θ : Thread} {f : Nat} : ∀ {qs : List Prod} {acc : List Thread} {n : Nat},
    f ≤ CG.nesting → CG.sumSome (qs.map fun q => C.cost f q.rhs) = some n → total C (startInto θ qs acc) = total C acc + n
  | [], acc, n, _, h => by cases h; rfl
  | q :: qs, acc, n, hf, h => by
    simp only [List.map_cons] at h
    cases hq : C.cost f q.rhs with
    | none => rw [hq] at h; cases h
    | some k =>
      rw [hq] at h
      simp only [CG.sumSome, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      have up : ∀ d, C.cost (f + d) q.rhs = some k := fun d => by
        induction d with
        | zero => exact hq
        | succ d ih => exact cost_succ ih
      have := up (CG.nesting - f)
      rw [show f + (CG.nesting - f) = CG.nesting by omega] at this
      simp only [startInto, startInto_total (θ := θ) hf hm, total, steps, Thread.into, this, Option.getD_some]
      omega

/-! ## The items are those of the grammar -/

variable {I : Input} {goals : List Nat}

/-- Every item is one of the grammar. -/
theorem _root_.EcmaParse.Item.tame (tame : C.Tame) {i : Nat} {θ : Thread} (h : Item C I goals i θ) : Tame C θ := by
  induction h with
  | goal _ hq => exact tame.fresh hq
  | t _ hr _ ih => exact ih.tail hr rfl rfl
  | e _ hr ih => exact ih.tail hr rfl rfl
  | z _ hr _ ih => exact ih.tail hr rfl rfl
  | call _ _ _ hq _ => exact tame.fresh hq
  | tcall _ _ _ hq ih => exact ⟨ih.nt, tame.cost _ _ hq⟩
  | ret _ _ _ hr' _ _ ih => exact ih.tail hr' rfl rfl

/-- The steps that are left, at most: those of the items in `todo`; for each nonterminal that is not predicted yet its productions;
and for each instance that is not complete yet what waits for it. -/
def left (C : CG) (cols : Tab Col) (i : Nat) (todo : List Thread) (mask : Nat) (seen : Seen) : Nat :=
  total C todo + C.most * C.most * free C.size mask +
    sumTo (fun j => free C.size (seenAt j seen) * (C.most * weight C cols j)) i

theorem returns_tame (hC : C.Ok) (tame : C.Tame) {cols : Tab Col} {org A : Nat} {t : Kid} {acc : List Thread}
    (h : ∀ c, cols.get? org = some c → ∀ θ ∈ c.wait, Tame C θ) :
    total C (returns C cols org A t acc) ≤ total C acc + C.most * weight C cols org := by
  unfold returns weight
  cases hc : cols.get? org with
  | none => simp
  | some c =>
    have h₁ := pastN_tame (A := A) (t := t) (acc := pastFirst c.mask org t (C.startsN A) acc) (h c hc)
    have h₂ := pastFirst_tame tame (mask := c.mask) (org := org) (t := t) (acc := acc)
      fun q hq => ((hC.startN A q).mp hq).1
    have h₃ := Nat.mul_le_mul_left C.most (tame.startN A)
    simp only [Nat.mul_add]; omega

/-- The set of the nonterminals that are predicted has with each one all that can start it. -/
theorem closed_pre (hC : C.Ok) {mask : Nat} (closed : ∀ A, mask.testBit A = true → ∀ q ∈ C.prodsOf A, ∀ D,
    CG.firstN q = some D → mask.testBit D = true) {A : Nat} (hA : mask.testBit A = true) :
    ∀ B, (C.preOf A).testBit B = true → mask.testBit B = true :=
  hC.pre_ind A (fun B => mask.testBit B = true) hA fun B hB q hq D hD => closed B hB q hq D hD

theorem start_left (hC : C.Ok) (tame : C.Tame) {mask i A : Nat} {todo : List Thread} (closed : ∀ A, mask.testBit A = true →
    ∀ q ∈ C.prodsOf A, ∀ D, CG.firstN q = some D → mask.testBit D = true) :
    total C (start mask i (C.specOf A) todo) + C.most * C.most * free C.size (mask ||| C.preOf A) ≤
      total C todo + C.most * C.most * free C.size mask := by
  have mono : ∀ B, mask.testBit B = true → (mask ||| C.preOf A).testBit B = true := fun B hB => by
    rw [Nat.testBit_or, hB, Bool.true_or]
  have le := Nat.mul_le_mul_left (C.most * C.most) (free_le (N := C.size) mono)
  by_cases hA : mask.testBit A = true
  · rw [start_old fun q hq => closed_pre hC closed hA _ ((hC.spec A q).mp hq).1]
    omega
  · by_cases none : C.prodsOf A = []
    · have only := hC.pre_ind A (· = A) rfl fun B hB q hq D _ => by subst hB; rw [none] at hq; cases hq
      have : C.specOf A = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
        obtain ⟨h₁, h₂, _⟩ := (hC.spec A q).mp hq
        rw [only _ h₁, none] at h₂; cases h₂
      rw [this]; simp only [start]; omega
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ none
      have lt := free_lt (N := C.size) mono (tame.small A q hq) (by simpa using hA) (by rw [Nat.testBit_or, hC.pre_self, Bool.or_true])
      have := Nat.mul_le_mul_left (C.most * C.most) lt
      have h₁ := start_tame tame (old := mask) (i := i) (acc := todo) (fun q hq => ((hC.spec A q).mp hq).2.1)
      have h₂ := Nat.mul_le_mul_left C.most (tame.spec A)
      rw [Nat.mul_succ] at this
      omega

/-- One step fewer past a symbol that reads nothing. -/
theorem steps_past {θ θ' : Thread} {x : Sym} {rest : List Sym} (h : Tame C θ) (hr : θ.rest = x :: rest) (hr' : θ'.rest = rest)
    (hx : ∀ f, C.cost (f + 1) (x :: rest) = (C.cost f rest).map (· + 1)) : steps C θ' + 1 = steps C θ := by
  obtain ⟨k, hk, _⟩ := h.cost _ (List.suffix_refl _)
  rw [hr] at hk
  have hk' := hk
  rw [show CG.nesting = 31 + 1 from rfl, hx, Option.map_eq_some_iff] at hk'
  obtain ⟨m, hm, rfl⟩ := hk'
  have := cost_succ hm
  rw [steps, steps, hr, hr', hk, show CG.nesting = 31 + 1 from rfl, this]
  rfl

/-- With more fuel than steps that are left, `close` does not run out of it. -/
theorem close_ends (hC : C.Ok) (tame : C.Tame) {cols : Tab Col} {i : Nat} (hcols : ColsRight C I goals i cols)
    {zw : Nat → List Kid → Bool} (hzw : ∀ c ks, zw c ks = true ↔ I.zw i c (ks.map Kid.full)) :
    ∀ (f : Nat) (todo : List Thread) (s : Cur), (∀ θ ∈ todo, Item C I goals i θ) →
      (∀ A, s.mask.testBit A = true → ∀ q ∈ C.prodsOf A, ∀ D, CG.firstN q = some D → s.mask.testBit D = true) →
      left C cols i todo s.mask s.seen < f → close C cols zw i f todo s ≠ .limit := by
  intro f
  induction f with
  | zero => intro todo s _ _ h; omega
  | succ f ih =>
    intro todo s item closed h
    cases todo with
    | nil => simp only [close]; exact nofun
    | cons θ todo =>
      have hθ := item θ List.mem_cons_self
      have tθ := hθ.tame tame
      have item' : ∀ x ∈ todo, Item C I goals i x := fun x hx => item x (List.mem_cons_of_mem _ hx)
      have pos := tθ.steps_pos
      simp only [left, total] at h
      cases hr : θ.rest with
      | nil =>
        simp only [close, hr]
        split
        · exact nofun
        · rename_i seen hm
          have lt := Item.org_lt hC hθ hr
          have wait : ∀ c, cols.get? θ.org = some c → ∀ x ∈ c.wait, Tame C x := fun c hc x hx => by
            obtain ⟨c', hc', right⟩ := hcols θ hθ hr
            rw [hc] at hc'; cases hc'
            exact (right.wait x hx).1.tame tame
          refine ih _ _ (fun x hx => ?_) closed ?_
          · rcases mem_returns.mp hx with hx | hx
            · exact item' x hx
            · exact returns_item hC hcols hθ hr hx
          · have h₁ := returns_tame hC tame (A := θ.nt) (t := θ.tree) (acc := todo) wait
            have new : (seenAt θ.org s.seen).testBit θ.nt = false := by
              cases hb : (seenAt θ.org s.seen).testBit θ.nt with
              | false => rfl
              | true => rw [mark_none.mpr hb] at hm; cases hm
            have more : ∀ o B, (seenAt o s.seen).testBit B = true → (seenAt o seen).testBit B = true :=
              fun o B hB => (mark_some hm o B).mpr (.inl hB)
            have h₂ : sumTo (fun j => free C.size (seenAt j seen) * (C.most * weight C cols j)) i +
                C.most * weight C cols θ.org ≤ sumTo (fun j => free C.size (seenAt j s.seen) * (C.most * weight C cols j)) i := by
              refine sumTo_drop (fun j _ => Nat.mul_le_mul_right _ (free_le (more j))) lt ?_
              have := Nat.mul_le_mul_right (C.most * weight C cols θ.org)
                (free_lt (more θ.org) tθ.nt new ((mark_some hm θ.org θ.nt).mpr (.inr ⟨rfl, rfl⟩)))
              rwa [Nat.succ_mul] at this
            simp only [left]; omega
      | cons sym rest =>
        cases sym with
        | t a =>
          simp only [close, hr]
          exact ih _ _ item' closed (by simp only [left]; omega)
        | e r =>
          simp only [close, hr]
          refine ih _ _ (fun x hx => ?_) closed ?_
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact .e hθ hr
            · exact item' x hx
          · have := steps_past (θ' := θ.step rest (.raw r)) tθ hr rfl fun _ => rfl
            simp only [left, total]; omega
        | z c =>
          simp only [close, hr]
          split
          · rename_i hz
            refine ih _ _ (fun x hx => ?_) closed ?_
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact .z hθ hr ((hzw _ _).mp hz)
              · exact item' x hx
            · have := steps_past (θ' := θ.skip rest) tθ hr rfl fun _ => rfl
              simp only [left, total]; omega
          · exact ih _ _ item' closed (by simp only [left]; omega)
        | n A =>
          simp only [close, hr]
          split
          · rename_i ht
            refine ih _ _ (fun x hx => ?_) closed ?_
            · rcases mem_startInto.mp hx with hx | ⟨q, hq, rfl⟩
              · exact item' x hx
              · exact .tcall hθ hr ht hq
            · -- its productions take what the cost of a tail call says
              obtain ⟨k, hk, _⟩ := tθ.cost _ (List.suffix_refl _)
              have hs : steps C θ = k := by simp only [steps, hk, Option.getD_some]
              rw [hr, show CG.nesting = 31 + 1 from rfl] at hk
              unfold CG.cost at hk
              rw [Thread.mayTail ht] at hk
              simp only [Option.map_eq_some_iff] at hk
              obtain ⟨m, hm, rfl⟩ := hk
              have := startInto_total (θ := θ) (acc := todo) (f := 31) (by decide) hm
              simp only [left]; omega
          · rename_i ht
            refine ih _ _ (fun x hx => ?_) (fun B hB q hq D hD => ?_) ?_
            · rcases mem_start.mp hx with hx | ⟨q, hq, _, rfl⟩
              · exact item' x hx
              · obtain ⟨h₁, h₂, _⟩ := (hC.spec _ _).mp hq
                exact called_items hC hθ hr ht _ h₁ q h₂
            · rw [Nat.testBit_or, Bool.or_eq_true] at hB ⊢
              rcases hB with hB | hB
              · exact .inl (closed B hB q hq D hD)
              · exact .inr (hC.pre_step A B hB q hq D hD)
            · have := start_left hC tame (i := i) (A := A) (todo := todo) closed
              simp only [left]; omega

theorem total_le {n : Nat} : ∀ {θs : List Thread}, (∀ θ ∈ θs, steps C θ ≤ n) → total C θs ≤ n * θs.length
  | [], _ => Nat.zero_le _
  | θ :: θs, h => by
    have h₁ := h θ List.mem_cons_self
    have h₂ := total_le fun θ hm => h θ (List.mem_cons_of_mem _ hm)
    simp only [total, List.length_cons, Nat.mul_succ]; omega

/-- `fuel` is more than the steps that are left at the beginning. -/
theorem left_lt (tame : C.Tame) {cols : Tab Col} {i load mask : Nat} {todo : List Thread} (item : ∀ θ ∈ todo, Item C I goals i θ)
    (hload : sumTo (weight C cols) i ≤ load) : left C cols i todo mask [] < fuel C load todo.length := by
  have h₁ := total_le fun θ hm => ((item θ hm).tame tame).steps_le
  have h₂ := Nat.mul_le_mul_left (C.most * C.most) (free_le_size C.size mask)
  have h₃ : ∀ n, sumTo (fun j => free C.size (seenAt j []) * (C.most * weight C cols j)) n ≤
      C.most * (C.size * sumTo (weight C cols) n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := Nat.mul_le_mul_right (C.most * weight C cols n) (free_le_size C.size (seenAt n []))
      have e : C.size * (C.most * weight C cols n) = C.most * (C.size * weight C cols n) := Nat.mul_left_comm _ _ _
      simp only [sumTo, Nat.mul_add]; omega
  have h₃ := Nat.le_trans (h₃ i) (Nat.mul_le_mul_left C.most (Nat.mul_le_mul_left C.size hload))
  have e : C.most * C.most * C.size = C.most * (C.size * C.most) := by rw [Nat.mul_assoc, Nat.mul_comm C.size]
  simp only [left, fuel, Nat.mul_add]; omega

end Engine

namespace St
open Engine
variable {C : CG} {I : Input} {goals : List Nat}

/-- A parse begins without a limit. -/
theorem init_ends (hC : C.Ok) (tame : C.Tame) {zw : Nat → List Kid → Bool}
    (hzw : ∀ c ks, zw c ks = true ↔ I.zw 0 c (ks.map Kid.full)) : init C goals zw ≠ .limit := by
  obtain ⟨g₁, g₂, _⟩ := goals_spec hC goals
  have item : ∀ θ ∈ (St.goals C goals).1, Item C I goals 0 θ := fun θ h => by
    obtain ⟨A, hA, q, hq, rfl⟩ := g₂ θ h
    obtain ⟨h₁, h₂, _⟩ := (hC.spec _ _).mp hq
    exact goal_items hC hA _ h₁ q h₂
  have ends := close_ends hC tame (cols := .nil) (fun θ hi hr => absurd (Item.org_lt hC hi hr) (Nat.not_lt_zero _)) hzw _ (St.goals C goals).1
    (.start (St.goals C goals).2) item
    (fun B hB q hq D hD => by
      obtain ⟨A, hA, hB⟩ := (g₁ B).mp hB
      exact (g₁ D).mpr ⟨A, hA, hC.pre_step A B hB q hq D hD⟩)
    (left_lt tame item (Nat.le_refl _))
  simp only [init, initFrom]
  split
  · exact nofun
  · exact nofun
  · rename_i h; exact absurd h ends

/-- Reading an input element meets no limit but that of the tables. -/
theorem feed_ends (hC : C.Ok) (tame : C.Tame) {s : St} (right : s.Right C I goals) {k : Tok} (hk : Gives C I goals s.i k)
    {zw : Nat → List Kid → Bool} (hzw : ∀ c ks, zw c ks = true ↔ I.zw (s.i + 1) c (ks.map Kid.full)) (hi : s.i < 2 ^ 63) :
    feed C s k zw ≠ some .limit := by
  have hfit : Tab.fits s.i = true := by simp only [Tab.fits, Nat.blt_eq]; exact hi
  simp only [feed]
  split
  · exact nofun
  · rename_i θ θs hs
    simp only [hfit, ite_true]
    have item : ∀ x ∈ θ :: θs, Item C I goals (s.i + 1) x := fun x hx => shift_item hC right.cur hk (by rw [hs]; exact hx)
    have fit : s.i + 1 < 2 ^ Tab.depth := by simp only [Tab.depth]; omega
    have ends := close_ends hC tame (right.cols_set hC fit) hzw _ (θ :: θs) (.start 0) item (by simp [Cur.start])
      (left_lt tame item (right.load_set fit))
    split
    · exact nofun
    · exact nofun
    · rename_i h; exact absurd h ends

end St
end EcmaParse
