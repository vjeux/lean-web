import EcmaParse.Engine.Grammar

/-!
# Items

The engine works on items: a production being matched, and what to do when it is done. `Item C I
goals i θ` says which items are right at boundary `i`, as a deduction system; this file proves that
it describes exactly the derivations (`Item.der`, `Item.complete`) and what may come next
(`Item.open`, `Open.item`). The algorithm is compared with it in `Run.lean` and `Exact.lean`.
-/

namespace EcmaParse

/-- A tree as the items hold it. An instance that ends in a chain of tail calls is not closed until
its tree is asked for: closing it at every position would be quadratic in the length of a comment or
a string. -/
inductive Kid where
  | raw (r : Raw)
  | node (alt args : Nat) (kids : List Kid)
  /-- `last`, closed in each of `frames`: alternative, parameters and earlier children (latest
  first), the innermost first. -/
  | chain (frames : List (Nat × Nat × List Kid)) (last : Kid)
deriving Repr, Inhabited

/-- Close pending tail calls around `t`. -/
def closeFrames : List (Nat × Nat × List Raw) → Raw → Raw
  | [], t => t
  | (alt, args, ks) :: fs, t => closeFrames fs (.node alt args (ks.reverse ++ [t]))

mutual
/-- The tree of a `Kid`. -/
def Kid.full : Kid → Raw
  | .raw r => r
  | .node alt args ks => .node alt args (Kid.fullAll ks)
  | .chain fs last => closeFrames (Kid.fullFrames fs) last.full
/-- The trees of a list. -/
def Kid.fullAll : List Kid → List Raw
  | [] => []
  | k :: ks => k.full :: Kid.fullAll ks
/-- The frames of a chain with their trees. -/
def Kid.fullFrames : List (Nat × Nat × List Kid) → List (Nat × Nat × List Raw)
  | [] => []
  | (alt, args, ks) :: fs => (alt, args, Kid.fullAll ks) :: Kid.fullFrames fs
end

theorem Kid.fullAll_eq (ks : List Kid) : Kid.fullAll ks = ks.map Kid.full := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [Kid.fullAll, ih]; rfl

/-- The trees of a list whose latest is first, in front of `acc` in the order of the text; `none` when one of them is not closed yet. -/
def Kid.raws : List Kid → List Raw → Option (List Raw)
  | [], acc => some acc
  | .raw r :: ks, acc => Kid.raws ks (r :: acc)
  | _ :: _, _ => none

theorem Kid.raws_eq : ∀ {ks : List Kid} {acc rs : List Raw}, Kid.raws ks acc = some rs → rs = (ks.map Kid.full).reverse ++ acc := by
  intro ks
  induction ks with
  | nil => intro acc rs h; cases h; rfl
  | cons k ks ih =>
    intro acc rs h
    cases k with
    | raw r => rw [ih h]; simp [Kid.full]
    | node | chain => cases h

/-- The tree of a production whose children are `kids`, latest first. Where they are all closed it is a tree at once: nothing holds it twice
then, once here and once as what the parse gives. -/
def Kid.made (alt args : Nat) (kids : List Kid) : Kid :=
  match Kid.raws kids [] with
  | some rs => .raw (.node alt args rs)
  | none => .node alt args kids.reverse

/-- spec 015 FR17: a tree that is made at once is the one that the children say. -/
theorem Kid.made_full (alt args : Nat) (kids : List Kid) : (Kid.made alt args kids).full = .node alt args (kids.map Kid.full).reverse := by
  unfold Kid.made
  split
  · rename_i rs h; rw [Kid.raws_eq h, List.append_nil]; rfl
  · simp only [Kid.full, Kid.fullAll_eq, List.map_reverse]

/-- A production being matched. When `rest` is empty and the tail calls in `frames` are closed
around it, it completes an instance of `nt` that began at boundary `org`. -/
structure Thread where
  alt    : Nat
  args   : Nat
  rest   : List Sym
  /-- The children so far, latest first. -/
  kids   : List Kid
  /-- Instances waiting for their last child, which continue in this item (tail calls). -/
  frames : List (Nat × Nat × List Kid)
  org    : Nat
  nt     : Nat
deriving Repr

namespace Thread

/-- The tree of a finished item. -/
def tree (θ : Thread) : Kid :=
  match θ.frames with
  | [] => .made θ.alt θ.args θ.kids
  | fs => .chain fs (.made θ.alt θ.args θ.kids)

/-- The first symbol is matched: `r` is its tree. -/
def step (θ : Thread) (rest : List Sym) (r : Kid) : Thread := { θ with rest, kids := r :: θ.kids }

/-- The first symbol was a check that holds. -/
def skip (θ : Thread) (rest : List Sym) : Thread := { θ with rest }

/-- Start `q` as the last child of `θ`. -/
def into (θ : Thread) (q : Prod) : Thread :=
  { alt := q.alt, args := q.args, rest := q.rhs, kids := [],
    frames := (θ.alt, θ.args, θ.kids) :: θ.frames, org := θ.org, nt := θ.nt }

theorem tree_full (θ : Thread) :
    θ.tree.full = closeFrames (Kid.fullFrames θ.frames)
      (.node θ.alt θ.args (θ.kids.map Kid.full).reverse) := by
  unfold tree
  split
  · rename_i h; rw [h, Kid.made_full]; rfl
  · simp only [Kid.full, Kid.made_full]

end Thread

/-- Whether a call of `A` at the end of `θ` is a tail call: the instance goes on in the item itself, and nothing waits for it. Right
recursion has one item so, where it would have one for each level and all of them would be gone through at every position. So the
nonterminal that calls has to be one of those too, and has to have matched something. At its start it is no tail call: there `Col.mask`
stands for all that can come, whoever waits for it, and a tail call would take an item for each production, at every place where one
can start. -/
def Thread.isTail (C : CG) (θ : Thread) (A : Nat) (rest : List Sym) : Bool :=
  C.mayTail A rest && match θ.frames with
    | [] => !θ.kids.isEmpty && C.tail.testBit θ.nt
    | _ :: _ => true

/-- Start `q`, an instance of `A`, at boundary `i`. -/
def fresh (q : Prod) (A i : Nat) : Thread :=
  { alt := q.alt, args := q.args, rest := q.rhs, kids := [], frames := [], org := i, nt := A }

/-- The items at boundary `i`, when parsing one of `goals` from boundary 0. -/
inductive Item (C : CG) (I : Input) (goals : List Nat) : Nat → Thread → Prop where
  | goal {A q} : A ∈ goals → q ∈ C.prodsOf A → Item C I goals 0 (fresh q A 0)
  | t {i θ a r rest} : Item C I goals i θ → θ.rest = .t a :: rest → I.term i a r →
      Item C I goals (i + 1) (θ.step rest (.raw r))
  | e {i θ r rest} : Item C I goals i θ → θ.rest = .e r :: rest → Item C I goals i (θ.step rest (.raw r))
  | z {i θ c rest} : Item C I goals i θ → θ.rest = .z c :: rest → I.zw i c (θ.kids.map Kid.full) →
      Item C I goals i (θ.skip rest)
  | call {i θ A rest q} : Item C I goals i θ → θ.rest = .n A :: rest → θ.isTail C A rest = false →
      q ∈ C.prodsOf A → Item C I goals i (fresh q A i)
  | tcall {i θ A rest q} : Item C I goals i θ → θ.rest = .n A :: rest → θ.isTail C A rest = true →
      q ∈ C.prodsOf A → Item C I goals i (θ.into q)
  | ret {i θ θ' rest} : Item C I goals i θ → θ.rest = [] → Item C I goals θ.org θ' →
      θ'.rest = .n θ.nt :: rest → θ'.isTail C θ.nt rest = false →
      Item C I goals i (θ'.step rest θ.tree)

variable {C : CG} {I : Input} {goals : List Nat}

theorem Thread.mayTail {θ : Thread} {A : Nat} {rest : List Sym} (h : θ.isTail C A rest = true) : C.mayTail A rest = true := by
  simp only [Thread.isTail, Bool.and_eq_true] at h; exact h.1

theorem isTail_rest {θ : Thread} {A : Nat} {rest : List Sym} (h : θ.isTail C A rest = true) : rest = [] := by
  have h := Thread.mayTail h
  simp only [CG.mayTail, Bool.and_eq_true] at h
  cases rest with
  | nil => rfl
  | cons a b => simp at h

/-- Nothing is a tail call at the start of a production. -/
theorem fresh_isTail {q : Prod} {B i A : Nat} {rest : List Sym} : (fresh q B i).isTail C A rest = false := by
  simp [Thread.isTail, fresh]

/-- What an item promises: whatever finishes it derives an instance of its nonterminal. -/
def Promise (C : CG) (I : Input) (i : Nat) (θ : Thread) : Prop :=
  ∀ i' ks, Ders C I θ.rest i i' (θ.kids.map Kid.full) ks →
    Der C I θ.nt θ.org i' (closeFrames (Kid.fullFrames θ.frames) (.node θ.alt θ.args ks.reverse))

/-- Items are sound: every item keeps its promise. -/
theorem Item.promise {i : Nat} {θ : Thread} (h : Item C I goals i θ) : Promise C I i θ := by
  induction h with
  | goal _ hq => intro i' ks h; exact ⟨_, hq, ks, h, rfl⟩
  | t _ hr hk ih => intro i' ks h; exact ih i' ks (hr ▸ .t hk h)
  | e _ hr ih => intro i' ks h; exact ih i' ks (hr ▸ .e h)
  | z _ hr hz ih => intro i' ks h; exact ih i' ks (hr ▸ .z hz h)
  | call _ _ _ hq _ => intro i' ks h; exact ⟨_, hq, ks, h, rfl⟩
  | @tcall i θ A rest q _ hr ht hq ih =>
    intro i' ks h
    have := isTail_rest ht; subst this
    have := ih i' _ (by rw [hr]; exact .n hq h .nil)
    simpa only [Thread.into, Kid.fullFrames, Kid.fullAll_eq, closeFrames, List.reverse_cons]
      using this
  | @ret i θ θ' rest _ hr _ hr' _ ih ih' =>
    intro i' ks h
    obtain ⟨q, hq, ks₁, hd, ht⟩ := ih i (θ.kids.map Kid.full) (by rw [hr]; exact .nil)
    refine ih' i' ks ?_
    rw [hr']
    refine .n hq hd ?_
    rw [← ht, ← θ.tree_full]; exact h

/-- A finished item is a derivation. -/
theorem Item.der {i : Nat} {θ : Thread} (h : Item C I goals i θ) (hr : θ.rest = []) :
    Der C I θ.nt θ.org i θ.tree.full := by
  rw [θ.tree_full]
  exact h.promise i (θ.kids.map Kid.full) (by rw [hr]; exact .nil)

/-- Items are complete: an item whose rest derives the input up to `i'` is finished there. -/
theorem Item.complete {rest : List Sym} {i i' : Nat} {ks ks' : List Raw}
    (h : Ders C I rest i i' ks ks') : ∀ {θ : Thread}, Item C I goals i θ → θ.rest = rest →
      θ.kids.map Kid.full = ks →
      ∃ θ', Item C I goals i' θ' ∧ θ'.rest = [] ∧ θ'.org = θ.org ∧ θ'.nt = θ.nt ∧
        θ'.tree.full =
          closeFrames (Kid.fullFrames θ.frames) (.node θ.alt θ.args ks'.reverse) := by
  induction h with
  | nil => intro θ h hr hk; exact ⟨θ, h, hr, rfl, rfl, by rw [Thread.tree_full, hk]⟩
  | t hk _ ih =>
    intro θ h hr hks
    exact ih (θ := θ.step _ _) (.t h hr hk) rfl (congrArg (_ :: ·) hks)
  | @n A q rest j m i ks ks' ks₁ hq _ _ ih₁ ih₂ =>
    intro θ h hr hks
    by_cases ht : θ.isTail C A rest = true
    · have := isTail_rest ht; subst this
      rename_i _ hd
      cases hd
      obtain ⟨θ', h', hr', ho, hn, htr⟩ := ih₁ (.tcall h hr ht hq) rfl rfl
      refine ⟨θ', h', hr', ho, hn, ?_⟩
      rw [htr, ← hks]
      simp only [Thread.into, Kid.fullFrames, Kid.fullAll_eq, closeFrames, List.reverse_cons]
    · have ht : θ.isTail C A rest = false := by simpa using ht
      obtain ⟨θ', h', hr', ho, hn, htr⟩ := ih₁ (.call h hr ht hq) rfl rfl
      have h₂ : Item C I goals m (θ.step rest θ'.tree) :=
        .ret h' hr' (by rw [ho]; exact h) (by rw [hn]; exact hr) (by rw [hn]; exact ht)
      refine ih₂ (θ := θ.step rest θ'.tree) h₂ rfl ?_
      show θ'.tree.full :: θ.kids.map Kid.full = _
      rw [htr, ← hks]; rfl
  | @z c rest j i ks ks' hz _ ih =>
    intro θ h hr hks
    exact ih (θ := θ.skip rest) (.z h hr (by rw [hks]; exact hz)) rfl hks
  | e _ ih =>
    intro θ h hr hks
    exact ih (θ := θ.step _ _) (.e h hr) rfl (congrArg (_ :: ·) hks)

/-- Every derivation of a goal is a finished item. -/
theorem Item.of_der {i A : Nat} {t : Raw} (hA : A ∈ goals) (h : Der C I A 0 i t) :
    ∃ θ, Item C I goals i θ ∧ θ.rest = [] ∧ θ.org = 0 ∧ θ.nt = A ∧ θ.tree.full = t := by
  obtain ⟨q, hq, ks, hd, rfl⟩ := h
  obtain ⟨θ, h, hr, ho, hn, ht⟩ := Item.complete (goals := goals) hd (.goal hA hq) rfl rfl
  exact ⟨θ, h, hr, ho, hn, ht⟩

/-- Items are inside productions that are open. -/
theorem Item.open {i : Nat} {θ : Thread} (h : Item C I goals i θ) :
    ∃ q, Open C I goals i q θ.rest (θ.kids.map Kid.full) := by
  induction h with
  | goal hA hq => exact ⟨_, .goal hA hq⟩
  | t _ hr hk ih => obtain ⟨q, h⟩ := ih; exact ⟨q, .t (hr ▸ h) hk⟩
  | e _ hr ih => obtain ⟨q, h⟩ := ih; exact ⟨q, .e (hr ▸ h)⟩
  | z _ hr hz ih => obtain ⟨q, h⟩ := ih; exact ⟨q, .z (hr ▸ h) hz⟩
  | call _ hr _ hq ih => obtain ⟨q, h⟩ := ih; exact ⟨_, .pred (hr ▸ h) hq⟩
  | tcall _ hr _ hq ih => obtain ⟨q, h⟩ := ih; exact ⟨_, .pred (hr ▸ h) hq⟩
  | ret h hr _ hr' _ _ ih' => obtain ⟨q, h'⟩ := ih'; exact ⟨q, .n (hr' ▸ h') (h.der hr)⟩

/-- Every open production with something left to match is an item. -/
theorem Open.item {i : Nat} {q : Prod} {rest : List Sym} {ks : List Raw}
    (h : Open C I goals i q rest ks) (hn : rest ≠ []) :
    ∃ θ, Item C I goals i θ ∧ θ.rest = rest ∧ θ.kids.map Kid.full = ks := by
  induction h with
  | goal hA hq => exact ⟨_, .goal hA hq, rfl, rfl⟩
  | @pred i q q' A rest ks _ hq ih =>
    obtain ⟨θ, h, hr, _⟩ := ih (by simp)
    by_cases ht : θ.isTail C A rest = true
    · exact ⟨_, .tcall h hr ht hq, rfl, rfl⟩
    · exact ⟨_, .call h hr (by simpa using ht) hq, rfl, rfl⟩
  | t _ hk ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    exact ⟨_, .t h hr hk, rfl, congrArg (_ :: ·) hks⟩
  | @n j i q A rest ks t _ hd ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    have ht : θ.isTail C A rest = false := by
      cases h : θ.isTail C A rest with
      | false => rfl
      | true => exact absurd (isTail_rest h) hn
    obtain ⟨q', hq', ks', hd', rfl⟩ := hd
    obtain ⟨θ', h', hr', ho, hnt, htr⟩ := Item.complete hd' (.call h hr ht hq') rfl rfl
    refine ⟨θ.step rest θ'.tree,
      .ret h' hr' (by rw [ho]; exact h) (by rw [hnt]; exact hr) (by rw [hnt]; exact ht), rfl, ?_⟩
    show θ'.tree.full :: θ.kids.map Kid.full = _
    rw [htr, hks]; rfl
  | z _ hz ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    exact ⟨_, .z h hr (by rw [hks]; exact hz), rfl, hks⟩
  | e _ ih =>
    obtain ⟨θ, h, hr, hks⟩ := ih (by simp)
    exact ⟨_, .e h hr, rfl, congrArg (_ :: ·) hks⟩

/-- The terminals that may come next are those of the items. -/
theorem permits_iff {i a : Nat} :
    Permits C I goals i a ↔ ∃ θ rest, Item C I goals i θ ∧ θ.rest = .t a :: rest := by
  constructor
  · rintro ⟨q, rest, ks, h⟩
    obtain ⟨θ, h, hr, _⟩ := h.item (by simp)
    exact ⟨θ, rest, h, hr⟩
  · rintro ⟨θ, rest, h, hr⟩
    obtain ⟨q, h⟩ := h.open
    exact ⟨q, rest, θ.kids.map Kid.full, hr ▸ h⟩

end EcmaParse
