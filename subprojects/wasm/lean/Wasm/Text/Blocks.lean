import Wasm.Text.Reading

/-!
# The head of a block is read as the grammar has it

Its label, with the context that it gives the instructions in the block, its type, and the clauses of a `try_table` (spec 016 FR2).
-/

namespace Wasm.Text

variable {I I' : Around} {J : IdCtxt} {ns ms rest : List Node} {name : Option Name}

/-! ## Labels -/

/-- The context with these labels. -/
def withLabels (J : IdCtxt) (labels : List (Option Name)) : IdCtxt := { J with LABELS := labels }

theorem Around.Fits.label (f : I.Fits J) {labels : List (Option Name)} (once : Once labels) : Around.Fits { I with labels } (withLabels J labels) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, _, h₁₁, h₁₂, h₁₃, ok⟩ := f
  obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, o₉, _, o₁₁, o₁₂⟩ := ok
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, rfl, h₁₁, h₁₂, h₁₃, .mk o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ (once_iff.mpr once) o₁₁ o₁₂⟩

theorem once_cons {nm : Name} {names : List (Option Name)} (once : Once names) (new : ¬some nm ∈ names) : Once (some nm :: names) := by
  intro i j x hi hj
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => cases hi; exact absurd (List.mem_of_getElem? (show names[j]? = some (some nm) from hj)) new
  | succ i =>
    cases j with
    | zero => cases hj; exact absurd (List.mem_of_getElem? (show names[i]? = some (some nm) from hi)) new
    | succ j => exact congrArg _ (once i j x hi hj)

theorem once_none_cons {names : List (Option Name)} (once : Once names) : Once (none :: names) := by
  intro i j x hi hj
  cases i with
  | zero => cases hi
  | succ i => cases j with
    | zero => cases hj
    | succ j => exact congrArg _ (once i j x hi hj)

theorem once_set {names : List (Option Name)} (once : Once names) (i : Nat) : Once (names.set i none) := by
  intro j k x hj hk
  rw [List.getElem?_set] at hj hk
  split at hj
  · split at hj <;> cases hj
  · split at hk
    · split at hk <;> cases hk
    · exact once j k x hj hk

theorem set_new {names : List (Option Name)} {nm : Name} {i : Nat} (once : Once names) (h : names[i]? = some (some nm)) : ¬some nm ∈ names.set i none := by
  intro hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  rw [List.getElem?_set] at hj
  split at hj
  · split at hj <;> cases hj
  · next ne => exact ne (once i j nm h hj)

/-- The context that a label gives its block fits what the reader has then. -/
theorem label_fits (f : I.Fits J) {us : List String} {J' : IdCtxt} (g : Spec.Tlabel_ J us (name, J')) : Around.Fits { I with labels := J'.LABELS } J' := by
  cases g with
  | mk h => subst h; exact f.label (once_none_cons (f.once .labelidx))
  | id _ new => exact f.label (once_cons (f.once .labelidx) new)
  | id_2 _ place _ => exact f.label (once_cons (once_set (f.once .labelidx) _) (set_new (f.once .labelidx) place))

/-- spec 016 FR2: a label is read as the grammar has it, with the context that it gives the block: where no identifier follows, or one stands there. -/
theorem label_iff (f : I.Fits J) (ok : OkAll ns) : Reads (label I ns) (name, I', rest) ↔
    ∃ ms J', ns = ms ++ rest ∧ Spec.Tlabel_ J (wordsOf ms) (name, J') ∧ I' = { I with labels := J'.LABELS } ∧ (name = none → (id? rest).1 = none) := by
  have once : Once I.labels := f.labels ▸ f.once .labelidx
  constructor
  · intro h
    unfold label at h
    split at h
    · next rest' e =>
      cases reads_pure.mp h
      obtain rfl : ns = rest := by
        have := id_rest (ns := ns) (by rw [e]); rw [this] at e; exact (Prod.mk.inj e).2
      exact ⟨[], withLabels J (none :: J.LABELS), rfl, .mk rfl, by rw [f.labels]; rfl, fun _ => by rw [e]⟩
    · next x rest' e =>
      obtain ⟨t, rfl, g⟩ := (id_first ok).mp e
      have g : Lexeme Spec.Tid [t.text] x := .token (by intro e; rw [e] at g; obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> cases e) g
      split at h
      · next none_ =>
        cases reads_pure.mp h
        have new : ¬some x ∈ J.LABELS := by
          intro hm; rw [← f.labels] at hm
          have := List.findIdx?_eq_none_iff.mp none_ _ hm; simp at this
        exact ⟨[.atom t], withLabels J (some x :: J.LABELS), rfl, .id g new, by rw [f.labels]; rfl, nofun⟩
      · next i found =>
        split at h
        · next small =>
          cases reads_pure.mp h
          have place := (find_name once).mp found
          rw [f.labels] at place
          have e : (BitVec.ofNat 32 i : Idx).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
          refine ⟨[.atom t], withLabels J (some x :: J.LABELS.set i none), rfl, ?_, by rw [f.labels]; rfl, nofun⟩
          have := Spec.Tlabel_.id_2 (x := BitVec.ofNat 32 i) g (by rw [e]; exact place) (by rw [e]; exact (List.getElem?_eq_some_iff.mp place).1)
          rw [e] at this; exact this
        · exact absurd h reads_fail
  · rintro ⟨ms, J', rfl, g, rfl, stop⟩
    have first {nm : Name} {us : List String} (e : wordsOf ms = us) (g : Lexeme Spec.Tid us nm) : ∃ t, ms = [.atom t] ∧ id? (ms ++ rest) = (some nm, rest) := by
      cases g with
      | nothing g => obtain ⟨_, ⟨e, _⟩ | ⟨_, e, _⟩⟩ := id_iff.mp g <;> cases e
      | @token w _ _ g =>
        obtain ⟨t, rfl, rfl, okt⟩ := atom_of (okAll_append.mp ok).1 e
        exact ⟨t, rfl, (id_first ok).mpr ⟨t, rfl, g⟩⟩
    unfold label
    generalize e : wordsOf ms = us at g
    cases g with
    | mk h =>
      subst h
      obtain rfl := no_words e
      have := id_rest (stop rfl)
      rw [show id? ([] ++ rest) = (none, rest) from this, f.labels]
      exact reads_pure.mpr rfl
    | @id nm _ g new =>
      obtain ⟨t, rfl, h⟩ := first e g
      rw [h]
      have : I.labels.findIdx? (· == some nm) = none := List.findIdx?_eq_none_iff.mpr fun l hl => by
        rw [f.labels] at hl
        exact beq_false_of_ne (by rintro rfl; exact new hl)
      simp only [this]
      rw [f.labels]; exact reads_pure.mpr rfl
    | id_2 g h _ =>
      obtain ⟨t, rfl, h'⟩ := first e g
      rw [h']
      have := (find_name once).mpr (by rw [f.labels]; exact h)
      simp only [this]
      rw [ite_eq_left (BitVec.isLt _), f.labels]; exact reads_pure.mpr rfl

/-! ## Block types -/

/-- Neither a type nor a parameter nor a result stands here. -/
structure NoUse (rest : List Node) : Prop where
  type : group? "type" rest = none
  param : group? "param" rest = none
  result : group? "result" rest = none

theorem blocktype_eq : blocktype I.scope ns = if (group? "type" ns).isSome then typeuseUnnamed I.scope ns >>= fun p => pure (.IDX p.1, p.2)
    else signature I.scope ns >>= fun p => match p.1, p.2.1 with
      | [], [] => pure (.RESULT none, p.2.2)
      | [], [t] => pure (.RESULT (some t), p.2.2)
      | _, _ => typeuseUnnamed I.scope ns >>= fun p => pure (.IDX p.1, p.2) := rfl

theorem signature_read (f : I.Fits J) (ok : OkAll (ms ++ rest)) (b : Spec.Tblocktype_.before_IDX J (wordsOf ms)) (no : group? "param" rest = none) (no' : group? "result" rest = none) :
    ∃ t? : Option ValType, Reads (signature I.scope (ms ++ rest)) ([], t?.toList, rest) := by
  generalize e : wordsOf ms = us at b
  cases b with
  | @RESULT t? bs bs_1 g g' =>
    obtain ⟨ms₁, ms₂, rfl, rfl, rfl⟩ := nodes_cut (okAll_append.mp ok).1 (param_balanced (f.once .typeidx) g) e
    exact ⟨t?, (signature_iff f.types (f.once .typeidx) ok).mpr ⟨ms₁, ms₂, rfl, g, g', no, no'⟩⟩

/-- What begins with `(type …)` is no signature. -/
theorem typed_no_result (f : I.Fits J) (stop : ms = [] → group? "type" rest = none) (typed : (group? "type" (ms ++ rest)).isSome = true) : ¬Spec.Tblocktype_.before_IDX J (wordsOf ms) := by
  intro b
  obtain ⟨⟨inside, rest'⟩, found⟩ := Option.isSome_iff_exists.mp typed
  obtain ⟨n, hn, words, _⟩ := group_some found
  cases ms with
  | nil => rw [List.nil_append, stop rfl] at found; cases found
  | cons m ms =>
    generalize ew : wordsOf (m :: ms) = us at b
    cases b with
    | RESULT g g' =>
      obtain ⟨rfl, _⟩ := List.cons.inj hn
      exact signature_no_type (f.once .typeidx) g g' (by rw [← ew]; show m.words ++ wordsOf ms = _; rw [words]; rfl)

/-- spec 016 FR2: a block type that is read is one of the grammar. -/
theorem blocktype_sound (f : I.Fits J) (ok : OkAll ns) {bt : BlockType} (h : Reads (blocktype I.scope ns) (bt, rest)) : ∃ ms, ns = ms ++ rest ∧ Spec.Tblocktype_ J (wordsOf ms) bt := by
  have sig {ns rest : List Node} {ps : List (ValType × Option Name)} {ts : List ValType} (ok : OkAll ns) := signature_iff f.types (f.once .typeidx) ok (ps := ps) (ts := ts) (rest := rest)
  have same {a b : List (ValType × Option Name) × List ValType × List Node} (h : Reads (signature I.scope ns) a) (h' : Reads (signature I.scope ns) b) : a = b := by
    unfold Reads at h h'; rw [h] at h'; exact Except.ok.inj h'
  rw [blocktype_eq] at h
  -- At most one result, and the reader of signatures finds it.
  have plain {rest : List Node} {t? : Option ValType} (h : Reads (signature I.scope ns) ([], t?.toList, rest)) : ∃ ms, ns = ms ++ rest ∧ Spec.Tblocktype_ J (wordsOf ms) (.RESULT t?) := by
    obtain ⟨ms, ms', e, g, g', _, _⟩ := (sig ok).mp h
    exact ⟨ms ++ ms', e, by rw [wordsOf_append]; exact .RESULT g g'⟩
  -- With an index, or with more than one result.
  have used (no : ∀ ms, ns = ms ++ rest → group? "param" rest = none → group? "result" rest = none → (ms = [] → group? "type" rest = none) → ¬Spec.Tblocktype_.before_IDX J (wordsOf ms))
      (h : Reads (typeuseUnnamed I.scope ns >>= fun p => pure (.IDX p.1, p.2)) (bt, rest)) : ∃ ms, ns = ms ++ rest ∧ Spec.Tblocktype_ J (wordsOf ms) bt := by
    obtain ⟨⟨x, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    cases reads_pure.mp h
    obtain ⟨names, h₁, all⟩ := unnamed_reads.mp h₁
    obtain ⟨ms, e, g, p, r, t⟩ := (typeuse_spec f.knows ok).mp h₁
    exact ⟨ms, e, .IDX g rfl all (no ms e p r t)⟩
  split at h
  · next typed => exact used (fun ms e _ _ t => typed_no_result f t (by rw [← e]; exact typed)) h
  · next typed =>
    obtain ⟨⟨ps, ts, rest₁⟩, h₁, h⟩ := reads_bind.mp h
    split at h
    · next e e' =>
      obtain rfl : ps = [] := e
      obtain rfl : ts = [] := e'
      cases reads_pure.mp h
      exact plain (t? := none) h₁
    · next t e e' =>
      obtain rfl : ps = [] := e
      obtain rfl : ts = [t] := e'
      cases reads_pure.mp h
      exact plain (t? := some t) h₁
    · next more one =>
      refine used (fun ms e p r _ b => ?_) h
      -- The signature that is read is the one of these words.
      subst e
      obtain ⟨t?, h₂⟩ := signature_read f ok b p r
      cases same h₁ h₂
      cases t? with
      | none => exact more rfl rfl
      | some t => exact one t rfl rfl

/-- spec 016 FR2: and every one of the grammar is read, where neither a type nor a parameter nor a result follows. -/
theorem blocktype_complete (f : I.Fits J) (ok : OkAll (ms ++ rest)) {bt : BlockType} (g : Spec.Tblocktype_ J (wordsOf ms) bt) (stop : group? "type" rest = none) (no : group? "param" rest = none) (no' : group? "result" rest = none) :
    Reads (blocktype I.scope (ms ++ rest)) (bt, rest) := by
  have sig {ns rest : List Node} {ps : List (ValType × Option Name)} {ts : List ValType} (ok : OkAll ns) := signature_iff f.types (f.once .typeidx) ok (ps := ps) (ts := ts) (rest := rest)
  rw [blocktype_eq]
  generalize e : wordsOf ms = us at g
  cases g with
  | @RESULT t? bs bs_1 g g' =>
    obtain ⟨ms₁, ms₂, rfl, rfl, rfl⟩ := nodes_cut (okAll_append.mp ok).1 (param_balanced (f.once .typeidx) g) e
    have b : Spec.Tblocktype_.before_IDX J (wordsOf (ms₁ ++ ms₂)) := by rw [e]; exact .RESULT g g'
    rw [ite_eq_right (fun typed => typed_no_result f (fun _ => stop) typed b)]
    refine reads_bind.mpr ⟨([], t?.toList, rest), (sig ok).mpr ⟨ms₁, ms₂, rfl, g, g', no, no'⟩, ?_⟩
    cases t? <;> exact reads_pure.mpr rfl
  | @IDX x _ names _ g e' all nb =>
    subst e' e
    have h := (typeuse_spec f.knows ok).mpr ⟨ms, rfl, g, no, no', fun _ => stop⟩
    have h' : Reads (typeuseUnnamed I.scope (ms ++ rest) >>= fun p => pure (BlockType.IDX p.1, p.2)) (.IDX x, rest) := reads_bind.mpr ⟨_, unnamed_reads.mpr ⟨names, h, all⟩, reads_pure.mpr rfl⟩
    split
    · exact h'
    · next typed =>
      rw [typeuse_eq, Option.not_isSome_iff_eq_none.mp typed] at h
      obtain ⟨⟨ps, ts, rest₁⟩, h₁, h⟩ := reads_bind.mp h
      obtain ⟨y, h₂, h⟩ := reads_bind.mp h
      obtain ⟨rfl, _, rfl⟩ : y = x ∧ ps.map (·.2) = names ∧ rest₁ = rest := by simpa using reads_pure.mp h
      refine reads_bind.mpr ⟨_, h₁, ?_⟩
      obtain ⟨m₁, m₂, e, g₁, g₂, _⟩ := (sig ok).mp h₁
      have e := List.append_cancel_right e
      split
      · next e₁ e₂ => obtain rfl : ps = [] := e₁; obtain rfl : ts = [] := e₂; exact absurd (by rw [e, wordsOf_append]; exact .RESULT (t? := none) g₁ g₂) nb
      · next t e₁ e₂ => obtain rfl : ps = [] := e₁; obtain rfl : ts = [t] := e₂; exact absurd (by rw [e, wordsOf_append]; exact .RESULT (t? := some t) g₁ g₂) nb
      · exact h'

/-! ## The clauses of a `try_table` -/

/-- One clause: what reads what is in the brackets, and the clause that it is. -/
theorem clause_words {us : List String} {c : Catch} : Spec.Tcatch_ J us c ↔
    (∃ as bs x l, us = "(" :: "catch" :: (as ++ bs ++ [")"]) ∧ Indexed J .tagidx as x ∧ Indexed J .labelidx bs l ∧ c = .CATCH x l) ∨ (∃ as bs x l, us = "(" :: "catch_ref" :: (as ++ bs ++ [")"]) ∧ Indexed J .tagidx as x ∧ Indexed J .labelidx bs l ∧ c = .CATCH_REF x l) ∨
    (∃ as l, us = "(" :: "catch_all" :: (as ++ [")"]) ∧ Indexed J .labelidx as l ∧ c = .CATCH_ALL l) ∨ ∃ as l, us = "(" :: "catch_all_ref" :: (as ++ [")"]) ∧ Indexed J .labelidx as l ∧ c = .CATCH_ALL_REF l := by
  constructor
  · intro g
    cases g with
    | CATCH g g' => exact .inl ⟨_, _, _, _, by simp, g, g', rfl⟩
    | CATCH_REF g g' => exact .inr (.inl ⟨_, _, _, _, by simp, g, g', rfl⟩)
    | CATCH_ALL g => exact .inr (.inr (.inl ⟨_, _, by simp, g, rfl⟩))
    | CATCH_ALL_REF g => exact .inr (.inr (.inr ⟨_, _, by simp, g, rfl⟩))
  · rintro (⟨as, bs, x, l, rfl, g, g', rfl⟩ | ⟨as, bs, x, l, rfl, g, g', rfl⟩ | ⟨as, l, rfl, g, rfl⟩ | ⟨as, l, rfl, g, rfl⟩)
    · simpa using Spec.Tcatch_.CATCH g g'
    · simpa using Spec.Tcatch_.CATCH_REF g g'
    · simpa using Spec.Tcatch_.CATCH_ALL g
    · simpa using Spec.Tcatch_.CATCH_ALL_REF g

/-- Whether a clause stands there. -/
def isClause : List Node → Bool
  | .list _ (.atom t :: _) :: _ => isCatchWord t.text
  | _ => false

theorem catch_iff (f : I.Fits J) {word : String} (hw : isCatchWord word = true) (ok : OkAll ns) {c : Catch} : Reads (catchOf I word ns) c ↔ Spec.Tcatch_ J ("(" :: word :: (wordsOf ns ++ [")"])) c := by
  have one {c : LabelIdx → Catch} {c' : Catch} : Reads (I.index .labelidx ns >>= fun p => done p.2 >>= fun _ => pure (c p.1)) c' ↔ ∃ l, Indexed J .labelidx (wordsOf ns) l ∧ c' = c l := by
    constructor
    · intro h
      obtain ⟨⟨l, more⟩, h₁, h⟩ := reads_bind.mp h
      obtain ⟨_, h₂, h⟩ := reads_bind.mp h
      obtain rfl : more = [] := reads_done.mp h₂
      cases reads_pure.mp h
      obtain ⟨t, rfl, g⟩ := (aroundIndex_iff f ok).mp h₁
      exact ⟨l, g, rfl⟩
    · rintro ⟨l, g, rfl⟩
      obtain ⟨t, rfl, g, _⟩ := indexed_node (ms := ns) (rest := []) (by simpa using ok) rfl g
      exact reads_bind.mpr ⟨(l, []), (aroundIndex_iff f ok).mpr ⟨t, rfl, g⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩
  have two {c : TagIdx → LabelIdx → Catch} {c' : Catch} : Reads (I.index .tagidx ns >>= fun p => I.index .labelidx p.2 >>= fun q => done q.2 >>= fun _ => pure (c p.1 q.1)) c' ↔
      ∃ as bs x l, wordsOf ns = as ++ bs ∧ Indexed J .tagidx as x ∧ Indexed J .labelidx bs l ∧ c' = c x l := by
    constructor
    · intro h
      obtain ⟨⟨x, more⟩, h₁, h⟩ := reads_bind.mp h
      obtain ⟨⟨l, more'⟩, h₂, h⟩ := reads_bind.mp h
      obtain ⟨_, h₃, h⟩ := reads_bind.mp h
      obtain rfl : more' = [] := reads_done.mp h₃
      cases reads_pure.mp h
      obtain ⟨t, rfl, g⟩ := (aroundIndex_iff f ok).mp h₁
      obtain ⟨u, rfl, g'⟩ := (aroundIndex_iff f ok.2).mp h₂
      exact ⟨[t.text], [u.text], x, l, rfl, g, g', rfl⟩
    · rintro ⟨as, bs, x, l, e, g, g', rfl⟩
      obtain ⟨m₁, m₂, rfl, e₁, e₂⟩ := nodes_cut ok (by obtain ⟨_, rfl, h⟩ := g.word; exact balanced_word h) e
      obtain ⟨t, rfl, g, _⟩ := indexed_node ok e₁ g
      obtain ⟨u, rfl, g', _⟩ := indexed_node (ms := m₂) (rest := []) (by simpa using (okAll_append.mp ok).2) e₂ g'
      exact reads_bind.mpr ⟨(x, [.atom u]), (aroundIndex_iff f ok).mpr ⟨t, rfl, g⟩, reads_bind.mpr ⟨(l, []), (aroundIndex_iff f ok.2).mpr ⟨u, rfl, g'⟩, reads_bind.mpr ⟨(), reads_done.mpr rfl, reads_pure.mpr rfl⟩⟩⟩
  rw [clause_words]
  have cut {as : List String} {w : String} : "(" :: word :: (wordsOf ns ++ [")"]) = "(" :: w :: (as ++ [")"]) ↔ word = w ∧ wordsOf ns = as := by simp
  simp only [isCatchWord, Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl
  all_goals simp only [cut]
  · exact two.trans (by simp)
  · exact two.trans (by simp)
  · exact one.trans (by simp)
  · exact one.trans (by simp)

theorem index_balanced {s : Space} {us : List String} {x : Idx} (g : Indexed J s us x) : Balanced us := by obtain ⟨_, rfl, h⟩ := g.word; exact balanced_word h

theorem clause_whole {us : List String} {c : Catch} (g : Spec.Tcatch_ J us c) : Whole us := by
  rcases clause_words.mp g with ⟨as, bs, x, l, rfl, g, g', _⟩ | ⟨as, bs, x, l, rfl, g, g', _⟩ | ⟨as, l, rfl, g, _⟩ | ⟨as, l, rfl, g, _⟩
  · exact .inr ⟨"catch" :: (as ++ bs), by simp, (balanced_word (t := "catch") (by decide)).append ((index_balanced g).append (index_balanced g'))⟩
  · exact .inr ⟨"catch_ref" :: (as ++ bs), by simp, (balanced_word (t := "catch_ref") (by decide)).append ((index_balanced g).append (index_balanced g'))⟩
  · exact .inr ⟨"catch_all" :: as, by simp, (balanced_word (t := "catch_all") (by decide)).append (index_balanced g)⟩
  · exact .inr ⟨"catch_all_ref" :: as, by simp, (balanced_word (t := "catch_all_ref") (by decide)).append (index_balanced g)⟩

/-- Clauses one behind the other. -/
inductive Clauses (J : IdCtxt) : List String → List Catch → Prop where
  | nil : Clauses J [] []
  | cons {us vs : List String} {c : Catch} {cs : List Catch} : Spec.Tcatch_ J us c → Clauses J vs cs → Clauses J (us ++ vs) (c :: cs)

theorem clauses_iff {us : List String} {cs : List Catch} : Clauses J us cs ↔ ∃ uss, us = uss.flatten ∧ cs.length = uss.length ∧ ∀ c vs, (c, vs) ∈ List.zip cs uss → Spec.Tcatch_ J vs c := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl, nofun⟩
    | @cons us _ _ _ g _ ih =>
      obtain ⟨uss, rfl, same, each⟩ := ih
      refine ⟨us :: uss, rfl, by simp [same], fun c vs hm => ?_⟩
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact g
      · exact each c vs hm
  · rintro ⟨uss, rfl, same, each⟩
    induction uss generalizing cs with
    | nil => obtain rfl := List.length_eq_zero_iff.mp same; exact .nil
    | cons us uss ih =>
      cases cs with
      | nil => cases same
      | cons c cs => exact .cons (each c us (List.mem_cons_self ..)) (ih (Nat.succ.inj same) fun c vs hm => each c vs (List.mem_cons_of_mem _ hm))

/-- spec 016 FR2: the clauses of a `try_table` are read exactly as the grammar has them, up to where none follows. -/
theorem catches_iff (f : I.Fits J) {fuel : Nat} {acc cs : List Catch} (ok : OkAll ns) (enough : ns.length ≤ fuel) :
    Reads (catches I fuel acc ns) (cs, rest) ↔ ∃ ms more, ns = ms ++ rest ∧ cs = acc.reverse ++ more ∧ Clauses J (wordsOf ms) more ∧ isClause rest = false := by
  -- What begins no clause is read as none.
  have stop {ns : List Node} {acc : List Catch} (no : isClause ns = false) (ok : OkAll ns) : ((acc.reverse, ns) = (cs, rest)) ↔ ∃ ms more, ns = ms ++ rest ∧ cs = acc.reverse ++ more ∧ Clauses J (wordsOf ms) more ∧ isClause rest = false := by
    constructor
    · intro e; cases e; exact ⟨[], [], rfl, by simp, .nil, no⟩
    · rintro ⟨ms, more, rfl, rfl, g, _⟩
      generalize e : wordsOf ms = us at g
      cases g with
      | nil => obtain rfl := no_words e; simp
      | cons g _ =>
        exfalso
        have first : ∃ word more, wordsOf ms = "(" :: word :: more ∧ isCatchWord word = true ∧ word ≠ "(" := by rw [e]; cases g <;> exact ⟨_, _, rfl, by decide, by decide⟩
        obtain ⟨word, more, e, hw, plain⟩ := first
        cases ms with
        | nil => cases e
        | cons m ms =>
          cases m with
          | atom t => exact (okAll_append.mp ok).1.1.2.1 (List.cons.inj e).1
          | list source inside =>
            cases inside with
            | nil =>
              have : ")" = word := (List.cons.inj (List.cons.inj e).2).1
              subst this; exact absurd hw (by decide)
            | cons n inside =>
              cases n with
              | atom t =>
                have : t.text = word := (List.cons.inj (List.cons.inj e).2).1
                rw [← this] at hw
                exact absurd (show isCatchWord t.text = false from no) (by rw [hw]; decide)
              | list _ _ => exact plain (List.cons.inj (List.cons.inj e).2).1.symm
  induction fuel generalizing ns acc with
  | zero =>
    obtain rfl : ns = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp enough)
    exact reads_pure.trans (stop rfl ok)
  | succ fuel ih =>
    unfold catches
    split
    · next source t inside more =>
      split
      · next hw =>
        have ok₁ : OkAll inside := ok.1.2
        rw [reads_bind]
        constructor
        · rintro ⟨c, h, h'⟩
          obtain ⟨ms, cs', rfl, rfl, g, no⟩ := (ih ok.2 (Nat.le_of_succ_le_succ enough)).mp h'
          refine ⟨.list source (.atom t :: inside) :: ms, c :: cs', rfl, by simp, ?_, no⟩
          have := Clauses.cons ((catch_iff f hw ok₁).mp h) g
          simpa [wordsOf, Node.words] using this
        · rintro ⟨ms, cs', e, rfl, g, no⟩
          cases ms with
          | nil => rw [← show _ = rest from e] at no; exact absurd (show isCatchWord t.text = false from no) (by rw [hw]; decide)
          | cons m ms =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            generalize ew : wordsOf (.list source (.atom t :: inside) :: ms) = us at g
            cases g with
            | nil => cases ew
            | @cons us vs c cs g g' =>
              obtain ⟨rfl, rfl⟩ := whole_cut (node_is_whole ok.1) (clause_whole g) ew
              refine ⟨c, (catch_iff f hw ok₁).mpr (by simpa [Node.words, wordsOf] using g), (ih ok.2 (Nat.le_of_succ_le_succ enough)).mpr ⟨ms, cs, rfl, by simp, g', no⟩⟩
      · next hw => exact reads_pure.trans (stop (Bool.eq_false_iff.mpr hw) ok)
    · next other =>
      refine reads_pure.trans (stop ?_ ok)
      unfold isClause; split
      · next source t inside more => exact absurd rfl (other _ _ _ _)
      · rfl

end Wasm.Text
