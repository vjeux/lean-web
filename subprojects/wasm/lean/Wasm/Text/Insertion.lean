import Wasm.Text.Found

/-!
# The types that are inserted

For each type use without an index, in the order of the text, the type is taken that is there, or a new one comes behind all others (spec 016 FR2).
-/

namespace Wasm.Text

variable {J : IdCtxt} {s : Scope} {ns ms rest : List Node} {us vs : List String} {es : List Entry}

/-- What the reader takes for the parameters and results of a type use is its type. -/
theorem signature_found (same : s.types = J.TYPES) (once : Once J.TYPES) (ok : OkAll ns) {ps : List (ValType × Option Name)} {ts : List ValType} (h : Reads (signature s ns) (ps, ts, rest)) :
    ∃ use, wordsOf ns = use ++ wordsOf rest ∧ Signature J use (wordsOf rest) (ps.map (·.1)) ts := by
  obtain ⟨m₁, m₂, rfl, g, g', no, no'⟩ := (signature_iff same once ok).mp h
  have okr : OkAll rest := (okAll_append.mp ok).2
  exact ⟨wordsOf m₁ ++ wordsOf m₂, by rw [wordsOf_append, wordsOf_append], ⟨_, _, ps, rfl, g, g', rfl⟩, (group_none okr (by decide)).mp no, (group_none okr (by decide)).mp no'⟩

/-- And one that the text has is found. -/
theorem signature_there (same : s.types = J.TYPES) (once : Once J.TYPES) (ok : OkAll ns) {use behind : List String} {t_1s t_2s : List ValType} (e : wordsOf ns = use ++ behind) (h : Signature J use behind t_1s t_2s) :
    ∃ ps rest, Reads (signature s ns) (ps, t_2s, rest) ∧ ps.map (·.1) = t_1s ∧ wordsOf rest = behind := by
  obtain ⟨⟨us, vs, ps, rfl, g, g', rfl⟩, no, no'⟩ := h
  have b₁ : Balanced us := grouped_balanced (by decide) value_whole ((param_grouped once).mp g)
  have b₂ : Balanced vs := grouped_balanced (by decide) value_whole ((result_grouped once).mp g')
  obtain ⟨m₁, m₂, rfl, rfl, e₂⟩ := nodes_cut ok b₁ (by rw [e, List.append_assoc])
  have ok₂ := (okAll_append.mp ok).2
  obtain ⟨m₃, rest, rfl, rfl, rfl⟩ := nodes_cut ok₂ b₂ e₂
  have okr := (okAll_append.mp ok₂).2
  exact ⟨ps, rest, (signature_iff same once ok).mpr ⟨m₁, m₃, by rw [List.append_assoc], g, g', (group_none okr (by decide)).mpr no, (group_none okr (by decide)).mpr no'⟩, rfl, rfl⟩

/-- The types that the reader inserts behind these. -/
def newTypes (s : Scope) (defs : Array (Option DefType)) (uses : List Use) : List (List String) × List (Option DefType) :=
  match uses with
  | [] => ([], [])
  | (isBlock, nodes) :: uses => match signature s nodes with
    | .ok (params, results, rest) =>
      let d := some (alone (params.map (·.1)) results)
      if isBlock ∧ params.isEmpty ∧ results.length ≤ 1 ∨ defs.contains d then newTypes s defs uses
      else
        let more := newTypes s (defs.push d) uses
        ((wordsOf nodes).take ((wordsOf nodes).length - (wordsOf rest).length) :: more.1, d :: more.2)
    | .error _ => newTypes s defs uses

theorem newTypes_step {defs : Array (Option DefType)} {isBlock : Bool} {nodes : List Node} {uses : List Use} : newTypes s defs ((isBlock, nodes) :: uses) = match signature s nodes with
    | .ok (params, results, rest) =>
      if isBlock ∧ params.isEmpty ∧ results.length ≤ 1 ∨ defs.contains (some (alone (params.map (·.1)) results)) then newTypes s defs uses
      else ((wordsOf nodes).take ((wordsOf nodes).length - (wordsOf rest).length) :: (newTypes s (defs.push (some (alone (params.map (·.1)) results))) uses).1,
        some (alone (params.map (·.1)) results) :: (newTypes s (defs.push (some (alone (params.map (·.1)) results))) uses).2)
    | .error _ => newTypes s defs uses := by rw [newTypes]

theorem insertTypes_new {defs : Array (Option DefType)} {uses : List Use} : (insertTypes s defs uses).toList = defs.toList ++ (newTypes s defs uses).2 := by
  induction uses generalizing defs with
  | nil => simp [insertTypes, newTypes]
  | cons u uses ih =>
    obtain ⟨isBlock, nodes⟩ := u
    rw [insertTypes, newTypes_step]
    cases h : signature s nodes with
    | error e => exact ih
    | ok p =>
      obtain ⟨params, results, rest⟩ := p
      dsimp only
      by_cases c : isBlock = true ∧ params.isEmpty = true ∧ results.length ≤ 1 ∨ defs.contains (some (alone (params.map (·.1)) results)) = true
      · rw [ite_eq_left c, ite_eq_left c]; exact ih
      · rw [ite_eq_right c, ite_eq_right c, ih]; simp

/-- spec 016 FR2: the types that are inserted are those that the text asks for, in its order. -/
theorem inserted_found (same : s.types = J.TYPES) (once : Once J.TYPES) {defs : Array (Option DefType)} {uses : List Use} (ok : ∀ u ∈ uses, OkAll u.2) : Inserted J defs.toList (uses.map place) (newTypes s defs uses).1 := by
  induction uses generalizing defs with
  | nil => exact .nil
  | cons u uses ih =>
    obtain ⟨isBlock, nodes⟩ := u
    have okn : OkAll nodes := ok (isBlock, nodes) (List.mem_cons_self ..)
    have ih := fun {defs} => ih (defs := defs) fun u hu => ok u (List.mem_cons_of_mem _ hu)
    rw [newTypes_step, List.map_cons]
    show Inserted J _ ((isBlock, wordsOf nodes) :: _) _
    cases h : signature s nodes with
    | error e =>
      refine .other (fun use rest t_1s t_2s e' g => ?_) ih
      obtain ⟨_, _, h', _⟩ := signature_there same once okn e' g
      rw [show signature s nodes = .ok _ from h'] at h; cases h
    | ok p =>
      obtain ⟨params, results, rest⟩ := p
      obtain ⟨use, e, g⟩ := signature_found same once okn h
      dsimp only
      have taken : (wordsOf nodes).take ((wordsOf nodes).length - (wordsOf rest).length) = use := by rw [e]; simp
      rw [taken, e]
      by_cases b : isBlock = true ∧ params.isEmpty = true ∧ results.length ≤ 1
      · rw [ite_eq_left (.inl b)]
        obtain ⟨rfl, hp, hr⟩ := b
        obtain rfl : params = [] := List.isEmpty_iff.mp hp
        exact .block g hr ih
      · have no : ¬(isBlock = true ∧ params.map (·.1) = [] ∧ results.length ≤ 1) := fun h => b ⟨h.1, by rw [List.map_eq_nil_iff.mp h.2.1]; rfl, h.2.2⟩
        by_cases there : defs.contains (some (alone (params.map (·.1)) results)) = true
        · rw [ite_eq_left (.inr there)]
          exact .known g no (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp there)) ih
        · rw [ite_eq_right (by rintro (h | h); exact b h; exact there h)]
          refine .new g no (fun h => there (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h))) ?_
          have := ih (defs := defs.push (some (alone (params.map (·.1)) results)))
          rw [Array.toList_push] at this; exact this

/-! ## Nothing else is inserted -/

theorem signature_same (once : Once J.TYPES) {use use' behind behind' : List String} {t_1s t_2s t_1s' t_2s' : List ValType} (h : Signature J use behind t_1s t_2s) (h' : Signature J use' behind' t_1s' t_2s') (e : use ++ behind = use' ++ behind') :
    use = use' ∧ t_1s = t_1s' ∧ t_2s = t_2s' := by
  obtain ⟨⟨us, vs, ps, rfl, g, g', rfl⟩, no, no'⟩ := h
  obtain ⟨⟨us', vs', ps', rfl, k, k', rfl⟩, ko, ko'⟩ := h'
  have g := (param_grouped once).mp g
  have k := (param_grouped once).mp k
  have g' := (result_grouped once).mp g'
  have k' := (result_grouped once).mp k'
  have inj : ∀ {ts ts' : List ValType}, ts.map (fun t => (t, (none : Option Name))) = ts'.map (·, none) → ts = ts' := fun h => (List.map_inj_right fun _ _ e => (Prod.mk.inj e).1).mp h
  -- No parameters come behind the parameters, and no results behind the results.
  have stop {vs rest : List String} {ts : List ValType} (g' : Grouped "result" (Spec.Tvaltype_ J) vs (ts.map (·, none))) (no : ¬["(", "param"] <+: rest) : ¬["(", "param"] <+: vs ++ rest := by
    rintro ⟨more, e⟩
    rcases grouped_first g' with h | ⟨more', h⟩
    · rw [h.1, List.nil_append] at e; exact no ⟨more, e⟩
    · rw [h] at e; exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)
  obtain ⟨rfl, rfl, e₁⟩ := grouped_unique value_whole value_no_id (value_unique once) g k (by simpa using e) (stop g' no) (stop k' ko)
  obtain ⟨rfl, e₂, _⟩ := grouped_unique value_whole value_no_id (value_unique once) g' k' e₁ no' ko'
  exact ⟨rfl, rfl, inj e₂⟩

theorem place_same {a b : Bool} {us vs : List String} {ps qs : List Place} (e : (a, us) :: ps = (b, vs) :: qs) : a = b ∧ us = vs ∧ ps = qs := by
  obtain ⟨e₁, e₂⟩ := List.cons.inj e; obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₁; exact ⟨e₃, e₄, e₂⟩

theorem inserted_unique (once : Once J.TYPES) {there : List (Option DefType)} {ps : List Place} {a b : List (List String)} (h : Inserted J there ps a) (h' : Inserted J there ps b) : a = b := by
  induction h generalizing b with
  | nil => cases h'; rfl
  | @block there use rest ps a t_2s g l _ ih =>
    generalize e : (true, use ++ rest) :: ps = qs at h'
    cases h' with
    | nil => cases e
    | block _ _ h' => obtain ⟨_, rfl⟩ := List.cons.inj e; exact ih h'
    | known g' no _ _ => obtain ⟨rfl, e₁, rfl⟩ := place_same e; obtain ⟨_, rfl, rfl⟩ := signature_same once g g' e₁; exact absurd ⟨rfl, rfl, l⟩ no
    | new g' no _ _ => obtain ⟨rfl, e₁, rfl⟩ := place_same e; obtain ⟨_, rfl, rfl⟩ := signature_same once g g' e₁; exact absurd ⟨rfl, rfl, l⟩ no
    | other no _ => obtain ⟨_, e₁, rfl⟩ := place_same e; exact absurd g (no _ _ _ _ e₁.symm)
  | @known there isBlock use rest ps a t_1s t_2s g no m _ ih =>
    generalize e : (isBlock, use ++ rest) :: ps = qs at h'
    cases h' with
    | nil => cases e
    | block g' l _ => obtain ⟨rfl, e₁, rfl⟩ := place_same e; obtain ⟨_, rfl, rfl⟩ := signature_same once g g' e₁; exact absurd ⟨rfl, rfl, l⟩ no
    | known _ _ _ h' => obtain ⟨_, rfl⟩ := List.cons.inj e; exact ih h'
    | new g' _ m' _ => obtain ⟨rfl, e₁, rfl⟩ := place_same e; obtain ⟨_, rfl, rfl⟩ := signature_same once g g' e₁; exact absurd m m'
    | other no _ => obtain ⟨_, e₁, rfl⟩ := place_same e; exact absurd g (no _ _ _ _ e₁.symm)
  | @new there isBlock use rest ps a t_1s t_2s g no m _ ih =>
    generalize e : (isBlock, use ++ rest) :: ps = qs at h'
    cases h' with
    | nil => cases e
    | block g' l _ => obtain ⟨rfl, e₁, rfl⟩ := place_same e; obtain ⟨_, rfl, rfl⟩ := signature_same once g g' e₁; exact absurd ⟨rfl, rfl, l⟩ no
    | known g' _ m' _ => obtain ⟨rfl, e₁, rfl⟩ := place_same e; obtain ⟨_, rfl, rfl⟩ := signature_same once g g' e₁; exact absurd m' m
    | new g' _ _ h' =>
      obtain ⟨rfl, e₁, rfl⟩ := place_same e
      obtain ⟨rfl, rfl, rfl⟩ := signature_same once g g' e₁
      rw [ih h']
    | other no _ => obtain ⟨_, e₁, rfl⟩ := place_same e; exact absurd g (no _ _ _ _ e₁.symm)
  | @other there isBlock ts ps a no _ ih =>
    generalize e : (isBlock, ts) :: ps = qs at h'
    cases h' with
    | nil => cases e
    | block g _ _ => obtain ⟨_, e₁, rfl⟩ := place_same e; exact absurd g (no _ _ _ _ e₁)
    | known g _ _ _ => obtain ⟨_, e₁, rfl⟩ := place_same e; exact absurd g (no _ _ _ _ e₁)
    | new g _ _ _ => obtain ⟨_, e₁, rfl⟩ := place_same e; exact absurd g (no _ _ _ _ e₁)
    | other _ h' => obtain ⟨_, rfl⟩ := List.cons.inj e; exact ih h'

end Wasm.Text
