import Unicode.Encoding.Laws

/-!
# The pieces of any sequence of code units (chapter 3, §3.9 and §3.9.6)

`maximal_subpart` says of the function that divides a sequence what D93a and D93b say: where it finds no value, no well-formed sequence begins, and its piece is the longest that begins one, or one unit. `not_begins_inside` is D84a: no well-formed sequence begins inside of a piece, so that what is ill-formed shares no unit with one. And the pieces
have all units between them (`length_pieces`).
-/

namespace Unicode.EncodingForm

/-! ## What is open after some units -/

/-- What holds of every part: some unit goes on, and no unit that goes on can be a first one. -/
def IsOpen (form : EncodingForm) : Begun → Prop
  | .whole _ => True
  | .part _ low high _ _ more => low ≤ high ∧ (∀ u, low ≤ u → u ≤ high → form.first u = none) ∧ (more = 0 ∨ form = .utf8)

theorem first_trail {u : Nat} (h1 : 0x80 ≤ u) (h2 : u ≤ 0xBF) : first utf8 u = none := by
  unfold first; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem isOpen_of_range {found low high base factor more : Nat} (h : low ≤ high) (h1 : 0x80 ≤ low) (h2 : high ≤ 0xBF) : IsOpen utf8 (.part found low high base factor more) :=
  ⟨h, fun _ hl hh => first_trail (by omega) (by omega), .inr rfl⟩

theorem isOpen_first {form : EncodingForm} {u : Nat} {begun : Begun} (h : form.first u = some begun) : form.IsOpen begun := by
  unfold first at h
  cases form with
  | utf32 => dsimp only at h; split at h <;> cases h; trivial
  | utf16 =>
    dsimp only at h
    split at h
    · cases h
      refine ⟨by omega, fun u h1 h2 => ?_, .inl rfl⟩
      unfold first
      dsimp only
      rw [ite_eq_right (by rw [isHighSurrogate_iff]; omega), ite_eq_left (by rw [isLowOrBeyond_iff]; omega)]
    · split at h <;> cases h; trivial
  | utf8 =>
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; trivial) | (cases h; exact isOpen_of_range (by omega) (by omega) (by omega)) | cases h

theorem isOpen_next {form : EncodingForm} {u : Nat} {before begun : Begun} (hb : form.IsOpen before) (h : before.next u = some begun) : form.IsOpen begun := by
  cases before with
  | whole c => cases h
  | part found low high base factor more =>
    rw [Begun.next.eq_def] at h
    dsimp only at h
    split at h
    · cases more with
      | zero => cases h; trivial
      | succ more =>
        cases h
        rcases hb.2.2 with h | rfl
        · cases h
        · exact isOpen_of_range (by omega) (by omega) (by omega)
    · cases h

theorem isOpen_step {form : EncodingForm} {u : Nat} {before : Option Begun} {begun : Begun} (hb : ∀ b, before = some b → form.IsOpen b) (h : form.step before u = some begun) : form.IsOpen begun := by
  cases before with
  | none => exact isOpen_first h
  | some b => exact isOpen_next (hb b rfl) h

/-! ## Going along -/

/-- Whether a beginning is of a value already. -/
def Begun.IsWhole : Begun → Prop
  | .whole _ => True
  | .part .. => False

theorem follow_none {form : EncodingForm} {begun : Option Begun} {count u : Nat} {rest : List Nat} (h : form.step begun u = none) : form.follow begun count (u :: rest) = (begun, count) := by rw [follow, h]

theorem follow_some {form : EncodingForm} {begun : Option Begun} {count u : Nat} {rest : List Nat} {b : Begun} (h : form.step begun u = some b) (hb : ¬b.IsWhole) :
    form.follow begun count (u :: rest) = form.follow (some b) (count + 1) rest := by
  cases b with
  | whole c => exact absurd trivial hb
  | part => rw [follow, h]

theorem follow_done {form : EncodingForm} {begun : Option Begun} {count u : Nat} {rest : List Nat} {c : Nat} (h : form.step begun u = some (.whole c)) :
    form.follow begun count (u :: rest) = (some (.whole c), count + 1) := by rw [follow, h]

/-- `follow` counts on from what was there, and takes no more than there is. -/
theorem le_follow (form : EncodingForm) : ∀ (units : List Nat) (begun : Option Begun) (count : Nat), count ≤ (form.follow begun count units).2 ∧ (form.follow begun count units).2 ≤ count + units.length
  | [], _, _ => by rw [follow]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | u :: rest, begun, count => by
    rw [List.length_cons]
    cases h : form.step begun u with
    | none => rw [follow_none h]; exact ⟨Nat.le_refl _, by omega⟩
    | some b =>
      by_cases hb : b.IsWhole
      · cases b with
        | whole c => rw [follow_done h]; exact ⟨by omega, by omega⟩
        | part => exact absurd hb id
      · rw [follow_some h hb]; have := le_follow form rest (some b) (count + 1); omega

/-- Units that are a part of a sequence are followed to their end, whatever stands behind them. -/
theorem follow_part (form : EncodingForm) {c : Nat} {behind : List Nat} (hb : behind ≠ []) : ∀ (units : List Nat) (begun : Option Begun) (count : Nat),
    form.follow begun count (units ++ behind) = (some (.whole c), count + (units ++ behind).length) → ∀ rest, count + units.length ≤ (form.follow begun count (units ++ rest)).2
  | [], begun, count, _, rest => (le_follow form rest begun count).1
  | u :: units, begun, count, h, rest => by
    have hl : 0 < behind.length := List.length_pos_iff.2 hb
    rw [List.cons_append, List.length_cons, List.length_append] at h
    rw [List.cons_append, List.length_cons]
    cases hs : form.step begun u with
    | none => rw [follow_none hs, Prod.mk.injEq] at h; omega
    | some b =>
      by_cases hw : b.IsWhole
      · cases b with
        | whole c' => rw [follow_done hs, Prod.mk.injEq] at h; omega
        | part => exact absurd hw id
      · rw [follow_some hs hw] at h ⊢
        have := follow_part form hb units (some b) (count + 1) (by rw [h, List.length_append]; congr 1; omega) rest
        omega

/-- What makes a whole of a part: its lowest unit, and 80 for each one behind that. -/
theorem exists_follow {form : EncodingForm} {b : Begun} (ho : form.IsOpen b) (hw : ¬b.IsWhole) (count : Nat) : ∃ behind c, form.follow (some b) count behind = (some (.whole c), count + behind.length) := by
  cases b with
  | whole c => exact absurd trivial hw
  | part found low high base factor more =>
    have key : ∀ (more found low high base factor count : Nat), low ≤ high → ∃ behind c, form.follow (some (.part found low high base factor more)) count behind = (some (.whole c), count + behind.length) := by
      intro more
      induction more with
      | zero => intro found low high base factor count h; exact ⟨[low], _, follow_last (Nat.le_refl _) h⟩
      | succ more ih =>
        intro found low high base factor count h
        obtain ⟨behind, c, hc⟩ := ih (found * factor + (low - base)) 0x80 0xBF 0x80 0x40 (count + 1) (by omega)
        refine ⟨low :: behind, c, ?_⟩
        rw [follow_more (Nat.le_refl _) h, hc, List.length_cons]; congr 1; omega
    exact key more found low high base factor count ho.1

/-- Where `follow` stops inside of a sequence, other units can stand behind those that it took, and make a whole with them. -/
theorem follow_stop (form : EncodingForm) : ∀ (units : List Nat) (begun : Option Begun) (count : Nat), (∀ b, begun = some b → form.IsOpen b ∧ ¬b.IsWhole) →
    ∀ b, (form.follow begun count units).1 = some b → ¬b.IsWhole →
    ∃ behind c, form.follow begun count (units.take ((form.follow begun count units).2 - count) ++ behind) = (some (.whole c), (form.follow begun count units).2 + behind.length)
  | [], begun, count, ho, b, hb, hw => by
    rw [follow] at hb ⊢
    obtain rfl : begun = some b := hb
    obtain ⟨behind, c, h⟩ := exists_follow (ho b rfl).1 hw count
    exact ⟨behind, c, by simpa using h⟩
  | u :: rest, begun, count, ho, b, hb, hw => by
    cases hs : form.step begun u with
    | none =>
      rw [follow_none hs] at hb ⊢
      obtain rfl : begun = some b := hb
      obtain ⟨behind, c, h⟩ := exists_follow (ho b rfl).1 hw count
      exact ⟨behind, c, by simpa using h⟩
    | some d =>
      by_cases hd : d.IsWhole
      · cases d with
        | whole c => rw [follow_done hs] at hb; cases hb; exact absurd trivial hw
        | part => exact absurd hd id
      · rw [follow_some hs hd] at hb ⊢
        have hl := (le_follow form rest (some d) (count + 1)).1
        obtain ⟨behind, c, h⟩ := follow_stop form rest (some d) (count + 1) (fun _ h' => by cases h'; exact ⟨isOpen_step (fun b h => (ho b h).1) hs, hd⟩) b hb hw
        refine ⟨behind, c, ?_⟩
        rw [show (form.follow (some d) (count + 1) rest).2 - count = ((form.follow (some d) (count + 1) rest).2 - (count + 1)) + 1 by omega, List.take_succ_cons, List.cons_append, follow_some hs hd]
        exact h

/-! ## D93a and D93b -/

/-- D93a: whether no well-formed sequence begins where these units begin: the offset of them is unconvertible. [Unicode Standard: 3.9.6/prose-4] -/
def IsUnconvertible (form : EncodingForm) (units : List Nat) : Prop := ∀ text rest, text ≠ [] → units ≠ text.flatMap form.encodeValue ++ rest ∨ text.all isScalarValue = false

/-- Whether some units are the beginning of a well-formed sequence of one value. [Unicode Standard: 3.9.6/prose-6] -/
def IsInitial (form : EncodingForm) (units : List Nat) : Prop := ∃ c behind, isScalarValue c = true ∧ form.encodeValue c = units ++ behind

theorem isInitial_iff (form : EncodingForm) {units : List Nat} : form.IsInitial units ↔ ∃ behind c, form.follow none 0 (units ++ behind) = (some (.whole c), (units ++ behind).length) := by
  constructor
  · rintro ⟨c, behind, hc, he⟩
    have := form.follow_encodeValue hc []
    rw [List.append_nil, he] at this
    exact ⟨behind, c, this⟩
  · rintro ⟨behind, c, h⟩
    obtain ⟨hc, hn, rest, he⟩ := of_follow h
    have : rest = [] := by
      have hl := congrArg List.length he
      rw [hn, List.length_append] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [this, List.append_nil] at he
    exact ⟨c, behind, hc, he.symm⟩

/-- spec 061 FR15, FR20: D93a and D93b, §3.9.6/prose-4 to §3.9.6/prose-7: where the function that divides a sequence finds something ill-formed, no well-formed sequence begins; and the units that it takes are the longest ones there that begin a well-formed sequence, or one unit where none does. [Unicode Standard: 3.9.6/prose-4, prose-5, prose-6, prose-7] -/
theorem maximal_subpart (form : EncodingForm) {units : List Nat} (hu : units ≠ []) {n : Nat} (h : form.pieceAtStart units = .illFormed n) :
    form.IsUnconvertible units ∧ n ≤ units.length ∧ (form.IsInitial (units.take n) ∨ n = 1) ∧ ∀ m, m ≤ units.length → form.IsInitial (units.take m) → m ≤ n := by
  have hw : ∀ c k, form.follow none 0 units ≠ (some (.whole c), k) := by
    intro c k hf
    rw [pieceAtStart, hf] at h; cases h
  have hn : n = max 1 (form.follow none 0 units).2 := by
    rw [pieceAtStart] at h
    split at h
    · cases h
    · next hf => cases h; rw [hf]
  have hl := (le_follow form units none 0).2
  have hu1 : 1 ≤ units.length := List.length_pos_iff.2 hu
  refine ⟨?_, by omega, ?_, ?_⟩
  · intro text rest ht
    cases text with
    | nil => exact absurd rfl ht
    | cons c text =>
      by_cases hc : isScalarValue c = true
      · left
        intro he
        rw [List.flatMap_cons, List.append_assoc] at he
        exact hw c _ (by rw [he]; exact form.follow_encodeValue hc _)
      · right; rw [List.all_cons, Bool.eq_false_iff.2 hc, Bool.false_and]
  · cases hb : (form.follow none 0 units).1 with
    | none =>
      right
      -- Nothing was open: the first unit begins nothing.
      cases units with
      | nil => exact absurd rfl hu
      | cons u rest =>
        cases hs : form.step none u with
        | none => rw [follow_none hs] at hn; rw [hn]; rfl
        | some d =>
          exfalso
          have key : ∀ (rest : List Nat) (d : Begun) (count : Nat), (form.follow (some d) count rest).1 ≠ none := by
            intro rest
            induction rest with
            | nil => intro d count; rw [follow]; simp
            | cons v rest ih =>
              intro d count
              cases hs : form.step (some d) v with
              | none => rw [follow_none hs]; simp
              | some e =>
                by_cases he : e.IsWhole
                · cases e with
                  | whole c => rw [follow_done hs]; simp
                  | part => exact absurd he id
                · rw [follow_some hs he]; exact ih e _
          by_cases hd : d.IsWhole
          · cases d with
            | whole c => exact hw c _ (follow_done hs)
            | part => exact hd
          · rw [follow_some hs hd] at hb; exact key _ _ _ hb
    | some b =>
      have hb' : ¬b.IsWhole := by
        cases b with
        | whole c => exact fun _ => hw c (form.follow none 0 units).2 (by rw [← hb])
        | part => exact id
      left
      obtain ⟨behind, c, hf⟩ := follow_stop form units none 0 (fun _ h => by cases h) b hb hb'
      have h1 : 1 ≤ (form.follow none 0 units).2 := by
        cases units with
        | nil => exact absurd rfl hu
        | cons u rest =>
          cases hs : form.step none u with
          | none => rw [follow_none hs] at hb; cases hb
          | some d =>
            by_cases hd : d.IsWhole
            · cases d with
              | whole c => exact absurd (follow_done hs) (hw c _)
              | part => exact absurd hd id
            · rw [follow_some hs hd]; have := (le_follow form rest (some d) (0 + 1)).1; omega
      rw [form.isInitial_iff]
      refine ⟨behind, c, ?_⟩
      rw [Nat.sub_zero] at hf
      rw [hn, Nat.max_eq_right h1, hf, List.length_append, List.length_take, Nat.min_eq_left (by omega)]
  · intro m hm hi
    obtain ⟨behind, c, hf⟩ := form.isInitial_iff.1 hi
    by_cases hb : behind = []
    · subst hb
      rw [List.append_nil] at hf
      obtain ⟨hc, _, rest, he⟩ := of_follow hf
      refine absurd ?_ (hw c (form.encodeValue c).length)
      have : units = form.encodeValue c ++ (rest ++ units.drop m) := by rw [← List.append_assoc, ← he, List.take_append_drop]
      rw [this]; exact form.follow_encodeValue hc _
    · have := follow_part form hb (units.take m) none 0 (by rw [hf, Nat.zero_add]) (units.drop m)
      rw [List.take_append_drop, List.length_take, Nat.min_eq_left hm] at this
      omega

/-! ## D84a -/

/-- No unit that goes on begins anything. -/
theorem follow_inside (form : EncodingForm) : ∀ (units : List Nat) (b : Begun) (count i : Nat), form.IsOpen b → count + i < (form.follow (some b) count units).2 → ∃ u, units[i]? = some u ∧ form.first u = none
  | [], _, _, _, _, h => by rw [follow] at h; omega
  | u :: rest, b, count, i, ho, h => by
    have hu : form.step (some b) u ≠ none → form.first u = none := by
      intro hs
      cases b with
      | whole c => exact absurd rfl hs
      | part found low high base factor more =>
        rw [step, Begun.next.eq_def] at hs
        dsimp only at hs
        split at hs
        · next hr =>
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hr
          exact ho.2.1 u hr.1 hr.2
        · exact absurd rfl hs
    cases hs : form.step (some b) u with
    | none => rw [follow_none hs] at h; omega
    | some d =>
      have hf := hu (by rw [hs]; simp)
      cases i with
      | zero => exact ⟨u, rfl, hf⟩
      | succ i =>
        by_cases hd : d.IsWhole
        · cases d with
          | whole c => rw [follow_done hs] at h; omega
          | part => exact absurd hd id
        · rw [follow_some hs hd] at h
          obtain ⟨v, hv, hf⟩ := follow_inside form rest d (count + 1) i (isOpen_next ho hs) (by omega)
          exact ⟨v, hv, hf⟩

/-- spec 061 FR15, FR20: D84a, §3.9/prose-23, §3.9/prose-24 and §3.9/prose-34: behind the first unit of a piece no well-formed sequence begins inside of it: what is ill-formed shares no unit with a well-formed one behind it, and a well-formed one is no part of another. [Unicode Standard: 3.9/prose-23, prose-24, prose-34/1, 2; 3.9.5/requirement-1/3] -/
theorem not_begins_inside (form : EncodingForm) {units : List Nat} {i : Nat} (h0 : 0 < i) (hi : i < (form.pieceAtStart units).length) : form.IsUnconvertible (units.drop i) := by
  have hf : (form.pieceAtStart units).length ≤ max 1 (form.follow none 0 units).2 := by
    rw [pieceAtStart]
    split
    · next h => rw [h]; exact Nat.le_max_right _ _
    · next h => rw [h]; exact Nat.le_refl _
  have h1 : i < (form.follow none 0 units).2 := by omega
  have key : ∃ u, units[i]? = some u ∧ form.first u = none := by
    cases units with
    | nil => rw [follow] at h1; omega
    | cons v rest =>
      cases hs : form.step none v with
      | none => rw [follow_none hs] at h1; omega
      | some b =>
        by_cases hb : b.IsWhole
        · cases b with
          | whole c => rw [follow_done hs] at h1; omega
          | part => exact absurd hb id
        · rw [follow_some hs hb] at h1
          obtain ⟨u, hu, hn⟩ := follow_inside form rest b (0 + 1) (i - 1) (isOpen_first hs) (by omega)
          refine ⟨u, ?_, hn⟩
          rw [show i = (i - 1) + 1 by omega, List.getElem?_cons_succ]; exact hu
  obtain ⟨u, hu, hn⟩ := key
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hu
  intro text rest ht
  cases text with
  | nil => exact absurd rfl ht
  | cons c text =>
    by_cases hc : isScalarValue c = true
    · left
      intro h
      have hd : form.follow none 0 (units.drop i) = (none, 0) := by rw [List.drop_eq_getElem_cons hl, he]; exact follow_none (form := form) (begun := none) hn
      rw [h, List.flatMap_cons, List.append_assoc, form.follow_encodeValue hc] at hd
      cases hd
    · right; rw [List.all_cons, Bool.eq_false_iff.2 hc, Bool.false_and]

/-! ## All of a sequence -/

theorem length_pieceAtStart_le (form : EncodingForm) {units : List Nat} (hu : units ≠ []) : (form.pieceAtStart units).length ≤ units.length := by
  have hl := (le_follow form units none 0).2
  have := List.length_pos_iff.2 hu
  rw [pieceAtStart]
  split
  · next h => rw [h, Nat.zero_add] at hl; exact hl
  · next h => rw [h] at hl; simp only [Piece.length]; omega

/-- spec 061 FR15, FR20: §3.9/prose-30, §3.9.6/prose-10 to §3.9.6/prose-12: the pieces have all units of a sequence between them, each of them in one piece. [Unicode Standard: 3.9/prose-30/2] -/
theorem length_pieces (form : EncodingForm) (units : List Nat) : ((form.pieces units).map Piece.length).sum = units.length := by
  have key : ∀ (fuel : Nat) (units : List Nat), units.length ≤ fuel → ((form.piecesWith fuel units).map Piece.length).sum = units.length := by
    intro fuel
    induction fuel with
    | zero => intro units h; cases units with | nil => rfl | cons u rest => simp at h
    | succ fuel ih =>
      intro units h
      cases units with
      | nil => rfl
      | cons u rest =>
        have h1 := form.one_le_length (u :: rest)
        have h2 := form.length_pieceAtStart_le (units := u :: rest) (by simp)
        have h3 : ((u :: rest).drop (form.pieceAtStart (u :: rest)).length).length ≤ fuel := by rw [List.length_drop]; omega
        show (List.map Piece.length (form.pieceAtStart (u :: rest) :: form.piecesWith fuel _)).sum = _
        rw [List.map_cons, List.sum_cons, ih _ h3, List.length_drop]
        omega
  exact key _ _ (Nat.le_refl _)

end Unicode.EncodingForm
