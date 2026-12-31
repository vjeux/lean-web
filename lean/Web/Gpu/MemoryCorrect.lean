import Web.Gpu.Memory

/-!
# Pages are the bytes of an allocation

“Create a device allocation for _b_ where each byte is zero.” (WebGPU §5.1.3) Here an allocation has pages, and one that nobody has written to is not there (`Web.Gpu.Memory`). What the text speaks of are its bytes:
`Memory.byteAt` says what each is, `Memory.valid_of_zeros` that those of a new one are zero, `Memory.read_eq` that a
reading gives those of its range, and `Memory.write_eq` that a writing changes those of its range and no others, and is never refused when they fit.
-/

namespace Web.Gpu

open Ecma

variable {M : Model}

/-- The byte at a place of an allocation. -/
def Memory.byteAt (m : Memory) (σ : M.Store) (i : Nat) : Option Nat := match M.elem σ m.pages (i / pageBytes) with
  | some (.record block) => (M.elem σ block (i % pageBytes)).bind byteOf
  | some .null => some 0
  | _ => none

/-- How many bytes a page has. -/
def Memory.lengthOf (m : Memory) (page : Nat) : Nat := min pageBytes (m.size - page * pageBytes)

/-- An allocation as `MemoryOfZeros` makes it and as each writing leaves it: every page is there, as null or as a block of its own with its bytes. -/
structure Memory.Valid (m : Memory) (σ : M.Store) : Prop where
  isThere : M.kind σ m.pages ≠ none
  pages : ∀ page, page * pageBytes < m.size → M.elem σ m.pages page = some .null ∨ ∃ block, M.elem σ m.pages page = some (.record block)
  blocks : ∀ page block, M.elem σ m.pages page = some (.record block) →
    M.kind σ block ≠ none ∧ block ≠ m.pages ∧ (M.elems σ block).length = m.lengthOf page ∧ ∀ i, i < m.lengthOf page → ∃ n, M.elem σ block i = some (ofNat n)
  areDistinct : ∀ p q block, M.elem σ m.pages p = some (.record block) → M.elem σ m.pages q = some (.record block) → p = q

/-! ## The store -/

theorem elem_setElem {σ : M.Store} {r : Ref} (h : M.kind σ r ≠ none) (i : Nat) (v : Value M) (s : Ref) (j : Nat) :
    M.elem (M.setElem σ r i v) s j = if s = r ∧ j = i ∧ i < (M.elems σ r).length then some v else M.elem σ s j := by
  have := congrArg Contents.elems (M.laws.setElem_eq σ r i v h s)
  rw [M.laws.elem_eq, M.laws.elem_eq, show M.elems (M.setElem σ r i v) s = _ from this]
  by_cases hs : s = r
  · subst hs; rw [ite_eq_left rfl]
    show ((M.elems σ s).set i v)[j]? = _
    rw [List.getElem?_set]
    by_cases hj : i = j
    · subst hj; by_cases hl : i < (M.elems σ s).length
      · simp [hl]
      · simp [hl]
    · have : ¬j = i := fun h => hj h.symm
      simp [hj, this]
  · rw [ite_eq_right hs, ite_eq_right fun h => hs h.1]; rfl

theorem kind_setElem {σ : M.Store} {r : Ref} (h : M.kind σ r ≠ none) (i : Nat) (v : Value M) (s : Ref) : M.kind (M.setElem σ r i v) s = M.kind σ s := by
  have := congrArg Contents.kind (M.laws.setElem_eq σ r i v h s)
  refine (show M.kind _ s = _ from this).trans ?_
  by_cases hs : s = r
  · rw [ite_eq_left hs, hs]; rfl
  · rw [ite_eq_right hs]; rfl

theorem length_setElem {σ : M.Store} {r : Ref} (h : M.kind σ r ≠ none) (i : Nat) (v : Value M) (s : Ref) : (M.elems (M.setElem σ r i v) s).length = (M.elems σ s).length := by
  have := congrArg Contents.elems (M.laws.setElem_eq σ r i v h s)
  rw [show M.elems (M.setElem σ r i v) s = _ from this]
  by_cases hs : s = r
  · rw [ite_eq_left hs, hs]; exact List.length_set ..
  · rw [ite_eq_right hs]; rfl

/-- What a store has after some items are written from a place on. -/
theorem elem_storeElems {r : Ref} : ∀ (vs : List (Value M)) (i : Nat) (σ : M.Store), M.kind σ r ≠ none → i + vs.length ≤ (M.elems σ r).length →
    (∀ s j, M.elem (Machine.Memory.storeElems r i vs σ) s j = if s = r ∧ i ≤ j ∧ j < i + vs.length then vs[j - i]? else M.elem σ s j) ∧
    (∀ s, M.kind (Machine.Memory.storeElems r i vs σ) s = M.kind σ s) ∧ ∀ s, (M.elems (Machine.Memory.storeElems r i vs σ) s).length = (M.elems σ s).length
  | [], i, σ, _, _ => ⟨fun s j => by rw [ite_eq_right (by simp only [List.length_nil]; omega)]; rfl, fun _ => rfl, fun _ => rfl⟩
  | v :: vs, i, σ, h, hl => by
    rw [List.length_cons] at hl
    have h' : M.kind (M.setElem σ r i v) r ≠ none := by rw [kind_setElem h]; exact h
    obtain ⟨elem, kind, length⟩ := elem_storeElems vs (i + 1) (M.setElem σ r i v) h' (by rw [length_setElem h]; omega)
    refine ⟨fun s j => ?_, fun s => (kind s).trans (kind_setElem h i v s), fun s => (length s).trans (length_setElem h i v s)⟩
    show M.elem (Machine.Memory.storeElems r (i + 1) vs (M.setElem σ r i v)) s j = _
    rw [elem, elem_setElem h, List.length_cons]
    by_cases hs : s = r
    · by_cases hj : j = i
      · subst hj; rw [ite_eq_right (by omega), ite_eq_left ⟨hs, rfl, by omega⟩, ite_eq_left ⟨hs, by omega, by omega⟩, Nat.sub_self]; rfl
      · by_cases hr : i + 1 ≤ j ∧ j < i + 1 + vs.length
        · rw [ite_eq_left ⟨hs, hr⟩, ite_eq_left ⟨hs, by omega, by omega⟩, show j - i = (j - (i + 1)) + 1 by omega]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right fun h => hs h.1, ite_eq_right fun h => hs h.1, ite_eq_right fun h => hs h.1]

/-- A new block with its items: it was nothing before, and all others are as they were. -/
theorem elem_block (σ : M.Store) (vs : List (Value M)) :
    let r := (M.alloc σ n%"Data Block" []).1
    let σ' := M.setElems (M.alloc σ n%"Data Block" []).2 r vs
    M.kind σ r = none ∧ M.kind σ' r ≠ none ∧ M.elems σ' r = vs ∧ ∀ s, s ≠ r → M.kind σ' s = M.kind σ s ∧ M.elems σ' s = M.elems σ s := by
  intro r σ'
  have new := M.laws.alloc_contents σ n%"Data Block" []
  have kind : M.kind (M.alloc σ n%"Data Block" []).2 r ≠ none := by
    have := congrArg Contents.kind (new r)
    rw [ite_eq_left rfl] at this
    rw [show M.kind _ r = _ from this]; exact nofun
  have set := M.laws.setElems_eq _ r vs kind
  refine ⟨congrArg Contents.kind (M.laws.alloc_new σ n%"Data Block" []), ?_, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · have := congrArg Contents.kind (set r)
    rw [ite_eq_left rfl] at this
    rw [show M.kind σ' r = _ from this]; exact kind
  · have := congrArg Contents.elems (set r)
    rw [ite_eq_left rfl] at this
    exact this
  · have a := congrArg Contents.kind (set s)
    have b := congrArg Contents.kind (new s)
    rw [ite_eq_right hs] at a b
    exact (show M.kind σ' s = _ from a).trans b
  · have a := congrArg Contents.elems (set s)
    have b := congrArg Contents.elems (new s)
    rw [ite_eq_right hs] at a b
    exact (show M.elems σ' s = _ from a).trans b

/-! ## Reading -/

/-- The bytes from a place on: what each is. -/
def Memory.Has (m : Memory) (σ : M.Store) (offset : Nat) (bytes : List Nat) : Prop := ∀ i, i < bytes.length → m.byteAt σ (offset + i) = bytes[i]?

theorem byteOf_ofNat (n : Nat) : byteOf (ofNat n : Value M) = some n := rfl

/-- Some items of a block that are bytes. -/
theorem elementsAt_bytes {σ : M.Store} {block : Ref} : ∀ (count first : Nat), (∀ i, i < count → ∃ n, M.elem σ block (first + i) = some (ofNat n)) →
    ∃ bytes : List Nat, bytes.length = count ∧ (Machine.Prim.elementsAt σ block count first).bind (·.mapM byteOf) = some bytes ∧ ∀ i, i < count → (M.elem σ block (first + i)).bind byteOf = bytes[i]?
  | 0, first, _ => ⟨[], rfl, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | count + 1, first, h => by
    obtain ⟨n, hn⟩ := h 0 (Nat.succ_pos count)
    obtain ⟨bytes, length, read, at_⟩ := elementsAt_bytes count (first + 1) fun i hi => by
      obtain ⟨k, hk⟩ := h (i + 1) (Nat.succ_lt_succ hi); exact ⟨k, by rw [show first + 1 + i = first + (i + 1) by omega]; exact hk⟩
    refine ⟨n :: bytes, by rw [List.length_cons, length], ?_, fun i hi => ?_⟩
    · rw [Nat.add_zero] at hn
      rw [Machine.Prim.elementsAt, hn]
      cases e : Machine.Prim.elementsAt σ block count (first + 1) with
      | none => rw [e] at read; exact nomatch read
      | some vs =>
        rw [e] at read
        show (((ofNat n : Value M) :: vs).mapM byteOf) = _
        rw [List.mapM_cons, byteOf_ofNat, show vs.mapM byteOf = some bytes from read]; rfl
    · cases i with
      | zero => rw [hn]; rfl
      | succ i =>
        rw [show first + (i + 1) = first + 1 + i by omega]
        exact at_ i (Nat.lt_of_succ_lt_succ hi)

theorem pageBytes_pos : 0 < pageBytes := by decide

/-- The pieces of a range: each lies in one page, they follow each other, and together they have as many bytes. -/
theorem piecesOf_eq : ∀ (fuel offset count : Nat), count ≤ (fuel - 1) * pageBytes + (pageBytes - offset % pageBytes) → 0 < fuel →
    count = 0 ∧ piecesOf fuel offset count = [] ∨ 0 < count ∧ ∃ here rest, here = min count (pageBytes - offset % pageBytes) ∧ 0 < here ∧
      piecesOf fuel offset count = (offset / pageBytes, offset % pageBytes, here) :: rest ∧ rest = piecesOf (fuel - 1) (offset + here) (count - here) ∧ (0 < count - here → 0 < fuel - 1 ∧
        count - here ≤ (fuel - 1 - 1) * pageBytes + (pageBytes - (offset + here) % pageBytes))
  | fuel + 1, offset, count, h, _ => by
    have first : offset % pageBytes < pageBytes := Nat.mod_lt _ pageBytes_pos
    by_cases hc : count = 0
    · exact .inl ⟨hc, by rw [piecesOf, ite_eq_left hc]⟩
    · refine .inr ⟨by omega, _, _, rfl, by omega, by rw [piecesOf, ite_eq_right hc]; rfl, rfl, fun more => ?_⟩
      have here : min count (pageBytes - offset % pageBytes) = pageBytes - offset % pageBytes := by omega
      have next : (offset + min count (pageBytes - offset % pageBytes)) % pageBytes = 0 := by
        rw [here, show offset + (pageBytes - offset % pageBytes) = pageBytes * (offset / pageBytes + 1) by
          have := Nat.div_add_mod offset pageBytes; rw [Nat.mul_add, Nat.mul_one]; omega]
        exact Nat.mul_mod_right ..
      rw [next, here] at *
      rw [Nat.add_sub_cancel] at h
      have : 0 < fuel := by
        cases fuel with
        | zero => rw [Nat.zero_mul] at h; omega
        | succ => exact Nat.succ_pos _
      refine ⟨by omega, ?_⟩
      show count - (pageBytes - offset % pageBytes) ≤ (fuel - 1) * pageBytes + (pageBytes - 0)
      have : fuel * pageBytes = (fuel - 1) * pageBytes + pageBytes := by
        obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
      omega

/-- A place in a page is below its length where the allocation has the byte. -/
theorem Memory.place_lt (m : Memory) {offset i : Nat} (h : offset + i < m.size) (hi : offset % pageBytes + i < pageBytes) :
    (offset / pageBytes) * pageBytes < m.size ∧ offset % pageBytes + i < m.lengthOf (offset / pageBytes) ∧ (offset + i) / pageBytes = offset / pageBytes ∧ (offset + i) % pageBytes = offset % pageBytes + i := by
  have e := Nat.div_add_mod offset pageBytes
  rw [Nat.mul_comm] at e
  have sum : offset + i = pageBytes * (offset / pageBytes) + (offset % pageBytes + i) := by rw [Nat.mul_comm]; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [Memory.lengthOf]; omega
  · rw [sum, Nat.mul_add_div pageBytes_pos, Nat.div_eq_of_lt hi, Nat.add_zero]
  · rw [sum, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

/-- What the reading of one piece gives: the bytes that are there. -/
theorem Memory.piece_eq {m : Memory} {σ : M.Store} (valid : m.Valid σ) {offset here : Nat} (fits : offset + here ≤ m.size) (inside : offset % pageBytes + here ≤ pageBytes) (some_ : 0 < here) :
    ∃ bytes : List Nat, bytes.length = here ∧ m.Has σ offset bytes ∧ (match M.elem σ m.pages (offset / pageBytes) with
      | some (.record block) => (Machine.Prim.elementsAt σ block here (offset % pageBytes)).bind (·.mapM byteOf)
      | some .null => some (List.replicate here 0)
      | _ => none) = some bytes := by
  have place := fun i (hi : i < here) => m.place_lt (offset := offset) (i := i) (by omega) (by omega)
  rcases valid.pages _ (place 0 some_).1 with empty | ⟨block, isBlock⟩
  · refine ⟨List.replicate here 0, List.length_replicate, fun i hi => ?_, by rw [empty]⟩
    rw [List.length_replicate] at hi
    rw [Memory.byteAt, (place i hi).2.2.1, empty, List.getElem?_replicate, ite_eq_left hi]
  · obtain ⟨bytes, length, read, at_⟩ := elementsAt_bytes (σ := σ) (block := block) here (offset % pageBytes) fun i hi => (valid.blocks _ _ isBlock).2.2.2 _ (place i hi).2.1
    refine ⟨bytes, length, fun i hi => ?_, by rw [isBlock]; exact read⟩
    rw [length] at hi
    rw [Memory.byteAt, (place i hi).2.2.1, isBlock, (place i hi).2.2.2]
    exact at_ i hi

theorem Memory.Has.append {m : Memory} {σ : M.Store} {offset : Nat} {bytes more : List Nat} (h : m.Has σ offset bytes) (h' : m.Has σ (offset + bytes.length) more) : m.Has σ offset (bytes ++ more) := fun i hi => by
  rw [List.length_append] at hi
  by_cases h₁ : i < bytes.length
  · rw [List.getElem?_append_left h₁]; exact h i h₁
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h₁), ← h' (i - bytes.length) (by omega), show offset + bytes.length + (i - bytes.length) = offset + i by omega]

/-- The pieces of a range, read one after the other. -/
theorem Memory.pieces_read {m : Memory} {σ : M.Store} (valid : m.Valid σ) : ∀ (fuel offset count : Nat), count ≤ (fuel - 1) * pageBytes + (pageBytes - offset % pageBytes) → 0 < fuel → offset + count ≤ m.size →
    ∃ all : List (List Nat), all.flatten.length = count ∧ m.Has σ offset all.flatten ∧ (piecesOf fuel offset count).mapM (fun (page, first, here) => match M.elem σ m.pages page with
      | some (.record block) => (Machine.Prim.elementsAt σ block here first).bind (·.mapM byteOf)
      | some .null => some (List.replicate here 0)
      | _ => none) = some all
  | fuel + 1, offset, count, enough, _, fits => by
    rcases piecesOf_eq (fuel + 1) offset count enough (Nat.succ_pos _) with ⟨rfl, none_⟩ | ⟨_, here, rest, isHere, some_, pieces, isRest, more⟩
    · exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero i), by rw [none_]; rfl⟩
    · obtain ⟨bytes, length, has, read⟩ := m.piece_eq valid (offset := offset) (here := here) (by omega) (by omega) some_
      rw [Nat.add_sub_cancel] at isRest more
      by_cases left : 0 < count - here
      · obtain ⟨fuel', enough'⟩ := more left
        obtain ⟨all, length', has', read'⟩ := pieces_read valid fuel (offset + here) (count - here) enough' fuel' (by omega)
        refine ⟨bytes :: all, by rw [List.flatten_cons, List.length_append, length, length']; omega, by rw [List.flatten_cons]; exact has.append (by rw [length]; exact has'), ?_⟩
        rw [pieces, List.mapM_cons, isRest, read']
        show (match M.elem σ m.pages (offset / pageBytes) with | some (.record block) => _ | some .null => _ | _ => none).bind _ = _
        rw [read]; rfl
      · have : count - here = 0 := by omega
        have empty : rest = [] := by rw [isRest, this]; cases fuel <;> simp [piecesOf]
        refine ⟨[bytes], by simp [length]; omega, by simpa using has, ?_⟩
        rw [pieces, empty, List.mapM_cons]
        show (match M.elem σ m.pages (offset / pageBytes) with | some (.record block) => _ | some .null => _ | _ => none).bind _ = _
        rw [read]; rfl

theorem enough_fuel (offset count : Nat) : count ≤ (count / pageBytes + 2 - 1) * pageBytes + (pageBytes - offset % pageBytes) := by
  have sum := Nat.div_add_mod count pageBytes
  have rest := Nat.mod_lt count pageBytes_pos
  rw [show count / pageBytes + 2 - 1 = count / pageBytes + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_comm (count / pageBytes)]
  exact Nat.le_trans (by omega) (Nat.le_add_right _ _)

/-- spec 026 FR8, spec 002 FR3: a range that the allocation has is read, byte for byte, and one that goes behind its end is not. -/
theorem Memory.read_eq {m : Memory} {σ : M.Store} (valid : m.Valid σ) (offset count : Nat) :
    (offset + count ≤ m.size → ∃ bytes, m.read σ offset count = some bytes ∧ bytes.length = count ∧ m.Has σ offset bytes) ∧ (m.size < offset + count → m.read σ offset count = none) := by
  refine ⟨fun fits => ?_, fun h => by rw [Memory.read, ite_eq_left h]⟩
  obtain ⟨all, length, has, read⟩ := m.pieces_read valid (count / pageBytes + 2) offset count (enough_fuel offset count) (Nat.succ_pos _) fits
  refine ⟨all.flatten, ?_, length, has⟩
  rw [Memory.read, ite_eq_right (by omega)]
  exact congrArg (Option.bind · fun all => some all.flatten) read

/-! ## Writing -/

/-- What one writing of some bytes leaves: they are there, and every other byte is as it was. -/
structure Memory.Wrote (m : Memory) (σ σ' : M.Store) (offset : Nat) (bytes : List Nat) : Prop where
  valid : m.Valid σ'
  bytes : ∀ i, i < m.size → m.byteAt σ' i = if offset ≤ i ∧ i < offset + bytes.length then bytes[i - offset]? else m.byteAt σ i

/-- One piece: its page gets the bytes, whether there is a block already or not. -/
theorem Memory.write_piece {m : Memory} {σ : M.Store} (valid : m.Valid σ) {offset : Nat} {bytes : List Nat} (fits : offset + bytes.length ≤ m.size) (inside : offset % pageBytes + bytes.length ≤ pageBytes)
    (some_ : 0 < bytes.length) : ∃ σ', (match M.elem σ m.pages (offset / pageBytes) with
      | some (.record block) => some (Machine.Memory.storeElems block (offset % pageBytes) (bytes.map ofNat) σ)
      | some .null =>
        if bytes.all (· == 0) then some σ
        else
          let length := min pageBytes (m.size - offset / pageBytes * pageBytes)
          match M.alloc σ n%"Data Block" [] with
          | (block, σ) =>
            let σ := M.setElems σ block ((List.replicate (offset % pageBytes) 0 ++ bytes ++ List.replicate (length - offset % pageBytes - bytes.length) 0).map ofNat)
            some (M.setElem σ m.pages (offset / pageBytes) (.record block))
      | _ => none) = some σ' ∧ m.Wrote σ σ' offset bytes := by
  have place := fun i (hi : i < bytes.length) => m.place_lt (offset := offset) (i := i) (by omega) (by omega)
  have last := (place (bytes.length - 1) (by omega)).2.1
  -- The place of a byte in its page, for one that is in the range and for one that is not.
  have inRange : ∀ i, i / pageBytes = offset / pageBytes → (offset % pageBytes ≤ i % pageBytes ∧ i % pageBytes < offset % pageBytes + bytes.length ↔ offset ≤ i ∧ i < offset + bytes.length) ∧
      (offset ≤ i → i % pageBytes - offset % pageBytes = i - offset) := fun i same => by
    have a := Nat.div_add_mod i pageBytes
    have b := Nat.div_add_mod offset pageBytes
    rw [same] at a; constructor
    · omega
    · omega
  have elsewhere : ∀ i, i / pageBytes ≠ offset / pageBytes → ¬(offset ≤ i ∧ i < offset + bytes.length) := fun i other range => by
    have := (place (i - offset) (by omega)).2.2.1
    rw [show offset + (i - offset) = i by omega] at this; exact other this
  rcases valid.pages _ (place 0 some_).1 with empty | ⟨block, isBlock⟩
  · rw [empty]
    by_cases zeros : bytes.all (· == 0) = true
    · -- A page of zeros has them already.
      refine ⟨σ, by simp only [zeros]; rfl, valid, fun i _ => ?_⟩
      by_cases range : offset ≤ i ∧ i < offset + bytes.length
      · rw [ite_eq_left range]
        have := (place (i - offset) (by omega)).2.2.1
        rw [show offset + (i - offset) = i by omega] at this
        rw [Memory.byteAt, this, empty, List.getElem?_eq_getElem (by omega)]
        have := List.all_eq_true.mp zeros _ (List.getElem_mem (l := bytes) (n := i - offset) (by omega))
        rw [beq_iff_eq] at this; rw [this]
      · rw [ite_eq_right range]
    · -- A new block, which no page has had.
      let first := offset % pageBytes
      let page := offset / pageBytes
      let filled : List Nat := List.replicate first 0 ++ bytes ++ List.replicate (min pageBytes (m.size - page * pageBytes) - first - bytes.length) 0
      obtain ⟨isNew, there, items, others⟩ := elem_block σ (M := M) (filled.map ofNat)
      let block := (M.alloc σ n%"Data Block" []).1
      let σ₁ := M.setElems (M.alloc σ n%"Data Block" []).2 block (filled.map ofNat)
      have notPages : m.pages ≠ block := fun h => valid.isThere (h ▸ isNew)
      have there₁ : M.kind σ₁ m.pages ≠ none := by rw [(others _ notPages).1]; exact valid.isThere
      have elem₁ : ∀ s, s ≠ block → ∀ j, M.elem σ₁ s j = M.elem σ s j := fun s hs j => by rw [M.laws.elem_eq, M.laws.elem_eq, (others s hs).2]
      have lengthFilled : filled.length = m.lengthOf page := by
        show (List.replicate _ _ ++ bytes ++ List.replicate _ _).length = _
        have enough : first + bytes.length ≤ min pageBytes (m.size - page * pageBytes) := by
          have : offset % pageBytes + (bytes.length - 1) < min pageBytes (m.size - offset / pageBytes * pageBytes) := last
          show offset % pageBytes + bytes.length ≤ min pageBytes (m.size - offset / pageBytes * pageBytes)
          omega
        rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate, Memory.lengthOf, Nat.sub_sub, Nat.add_sub_cancel' enough]
      have pagesLong : page < (M.elems σ₁ m.pages).length := by
        rw [(others _ notPages).2]
        have := empty; rw [M.laws.elem_eq] at this
        exact (List.getElem?_eq_some_iff.mp this).1
      -- What the pages and the blocks are afterwards.
      have pages : ∀ p, M.elem (M.setElem σ₁ m.pages page (.record block)) m.pages p = if p = page then some (.record block) else M.elem σ m.pages p := fun p => by
        rw [elem_setElem there₁]
        by_cases h : p = page
        · rw [ite_eq_left ⟨rfl, h, pagesLong⟩, ite_eq_left h]
        · rw [ite_eq_right fun h' => h h'.2.1, ite_eq_right h, elem₁ _ notPages]
      have inBlock : ∀ i, M.elem (M.setElem σ₁ m.pages page (.record block)) block i = (filled[i]?).map ofNat := fun i => by
        rw [elem_setElem there₁, ite_eq_right fun h => notPages h.1.symm, M.laws.elem_eq, items, List.getElem?_map]
      have old : ∀ p b, M.elem σ m.pages p = some (.record b) → b ≠ block := fun p b hb h => (valid.blocks p b hb).1 (h ▸ isNew)
      have inOld : ∀ b, b ≠ block → b ≠ m.pages → ∀ i, M.elem (M.setElem σ₁ m.pages page (.record block)) b i = M.elem σ b i := fun b hb hp i => by
        rw [elem_setElem there₁, ite_eq_right fun h => hp h.1, elem₁ b hb]
      refine ⟨M.setElem σ₁ m.pages page (.record block), by simp only [zeros]; rfl, ⟨by rw [kind_setElem there₁]; exact there₁, fun p hp => ?_, fun p b hb => ?_, fun p q b hp hq => ?_⟩, fun i hi => ?_⟩
      · rw [pages]
        by_cases h : p = page
        · rw [ite_eq_left h]; exact .inr ⟨_, rfl⟩
        · rw [ite_eq_right h]; exact valid.pages p hp
      · rw [pages] at hb
        by_cases h : p = page
        · rw [ite_eq_left h] at hb
          have hb : block = b := by injection hb with hb; injection hb
          subst hb
          refine ⟨by rw [kind_setElem there₁]; exact there, fun h => notPages h.symm, by rw [length_setElem there₁, items, List.length_map, lengthFilled, h], fun i hi => ?_⟩
          rw [inBlock, List.getElem?_eq_getElem (by rw [lengthFilled, ← h]; exact hi)]; exact ⟨_, rfl⟩
        · rw [ite_eq_right h] at hb
          have of := valid.blocks p b hb
          refine ⟨by rw [kind_setElem there₁, (others b (old p b hb)).1]; exact of.1, of.2.1, by rw [length_setElem there₁, (others b (old p b hb)).2]; exact of.2.2.1, fun i hi => ?_⟩
          rw [inOld b (old p b hb) of.2.1]; exact of.2.2.2 i hi
      · rw [pages] at hp hq
        by_cases hp' : p = page <;> by_cases hq' : q = page
        · rw [hp', hq']
        · rw [ite_eq_left hp'] at hp; rw [ite_eq_right hq'] at hq
          have hp : block = b := by injection hp with hp; injection hp
          exact absurd hp.symm (old q b hq)
        · rw [ite_eq_right hp'] at hp; rw [ite_eq_left hq'] at hq
          have hq : block = b := by injection hq with hq; injection hq
          exact absurd hq.symm (old p b hp)
        · rw [ite_eq_right hp'] at hp; rw [ite_eq_right hq'] at hq; exact valid.areDistinct p q b hp hq
      · rw [Memory.byteAt, pages]
        by_cases same : i / pageBytes = page
        · rw [ite_eq_left same]
          show (M.elem _ block (i % pageBytes)).bind byteOf = _
          have inPage : i % pageBytes < filled.length := by
            rw [lengthFilled, Memory.lengthOf]
            have sum := Nat.div_add_mod i pageBytes
            have rest := Nat.mod_lt i pageBytes_pos
            rw [same, Nat.mul_comm] at sum
            exact Nat.lt_min.mpr ⟨rest, by omega⟩
          rw [inBlock]
          obtain ⟨iff, place_⟩ := inRange i same
          have before : (List.replicate first 0 ++ bytes).length = first + bytes.length := by rw [List.length_append, List.length_replicate]
          by_cases range : offset ≤ i ∧ i < offset + bytes.length
          · have inside := iff.mpr range
            rw [ite_eq_left range, ← place_ range.1]
            show ((List.replicate first 0 ++ bytes ++ List.replicate _ 0)[i % pageBytes]?.map ofNat).bind byteOf = _
            rw [List.getElem?_append_left (by rw [before]; exact inside.2), List.getElem?_append_right (by rw [List.length_replicate]; exact inside.1), List.length_replicate,
              List.getElem?_eq_getElem (by show i % pageBytes - offset % pageBytes < _; omega)]; rfl
          · have outside := fun h => range (iff.mp h)
            rw [ite_eq_right range, Memory.byteAt, same, empty]
            show ((List.replicate first 0 ++ bytes ++ List.replicate _ 0)[i % pageBytes]?.map ofNat).bind byteOf = _
            by_cases low : i % pageBytes < first
            · rw [List.getElem?_append_left (by rw [before]; omega), List.getElem?_append_left (by rw [List.length_replicate]; exact low), List.getElem?_replicate, ite_eq_left low]; rfl
            · have high : first + bytes.length ≤ i % pageBytes := by
                refine Nat.le_of_not_lt fun h => outside ⟨Nat.le_of_not_lt low, h⟩
              have : i % pageBytes < first + bytes.length + (min pageBytes (m.size - page * pageBytes) - first - bytes.length) := by
                have := inPage
                rw [show filled.length = (List.replicate first 0 ++ bytes).length + (List.replicate (min pageBytes (m.size - page * pageBytes) - first - bytes.length) 0).length from List.length_append,
                  before, List.length_replicate] at this
                exact this
              rw [List.getElem?_append_right (by rw [before]; exact high), before, List.getElem?_replicate, ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right same, ite_eq_right (elsewhere i same), Memory.byteAt]
          cases e : M.elem σ m.pages (i / pageBytes) with
          | none => rfl
          | some v => cases v with
            | record b =>
              show (M.elem _ b (i % pageBytes)).bind byteOf = (M.elem σ b (i % pageBytes)).bind byteOf
              rw [inOld b (old _ b e) (valid.blocks _ b e).2.1]
            | _ => rfl
  · -- The block of the page.
    have own := valid.blocks _ _ isBlock
    rw [isBlock]
    have fitsBlock : offset % pageBytes + (bytes.map (ofNat (M := M))).length ≤ (M.elems σ block).length := by rw [own.2.2.1, List.length_map]; omega
    obtain ⟨elem, kind, length⟩ := elem_storeElems (bytes.map ofNat) (offset % pageBytes) σ own.1 fitsBlock
    have pages : ∀ p, M.elem (Machine.Memory.storeElems block (offset % pageBytes) (bytes.map ofNat) σ) m.pages p = M.elem σ m.pages p := fun p => by
      rw [elem, ite_eq_right fun h => own.2.1 h.1.symm]
    refine ⟨_, rfl, ⟨by rw [kind]; exact valid.isThere, fun p hp => by rw [pages]; exact valid.pages p hp, fun p b hb => ?_, fun p q b hp hq => ?_⟩, fun i hi => ?_⟩
    · rw [pages] at hb
      have of := valid.blocks p b hb
      refine ⟨by rw [kind]; exact of.1, of.2.1, by rw [length]; exact of.2.2.1, fun i hi => ?_⟩
      rw [elem]
      by_cases h : b = block ∧ offset % pageBytes ≤ i ∧ i < offset % pageBytes + (bytes.map (ofNat (M := M))).length
      · rw [ite_eq_left h, List.getElem?_map]
        rw [List.length_map] at h
        rw [List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
      · rw [ite_eq_right h]; exact of.2.2.2 i hi
    · rw [pages] at hp hq; exact valid.areDistinct p q b hp hq
    · rw [Memory.byteAt, pages]
      by_cases same : i / pageBytes = offset / pageBytes
      · rw [same, isBlock]
        show (M.elem _ block (i % pageBytes)).bind byteOf = _
        rw [elem, List.length_map]
        obtain ⟨iff, place_⟩ := inRange i same
        by_cases range : offset ≤ i ∧ i < offset + bytes.length
        · rw [ite_eq_left ⟨rfl, iff.mpr range⟩, ite_eq_left range, place_ range.1, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
        · rw [ite_eq_right fun h => range (iff.mp h.2), ite_eq_right range, Memory.byteAt, same, isBlock]
      · rw [ite_eq_right (elsewhere i same), Memory.byteAt]
        cases e : M.elem σ m.pages (i / pageBytes) with
        | none => rfl
        | some v => cases v with
          | record b =>
            have other : b ≠ block := fun h => same (valid.areDistinct _ _ block (h ▸ e) isBlock)
            show (M.elem _ b (i % pageBytes)).bind byteOf = (M.elem σ b (i % pageBytes)).bind byteOf
            rw [elem, ite_eq_right fun h => other h.1]
          | _ => rfl

theorem Memory.Wrote.refl {m : Memory} {σ : M.Store} (valid : m.Valid σ) (offset : Nat) : m.Wrote σ σ offset [] := ⟨valid, fun i _ => by rw [ite_eq_right (by simp only [List.length_nil]; omega)]⟩

theorem Memory.Wrote.append {m : Memory} {σ σ₁ σ₂ : M.Store} {offset : Nat} {bytes more : List Nat} (h : m.Wrote σ σ₁ offset bytes) (h' : m.Wrote σ₁ σ₂ (offset + bytes.length) more) :
    m.Wrote σ σ₂ offset (bytes ++ more) := ⟨h'.valid, fun i hi => by
  rw [h'.bytes i hi, h.bytes i hi, List.length_append]
  by_cases second : offset + bytes.length ≤ i ∧ i < offset + bytes.length + more.length
  · rw [ite_eq_left second, ite_eq_left (by omega), List.getElem?_append_right (by omega), show i - offset - bytes.length = i - (offset + bytes.length) by omega]
  · rw [ite_eq_right second]
    by_cases first : offset ≤ i ∧ i < offset + bytes.length
    · rw [ite_eq_left first, ite_eq_left (by omega), List.getElem?_append_left (by omega)]
    · rw [ite_eq_right first, ite_eq_right (by omega)]⟩

/-- The pieces of a range, written one after the other. -/
theorem Memory.pieces_written {m : Memory} : ∀ (fuel offset : Nat) (bytes : List Nat) (σ : M.Store), m.Valid σ → bytes.length ≤ (fuel - 1) * pageBytes + (pageBytes - offset % pageBytes) → 0 < fuel →
    offset + bytes.length ≤ m.size → ∃ σ', Memory.write.go m (piecesOf fuel offset bytes.length) bytes σ = some σ' ∧ m.Wrote σ σ' offset bytes
  | fuel + 1, offset, bytes, σ, valid, enough, _, fits => by
    rcases piecesOf_eq (fuel + 1) offset bytes.length enough (Nat.succ_pos _) with ⟨none_, noPieces⟩ | ⟨_, here, rest, isHere, some_, pieces, isRest, more⟩
    · have : bytes = [] := List.length_eq_zero_iff.mp none_
      subst this
      exact ⟨σ, by rw [noPieces]; rfl, .refl valid offset⟩
    · rw [Nat.add_sub_cancel] at isRest more
      have lengthHere : (bytes.take here).length = here := by rw [List.length_take]; omega
      obtain ⟨σ₁, one, wrote⟩ := m.write_piece valid (offset := offset) (bytes := bytes.take here) (by rw [lengthHere]; omega) (by rw [lengthHere]; omega) (by rw [lengthHere]; exact some_)
      have step : Memory.write.go m ((offset / pageBytes, offset % pageBytes, here) :: rest) bytes σ = Memory.write.go m rest (bytes.drop here) σ₁ := by
        rw [Memory.write.go]
        cases e : M.elem σ m.pages (offset / pageBytes) with
        | none => rw [e] at one; exact nomatch one
        | some v =>
          rw [e] at one
          cases v with
          | record block =>
            have one : Machine.Memory.storeElems block (offset % pageBytes) ((bytes.take here).map ofNat) σ = σ₁ := Option.some.inj one
            show Memory.write.go m rest (bytes.drop here) _ = _
            rw [one]
          | null =>
            by_cases zeros : (bytes.take here).all (· == 0) = true
            · have one : σ = σ₁ := by simpa only [zeros, ite_true, Option.some.injEq] using one
              show (if (bytes.take here).all (· == 0) = true then _ else _) = _
              rw [ite_eq_left zeros, one]
            · have one := by simpa only [zeros, Bool.false_eq_true, ite_false, Option.some.injEq] using one
              show (if (bytes.take here).all (· == 0) = true then _ else _) = _
              rw [ite_eq_right zeros, ← one, lengthHere]
          | _ => exact nomatch one
      rw [pieces, step]
      by_cases left : 0 < bytes.length - here
      · obtain ⟨fuel', enough'⟩ := more left
        have length' : (bytes.drop here).length = bytes.length - here := List.length_drop ..
        obtain ⟨σ₂, written, wrote'⟩ := pieces_written fuel (offset + here) (bytes.drop here) σ₁ wrote.valid (by rw [length']; exact enough') fuel' (by rw [length']; omega)
        refine ⟨σ₂, by rw [isRest, ← length']; exact written, ?_⟩
        have := wrote.append (more := bytes.drop here) (by rw [lengthHere]; exact wrote')
        rwa [List.take_append_drop] at this
      · have done : bytes.length - here = 0 := by omega
        have empty : rest = [] := by rw [isRest, done]; cases fuel <;> simp [piecesOf]
        refine ⟨σ₁, by rw [empty]; rfl, ?_⟩
        have : bytes.take here = bytes := List.take_of_length_le (by omega)
        rwa [this] at wrote

/-- spec 026 FR8, spec 002 FR3: bytes that fit into an allocation are written, those of the range are what was written, and every other byte stays as it was.
What goes behind the end is refused, and nothing is written. -/
theorem Memory.write_eq {m : Memory} {σ : M.Store} (valid : m.Valid σ) (offset : Nat) (bytes : List Nat) :
    (offset + bytes.length ≤ m.size → ∃ σ', m.write offset bytes σ = some σ' ∧ m.Wrote σ σ' offset bytes) ∧ (m.size < offset + bytes.length → m.write offset bytes σ = none) := by
  refine ⟨fun fits => ?_, fun h => by rw [Memory.write]; exact ite_eq_left h⟩
  obtain ⟨σ', written, wrote⟩ := m.pieces_written (bytes.length / pageBytes + 2) offset bytes σ valid (enough_fuel offset bytes.length) (Nat.succ_pos _) fits
  refine ⟨σ', ?_, wrote⟩
  rw [Memory.write]
  show (if m.size < offset + bytes.length then none else _) = _
  rw [ite_eq_right (by omega)]; exact written

/-- spec 026 FR8: what was written is what is read afterwards. -/
theorem Memory.read_of_write {m : Memory} {σ σ' : M.Store} (valid : m.Valid σ) {offset : Nat} {bytes : List Nat} (h : m.write offset bytes σ = some σ') : m.read σ' offset bytes.length = some bytes := by
  by_cases fits : offset + bytes.length ≤ m.size
  · obtain ⟨σ₁, written, wrote⟩ := (m.write_eq valid offset bytes).1 fits
    have : σ₁ = σ' := Option.some.inj (written.symm.trans h)
    subst this
    obtain ⟨all, read, length, has⟩ := (m.read_eq wrote.valid offset bytes.length).1 fits
    rw [read]
    refine congrArg some (List.ext_getElem? fun i => ?_)
    by_cases hi : i < bytes.length
    · rw [← has i (by omega), wrote.bytes _ (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [(m.write_eq valid offset bytes).2 (by omega)] at h; exact nomatch h

/-- spec 026 FR8: a new allocation, whose pages are all null, has as many bytes as were asked for, and each is zero (`MemoryOfZeros` in `spec-data/webgpu/20261116/timelines.notation`). -/
theorem Memory.valid_of_zeros {m : Memory} {σ : M.Store} (isThere : M.kind σ m.pages ≠ none) (pages : M.elems σ m.pages = List.replicate ((m.size + (pageBytes - 1)) / pageBytes) .null) :
    m.Valid σ ∧ ∀ i, i < m.size → m.byteAt σ i = some 0 := by
  have elem : ∀ p, M.elem σ m.pages p = if p < (m.size + (pageBytes - 1)) / pageBytes then some .null else none := fun p => by rw [M.laws.elem_eq, pages, List.getElem?_replicate]
  have isNull : ∀ p, p * pageBytes < m.size → M.elem σ m.pages p = some .null := fun p hp => by
    rw [elem, ite_eq_left]
    refine (Nat.lt_div_iff_mul_lt pageBytes_pos).mpr ?_
    omega
  have noBlock : ∀ p b, M.elem σ m.pages p ≠ some (.record b) := fun p b h => by
    rw [elem] at h
    by_cases hp : p < (m.size + (pageBytes - 1)) / pageBytes
    · rw [ite_eq_left hp] at h; injection h with h; exact nomatch h
    · rw [ite_eq_right hp] at h; exact nomatch h
  refine ⟨⟨isThere, fun p hp => .inl (isNull p hp), fun p b h => absurd h (noBlock p b), fun p _ b h => absurd h (noBlock p b)⟩, fun i hi => ?_⟩
  rw [Memory.byteAt, isNull]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self i pageBytes) hi

end Web.Gpu
