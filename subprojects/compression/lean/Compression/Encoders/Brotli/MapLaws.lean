import Compression.Encoders.Brotli.SwitchLaws
import Compression.Loops

/-!
# The context maps that Brotli's encoder writes are those of RFC 7932 §7.3

A map goes out with its zeros as runs, behind a move-to-front transform. The function that the text has for undoing it gives the map back.
-/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure finds_flag)

/-! ## Move to front -/

/-- The bytes of some numbers. -/
def bytesOf (l : List Nat) : ByteArray := (l.map Nat.toUInt8).toByteArray

theorem bytesOf_size (l : List Nat) : (bytesOf l).size = l.length := by simp [bytesOf]

theorem bytesOf_get {l : List Nat} {i : Nat} (h : i < l.length) : (bytesOf l)[i]! = l[i].toUInt8 := by
  rw [getElem!_pos (bytesOf l) i (by rw [bytesOf_size]; exact h)]
  simp [bytesOf, ByteArray.getElem_eq_getElem_data]

theorem bytesOf_set {l : List Nat} {i : Nat} (h : i < l.length) (v : Nat) : setByte (bytesOf l) i v.toUInt8 = bytesOf (l.set i v) := by
  unfold setByte
  rw [dite_eq_left (show i < (bytesOf l).size by rw [bytesOf_size]; exact h)]
  apply ByteArray.ext
  simp [bytesOf, ByteArray.set, List.map_set]
/-- One step of the inner loop: a byte goes to the place behind it. -/
def up (s : ByteArray × UInt8) : ByteArray × UInt8 := (setByte s.1 s.2.toNat s.1[minus s.2.toNat 1]!, (minus s.2.toNat 1).toUInt8)

theorem toUInt8_toNat {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  rw [Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem toUInt8_ne {n : Nat} (h : n < 256) (h0 : n ≠ 0) : n.toUInt8 ≠ 0 := fun e => by
  have := congrArg UInt8.toNat e
  rw [toUInt8_toNat h] at this
  exact h0 (by simpa using this)

/-- The inner loop of the text's function: everything before a place moves up by one, over what was there. -/
theorem moved_up : ∀ (n i : Nat) (l : List Nat), i ≤ n → i < l.length → l.length ≤ 256 →
    whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up n (bytesOf l, i.toUInt8) = (bytesOf (l.headD 0 :: l.eraseIdx i), 0)
  | n, 0, x :: l, _, _, _ => by
    have stop : whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up n (bytesOf (x :: l), 0) = (bytesOf (x :: l), 0) := by
      cases n with
      | zero => rfl
      | succ n => rw [whileUpTo, ite_eq_right (by simp)]
    exact stop
  | 0, i + 1, _, h, _, _ => by omega
  | n + 1, i + 1, l, hn, hi, h256 => by
    have hi8 : i + 1 < 256 := by omega
    rw [whileUpTo, ite_eq_left (show (i + 1).toUInt8 ≠ 0 from toUInt8_ne hi8 (by omega))]
    have step : up (bytesOf l, (i + 1).toUInt8) = (bytesOf (l.set (i + 1) l[i]), i.toUInt8) := by
      unfold up
      dsimp only
      rw [toUInt8_toNat hi8, show minus (i + 1) 1 = i from minus_eq (by omega), bytesOf_get (by omega), bytesOf_set hi]
    rw [step, moved_up n i _ (by omega) (by rw [List.length_set]; omega) (by rw [List.length_set]; exact h256)]
    congr 2
    have head : (l.set (i + 1) l[i]).headD 0 = l.headD 0 := by cases l <;> simp
    rw [head]
    congr 1
    apply List.ext_getElem
    · rw [List.length_eraseIdx, List.length_eraseIdx, List.length_set, ite_eq_left (by omega), ite_eq_left hi]
    · intro j h1 h2
      rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
      by_cases hj : j < i
      · rw [dite_eq_left hj, dite_eq_left (show j < i + 1 by omega), List.getElem_set, ite_eq_right (by omega)]
      · rw [dite_eq_right hj, List.getElem_set]
        by_cases hj' : j = i
        · subst hj'; simp
        · rw [ite_eq_right (by omega), dite_eq_right (by omega)]

/-- The outer loop of the text's function: what is at a place names a value of the front, which goes to the first place of it. -/
def undo (i : Nat) (s : ByteArray × ByteArray) : ByteArray × ByteArray :=
  let value := s.2[s.1[i]!.toNat]!
  (setByte s.1 i value, setByte (whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 (s.2, s.1[i]!)).1 0 value)

/-- What is at a place leads to its value, and the value becomes the first one of the front. -/
theorem undo_spec {front : List Nat} {i v : Nat} {a : List Nat} (hf : front.length ≤ 256) (hv : v ∈ front) (hi : i < a.length) (ha : a[i] = front.idxOf v) :
    undo i (bytesOf a, bytesOf front) = (bytesOf (a.set i v), bytesOf (v :: front.erase v)) := by
  have hx := List.idxOf_lt_length_of_mem hv
  unfold undo
  dsimp only
  rw [bytesOf_get hi, ha, toUInt8_toNat (by omega), bytesOf_get hx, List.getElem_idxOf, bytesOf_set hi, moved_up _ _ _ (by omega) hx hf]
  dsimp only
  rw [bytesOf_set (by simp), List.set_cons_zero, List.erase_eq_eraseIdx_of_idxOf rfl]

theorem moveToFront_length : ∀ (values front : List Nat), (moveToFront front values).length = values.length
  | [], _ => rfl
  | v :: values, front => by rw [moveToFront, List.length_cons, moveToFront_length, List.length_cons]

/-- All rounds: what was undone stays, and the front goes on as the encoder's did. -/
theorem undo_all : ∀ (values front done : List Nat), front.length ≤ 256 → (∀ v ∈ values, v ∈ front) →
    (count undo values.length done.length (bytesOf (done ++ moveToFront front values), bytesOf front)).1 = bytesOf (done ++ values)
  | [], front, done, _, _ => by simp [count, moveToFront]
  | v :: values, front, done, hf, hv => by
    have mem := hv v (.head _)
    rw [List.length_cons, count, undo_spec hf mem (v := v) (by rw [List.length_append, moveToFront, List.length_cons]; omega)
      (by rw [List.getElem_append_right (Nat.le_refl _)]; simp [moveToFront])]
    have e : (done ++ moveToFront front (v :: values)).set done.length v = (done ++ [v]) ++ moveToFront (v :: front.erase v) values := by
      rw [moveToFront, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc]; rfl
    have l : done.length + 1 = (done ++ [v]).length := by simp
    have len := List.length_erase_of_mem mem
    have pos := List.length_pos_of_mem mem
    rw [e, l, undo_all values (v :: front.erase v) (done ++ [v]) (by rw [List.length_cons]; omega) (fun x hx => by
      by_cases hxv : x = v
      · subst hxv; exact .head _
      · exact .tail _ ((List.mem_erase_of_ne hxv).2 (hv x (.tail _ hx)))), List.append_assoc]
    rfl

/-- What a value's place is in the front stays when values stand behind it that do not come up. -/
theorem moveToFront_more (more : List Nat) : ∀ (values front : List Nat), (∀ v ∈ values, v ∈ front) → moveToFront (front ++ more) values = moveToFront front values
  | [], _, _ => rfl
  | v :: values, front, hv => by
    have mem := hv v (.head _)
    rw [moveToFront, moveToFront, List.idxOf_append, ite_eq_left mem, List.erase_append_left _ mem, ← List.cons_append,
      moveToFront_more more values (v :: front.erase v) fun x hx => by
        by_cases hxv : x = v
        · subst hxv; exact .head _
        · exact .tail _ ((List.mem_erase_of_ne hxv).2 (hv x (.tail _ hx)))]

theorem moveToFront_lt : ∀ (values front : List Nat), (∀ v ∈ values, v ∈ front) → ∀ x ∈ moveToFront front values, x < front.length
  | [], _, _, x, hx => by cases hx
  | v :: values, front, hv, x, hx => by
    have mem := hv v (.head _)
    rw [moveToFront] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.idxOf_lt_length_of_mem mem
    · have := moveToFront_lt values (v :: front.erase v) (fun x hx => by
        by_cases hxv : x = v
        · subst hxv; exact .head _
        · exact .tail _ ((List.mem_erase_of_ne hxv).2 (hv x (.tail _ hx)))) x hx
      rw [List.length_cons, List.length_erase_of_mem mem] at this
      have := List.length_pos_of_mem mem
      omega

/-- The list with which the text's function begins: each byte at its place. -/
theorem first_front : ∀ (left i : Nat), i + left = 256 →
    count (fun i mtf => setByte mtf i i.toUInt8) left i (bytesOf (List.range i ++ List.replicate left 0)) = bytesOf (List.range 256)
  | 0, i, h => by rw [show i = 256 by omega]; simp [count]
  | left + 1, i, h => by
    rw [count, bytesOf_set (by simp)]
    have e : (List.range i ++ List.replicate (left + 1) 0).set i i = List.range (i + 1) ++ List.replicate left 0 := by
      rw [List.set_append_right _ _ (by simp), List.length_range, Nat.sub_self, List.replicate_succ, List.set_cons_zero, List.range_succ, List.append_assoc]; rfl
    rw [e]
    exact first_front left (i + 1) (by omega)

/-- What stands at the next place names the value by its place in the front. -/
theorem next_place {done front : List Nat} {v : Nat} {rest : List Nat} :
    (bytesOf (done ++ moveToFront front (v :: rest)))[done.length]! = (front.idxOf v).toUInt8 := by
  rw [bytesOf_get (by rw [List.length_append, moveToFront, List.length_cons]; omega), List.getElem_append_right (Nat.le_refl _)]
  simp [moveToFront]

/-- spec 062 FR17: the function of the text that undoes the move-to-front transform undoes the encoder's. -/
theorem inverse_moveToFront {front values : List Nat} (hf : front <+: List.range 256) (hv : ∀ v ∈ values, v ∈ front) :
    Gen.Brotli.InverseMoveToFrontTransform (bytesOf (moveToFront front values)) values.length = bytesOf values := by
  obtain ⟨more, hmore⟩ := hf
  rw [← moveToFront_more more values front hv, hmore]
  have inside : ∀ v ∈ values, v ∈ List.range 256 := fun v h => by rw [← hmore]; exact List.mem_append_left _ (hv v h)
  have start : (⟨Array.replicate 256 0⟩ : ByteArray) = bytesOf (List.range 0 ++ List.replicate 256 0) := by
    have any : ∀ n : Nat, (⟨Array.replicate n 0⟩ : ByteArray) = bytesOf (List.range 0 ++ List.replicate n 0) := fun n => by
      apply ByteArray.ext; simp [bytesOf]
    exact any 256
  have firsts := first_front 256 0 rfl
  rw [← start] at firsts
  have all := undo_all values (List.range 256) [] (by simp) inside
  rw [List.nil_append, List.nil_append, List.length_nil] at all
  -- The rounds with what the generated loop has besides: whether it came to its bound, which it does not.
  have rounds (bad : ByteArray) (left : Nat) : ∀ (i : Nat) (s : ByteArray × ByteArray),
      (∀ k < left, (whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 ((count undo k i s).2, (count undo k i s).1[i + k]!)).2 = 0) →
      (forIn (m := Id) (List.range' i left 1) ((none : Option ByteArray), s) fun i r =>
        let t := whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 (r.2.2, r.2.1[i]!)
        if t.2 ≠ 0 then pure (ForInStep.done (some bad, setByte r.2.1 i r.2.2[r.2.1[i]!.toNat]!, t.1))
        else pure (ForInStep.yield (none, setByte r.2.1 i r.2.2[r.2.1[i]!.toNat]!, setByte t.1 0 r.2.2[r.2.1[i]!.toNat]!))) = (none, count undo left i s) := by
    induction left with
    | zero => intro i s _; rfl
    | succ left ih =>
      intro i s h
      rw [List.range'_succ, List.forIn_cons]
      dsimp only
      have h0 : (whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 (s.2, s.1[i]!)).2 = 0 := h 0 (Nat.succ_pos _)
      rw [ite_eq_right (not_not_intro h0)]
      exact ih (i + 1) (undo i s) fun k hk => by
        have := h (k + 1) (Nat.succ_lt_succ hk)
        rw [count] at this
        rwa [show i + 1 + k = i + (k + 1) by omega]
  unfold Gen.Brotli.InverseMoveToFrontTransform
  simp only [Id.run]
  rw [show (forIn (m := Id) [0:256] (⟨Array.replicate 256 0⟩ : ByteArray) fun i b => pure (ForInStep.yield (setByte b i i.toUInt8))) = bytesOf (List.range 256) from
    (forIn_range 0 256 _ _).trans firsts]
  have inner (s : ByteArray × UInt8) : (forIn (m := Id) [0:256] s fun _ s =>
      if ¬ s.2 ≠ 0 then pure (ForInStep.done (s.1, s.2)) else
        pure (ForInStep.yield (setByte s.1 s.2.toNat s.1[minus s.2.toNat 1]!, (minus s.2.toNat 1).toUInt8))) =
      whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 s := forIn_while 256 s (fun s : ByteArray × UInt8 => s.2 ≠ 0) up
  simp only [inner]
  have size : ([0:values.length] : Std.Legacy.Range).size = values.length := by simp [Std.Legacy.Range.size]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', size]
  -- No round comes to the bound: each place of the front is below 256.
  have fine : ∀ k < values.length, (whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256
      ((count undo k 0 (bytesOf (moveToFront (List.range 256) values), bytesOf (List.range 256))).2,
        (count undo k 0 (bytesOf (moveToFront (List.range 256) values), bytesOf (List.range 256))).1[0 + k]!)).2 = 0 := by
    intro k hk
    obtain ⟨done, rest, hv', hd⟩ : ∃ done rest, values = done ++ rest ∧ done.length = k := ⟨values.take k, values.drop k, by simp, by simp; omega⟩
    obtain ⟨front', hf', hin, hs⟩ : ∃ front' : List Nat, front'.length ≤ 256 ∧ (∀ v ∈ rest, v ∈ front') ∧
        count undo k 0 (bytesOf (moveToFront (List.range 256) values), bytesOf (List.range 256)) = (bytesOf (done ++ moveToFront front' rest), bytesOf front') := by
      have go : ∀ (did todo front : List Nat), front.length ≤ 256 → (∀ v ∈ todo ++ rest, v ∈ front) → ∃ front' : List Nat, front'.length ≤ 256 ∧
          (∀ v ∈ rest, v ∈ front') ∧ count undo todo.length did.length (bytesOf (did ++ moveToFront front (todo ++ rest)), bytesOf front) =
            (bytesOf (did ++ todo ++ moveToFront front' rest), bytesOf front') := by
        intro did todo
        induction todo generalizing did with
        | nil => intro front h1 h2; exact ⟨front, h1, h2, by simp [count]⟩
        | cons v todo ih =>
          intro front h1 h2
          have mem := h2 v (by simp)
          have len := List.length_erase_of_mem mem
          have pos := List.length_pos_of_mem mem
          have step := undo_spec (a := did ++ moveToFront front (v :: (todo ++ rest))) (i := did.length) h1 mem
            (by rw [List.length_append, moveToFront, List.length_cons]; omega) (by rw [List.getElem_append_right (Nat.le_refl _)]; simp [moveToFront])
          have e : (did ++ moveToFront front (v :: (todo ++ rest))).set did.length v = (did ++ [v]) ++ moveToFront (v :: front.erase v) (todo ++ rest) := by
            rw [moveToFront, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc]; rfl
          obtain ⟨front', a, b, c⟩ := ih (did ++ [v]) (v :: front.erase v) (by rw [List.length_cons]; omega) fun x hx => by
            by_cases hxv : x = v
            · subst hxv; exact .head _
            · exact .tail _ ((List.mem_erase_of_ne hxv).2 (h2 x (.tail _ hx)))
          refine ⟨front', a, b, ?_⟩
          rw [List.cons_append, List.length_cons, count, step, e, show did.length + 1 = (did ++ [v]).length by simp, c, List.append_assoc did]
          rfl
      have := go [] done (List.range 256) (by simp) (by rw [← hv']; exact inside)
      rw [← hv', hd] at this
      simpa using this
    generalize count undo k 0 (bytesOf (moveToFront (List.range 256) values), bytesOf (List.range 256)) = now at hs ⊢
    subst hs
    dsimp only
    rw [Nat.zero_add]
    cases rest with
    | nil => rw [hv', List.append_nil] at hk; omega
    | cons v rest =>
      have mem := hin v (.head _)
      have hx := List.idxOf_lt_length_of_mem mem
      have at_ : (bytesOf (done ++ moveToFront front' (v :: rest)))[k]! = (front'.idxOf v).toUInt8 := by
        rw [← hd]; exact next_place
      rw [at_]
      exact congrArg Prod.snd (moved_up 256 (front'.idxOf v) front' (Nat.le_of_lt (Nat.lt_of_lt_of_le hx hf')) hx hf')
  generalize bytesOf (List.range 256) = front0 at *
  generalize bytesOf (moveToFront (List.range 256) values) = kept at *
  have whole := fun bad => rounds bad values.length 0 (kept, front0) fine
  have idBind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
  have idPure {α : Type} (x : α) : (pure x : Id α) = x := rfl
  have same (bad bad' : ByteArray) (hb : bad = bad') : (forIn (m := Id) (List.range' 0 values.length 1) ((none : Option ByteArray), kept, front0) fun i r =>
      (if (whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 (r.2.2, r.2.1[i]!)).2 ≠ 0 then
        pure (ForInStep.done (some bad, setByte r.2.1 i r.2.2[r.2.1[i]!.toNat]!, (whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 (r.2.2, r.2.1[i]!)).1))
      else pure (ForInStep.yield (none, setByte r.2.1 i r.2.2[r.2.1[i]!.toNat]!,
        setByte (whileUpTo (fun s : ByteArray × UInt8 => s.2 ≠ 0) up 256 (r.2.2, r.2.1[i]!)).1 0 r.2.2[r.2.1[i]!.toNat]!)) :
          Id (ForInStep (Option ByteArray × ByteArray × ByteArray)))) = (none, count undo values.length 0 (kept, front0)) := by
    subst hb; exact whole bad
  simp only [idBind]
  rw [same _ _ rfl]
  exact all

/-! ## Values, with runs of zeros -/

variable {codes : Array (Nat × Nat)} {code : Full} {most : Nat}

/-- The bits of a symbol of a map, with its extra bits when it says a run. -/
def mapBits (codes : Array (Nat × Nat)) (most : Nat) (r : Run) : List Bool :=
  fieldsBits (codes[r.1]! :: if 0 < r.1 ∧ r.1 ≤ most then [(r.2, r.1)] else [])

theorem readMapValues_zeros (left : Nat) : ∀ (n : Nat) (read : List Nat),
    Brotli.readMapValues code most (left + n) n read = Brotli.readMapValues code most left 0 (List.replicate n 0 ++ read)
  | 0, _ => rfl
  | n + 1, read => by
    rw [← Nat.add_assoc, Brotli.readMapValues, readMapValues_zeros left n (0 :: read), List.replicate_succ', List.append_assoc]
    rfl

/-- What the reader makes of some symbols: values behind those that were read. -/
def Reads (code : Full) (most : Nat) (bits : List Bool) (values : List Nat) : Prop :=
  ∀ (pos left : Nat) (read all : List Nat) (more : List Bool), Finds (Brotli.readMapValues code most left 0 (values.reverse ++ read)) (pos + bits.length) more all →
    Finds (Brotli.readMapValues code most (left + values.length) 0 read) pos (bits ++ more) all

theorem Reads.nil (code : Full) (most : Nat) : Reads code most [] [] := fun _ _ _ _ _ h => by simpa using h

theorem Reads.append {a b : List Bool} {x y : List Nat} (h : Reads code most a x) (h' : Reads code most b y) : Reads code most (a ++ b) (x ++ y) := by
  intro pos left read all more hf
  rw [List.append_assoc, List.length_append, Nat.add_comm x.length, ← Nat.add_assoc]
  refine h pos _ read all _ (h' _ left _ all more ?_)
  rwa [List.length_append, ← Nat.add_assoc, List.reverse_append, List.append_assoc] at hf

/-- A value that isn't 0. -/
theorem reads_value {v : Nat} (h0 : v ≠ 0) (h : Sends codes code (v + most)) : Reads code most (mapBits codes most (v + most, 0)) [v] := by
  intro pos left read all more hf
  have bits : mapBits codes most (v + most, 0) = numberBits codes[v + most]!.2 codes[v + most]!.1 := by
    unfold mapBits
    rw [ite_eq_right (by dsimp only; omega), fieldsBits_cons, fieldsBits_nil, List.append_nil]
  rw [bits] at hf ⊢
  show Finds (Brotli.readMapValues code most (left + 1) 0 read) pos _ all
  rw [Brotli.readMapValues]
  refine finds_bind (Full.finds_read h.2 pos) ?_
  rw [ite_eq_left (by simp; omega), Nat.add_sub_cancel]
  exact hf

/-- A run of zeros, from one to as many as a symbol can say. -/
theorem reads_run {n : Nat} (h1 : 1 ≤ n) (hn : Nat.log2 n ≤ most) (h : Sends codes code (Nat.log2 n)) :
    Reads code most (mapBits codes most (Nat.log2 n, n - 2 ^ Nat.log2 n)) (List.replicate n 0) := by
  intro pos left read all more hf
  have ⟨b1, b2⟩ := log2_spec (n := n) (by omega)
  rw [List.reverse_replicate] at hf
  rw [List.length_replicate]
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← Nat.add_assoc, Brotli.readMapValues]
  have ready : List.replicate (n + 1) 0 ++ read = List.replicate n 0 ++ 0 :: read := by rw [List.replicate_succ', List.append_assoc]; rfl
  rw [ready] at hf
  by_cases h0 : Nat.log2 (n + 1) = 0
  · rw [h0] at hf b1 b2 h ⊢
    have : n = 0 := by simp at b2; omega
    subst this
    have bits : mapBits codes most (0, 0 + 1 - 2 ^ 0) = numberBits codes[0]!.2 codes[0]!.1 := by
      unfold mapBits
      rw [ite_eq_right (by simp), fieldsBits_cons, fieldsBits_nil, List.append_nil]
    rw [bits] at hf ⊢
    refine finds_bind (Full.finds_read h.2 pos) ?_
    rw [ite_eq_left (by simp), Nat.zero_sub]
    exact hf
  · have bits : mapBits codes most (Nat.log2 (n + 1), n + 1 - 2 ^ Nat.log2 (n + 1)) =
        numberBits codes[Nat.log2 (n + 1)]!.2 codes[Nat.log2 (n + 1)]!.1 ++ numberBits (Nat.log2 (n + 1)) (n + 1 - 2 ^ Nat.log2 (n + 1)) := by
      unfold mapBits
      rw [ite_eq_left ⟨by dsimp only; omega, hn⟩, fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil]
    rw [bits] at hf ⊢
    generalize Nat.log2 (n + 1) = b at *
    rw [List.append_assoc]
    refine finds_bind (Full.finds_read h.2 pos) ?_
    rw [ite_eq_right (by simp [h0]; omega)]
    refine finds_bind (finds_number (by rw [Nat.pow_succ] at b2; omega) _) ?_
    rw [show 2 ^ b + (n + 1 - 2 ^ b) = n + 1 by omega, ite_eq_right (by omega), Nat.add_sub_cancel, readMapValues_zeros]
    rwa [List.length_append, ← Nat.add_assoc] at hf

theorem zeroRuns_spec : ∀ (fuel n : Nat), n ≤ fuel → (∀ r ∈ zeroRuns most fuel n, Sends codes code r.1) →
    Reads code most ((zeroRuns most fuel n).flatMap (mapBits codes most)) (List.replicate n 0)
  | 0, n, hn, _ => by have : n = 0 := by omega
                      subst this; exact Reads.nil code most
  | fuel + 1, n, hn, hs => by
    unfold zeroRuns at hs ⊢
    by_cases h0 : n = 0
    · subst h0; rw [ite_eq_left rfl]; exact Reads.nil code most
    · rw [ite_eq_right h0] at hs ⊢
      have pow := Nat.two_pow_pos (most + 1)
      by_cases hb : n < 2 ^ (most + 1)
      · rw [ite_eq_left hb] at hs ⊢
        have lm : Nat.log2 n ≤ most := Nat.le_of_lt_succ ((Nat.log2_lt h0).2 hb)
        have := reads_run (by omega) lm (hs _ (.head _))
        simpa using this
      · rw [ite_eq_right hb] at hs ⊢
        have big : 2 ≤ 2 ^ (most + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos most; omega
        have log : Nat.log2 (2 ^ (most + 1) - 1) = most := by
          rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]
          have := Nat.two_pow_pos most
          omega
        have first := reads_run (codes := codes) (code := code) (most := most) (n := 2 ^ (most + 1) - 1) (by omega) (by omega) (by rw [log]; exact hs _ (.head _))
        rw [log, show 2 ^ (most + 1) - 1 - 2 ^ most = 2 ^ most - 1 by rw [Nat.pow_succ]; omega] at first
        have second := zeroRuns_spec fuel (n - (2 ^ (most + 1) - 1)) (by omega) fun r hr => hs r (.tail _ hr)
        have all := first.append second
        rw [List.replicate_append_replicate, show 2 ^ (most + 1) - 1 + (n - (2 ^ (most + 1) - 1)) = n by omega] at all
        rw [List.flatMap_cons]
        exact all

/-- spec 062 FR17: the values of a map are read from the symbols that `RunLengthCodeZeros` makes of them. -/
theorem mapSymbols_spec : ∀ (runs : List (Nat × Nat)), (∀ r ∈ mapSymbols most runs, Sends codes code r.1) →
    Reads code most ((mapSymbols most runs).flatMap (mapBits codes most)) (spread runs)
  | [], _ => Reads.nil code most
  | (v, n) :: runs, hs => by
    have whole : mapSymbols most ((v, n) :: runs) = (if v = 0 then zeroRuns most n n else List.replicate n (v + most, 0)) ++ mapSymbols most runs := by simp [mapSymbols]
    have whole' : spread ((v, n) :: runs) = List.replicate n v ++ spread runs := by simp [spread]
    rw [whole] at hs ⊢
    rw [whole', List.flatMap_append]
    refine Reads.append ?_ (mapSymbols_spec runs fun r hr => hs r (List.mem_append_right _ hr))
    have hs := fun r hr => hs r (List.mem_append_left _ hr)
    by_cases h0 : v = 0
    · subst h0
      rw [ite_eq_left rfl] at hs ⊢
      exact zeroRuns_spec n n (Nat.le_refl n) hs
    · rw [ite_eq_right h0] at hs ⊢
      have each : ∀ m, m ≤ n → Reads code most ((List.replicate m (v + most, 0)).flatMap (mapBits codes most)) (List.replicate m v) := fun m => by
        induction m with
        | zero => intro _; exact Reads.nil code most
        | succ m ih =>
          intro hm
          rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons]
          exact Reads.append (x := [v]) (reads_value h0 (hs (v + most, 0) (by simp; omega))) (ih (by omega))
      exact each n (Nat.le_refl n)

/-! ## A whole map -/

/-- What a symbol of a map is: below the number of codes and runs, with extra bits that fit. -/
theorem zeroRuns_small : ∀ (fuel n : Nat), ∀ r ∈ zeroRuns most fuel n, r.1 ≤ most ∧ (0 < r.1 → r.2 < 2 ^ r.1)
  | 0, _, r, hr => by cases hr
  | fuel + 1, n, r, hr => by
    unfold zeroRuns at hr
    split at hr
    · cases hr
    · next h0 =>
      split at hr
      · next hb =>
        rw [List.mem_singleton] at hr
        subst hr
        have ⟨b1, b2⟩ := log2_spec (n := n) h0
        exact ⟨Nat.le_of_lt_succ ((Nat.log2_lt h0).2 hb), fun _ => by rw [Nat.pow_succ] at b2; dsimp only; omega⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨Nat.le_refl most, fun _ => by have := Nat.two_pow_pos most; dsimp only; omega⟩
        · exact zeroRuns_small fuel _ r hr

theorem mapSymbols_small {trees : Nat} (h1 : 1 ≤ trees) : ∀ (runs : List (Nat × Nat)), (∀ r ∈ runs, r.1 < trees) →
    ∀ r ∈ mapSymbols most runs, r.1 < trees + most ∧ (0 < r.1 → r.1 ≤ most → r.2 < 2 ^ r.1)
  | [], _, r, hr => by cases hr
  | (v, n) :: runs, h, r, hr => by
    have whole : mapSymbols most ((v, n) :: runs) = (if v = 0 then zeroRuns most n n else List.replicate n (v + most, 0)) ++ mapSymbols most runs := by simp [mapSymbols]
    rw [whole] at hr
    rcases List.mem_append.1 hr with hr | hr
    · split at hr
      · have ⟨a, b⟩ := zeroRuns_small n n r hr
        exact ⟨by omega, fun h _ => b h⟩
      · rw [(List.mem_replicate.1 hr).2]
        have := h (v, n) (.head _)
        exact ⟨by dsimp only at this ⊢; omega, fun _ _ => Nat.two_pow_pos _⟩
    · exact mapSymbols_small h1 runs (fun r hr => h r (.tail _ hr)) r hr

/-- spec 062 FR17: `EncodeContextMap` writes a map that a decoder reads as it is: with values that are the numbers of `trees` codes, each of which comes up. -/
theorem mapFields_spec {map : List Nat} {trees : Nat} (h1 : 1 ≤ trees) (hm : ∀ v ∈ map, v < trees) (hall : ∀ v < trees, v ∈ map) {fields : List Field}
    (h : mapFields map trees = some fields) (rules : Brotli.Rules) :
    Fit fields ∧ ∀ pos, Finds (Brotli.readContextMap rules map.length : Reader Brotli.Error (Nat × Array Nat)) pos (fieldsBits fields) (trees, map.toArray) := by
  unfold mapFields at h
  by_cases h1' : trees ≤ 1
  · have : trees = 1 := by omega
    subst this
    rw [ite_eq_left (Nat.le_refl 1)] at h
    cases h
    refine ⟨fit_count (by decide), fun pos => ?_⟩
    unfold Brotli.readContextMap
    refine finds_map (finds_count (by decide) (by decide) pos) ?_
    rw [ite_eq_left rfl]
    have zeros : Array.replicate map.length 0 = map.toArray := by
      apply Array.ext
      · simp
      · intro i h1 h2
        have := hm map[i] (List.getElem_mem (by simpa using h2))
        simp; omega
    rw [zeros]
    exact finds_pure _ _
  · rw [ite_eq_right h1'] at h
    have h256 : trees ≤ 256 := Nat.le_of_not_lt fun h' => by rw [ite_eq_left h'] at h; cases h
    rw [ite_eq_right (by omega)] at h
    dsimp only at h
    have front : List.range trees <+: List.range 256 := by
      obtain ⟨n, hn⟩ : ∃ n, 256 = trees + n := ⟨256 - trees, by omega⟩
      rw [hn, List.range_add]; exact List.prefix_append _ _
    have inside : ∀ v ∈ map, v ∈ List.range trees := fun v hv => List.mem_range.2 (hm v hv)
    have back := inverse_moveToFront front inside
    have len := moveToFront_length map (List.range trees)
    have small := moveToFront_lt map (List.range trees) inside
    rw [List.length_range] at small
    generalize moveToFront (List.range trees) map = moved at h back len small
    have ⟨g1, g2⟩ := group_spec moved
    have runsSmall : ∀ r ∈ group moved, r.1 < trees := fun r hr => small _ (by have := (mem_spread g2 r hr).1; rwa [g1] at this)
    generalize hmost : min (Nat.log2 (((group moved).filter (·.1 = 0)).foldl (fun n r => max n r.2) 0)) 6 = most at h
    have most6 : most ≤ 6 := by omega
    have symbolsSmall := mapSymbols_small (most := most) h1 (group moved) runsSmall
    have valuesRead := fun codes code hs => mapSymbols_spec (codes := codes) (code := code) (most := most) (group moved) hs
    rw [g1] at valuesRead
    generalize mapSymbols most (group moved) = symbols at h symbolsSmall valuesRead
    obtain ⟨own, hown, rfl⟩ := Option.map_eq_some_iff.1 h
    have ⟨fit, f, read, sends⟩ := codingOf_spec (by omega) hown
    have sends : ∀ r ∈ symbols, Sends own.codes f r.1 := fun r hr =>
      sends r.1 (symbolsSmall r hr).1 (countsOf_ne_zero (symbolsSmall r hr).1 (List.mem_map_of_mem hr))
    have valuesRead := valuesRead own.codes f sends
    constructor
    · rw [fit_append, fit_append, fit_append, fit_append]
      refine ⟨⟨⟨⟨fit_count h256, ?_⟩, fit⟩, fit_flatMap fun r hr x hx => ?_⟩, ?_⟩
      · split
        · intro x hx; rw [List.mem_singleton] at hx; subst hx; decide
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · decide
          · show most - 1 < 16; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact (sends r hr).1
        · split at hx
          · next hc => rw [List.mem_singleton] at hx; subst hx; exact (symbolsSmall r hr).2 hc.1 hc.2
          · cases hx
      · intro x hx; rw [List.mem_singleton] at hx; subst hx; decide
    · intro pos
      rw [fieldsBits_append, fieldsBits_append, fieldsBits_append, fieldsBits_append, List.append_assoc, List.append_assoc, List.append_assoc, fieldsBits_flatMap]
      unfold Brotli.readContextMap
      refine finds_bind (finds_count h1 h256 pos) ?_
      rw [ite_eq_right (by omega)]
      refine finds_bind (a := most) ?_ ?_
      · unfold Brotli.readRuns
        by_cases h0 : most = 0
        · rw [ite_eq_left h0]
          refine finds_map (a := false) (finds_flag false _) ?_
          rw [h0]
          exact finds_pure _ _
        · rw [ite_eq_right h0, fieldsBits_cons, fieldsBits_cons, fieldsBits_nil, List.append_nil]
          refine finds_bind (a := true) (finds_flag true _) ?_
          refine finds_map (finds_number (n := Gen.Brotli.runBits) (value := most - 1) (by show _ < 16; omega) _) ?_
          rw [Nat.sub_add_cancel (by omega)]
          exact finds_pure _ _
      refine finds_bind (read _) ?_
      have values : ∀ pos, Finds (Brotli.readMapValues f most map.length 0 []) pos (symbols.flatMap (mapBits own.codes most)) moved := fun pos => by
        have := valuesRead pos 0 [] moved [] (by
          unfold Brotli.readMapValues
          rw [List.append_nil, List.reverse_reverse]
          exact finds_pure _ _)
        rwa [Nat.zero_add, len, List.append_nil] at this
      refine finds_bind (values _) ?_
      refine finds_bind (a := true) (bits' := []) (finds_flag true _) ?_
      dsimp only
      rw [show (moved.map Nat.toUInt8).toByteArray = bytesOf moved from rfl, bytesOf_size, len, back]
      have whole : (bytesOf map).data.map UInt8.toNat = map.toArray := by
        unfold bytesOf
        apply Array.ext
        · simp
        · intro i h1 h2
          have := hm map[i] (List.getElem_mem (by simpa using h2))
          simp only [List.data_toByteArray, Array.getElem_map, List.getElem_toArray, List.getElem_map]
          exact toUInt8_toNat (by omega)
      rw [ite_eq_left rfl, whole]
      have used : (List.range trees).all map.toArray.contains = true := List.all_eq_true.2 fun v hv => by
        rw [List.mem_range] at hv
        simpa using hall v hv
      rw [used]
      rw [ite_eq_right (by simp)]
      exact finds_pure _ _

end Compression.Encoders.Brotli
