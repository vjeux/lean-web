/-!
# How values stand in bytes

The formats of files say in tables what stands in a piece of a file: names, each with so many bytes. A `Layout` is such a table, both ways:
which value some bytes are, and which bytes a value has. What is generated from the tables of a text puts its layouts together from the few
kinds of fields that are here. A layout has its two laws with it, so whatever is put together keeps them, and no table needs a proof of its
own:

* what is written is read again, and what is read is what was there (`Layout.of_iff`);
* what goes to the end of the bytes can only be the last field, by its type (`Extent`).

A layout is only about the form. What a text asks of the values besides, "Zero is an invalid value", is no part of it: a file that breaks such
a rule has a value all the same, for decoders take many of them.
-/

namespace Raster

/-- Lean's library shows no `ByteArray`. For who opens this namespace, it is a list of numbers. -/
scoped instance : Repr ByteArray where
  reprPrec b _ := repr b.toList

/-- How far a layout goes. -/
inductive Extent where
  /-- As far as it says itself, so that something can follow. -/
  | own
  /-- To the end of the bytes. -/
  | rest
deriving Repr, DecidableEq

/-- How the values of a type stand in bytes. -/
structure Layout (e : Extent) (α : Type) where
  /-- Whether a value has a form: a number that is not too large, a text that is not too long. -/
  fits : α → Bool
  /-- The form of a value. -/
  write : α → ByteArray
  /-- The value whose form begins at byte `i` and ends at `stop` at the latest, and where the form ends. -/
  read : (data : ByteArray) → (i stop : Nat) → Option (α × Nat)
  /-- What is written is read, wherever it stands. -/
  read_write {x : α} : fits x → ∀ (before after : ByteArray) (stop : Nat), before.size + (write x).size ≤ stop →
    stop ≤ (before ++ write x ++ after).size → (e = .rest → stop = before.size + (write x).size) →
    read (before ++ write x ++ after) before.size stop = some (x, before.size + (write x).size)
  /-- What is read is the form of the value, and nothing else is. -/
  write_read {data : ByteArray} {i stop : Nat} {x : α} {j : Nat} : stop ≤ data.size → read data i stop = some (x, j) →
    fits x ∧ i ≤ j ∧ j ≤ stop ∧ data.extract i j = write x ∧ (e = .rest → j = stop)

/-! ## The bytes of numbers -/

/-- The number in the `count` bytes from byte `i` on, the most significant one first. -/
def bigEndian (data : ByteArray) (i : Nat) : (count : Nat) → Nat
  | 0 => 0
  -- [ICC.1:2022: 3.1/10, 11; 4.10/1; 4.11/1; 4.12/1; 4.13/1; 7.1.2/5; ICC.1:2001-04: 4.3/1; 4.4/1; 5.3.6/1; 5.3.7/1; 5.3.8/1; 5.3.9/1; 6/14]
  | count + 1 => 256 * bigEndian data i count + data[i + count]!.toNat

/-- The `count` bytes of a number, the most significant one first. -/
def bigEndianBytes : (count value : Nat) → ByteArray
  | 0, _ => .empty
  | count + 1, value => (bigEndianBytes count (value / 256)).push value.toUInt8

/-- The number in the `count` bytes from byte `i` on, the least significant one first. -/
def littleEndian (data : ByteArray) (i : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => data[i]!.toNat + 256 * littleEndian data (i + 1) count

/-- The `count` bytes of a number behind some others, the least significant one first. -/
def littleEndianBytes (out : ByteArray) : (count value : Nat) → ByteArray
  | 0, _ => out
  | count + 1, value => littleEndianBytes (out.push value.toUInt8) count (value / 256)

theorem size_bigEndianBytes (count value : Nat) : (bigEndianBytes count value).size = count := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih => rw [bigEndianBytes, ByteArray.size_push, ih]

theorem littleEndianBytes_eq (out : ByteArray) (count value : Nat) :
    littleEndianBytes out count value = out ++ littleEndianBytes .empty count value := by
  induction count generalizing value out with
  | zero => rw [littleEndianBytes, littleEndianBytes, ByteArray.append_empty]
  | succ count ih =>
    rw [littleEndianBytes, littleEndianBytes, ih, ih (ByteArray.empty.push _), ← ByteArray.append_assoc,
      ← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton, ByteArray.empty_append]

theorem size_littleEndianBytes (out : ByteArray) (count value : Nat) :
    (littleEndianBytes out count value).size = out.size + count := by
  induction count generalizing value out with
  | zero => rfl
  | succ count ih => rw [littleEndianBytes, ih, ByteArray.size_push]; omega

private theorem push_append (a b : ByteArray) (x : UInt8) : a.push x ++ b = a ++ ([x].toByteArray ++ b) := by
  rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc]

private theorem getElem!_middle (before after : ByteArray) (x : UInt8) :
    (before ++ ([x].toByteArray ++ after))[before.size]! = x := by
  have h : before.size < (before ++ ([x].toByteArray ++ after)).size := by
    simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
  rw [getElem!_pos (before ++ ([x].toByteArray ++ after)) before.size h, ByteArray.getElem_append_right (Nat.le_refl _),
    ByteArray.getElem_append_left (by simp only [List.size_toByteArray, List.length_singleton]; omega)]
  simp only [Nat.sub_self]
  rfl

private theorem extract_middle (before b after : ByteArray) :
    (before ++ b ++ after).extract before.size (before.size + b.size) = b := by
  have := ByteArray.extract_append_size_add (a := before) (b := b ++ after) (i := 0) (j := b.size)
  rw [Nat.add_zero] at this
  rw [ByteArray.append_assoc, this, ByteArray.extract_append_size_left, ByteArray.extract_zero_size]

private theorem toNat_byte (value : Nat) : value.toUInt8.toNat = value % 256 := rfl

private theorem byte_toNat (high : Nat) (b : UInt8) : (256 * high + b.toNat).toUInt8 = b := by
  apply UInt8.toNat_inj.1
  have := b.toNat_lt
  rw [toNat_byte]
  omega

theorem bigEndian_append {count value : Nat} (h : value < 256 ^ count) (before after : ByteArray) :
    bigEndian (before ++ bigEndianBytes count value ++ after) before.size count = value := by
  induction count generalizing value after with
  | zero => rw [Nat.pow_zero] at h; show 0 = value; omega
  | succ count ih =>
    have hq : value / 256 < 256 ^ count := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at h; exact h
    show 256 * bigEndian _ _ count + _ = value
    rw [bigEndianBytes, ByteArray.append_assoc, push_append, ← ByteArray.append_assoc, ih hq]
    have hs : before.size + count = (before ++ bigEndianBytes count (value / 256)).size := by
      rw [ByteArray.size_append, size_bigEndianBytes]
    rw [hs, getElem!_middle, toNat_byte]
    omega

theorem bigEndian_lt (data : ByteArray) (i count : Nat) : bigEndian data i count < 256 ^ count := by
  induction count with
  | zero => exact Nat.one_pos
  | succ count ih =>
    have := data[i + count]!.toNat_lt
    rw [bigEndian, Nat.pow_succ]
    omega

theorem extract_bigEndian {data : ByteArray} {i count : Nat} (h : i + count ≤ data.size) :
    data.extract i (i + count) = bigEndianBytes count (bigEndian data i count) := by
  induction count with
  | zero => rw [Nat.add_zero, ByteArray.extract_same]; rfl
  | succ count ih =>
    have hb := data[i + count]!.toNat_lt
    have hv : (256 * bigEndian data i count + data[i + count]!.toNat) / 256 = bigEndian data i count := by omega
    rw [bigEndian, bigEndianBytes, hv, byte_toNat, ← ih (by omega), ← ByteArray.append_toByteArray_singleton,
      ByteArray.extract_eq_extract_append_extract (i + count) (by omega) (by omega)]
    congr 1
    rw [← Nat.add_assoc, ByteArray.extract_add_one (by omega), getElem!_pos data (i + count) (by omega)]

theorem littleEndian_append {count value : Nat} (h : value < 256 ^ count) (before after : ByteArray) :
    littleEndian (before ++ littleEndianBytes .empty count value ++ after) before.size count = value := by
  induction count generalizing value before with
  | zero => rw [Nat.pow_zero] at h; show 0 = value; omega
  | succ count ih =>
    have hq : value / 256 < 256 ^ count := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at h; exact h
    have shape : before ++ littleEndianBytes .empty (count + 1) value ++ after =
        before ++ ([value.toUInt8].toByteArray ++ (littleEndianBytes .empty count (value / 256) ++ after)) := by
      rw [littleEndianBytes, littleEndianBytes_eq, ← ByteArray.append_toByteArray_singleton, ByteArray.empty_append,
        ByteArray.append_assoc, ByteArray.append_assoc]
    have := ih hq (before.push value.toUInt8)
    rw [ByteArray.size_push, ByteArray.append_assoc, push_append] at this
    rw [littleEndian, shape, getElem!_middle, this, toNat_byte]
    omega

theorem littleEndian_lt (data : ByteArray) (i count : Nat) : littleEndian data i count < 256 ^ count := by
  induction count generalizing i with
  | zero => exact Nat.one_pos
  | succ count ih =>
    have := data[i]!.toNat_lt
    have := ih (i + 1)
    rw [littleEndian, Nat.pow_succ]
    omega

theorem extract_littleEndian {data : ByteArray} {i count : Nat} (h : i + count ≤ data.size) :
    data.extract i (i + count) = littleEndianBytes .empty count (littleEndian data i count) := by
  induction count generalizing i with
  | zero => rw [Nat.add_zero, ByteArray.extract_same]; rfl
  | succ count ih =>
    have hb := data[i]!.toNat_lt
    have hv : (data[i]!.toNat + 256 * littleEndian data (i + 1) count) / 256 = littleEndian data (i + 1) count := by omega
    rw [littleEndian, littleEndianBytes, hv, Nat.add_comm data[i]!.toNat, byte_toNat, littleEndianBytes_eq,
      ← ih (by omega), ← ByteArray.append_toByteArray_singleton, ByteArray.empty_append,
      ByteArray.extract_eq_extract_append_extract (i + 1) (by omega) (by omega), ByteArray.extract_add_one (by omega),
      getElem!_pos data i (by omega), show i + 1 + count = i + (count + 1) by omega]

/-! ## Fields inside of a number -/

/-- How the values of a type stand in the lowest `width` bits of a number. -/
structure Bits (width : Nat) (α : Type) where
  fits : α → Bool
  write : α → Nat
  read : Nat → Option α
  read_write {x : α} : fits x → write x < 2 ^ width ∧ read (write x) = some x
  write_read {n : Nat} {x : α} : n < 2 ^ width → read n = some x → fits x ∧ write x = n

namespace Bits

variable {α β : Type} {m n : Nat}

/-- An unsigned number. -/
def number (width : Nat) : Bits width Nat where
  fits x := x < 2 ^ width
  write x := x
  read x := some x
  read_write h := ⟨of_decide_eq_true h, rfl⟩
  write_read h hx := by cases hx; exact ⟨decide_eq_true h, rfl⟩

/-- A signed number in two's complement. -/
def signed (width : Nat) : Bits width Int where
  fits x := -(2 ^ width : Int) ≤ 2 * x && 2 * x < 2 ^ width
  write x := (x % 2 ^ width).toNat
  read v := some (if 2 * v < 2 ^ width then v else v - 2 ^ width)
  read_write {x} h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : ((2 ^ width : Nat) : Int) = 2 ^ width := by rw [Int.natCast_pow]; rfl
    have hp := Nat.two_pow_pos width
    rw [← hc] at h ⊢
    generalize 2 ^ width = p at h hp ⊢
    have h0 := Int.emod_nonneg x (b := (p : Int)) (by omega)
    have h1 := Int.emod_lt_of_pos x (b := (p : Int)) (by omega)
    refine ⟨by omega, congrArg some ?_⟩
    by_cases hx : x < 0
    · have : x % (p : Int) = x + p := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this, ite_eq_right (by omega)]; omega
    · have : x % (p : Int) = x := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this, ite_eq_left (by omega)]; omega
  write_read {v x} h hx := by
    cases hx
    have hc : ((2 ^ width : Nat) : Int) = 2 ^ width := by rw [Int.natCast_pow]; rfl
    rw [← hc]
    generalize 2 ^ width = p at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split
    · refine ⟨by omega, ?_⟩
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · refine ⟨by omega, ?_⟩
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- A bit that says whether something is so. -/
def flag : Bits 1 Bool where
  fits _ := true
  write x := x.toNat
  read v := some (v = 1)
  read_write {x} _ := by cases x <;> exact ⟨by decide, rfl⟩
  write_read {v x} h hx := by
    cases hx
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- A field, and in the lower bits what follows it, whose form can depend on it. -/
def andThen (a : Bits m α) (b : α → Bits n β) : Bits (m + n) (α × β) where
  fits x := a.fits x.1 && (b x.1).fits x.2
  write x := a.write x.1 * 2 ^ n + (b x.1).write x.2
  read v := match a.read (v / 2 ^ n) with
    | none => none
    | some x => match (b x).read (v % 2 ^ n) with
      | none => none
      | some y => some (x, y)
  read_write {x} h := by
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := a.read_write hx
    obtain ⟨h3, h4⟩ := (b x.1).read_write hy
    have hd : (a.write x.1 * 2 ^ n + (b x.1).write x.2) / 2 ^ n = a.write x.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt h3, Nat.add_zero]
    have hm : (a.write x.1 * 2 ^ n + (b x.1).write x.2) % 2 ^ n = (b x.1).write x.2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
    refine ⟨?_, by simp only [hd, hm, h2, h4]⟩
    calc _ < a.write x.1 * 2 ^ n + 2 ^ n := by omega
      _ = (a.write x.1 + 1) * 2 ^ n := by rw [Nat.succ_mul]
      _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (m + n) := (Nat.pow_add ..).symm
  write_read {v x} h hx := by
    split at hx
    · cases hx
    · next x hx' =>
      split at hx <;> cases hx
      next y hy =>
      have h1 : v / 2 ^ n < 2 ^ m := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add]; exact h
      obtain ⟨h2, h3⟩ := a.write_read h1 hx'
      obtain ⟨h4, h5⟩ := (b x).write_read (Nat.mod_lt _ (Nat.two_pow_pos n)) hy
      refine ⟨Bool.and_eq_true_iff.2 ⟨h2, h4⟩, ?_⟩
      simp only [h3, h5]
      rw [Nat.mul_comm, Nat.div_add_mod]

/-- Two fields, the first one in the higher bits. -/
def pair (a : Bits m α) (b : Bits n β) : Bits (m + n) (α × β) := a.andThen fun _ => b

/-- The same bits for values of another type, with one for each. -/
def map (l : Bits n α) (to : α → β) (back : β → α) (back_to : ∀ a, l.fits a → back (to a) = a := by intros; rfl)
    (to_back : ∀ b, l.fits (back b) → to (back b) = b := by intros; rfl) : Bits n β where
  fits b := l.fits (back b)
  write b := l.write (back b)
  read v := (l.read v).map to
  read_write {b} h := by
    obtain ⟨h1, h2⟩ := l.read_write h
    exact ⟨h1, by rw [h2, Option.map_some, to_back b h]⟩
  write_read {v b} h hb := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨h1, h2⟩ := l.write_read h ha
    rw [back_to a h1]
    exact ⟨h1, h2⟩

end Bits

namespace Layout

variable {e : Extent} {α β : Type}

/-! ## Numbers -/

/-- A number of so many bytes, the most significant one first. -/
def number (count : Nat) : Layout .own Nat where
  fits x := x < 256 ^ count
  write := bigEndianBytes count
  read data i stop := if i + count ≤ stop then some (bigEndian data i count, i + count) else none
  read_write {x} h before after stop hs _ _ := by
    rw [size_bigEndianBytes] at hs ⊢
    rw [ite_eq_left hs, bigEndian_append (of_decide_eq_true h)]
  write_read {data i stop x j} hs h := by
    split at h <;> cases h
    exact ⟨decide_eq_true (bigEndian_lt ..), Nat.le_add_right .., ‹_›, extract_bigEndian (by omega), nofun⟩

/-- A number of so many bytes, the least significant one first. -/
def little (count : Nat) : Layout .own Nat where
  fits x := x < 256 ^ count
  write := littleEndianBytes .empty count
  read data i stop := if i + count ≤ stop then some (littleEndian data i count, i + count) else none
  read_write {x} h before after stop hs _ _ := by
    rw [size_littleEndianBytes, ByteArray.size_empty, Nat.zero_add] at hs ⊢
    rw [ite_eq_left hs, littleEndian_append (of_decide_eq_true h)]
  write_read {data i stop x j} hs h := by
    split at h <;> cases h
    exact ⟨decide_eq_true (littleEndian_lt ..), Nat.le_add_right .., ‹_›, extract_littleEndian (by omega), nofun⟩

/-- The fields inside of a number of bytes. -/
def bits (l : Layout .own Nat) {width : Nat} (b : Bits width α) (h : ∀ v, l.fits v ↔ v < 2 ^ width) : Layout .own α where
  fits x := b.fits x
  write x := l.write (b.write x)
  read data i stop := match l.read data i stop with
    | none => none
    | some (v, j) => match b.read v with
      | none => none
      | some x => some (x, j)
  read_write {x} hx before after stop h1 h2 h3 := by
    obtain ⟨h4, h5⟩ := b.read_write hx
    simp only [l.read_write ((h _).2 h4) before after stop h1 h2 h3, h5]
  write_read {data i stop x j} hs hx := by
    split at hx
    · cases hx
    · next v j hv =>
      split at hx <;> cases hx
      next hr =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := l.write_read hs hv
      obtain ⟨h6, h7⟩ := b.write_read ((h v).1 h1) hr
      exact ⟨h6, h2, h3, by rw [h7, h4], h5⟩

private theorem whole_bytes {width : Nat} (h : width % 8 = 0) (v : Nat) : decide (v < 256 ^ (width / 8)) = true ↔ v < 2 ^ width := by
  have : 2 ^ width = 256 ^ (width / 8) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
  rw [decide_eq_true_eq, this]

/-- Fields inside of some bytes, which they have whole, the first ones in the first byte. -/
def bigBits {width : Nat} (b : Bits width α) (h : width % 8 = 0 := by decide) : Layout .own α :=
  (number (width / 8)).bits b (whole_bytes h)

/-- Fields inside of some bytes, which they have whole, the first ones in the last byte. -/
def littleBits {width : Nat} (b : Bits width α) (h : width % 8 = 0 := by decide) : Layout .own α :=
  (little (width / 8)).bits b (whole_bytes h)

/-! ## Bytes and texts -/

/-- So many bytes, whatever they are. -/
def bytes (count : Nat) : Layout .own ByteArray where
  fits b := b.size = count
  write b := b
  read data i stop := if i + count ≤ stop then some (data.extract i (i + count), i + count) else none
  read_write {b} h before after stop hs _ _ := by
    replace h : b.size = count := of_decide_eq_true h
    subst h
    rw [ite_eq_left hs, extract_middle]
  write_read {data i stop b j} hs h := by
    split at h <;> cases h
    refine ⟨decide_eq_true ?_, Nat.le_add_right .., ‹_›, rfl, nofun⟩
    rw [ByteArray.size_extract]; omega

/-- All the bytes that are left. -/
def rest : Layout .rest ByteArray where
  fits _ := true
  write b := b
  read data i stop := if i ≤ stop then some (data.extract i stop, stop) else none
  read_write {b} _ before after stop _ _ h := by
    rw [h rfl, ite_eq_left (Nat.le_add_right ..), extract_middle]
  write_read {data i stop b j} hs h := by
    split at h <;> cases h
    exact ⟨rfl, ‹_›, Nat.le_refl _, rfl, fun _ => rfl⟩

/-- Where the first zero byte is among the next `left` bytes from `i` on. -/
def zeroFrom (data : ByteArray) : (left i : Nat) → Option Nat
  | 0, _ => none
  | left + 1, i => if data[i]! = 0 then some i else zeroFrom data left (i + 1)

/-- The first place from `i` on where two bytes are zero that belong to one number of 16 bits, when these begin at `i`; `left` is how many such numbers there can be. -/
def zerosFrom (data : ByteArray) : (left i : Nat) → Option Nat
  | 0, _ => none
  | left + 1, i => if data[i]! = 0 && data[i + 1]! = 0 then some i else zerosFrom data left (i + 2)

/-- It is a zero byte with none before it. -/
theorem zeroFrom_some {data : ByteArray} {left i j : Nat} (h : zeroFrom data left i = some j) :
    i ≤ j ∧ j < i + left ∧ data[j]! = 0 ∧ ∀ k, i ≤ k → k < j → data[k]! ≠ 0 := by
  induction left generalizing i with
  | zero => cases h
  | succ left ih =>
    rw [zeroFrom] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, by omega, ‹_›, fun k h1 h2 => absurd h1 (by omega)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨by omega, by omega, h3, fun k hk hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · assumption
      · exact h4 k hk hj

theorem zeroFrom_eq {data : ByteArray} {left i j : Nat} (hi : i ≤ j) (hj : j < i + left) (h0 : data[j]! = 0)
    (h : ∀ k, i ≤ k → k < j → data[k]! ≠ 0) : zeroFrom data left i = some j := by
  induction left generalizing i with
  | zero => omega
  | succ left ih =>
    rw [zeroFrom]
    split
    · refine congrArg some ?_
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rfl
      · exact absurd ‹data[i]! = 0› (h i (Nat.le_refl _) hi)
    · rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact absurd h0 ‹_›
      · exact ih hi (by omega) (fun k hk => h k (by omega))

/-- Whether bytes are a text of a length that is allowed, without a zero byte. -/
def isText (least : Nat) (most : Option Nat) (b : ByteArray) : Bool :=
  least ≤ b.size && most.all (b.size ≤ ·) && b.data.all (· != 0)

/-- A text and the zero byte behind it, which is no part of it. -/
def text (least : Nat) (most : Option Nat) : Layout .own ByteArray where
  fits := isText least most
  write b := b.push 0
  read data i stop := match zeroFrom data (stop - i) i with
    | none => none
    | some j => if isText least most (data.extract i j) then some (data.extract i j, j + 1) else none
  read_write {b} h before after stop hs _ _ := by
    rw [ByteArray.size_push] at hs
    have shape : before ++ b.push 0 ++ after = before ++ b ++ ([(0 : UInt8)].toByteArray ++ after) := by
      rw [ByteArray.append_assoc, push_append, ← ByteArray.append_assoc]
    have size : (before ++ b.push 0 ++ after).size = before.size + b.size + 1 + after.size := by
      simp only [ByteArray.size_append, ByteArray.size_push]; omega
    have hz : zeroFrom (before ++ b.push 0 ++ after) (stop - before.size) before.size = some (before.size + b.size) := by
      refine zeroFrom_eq (Nat.le_add_right ..) (by omega) ?_ fun k h1 h2 => ?_
      · rw [shape, ← ByteArray.size_append, getElem!_middle]
      · rw [getElem!_pos _ _ (by omega)]
        simp only [shape]
        rw [ByteArray.getElem_append_left (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_right h1]
        unfold isText at h
        simp only [Bool.and_eq_true] at h
        have := Array.all_eq_true.1 h.2 (k - before.size) (by show _ < b.size; omega)
        exact bne_iff_ne.1 this
    have hx : (before ++ b.push 0 ++ after).extract before.size (before.size + b.size) = b := by
      rw [shape, extract_middle]
    simp only [hz, hx, ite_eq_left h, ByteArray.size_push, Nat.add_assoc]
  write_read {data i stop b j} hs h := by
    split at h
    · cases h
    · next j hj =>
      split at h <;> cases h
      obtain ⟨h1, h2, h3, -⟩ := zeroFrom_some hj
      refine ⟨‹_›, by omega, by omega, ?_, nofun⟩
      rw [ByteArray.extract_eq_extract_append_extract j (by omega) (by omega), ByteArray.extract_add_one (by omega),
        ← ByteArray.append_toByteArray_singleton, ← getElem!_pos data j (by omega), h3]

/-! ## Several fields -/

/-- Nothing, in no bytes. -/
def nothing : Layout .own Unit where
  fits _ := true
  write _ := .empty
  read _ i stop := if i ≤ stop then some ((), i) else none
  read_write _ before after stop hs _ _ := by rw [ite_eq_left (by omega)]; rfl
  write_read hs h := by
    split at h <;> cases h
    exact ⟨rfl, Nat.le_refl _, ‹_›, ByteArray.extract_same, nofun⟩

/-- These bytes and no others, such as those by which a format is known. -/
def exactly (b : ByteArray) : Layout .own Unit where
  fits _ := true
  write _ := b
  read data i stop := if i + b.size ≤ stop ∧ data.extract i (i + b.size) = b then some ((), i + b.size) else none
  read_write _ before after stop hs _ _ := by rw [extract_middle, ite_eq_left ⟨hs, rfl⟩]
  write_read hs h := by
    split at h <;> cases h
    next hb => exact ⟨rfl, Nat.le_add_right .., hb.1, hb.2, nofun⟩

/-- No bytes have this form: what an earlier field says is not known. -/
def never : Layout e α where
  fits _ := false
  write _ := .empty
  read _ _ _ := none
  read_write h := nomatch h
  write_read _ h := nomatch h

/-- A field and what follows it, whose form can depend on it. -/
def andThen (a : Layout .own α) (b : α → Layout e β) : Layout e (α × β) where
  fits x := a.fits x.1 && (b x.1).fits x.2
  write x := a.write x.1 ++ (b x.1).write x.2
  read data i stop := match a.read data i stop with
    | none => none
    | some (x, j) => match (b x).read data j stop with
      | none => none
      | some (y, k) => some ((x, y), k)
  read_write {x} h before after stop h1 h2 h3 := by
    obtain ⟨x, y⟩ := x
    obtain ⟨hx, hy⟩ : a.fits x ∧ (b x).fits y := Bool.and_eq_true_iff.1 h
    dsimp only at h1 h2 h3
    simp only [ByteArray.size_append] at h1 h2 h3
    have ha := a.read_write hx before ((b x).write y ++ after) stop (by omega)
      (by simp only [ByteArray.size_append]; omega) nofun
    have hb := (b x).read_write hy (before ++ a.write x) after stop (by simp only [ByteArray.size_append]; omega)
      (by simp only [ByteArray.size_append]; omega) (fun he => by have := h3 he; simp only [ByteArray.size_append]; omega)
    simp only [← ByteArray.append_assoc] at ha hb ⊢
    rw [ByteArray.size_append] at hb
    simp only [ha, hb, ByteArray.size_append, Nat.add_assoc]
  write_read {data i stop x k} hs h := by
    split at h
    · cases h
    · next x j hx =>
      split at h
      · cases h
      · next y k hy =>
        cases h
        obtain ⟨h1, h2, h3, h4, -⟩ := a.write_read hs hx
        obtain ⟨h5, h6, h7, h8, h9⟩ := (b x).write_read hs hy
        refine ⟨Bool.and_eq_true_iff.2 ⟨h1, h5⟩, Nat.le_trans h2 h6, h7, ?_, h9⟩
        rw [ByteArray.extract_eq_extract_append_extract j h2 h6, h4, h8]

/-- Two fields, one after the other. -/
def pair (a : Layout .own α) (b : Layout e β) : Layout e (α × β) := a.andThen fun _ => b

/-- What says how something behind it stands, and that: how many there are, or that and the size of each. No value has it, for it can be told
from the value itself. -/
def counted {γ : Type} (count : Layout .own γ) (l : γ → Layout e α) (length : α → γ) (h : ∀ n x, (l n).fits x → length x = n) :
    Layout e α where
  fits x := count.fits (length x) && (l (length x)).fits x
  write x := count.write (length x) ++ (l (length x)).write x
  read data i stop := match (count.andThen l).read data i stop with
    | none => none
    | some ((_, x), j) => some (x, j)
  read_write {x} hx before after stop h1 h2 h3 := by
    have := (count.andThen l).read_write (x := (length x, x)) hx before after stop h1 h2 h3
    show (match (count.andThen l).read (before ++ (count.andThen l).write (length x, x) ++ after) before.size stop with
      | none => none
      | some ((_, x), j) => some (x, j)) = _
    rw [this]
    rfl
  write_read {data i stop x j} hs hx := by
    split at hx
    · cases hx
    · next n x j hn =>
      cases hx
      have hw := (count.andThen l).write_read hs hn
      obtain rfl := h n x (Bool.and_eq_true_iff.1 hw.1).2
      exact hw

/-- What goes to the end of the bytes whole, with nothing behind it. -/
def toEnd (l : Layout e α) : Layout .rest α where
  fits := l.fits
  write := l.write
  read data i stop := match l.read data i stop with
    | none => none
    | some (x, j) => if j = stop then some (x, j) else none
  read_write {x} h before after stop h1 h2 h3 := by
    rw [l.read_write h before after stop h1 h2 fun _ => h3 rfl]
    exact ite_eq_left (h3 rfl).symm
  write_read {data i stop x j} hs h := by
    split at h
    · cases h
    · next x j hx =>
      split at h <;> cases h
      obtain ⟨h1, h2, h3, h4, -⟩ := l.write_read hs hx
      exact ⟨h1, h2, h3, h4, fun _ => ‹_›⟩

/-- A part of so many bytes, and inside of it what goes to its end. -/
def sized (count : Nat) (l : Layout e α) : Layout .own α where
  fits x := l.fits x && (l.write x).size = count
  write := l.write
  read data i stop := if i + count ≤ stop then
      match l.read data i (i + count) with
      | none => none
      | some (x, j) => if j = i + count then some (x, j) else none
    else none
  read_write {x} h before after stop h1 h2 _ := by
    obtain ⟨hx, hc⟩ := Bool.and_eq_true_iff.1 h
    replace hc := of_decide_eq_true hc
    subst hc
    rw [ite_eq_left h1, l.read_write hx before after _ (Nat.le_refl _) (by omega) fun _ => rfl]
    exact ite_eq_left rfl
  write_read {data i stop x j} hs h := by
    split at h
    · split at h
      · cases h
      · next x j hx =>
        split at h <;> cases h
        obtain ⟨h1, h2, h3, h4, -⟩ := l.write_read (by omega) hx
        refine ⟨Bool.and_eq_true_iff.2 ⟨h1, decide_eq_true ?_⟩, h2, by omega, h4, nofun⟩
        rw [← h4, ByteArray.size_extract]; omega
    · cases h

/-! ## The same again and again -/

/-- The forms of some values, one after the other. -/
def writeAll (l : Layout .own α) : List α → ByteArray
  | [] => .empty
  | x :: xs => l.write x ++ writeAll l xs

/-- The same for an array. -/
def writeArray (l : Layout .own α) (xs : Array α) : ByteArray := xs.foldl (fun out x => out ++ l.write x) .empty

theorem writeArray_eq (l : Layout .own α) (xs : Array α) : writeArray l xs = writeAll l xs.toList := by
  have h (xs : List α) (out : ByteArray) : xs.foldl (fun out x => out ++ l.write x) out = out ++ writeAll l xs := by
    induction xs generalizing out with
    | nil => exact ByteArray.append_empty.symm
    | cons x xs ih => rw [List.foldl_cons, ih, writeAll, ByteArray.append_assoc]
  rw [writeArray, ← Array.foldl_toList, h, ByteArray.empty_append]

private theorem push_toArray (out : Array α) (x : α) (xs : List α) : out.push x ++ xs.toArray = out ++ (x :: xs).toArray := by
  apply Array.toList_inj.1
  simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]

/-- So many values from byte `i` on, behind those that were read before. -/
def readArray (l : Layout .own α) (data : ByteArray) (stop : Nat) : (count i : Nat) → Array α → Option (Array α × Nat)
  | 0, i, out => some (out, i)
  | count + 1, i, out => match l.read data i stop with
    | none => none
    | some (x, j) => readArray l data stop count j (out.push x)

theorem readArray_write (l : Layout .own α) {xs : List α} (h : ∀ x ∈ xs, l.fits x) (before after : ByteArray) {stop : Nat}
    (h1 : before.size + (writeAll l xs).size ≤ stop) (h2 : stop ≤ (before ++ writeAll l xs ++ after).size) (out : Array α) :
    readArray l (before ++ writeAll l xs ++ after) stop xs.length before.size out =
      some (out ++ xs.toArray, before.size + (writeAll l xs).size) := by
  induction xs generalizing before out with
  | nil => simp only [List.length_nil, readArray, writeAll, ByteArray.size_empty, Nat.add_zero, Array.append_empty]
  | cons x xs ih =>
    simp only [writeAll, ByteArray.size_append] at h1 h2
    have hr := l.read_write (h x (List.mem_cons_self ..)) before (writeAll l xs ++ after) stop (by omega)
      (by simp only [ByteArray.size_append]; omega) nofun
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (before ++ l.write x)
      (by simp only [ByteArray.size_append]; omega) (by simp only [ByteArray.size_append]; omega) (out.push x)
    simp only [← ByteArray.append_assoc] at hr hs
    rw [ByteArray.size_append] at hs
    simp only [List.length_cons, readArray, writeAll, ← ByteArray.append_assoc, hr, hs, ByteArray.size_append, Nat.add_assoc,
      push_toArray]

theorem write_readArray (l : Layout .own α) {data : ByteArray} {stop count i j : Nat} {out all : Array α}
    (hs : stop ≤ data.size) (hi : i ≤ stop) (h : readArray l data stop count i out = some (all, j)) :
    ∃ xs : List α, all = out ++ xs.toArray ∧ xs.length = count ∧ (∀ x ∈ xs, l.fits x) ∧ i ≤ j ∧ j ≤ stop ∧
      data.extract i j = writeAll l xs := by
  induction count generalizing i out with
  | zero =>
    cases h
    exact ⟨[], by simp only [Array.append_empty], rfl, nofun, Nat.le_refl _, hi, ByteArray.extract_same⟩
  | succ count ih =>
    rw [readArray] at h
    split at h
    · cases h
    · next x k hx =>
      obtain ⟨h1, h2, h3, h4, -⟩ := l.write_read hs hx
      obtain ⟨xs, rfl, rfl, h5, h6, h7, h8⟩ := ih h3 h
      refine ⟨x :: xs, push_toArray .., rfl, fun y hy => ?_, Nat.le_trans h2 h6, h7, ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact h1
        · exact h5 y hy
      · rw [ByteArray.extract_eq_extract_append_extract k h2 h6, h4, h8, writeAll]

/-- So many values, one after the other. -/
def array (count : Nat) (l : Layout .own α) : Layout .own (Array α) where
  fits xs := xs.size = count && xs.all l.fits
  write := writeArray l
  read data i stop := if i ≤ stop then readArray l data stop count i #[] else none
  read_write {xs} h before after stop h1 h2 _ := by
    rw [writeArray_eq] at h1 h2 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
    obtain ⟨rfl, h⟩ := h
    rw [ite_eq_left (by omega)]
    have := readArray_write l (xs := xs.toList) (fun x hx => h x (Array.mem_toList_iff.1 hx)) before after h1 h2 #[]
    rw [Array.empty_append, Array.toArray_toList] at this
    exact this
  write_read {data i stop xs j} hs h := by
    split at h
    · obtain ⟨xs, rfl, h1, h2, h3, h4, h5⟩ := write_readArray l hs ‹_› h
      rw [writeArray_eq, Array.empty_append]
      refine ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true h1, ?_⟩, h3, h4, h5, nofun⟩
      exact Array.all_eq_true_iff_forall_mem.2 fun x hx => h2 x (List.mem_toArray.1 hx)
    · cases h

/-- The values from byte `i` to `stop`, at most `fuel` of them, behind those that were read before. -/
def readMany (l : Layout .own α) (data : ByteArray) (stop : Nat) : (fuel i : Nat) → Array α → Option (Array α)
  | 0, i, out => if i = stop then some out else none
  | fuel + 1, i, out => if i = stop then some out else match l.read data i stop with
    | none => none
    | some (x, j) => if i < j then readMany l data stop fuel j (out.push x) else none

theorem readMany_write (l : Layout .own α) {xs : List α} (h : ∀ x ∈ xs, l.fits x ∧ 0 < (l.write x).size)
    (before after : ByteArray) {fuel : Nat} (hf : (writeAll l xs).size ≤ fuel) (out : Array α) :
    readMany l (before ++ writeAll l xs ++ after) (before.size + (writeAll l xs).size) fuel before.size out =
      some (out ++ xs.toArray) := by
  induction xs generalizing before fuel out with
  | nil => cases fuel <;> simp only [readMany, writeAll, ByteArray.size_empty, Nat.add_zero, ite_true, Array.append_empty]
  | cons x xs ih =>
    obtain ⟨hx, h0⟩ := h x (List.mem_cons_self ..)
    rw [writeAll, ByteArray.size_append] at hf
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have hr := l.read_write hx before (writeAll l xs ++ after) (before.size + (l.write x).size + (writeAll l xs).size)
      (by omega) (by simp only [ByteArray.size_append]; omega) nofun
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (before ++ l.write x) (fuel := fuel) (by omega) (out.push x)
    simp only [← ByteArray.append_assoc] at hr hs
    rw [ByteArray.size_append] at hs
    simp only [readMany, writeAll, ← ByteArray.append_assoc, ByteArray.size_append, ← Nat.add_assoc, hr, hs, push_toArray,
      ite_eq_right (show ¬before.size = before.size + (l.write x).size + (writeAll l xs).size by omega),
      ite_eq_left (show before.size < before.size + (l.write x).size by omega)]

theorem write_readMany (l : Layout .own α) {data : ByteArray} {stop fuel i : Nat} {out all : Array α} (hs : stop ≤ data.size)
    (h : readMany l data stop fuel i out = some all) :
    ∃ xs : List α, all = out ++ xs.toArray ∧ (∀ x ∈ xs, l.fits x ∧ 0 < (l.write x).size) ∧ i ≤ stop ∧
      data.extract i stop = writeAll l xs := by
  induction fuel generalizing i out with
  | zero =>
    rw [readMany] at h
    split at h <;> cases h
    subst i
    exact ⟨[], by simp only [Array.append_empty], nofun, Nat.le_refl _, ByteArray.extract_same⟩
  | succ fuel ih =>
    rw [readMany] at h
    split at h
    · cases h
      subst i
      exact ⟨[], by simp only [Array.append_empty], nofun, Nat.le_refl _, ByteArray.extract_same⟩
    · split at h
      · cases h
      · next x j hx =>
        split at h
        · obtain ⟨h1, h2, h3, h4, -⟩ := l.write_read hs hx
          obtain ⟨xs, rfl, h5, h6, h7⟩ := ih h
          refine ⟨x :: xs, push_toArray .., fun y hy => ?_, by omega, ?_⟩
          · rcases List.mem_cons.1 hy with rfl | hy
            · refine ⟨h1, ?_⟩
              rw [← h4, ByteArray.size_extract]; omega
            · exact h5 y hy
          · rw [ByteArray.extract_eq_extract_append_extract j h2 h6, h4, h7, writeAll]
        · cases h

/-- Values one after the other, up to the end of the bytes. Each has a byte at least. -/
def many (l : Layout .own α) : Layout .rest (Array α) where
  fits xs := xs.all fun x => l.fits x && 0 < (l.write x).size
  write := writeArray l
  read data i stop := match readMany l data stop (stop - i) i #[] with
    | none => none
    | some xs => some (xs, stop)
  read_write {xs} h before after stop _ _ h3 := by
    replace h3 := h3 rfl
    rw [writeArray_eq] at h3 ⊢
    simp only [Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, decide_eq_true_eq] at h
    have := readMany_write l (xs := xs.toList) (fun x hx => h x (Array.mem_toList_iff.1 hx)) before after
      (fuel := stop - before.size) (by omega) #[]
    rw [Array.empty_append, Array.toArray_toList, ← h3] at this
    rw [this, ← h3]
  write_read {data i stop xs j} hs h := by
    split at h
    · cases h
    · cases h
      obtain ⟨xs, rfl, h1, h2, h3⟩ := write_readMany l hs ‹_›
      rw [writeArray_eq, Array.empty_append]
      refine ⟨Array.all_eq_true_iff_forall_mem.2 fun x hx => ?_, h2, Nat.le_refl _, h3, fun _ => rfl⟩
      obtain ⟨h4, h5⟩ := h1 x (List.mem_toArray.1 hx)
      exact Bool.and_eq_true_iff.2 ⟨h4, decide_eq_true h5⟩

/-! ## Up to a mark -/

/-- Values from byte `i` on, behind those that were read before, up to a byte that no value begins with: the mark of their end. There are at most `fuel` steps. It answers where what
follows the mark begins. -/
def readUpTo (mark : UInt8) (l : Layout .own α) (data : ByteArray) (stop : Nat) : (fuel i : Nat) → Array α → Option (Array α × Nat)
  | 0, _, _ => none
  | fuel + 1, i, out =>
    if i < stop then
      if data[i]! = mark then some (out, i + 1)
      else match l.read data i stop with
        | none => none
        | some (x, j) => if i < j then readUpTo mark l data stop fuel j (out.push x) else none
    else none

/-- Whether a value can stand in front of the mark: it has a byte, and does not begin with the mark. -/
private def Begins (mark : UInt8) (l : Layout .own α) (x : α) : Prop := l.fits x ∧ 0 < (l.write x).size ∧ (l.write x)[0]! ≠ mark

private theorem getElem!_begin (before b after : ByteArray) (h : 0 < b.size) : (before ++ b ++ after)[before.size]! = b[0]! := by
  rw [getElem!_pos (before ++ b ++ after) before.size (by simp only [ByteArray.size_append]; omega), getElem!_pos b 0 h,
    ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega), ByteArray.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self]

theorem readUpTo_write (mark : UInt8) (l : Layout .own α) {xs : List α} (h : ∀ x ∈ xs, Begins mark l x) (before after : ByteArray) {stop fuel : Nat}
    (hf : (writeAll l xs).size < fuel) (h1 : before.size + (writeAll l xs).size < stop)
    (h2 : stop ≤ (before ++ (writeAll l xs ++ [mark].toByteArray) ++ after).size) (out : Array α) :
    readUpTo mark l (before ++ (writeAll l xs ++ [mark].toByteArray) ++ after) stop fuel before.size out =
      some (out ++ xs.toArray, before.size + (writeAll l xs).size + 1) := by
  induction xs generalizing before fuel out with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    simp only [writeAll, ByteArray.empty_append, ByteArray.size_empty, Nat.add_zero, Array.append_empty] at h1 ⊢
    rw [readUpTo, ite_eq_left h1, ByteArray.append_assoc, getElem!_middle, ite_eq_left rfl]
  | cons x xs ih =>
    obtain ⟨hx, h0, hm⟩ := h x (List.mem_cons_self ..)
    simp only [writeAll, ByteArray.size_append] at hf h1 h2
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have hb := getElem!_begin before (l.write x) (writeAll l xs ++ [mark].toByteArray ++ after) h0
    have hr := l.read_write hx before (writeAll l xs ++ [mark].toByteArray ++ after) stop (by omega) (by simp only [ByteArray.size_append]; omega) nofun
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (before ++ l.write x) (fuel := fuel) (by omega) (by simp only [ByteArray.size_append]; omega)
      (by simp only [ByteArray.size_append]; omega) (out.push x)
    simp only [← ByteArray.append_assoc] at hb hr hs
    rw [ByteArray.size_append] at hs
    simp only [readUpTo, writeAll, ← ByteArray.append_assoc, ByteArray.size_append, ← Nat.add_assoc, hb, hr, hs, push_toArray, ite_eq_right hm,
      ite_eq_left (show before.size < stop by omega), ite_eq_left (show before.size < before.size + (l.write x).size by omega)]

theorem write_readUpTo (mark : UInt8) (l : Layout .own α) {data : ByteArray} {stop fuel i j : Nat} {out all : Array α} (hs : stop ≤ data.size)
    (h : readUpTo mark l data stop fuel i out = some (all, j)) :
    ∃ xs : List α, all = out ++ xs.toArray ∧ (∀ x ∈ xs, Begins mark l x) ∧ i ≤ j ∧ j ≤ stop ∧ data.extract i j = writeAll l xs ++ [mark].toByteArray := by
  induction fuel generalizing i out with
  | zero => cases h
  | succ fuel ih =>
    rw [readUpTo] at h
    split at h
    · next hi =>
      split at h
      · next hm =>
        cases h
        refine ⟨[], by simp only [Array.append_empty], nofun, by omega, by omega, ?_⟩
        rw [writeAll, ByteArray.empty_append, ByteArray.extract_add_one (by omega), ← getElem!_pos data i (by omega), hm]
      · next hm =>
        split at h
        · cases h
        · next x k hx =>
          split at h
          · next hk =>
            obtain ⟨h1, h2, h3, h4, -⟩ := l.write_read hs hx
            obtain ⟨xs, rfl, h5, h6, h7, h8⟩ := ih h
            have size : (l.write x).size = k - i := by rw [← h4, ByteArray.size_extract]; omega
            refine ⟨x :: xs, push_toArray .., fun y hy => ?_, by omega, h7, ?_⟩
            · rcases List.mem_cons.1 hy with rfl | hy
              · refine ⟨h1, by omega, ?_⟩
                have : (l.write y)[0]! = data[i]! := by
                  rw [getElem!_pos (l.write y) 0 (by omega), getElem!_pos data i (by omega)]
                  simp only [← h4, ByteArray.getElem_extract, Nat.add_zero]
                rw [this]; exact hm
              · exact h5 y hy
            · rw [ByteArray.extract_eq_extract_append_extract k h2 h6, h4, h8, writeAll, ByteArray.append_assoc]
          · cases h
    · cases h

/-- Values one after the other, and behind the last one the mark of their end. Each has a byte at least, and does not begin with the mark. -/
def upTo (mark : UInt8) (l : Layout .own α) : Layout .own (Array α) where
  fits xs := xs.all fun x => l.fits x && 0 < (l.write x).size && (l.write x)[0]! != mark
  write xs := writeArray l xs ++ [mark].toByteArray
  read data i stop := readUpTo mark l data stop (stop - i) i #[]
  read_write {xs} h before after stop h1 h2 _ := by
    rw [writeArray_eq, ByteArray.size_append, List.size_toByteArray, List.length_singleton] at h1
    rw [writeArray_eq] at h2 ⊢
    simp only [Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] at h
    have := readUpTo_write mark l (xs := xs.toList) (fun x hx => h x (Array.mem_toList_iff.1 hx)) before after (stop := stop) (fuel := stop - before.size)
      (by omega) (by omega) h2 #[]
    rw [Array.empty_append, Array.toArray_toList] at this
    rw [this, ByteArray.size_append, List.size_toByteArray, List.length_singleton, Nat.add_assoc]
  write_read {data i stop xs j} hs h := by
    obtain ⟨xs, rfl, h1, h2, h3, h4⟩ := write_readUpTo mark l hs h
    rw [writeArray_eq, Array.empty_append]
    refine ⟨Array.all_eq_true_iff_forall_mem.2 fun x hx => ?_, h2, h3, h4, nofun⟩
    obtain ⟨h5, h6, h7⟩ := h1 x (List.mem_toArray.1 hx)
    simp only [h5, h6, h7, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, and_self]

/-! ## Names for fields -/

/-- The same bytes for values of another type, with one for each. -/
def map (l : Layout e α) (to : α → β) (back : β → α) (back_to : ∀ a, l.fits a → back (to a) = a := by intros; rfl)
    (to_back : ∀ b, l.fits (back b) → to (back b) = b := by intros; rfl) : Layout e β where
  fits b := l.fits (back b)
  write b := l.write (back b)
  read data i stop := match l.read data i stop with
    | none => none
    | some (a, j) => some (to a, j)
  read_write {b} h before after stop h1 h2 h3 := by
    simp only [l.read_write h before after stop h1 h2 h3, to_back b h]
  write_read {data i stop b j} hs h := by
    split at h
    · cases h
    · next a j ha =>
      cases h
      obtain ⟨h1, h2, h3, h4, h5⟩ := l.write_read hs ha
      rw [back_to a h1]
      exact ⟨h1, h2, h3, h4, h5⟩

/-- The same bytes for one case of a type that has several. -/
def case (l : Layout e α) (to : α → β) (back : β → Option α) (back_to : ∀ a, back (to a) = some a := by intros; rfl)
    (to_back : ∀ b a, back b = some a → to a = b := by intro b a h; cases b <;> cases h <;> rfl) : Layout e β where
  fits b := (back b).any l.fits
  write b := match back b with
    | none => .empty
    | some a => l.write a
  read data i stop := match l.read data i stop with
    | none => none
    | some (a, j) => some (to a, j)
  read_write {b} h before after stop h1 h2 h3 := by
    obtain ⟨a, ha, h⟩ := (Option.any_eq_true ..).1 h
    simp only [ha] at h1 h2 h3 ⊢
    simp only [l.read_write h before after stop h1 h2 h3, to_back b a ha]
  write_read {data i stop b j} hs h := by
    split at h
    · cases h
    · next a j ha =>
      cases h
      obtain ⟨h1, h2, h3, h4, h5⟩ := l.write_read hs ha
      simp only [back_to a]
      exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Marks around a value -/

/-- What is always the same, such as a mark, and behind it a value. -/
def behind (mark : Layout .own Unit) (l : Layout e α) : Layout e α := .map (.pair mark l) (·.2) fun x => ((), x)

/-- A value, and behind it what is always the same. -/
def before (l : Layout .own α) (mark : Layout e Unit) : Layout e α := .map (.pair l mark) (·.1) fun x => (x, ())

/-! ## All of some bytes -/

/-- The value whose form some bytes are, all of them. -/
def of (l : Layout e α) (data : ByteArray) : Option α := match l.read data 0 data.size with
  | none => none
  | some (x, j) => if j = data.size then some x else none

/-- spec 066 FR18: the bytes that a layout takes are the forms of the values that fit, and no value has two. -/
theorem of_iff (l : Layout e α) {data : ByteArray} {x : α} : l.of data = some x ↔ l.fits x ∧ l.write x = data := by
  constructor
  · intro h
    unfold of at h
    split at h
    · cases h
    · next hx =>
      split at h <;> cases h
      obtain ⟨h1, -, -, h2, -⟩ := l.write_read (Nat.le_refl _) hx
      subst_vars
      rw [ByteArray.extract_zero_size] at h2
      exact ⟨h1, h2.symm⟩
  · rintro ⟨h, rfl⟩
    have := l.read_write h .empty .empty (l.write x).size (by rw [ByteArray.size_empty]; omega)
      (by simp only [ByteArray.size_append]; omega) (fun _ => by rw [ByteArray.size_empty, Nat.zero_add])
    rw [ByteArray.append_empty, ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at this
    unfold of
    simp only [this, ite_true]

/-! ## A place that a file names -/

/-- The value whose form begins at byte `i` and ends at `stop` at the latest, and where it ends. Both can be what a file says, and lead behind
its end: then there is none. -/
def readAt (l : Layout e α) (data : ByteArray) (i stop : Nat) : Option (α × Nat) := if stop ≤ data.size then l.read data i stop else none

/-- spec 066 FR18: what is read at a place are the bytes that are there, all of them inside of the file and of the part. -/
theorem readAt_iff (l : Layout e α) {data : ByteArray} {i stop j : Nat} {x : α} : l.readAt data i stop = some (x, j) ↔
    l.fits x ∧ l.write x = data.extract i j ∧ i ≤ j ∧ j ≤ stop ∧ stop ≤ data.size ∧ (e = .rest → j = stop) := by
  unfold readAt
  constructor
  · intro h
    split at h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := l.write_read ‹_› h
      exact ⟨h1, h4.symm, h2, h3, ‹_›, h5⟩
    · cases h
  · rintro ⟨h1, h2, h3, h4, hs, h5⟩
    have hi : (data.extract 0 i).size = i := by rw [ByteArray.size_extract]; omega
    have hw : (l.write x).size = j - i := by rw [h2, ByteArray.size_extract]; omega
    have hd : data.extract 0 i ++ l.write x ++ data.extract j data.size = data := by
      rw [h2, ← ByteArray.extract_eq_extract_append_extract i (by omega) h3,
        ← ByteArray.extract_eq_extract_append_extract j (by omega) (by omega), ByteArray.extract_zero_size]
    have := l.read_write h1 (data.extract 0 i) (data.extract j data.size) stop (by omega) (by rw [hd]; exact hs)
      fun he => by have := h5 he; omega
    rw [hd, hi, hw, show i + (j - i) = j by omega] at this
    rw [ite_eq_left hs, this]

end Layout

end Raster
