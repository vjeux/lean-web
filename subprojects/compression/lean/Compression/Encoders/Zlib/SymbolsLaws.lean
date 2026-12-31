import Compression.Deflate.Adds
import Compression.Deflate.Search
import Compression.Encoders.Zlib.CodesLaws

/-!
# The symbols of a block are written as RFC 1951 has them

zlib's tables are held to the text's here: which code each length and each distance has, with its extra bits, and the fixed codes. With them the bits that `compress_block` sends for a symbol are those of the format, whatever the codes are.
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (Symbol Coded Adds EncodesAll Codes)

/-! ## The tables -/

/-- What a code of zlib's tables says of a value is what a row of the text says, whose first value is `least` more than zlib's. Where a code has no extra bits nobody asks for its first value, and `base_length` has 0 for the length 258. -/
def rowIsRight (rows : Array (Nat × Nat)) (base extra : Array Nat) (least row value : Nat) : Bool :=
  row < rows.size && rows[row]!.2 == extra[row]! && rows[row]!.1 ≤ value + least && value + least - rows[row]!.1 < 2 ^ extra[row]! &&
    (extra[row]! == 0 || rows[row]!.1 == base[row]! + least) && (rows[row + 1]?).all (value + least < ·.1)

/-- spec 062 FR17: each length has the code that §3.2.5 gives it, with its extra bits. -/
theorem lengths_are_right : ∀ value < 256, rowIsRight Gen.Deflate.lengths baseLength extraLengthBits 3 lengthCode[value]! value = true := by
  decide +kernel

/-- The rows of distances: where each begins and ends, by its number. -/
def distanceRowIsRight (row : Nat) : Bool :=
  Gen.Deflate.distances[row]! == (baseDist[row]! + 1, extraDistanceBits[row]!) &&
    (Gen.Deflate.distances[row + 1]?).all (baseDist[row]! + 2 ^ extraDistanceBits[row]! + 1 == ·.1)

theorem distance_rows_are_right : ∀ row < 30, distanceRowIsRight row = true := by decide +kernel

/-- Up to 256 each distance has its own entry, and from there on 128 distances share one, which are all in one row. -/
theorem distances_are_right : (∀ dist < 256, distCode[dist]! < 30 ∧ baseDist[distCode[dist]!]! ≤ dist ∧
      dist < baseDist[distCode[dist]!]! + 2 ^ extraDistanceBits[distCode[dist]!]!) ∧
    ∀ part < 256, 2 ≤ part → distCode[256 + part]! < 30 ∧ baseDist[distCode[256 + part]!]! ≤ part * 128 ∧
      part * 128 + 128 ≤ baseDist[distCode[256 + part]!]! + 2 ^ extraDistanceBits[distCode[256 + part]!]! := by
  decide +kernel

theorem dCode_spec {dist : Nat} (h : dist < 32768) :
    dCode dist < 30 ∧ baseDist[dCode dist]! ≤ dist ∧ dist < baseDist[dCode dist]! + 2 ^ extraDistanceBits[dCode dist]! := by
  unfold dCode
  by_cases h' : dist < 256
  · rw [ite_eq_left h']; exact distances_are_right.1 dist h'
  · rw [ite_eq_right h']
    have ⟨h1, h2, h3⟩ := distances_are_right.2 (dist / 128) (by omega) (by omega)
    exact ⟨h1, by omega, by omega⟩

/-! ## The bits of a symbol -/

/-- What `compress_block` sends for a symbol. -/
def bitsOf (literals distances : Array (Nat × Nat)) : Symbol → List Bool
  | .literal b => numberBits literals[b.toNat]!.2 literals[b.toNat]!.1
  | .copy length distance =>
    let row := lengthCode[length - 3]!
    let row' := dCode (distance - 1)
    numberBits literals[row + 257]!.2 literals[row + 257]!.1 ++ numberBits extraLengthBits[row]! (length - 3 - baseLength[row]!) ++
      (numberBits distances[row']!.2 distances[row']!.1 ++ numberBits extraDistanceBits[row']! (distance - 1 - baseDist[row']!))

/-- The symbol of a length, and that of a distance. -/
def lengthSymbol (length : Nat) : Nat := lengthCode[length - 3]! + 257

/-- Every symbol that a block needs has a code: those of its literals, its lengths and its distances, and the end. -/
structure HasCodes (literals distances : Array (Nat × Nat)) (codes : Codes) (symbols : List Symbol) : Prop where
  literal : ∀ b, .literal b ∈ symbols → Sends literals codes.literals b.toNat
  length : ∀ length distance, .copy length distance ∈ symbols → Sends literals codes.literals (lengthSymbol length)
  distance : ∀ length distance, .copy length distance ∈ symbols → Sends distances codes.distances (dCode (distance - 1))
  ends : Sends literals codes.literals 256

theorem length_coded {c : Code} {literals : Array (Nat × Nat)} {length : Nat} (h1 : 3 ≤ length) (h2 : length ≤ 258)
    (h : Sends literals c (lengthSymbol length)) :
    (extraLengthBits[lengthCode[length - 3]!]! = 0 ∨ length - 3 - baseLength[lengthCode[length - 3]!]! < 2 ^ extraLengthBits[lengthCode[length - 3]!]!) ∧
      Coded c Gen.Deflate.lengths Gen.Deflate.firstLength length (numberBits literals[lengthCode[length - 3]! + 257]!.2 literals[lengthCode[length - 3]! + 257]!.1 ++
        numberBits extraLengthBits[lengthCode[length - 3]!]! (length - 3 - baseLength[lengthCode[length - 3]!]!)) := by
  have right := lengths_are_right (length - 3) (by omega)
  unfold lengthSymbol at h
  generalize lengthCode[length - 3]! = row at *
  unfold rowIsRight at right
  rw [show length - 3 + 3 = length by omega] at right
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at right
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩ := right
  have same : numberBits extraLengthBits[row]! (length - 3 - baseLength[row]!) = numberBits extraLengthBits[row]! (length - Gen.Deflate.lengths[row]!.1) := by
    rcases r5 with h0 | h0
    · rw [h0]; rfl
    · rw [h0, Nat.add_comm (baseLength[row]!), ← Nat.sub_sub]
  refine ⟨r5.imp_right fun h0 => by omega, ⟨row, Gen.Deflate.lengths[row]!.1, extraLengthBits[row]!, numberBits literals[row + 257]!.2 literals[row + 257]!.1, ?_, r3, r4,
    fun next hn => ?_, ?_, by rw [same]⟩⟩
  · rw [← r2, getElem!_pos Gen.Deflate.lengths row r1, Array.getElem?_eq_getElem r1]
  · rw [hn] at r6
    exact of_decide_eq_true r6
  · rw [show Gen.Deflate.firstLength + row = row + 257 from Nat.add_comm _ _]; exact h.2

theorem distance_coded {c : Code} {distances : Array (Nat × Nat)} {distance : Nat} (h1 : 1 ≤ distance) (h2 : distance ≤ 32768)
    (h : Sends distances c (dCode (distance - 1))) : distance - 1 - baseDist[dCode (distance - 1)]! < 2 ^ extraDistanceBits[dCode (distance - 1)]! ∧
      Coded c Gen.Deflate.distances 0 distance (numberBits distances[dCode (distance - 1)]!.2 distances[dCode (distance - 1)]!.1 ++
        numberBits extraDistanceBits[dCode (distance - 1)]! (distance - 1 - baseDist[dCode (distance - 1)]!)) := by
  have ⟨d1, d2, d3⟩ := dCode_spec (dist := distance - 1) (by omega)
  generalize dCode (distance - 1) = row at *
  have right := distance_rows_are_right row d1
  unfold distanceRowIsRight at right
  simp only [Bool.and_eq_true, beq_iff_eq] at right
  obtain ⟨r2, r5⟩ := right
  have r1 : row < Gen.Deflate.distances.size := by have : Gen.Deflate.distances.size = 30 := by decide +kernel
                                                   omega
  refine ⟨by omega, ⟨row, baseDist[row]! + 1, extraDistanceBits[row]!, numberBits distances[row]!.2 distances[row]!.1, ?_, by omega, by omega, fun next hn => ?_, ?_, ?_⟩⟩
  · rw [← r2, getElem!_pos Gen.Deflate.distances row r1, Array.getElem?_eq_getElem r1]
  · rw [hn] at r5
    have := beq_iff_eq.1 r5
    omega
  · rw [Nat.zero_add]; exact h.2
  · rw [Nat.add_comm (baseDist[row]!), ← Nat.sub_sub]

theorem sendSymbol_spec {literals distances : Array (Nat × Nat)} {codes : Codes} {symbols : List Symbol} (h : HasCodes literals distances codes symbols) {s : Symbol}
    (hs : s ∈ symbols) (small : s.IsSmall) {b : Bits} (hb : b.Right) :
    (sendSymbol literals distances b s).Right ∧ (sendSymbol literals distances b s).list = b.list ++ bitsOf literals distances s := by
  -- Extra bits are sent when there are any.
  have extra : ∀ {b : Bits} {n v : Nat}, b.Right → n = 0 ∨ v < 2 ^ n → (if n = 0 then b else b.send v n).Right ∧ (if n = 0 then b else b.send v n).list = b.list ++ numberBits n v := by
    intro b n v hb hv
    split
    · next h0 => subst h0; exact ⟨hb, (List.append_nil _).symm⟩
    · next h0 => exact Bits.send_spec hb (hv.resolve_left h0)
  cases s with
  | literal c => exact Bits.send_spec hb (h.literal c hs).1
  | copy length distance =>
    obtain ⟨h1, h2, h3, h4⟩ := small
    have ⟨e1, _⟩ := length_coded h1 h2 (h.length _ _ hs)
    have ⟨e2, _⟩ := distance_coded h3 h4 (h.distance _ _ hs)
    have ⟨a1, a2⟩ := Bits.send_spec hb (h.length _ _ hs).1
    have ⟨b1, b2⟩ := extra a1 e1
    have ⟨c1, c2⟩ := Bits.send_spec b1 (h.distance _ _ hs).1
    have ⟨d1, d2⟩ := extra c1 (.inr e2)
    refine ⟨d1, d2.trans ?_⟩
    rw [c2, b2, a2]
    simp only [bitsOf, List.append_assoc]
    rfl

/-- `compress_block` sends the bits of all symbols, and those of the end. -/
theorem compressBlock_spec {literals distances : Array (Nat × Nat)} {codes : Codes} {symbols : Array Symbol} (h : HasCodes literals distances codes symbols.toList)
    (small : ∀ s ∈ symbols.toList, s.IsSmall) {b : Bits} (hb : b.Right) :
    (compressBlock literals distances symbols b).Right ∧ (compressBlock literals distances symbols b).list =
      b.list ++ symbols.toList.flatMap (bitsOf literals distances) ++ numberBits literals[256]!.2 literals[256]!.1 := by
  have all : ∀ (list : List Symbol), (∀ s ∈ list, s ∈ symbols.toList) → ∀ {b : Bits}, b.Right → (list.foldl (sendSymbol literals distances) b).Right ∧
      (list.foldl (sendSymbol literals distances) b).list = b.list ++ list.flatMap (bitsOf literals distances) := by
    intro list
    induction list with
    | nil => intro _ b hb; exact ⟨hb, (List.append_nil _).symm⟩
    | cons s list ih =>
      intro hl b hb
      have hs := hl s (List.mem_cons_self ..)
      have ⟨a1, a2⟩ := sendSymbol_spec h hs (small s hs) hb
      have ⟨b1, b2⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) a1
      rw [List.foldl_cons, List.flatMap_cons]
      exact ⟨b1, by rw [b2, a2, List.append_assoc]⟩
  unfold compressBlock
  rw [← Array.foldl_toList]
  have ⟨a1, a2⟩ := all symbols.toList (fun _ h => h) hb
  have ⟨b1, b2⟩ := Bits.send_spec a1 h.ends.1
  exact ⟨b1, by rw [← a2]; exact b2⟩

/-- What is sent for the symbols of a block is what the format has for them. -/
theorem HasCodes.encodes {literals distances : Array (Nat × Nat)} {codes : Codes} {reaches : Nat → Nat → Bool} {history out out' : ByteArray} {symbols : List Symbol}
    (h : HasCodes literals distances codes symbols) (ha : Adds reaches out symbols out') :
    EncodesAll codes reaches history out symbols (symbols.flatMap (bitsOf literals distances)) out' :=
  ha.encodes (fun b hb => (h.literal b hb).2) fun length distance hs => by
    obtain ⟨h1, h2, h3, h4⟩ := ha.isSmall _ hs
    exact ⟨_, _, rfl, (length_coded h1 h2 (h.length _ _ hs)).2, (distance_coded h3 h4 (h.distance _ _ hs)).2⟩

/-! ## The fixed codes -/

attribute [local irreducible] Code.Leads Deflate.fixedCodes

theorem static_tables : (∀ s < 288, numberBits staticLiterals[s]!.2 staticLiterals[s]!.1 = Deflate.fixedLiteralBits s ∧ staticLiterals[s]!.1 < 2 ^ staticLiterals[s]!.2) ∧
    ∀ s < 30, numberBits staticDistances[s]!.2 staticDistances[s]!.1 = (Deflate.fixedDistanceCodes.lookup s).getD [] ∧ staticDistances[s]!.1 < 2 ^ staticDistances[s]!.2 := by
  decide +kernel

theorem lengthCode_lt : ∀ value < 256, lengthCode[value]! < 29 := by decide +kernel

/-- spec 062 FR17: `static_ltree` and `static_dtree` are the fixed codes of §3.2.6. -/
theorem static_codes {symbols : List Symbol} (small : ∀ s ∈ symbols, s.IsSmall) : HasCodes staticLiterals staticDistances Deflate.fixedCodes symbols := by
  have literal : ∀ s < 288, Sends staticLiterals Deflate.fixedCodes.literals s := fun s hs => by
    have ⟨h1, h2⟩ := static_tables.1 s hs
    exact ⟨h2, by rw [h1]; exact Deflate.leads_fixed_literal hs⟩
  refine ⟨fun b _ => literal _ (Nat.lt_of_lt_of_le (UInt8.toNat_lt b) (by decide)), fun l d h => literal _ ?_, fun l d h => ?_, literal _ (by decide)⟩
  · have ⟨_, h2, _, _⟩ := small _ h
    have := lengthCode_lt (l - 3) (by omega)
    unfold lengthSymbol
    omega
  · have ⟨_, _, h3, h4⟩ := small _ h
    have ⟨d1, _, _⟩ := dCode_spec (dist := d - 1) (by omega)
    have ⟨h1, h2⟩ := static_tables.2 _ d1
    exact ⟨h2, by rw [h1]; exact Deflate.leads_fixed_distance (by omega)⟩

end Compression.Encoders.Zlib
