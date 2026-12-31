import Compression.Encoders.Zlib.StreamLaws

/-!
# What comes out in the end decodes to the input

Around the blocks stand the header and the trailer of zlib or gzip, which `deflate` writes. They are what RFC 1950 and RFC 1952 have there, so whatever a browser gets from its calls is a stream of its format for all that a page wrote.
-/

namespace Compression.Encoders

open Compression.Deflate (Rules)

/-- Some pieces, one after the other. -/
def joined (pieces : List ByteArray) : ByteArray := pieces.foldl (· ++ ·) .empty

theorem joined_from (pieces : List ByteArray) (a : ByteArray) : pieces.foldl (· ++ ·) a = a ++ joined pieces := by
  unfold joined
  induction pieces generalizing a with
  | nil => exact ByteArray.append_empty.symm
  | cons p pieces ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (.empty ++ p), ByteArray.empty_append, ByteArray.append_assoc]

theorem joined_append (a b : List ByteArray) : joined (a ++ b) = joined a ++ joined b := by
  show (a ++ b).foldl _ _ = _
  rw [List.foldl_append]
  exact joined_from b _

theorem joined_cons (a : ByteArray) (pieces : List ByteArray) : joined (a :: pieces) = a ++ joined pieces := by
  show List.foldl _ (ByteArray.empty ++ a) _ = _
  rw [ByteArray.empty_append]
  exact joined_from pieces a

/-- What some bytes decode to in a format, as RFC 1951, RFC 1950 and RFC 1952 have it: the output, and whether the stream ends where the bytes do. -/
def StreamFormat.decodes (format : StreamFormat) (rules : Rules) (stream input : ByteArray) : Prop :=
  match format with
  | .deflateRaw => Deflate.decode stream {} rules = ⟨input, stream.size, .done⟩
  | .deflate => Compression.Zlib.decode stream {} rules = ⟨input, stream.size, .done⟩
  | .gzip => Gzip.decode stream {} rules = ⟨input, stream.size, .done⟩

namespace Zlib

/-! ## The header and the trailer -/

theorem bytesBits_list (list : List UInt8) : bytesBits ⟨list.toArray⟩ = list.flatMap fun b => numberBits 8 b.toNat := rfl

theorem numberBits_mod (n v : Nat) : numberBits n (v % 2 ^ n) = numberBits n v := by
  apply List.ext_getElem
  · rw [numberBits_length, numberBits_length]
  · intro i h1 h2
    have hi : i < n := by simpa [numberBits_length] using h1
    simp only [numberBits, List.getElem_map, List.getElem_range, Nat.testBit_mod_two_pow]
    simp [hi]

/-- The header of zlib says a window of 32 KB. -/
theorem zlib_header (level : Nat) : Compression.Zlib.HeaderBits [] 7 .empty (bytesBits (headerOf level .deflate)) := by
  have all : ∀ flags < 4, ∃ check < 32, bytesBits ⟨#[(((8 + 7 * 16) * 256 + flags * 64 + (31 - ((8 + 7 * 16) * 256 + flags * 64) % 31)) / 256).toUInt8,
      ((8 + 7 * 16) * 256 + flags * 64 + (31 - ((8 + 7 * 16) * 256 + flags * 64) % 31)).toUInt8]⟩ = numberBits 8 (8 + 16 * 7) ++ numberBits 8 (check + 64 * flags) ∧
      (256 * (8 + 16 * 7) + (check + 64 * flags)) % Gen.Zlib.checkMultiple = 0 := by decide +kernel
  have small : (if level < 2 then 0 else if level < 6 then 1 else if level = 6 then 2 else 3) < 4 := by split <;> (try split) <;> (try split) <;> decide
  obtain ⟨check, h1, h2, h3⟩ := all _ small
  unfold headerOf
  dsimp only
  rw [h2]
  exact .plain (by decide) small h1 h3

/-- What `deflate` writes in front of a gzip member is what RFC 1952 has when nothing optional is there. -/
def choiceOf (level : Nat) : Gzip.Choice := { extraFlags := if level = 9 then 2 else if level < 2 then 4 else 0, system := 3 }

theorem gzip_header (level : Nat) : (choiceOf level).Fits ∧ ∃ h, Gzip.HeaderBits (choiceOf level) (bytesBits (headerOf level .gzip)) h := by
  have flags : (if level = 9 then 2 else if level < 2 then 4 else 0) = 2 ∨ (if level = 9 then 2 else if level < 2 then 4 else 0) = 4 ∨ (if level = 9 then 2 else if level < 2 then 4 else 0) = 0 := by
    split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  refine ⟨⟨(by decide : 0 < 2 ^ 32), ?_, (by decide : Gzip.isSystem 3 = true), nofun, nofun, nofun⟩, (choiceOf level).start, ?_⟩
  · show Gzip.isExtraFlags (if level = 9 then 2 else if level < 2 then 4 else 0) = true
    rcases flags with h | h | h <;> rw [h] <;> decide
  · have bits : bytesBits (headerOf level .gzip) = numberBits 80 (choiceOf level).first ++ [] ++ [] ++ [] ++ [] := by
      have all : ∀ x ∈ [(2 : Nat), 4, 0], bytesBits ⟨#[31, 139, 8, 0, 0, 0, 0, 0, x.toUInt8, 3]⟩ = numberBits 80 ({ extraFlags := x, system := 3 } : Gzip.Choice).first ++ [] ++ [] ++ [] ++ [] := by decide +kernel
      have := all (if level = 9 then 2 else if level < 2 then 4 else 0) (by rcases flags with h | h | h <;> rw [h] <;> simp)
      have byte : (if level = 9 then 2 else if level < 2 then 4 else 0 : UInt8) = (if level = 9 then 2 else if level < 2 then 4 else 0 : Nat).toUInt8 := by
        split
        · rfl
        · split <;> rfl
      unfold choiceOf
      rw [← this, ← byte]
      rfl
    rw [bits]
    exact .mk ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl

theorem zlib_trailer (check : UInt32) (total : Nat) : bytesBits (trailerOf check total .deflate) = bigEndianBits Gen.Zlib.adler32Bytes check.toNat := by
  have h4 : Gen.Zlib.adler32Bytes = 4 := rfl
  have byte : ∀ (x y : Nat), x % 256 = y % 256 → numberBits 8 x = numberBits 8 y := fun x y h => by rw [← numberBits_mod 8 x, ← numberBits_mod 8 y]; exact congrArg _ h
  rw [h4]
  unfold trailerOf
  rw [bytesBits_list]
  simp only [List.flatMap_cons, List.flatMap_nil, bigEndianBits]
  congr 1
  · refine byte _ _ ?_
    simp [Nat.shiftRight_eq_div_pow]
  · congr 1
    · refine byte _ _ ?_
      simp [Nat.shiftRight_eq_div_pow]
    · congr 1
      · refine byte _ _ ?_
        simp [Nat.shiftRight_eq_div_pow]
      · congr 1
        refine byte _ _ ?_
        simp

theorem number_little (n : UInt32) : numberBits 8 n.toUInt8.toNat ++ (numberBits 8 (n >>> 8).toUInt8.toNat ++ (numberBits 8 (n >>> 16).toUInt8.toNat ++ numberBits 8 (n >>> 24).toUInt8.toNat)) = numberBits 32 n.toNat := by
  have small : n.toNat < 2 ^ 32 := n.toNat_lt
  have b0 : n.toUInt8.toNat = n.toNat % 256 := by simp
  have b1 : (n >>> 8).toUInt8.toNat = n.toNat / 256 % 256 := by simp [Nat.shiftRight_eq_div_pow]
  have b2 : (n >>> 16).toUInt8.toNat = n.toNat / 65536 % 256 := by simp [Nat.shiftRight_eq_div_pow]
  have b3 : (n >>> 24).toUInt8.toNat = n.toNat / 16777216 % 256 := by simp [Nat.shiftRight_eq_div_pow]
  rw [b0, b1, b2, b3, ← numberBits_add 8 8 _ _ (Nat.mod_lt _ (by decide)), ← numberBits_add 8 (8 + 8) _ _ (Nat.mod_lt _ (by decide)), ← numberBits_add 8 (8 + (8 + 8)) _ _ (Nat.mod_lt _ (by decide))]
  congr 1
  omega

theorem gzip_trailer (check : UInt32) (total : Nat) : bytesBits (trailerOf check total .gzip) = numberBits 32 check.toNat ++ numberBits 32 (total % 2 ^ 32) := by
  have size : total.toUInt32.toNat = total % 2 ^ 32 := by simp
  rw [← number_little check, ← size, ← number_little total.toUInt32]
  unfold trailerOf
  rw [bytesBits_list]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-! ## A stream -/

/-- Who may copy from farther away may write all that others may. -/
theorem wider {rules : Rules} {reaches reaches' : Nat → Nat → Bool} (h : ∀ length distance, reaches length distance = true → reaches' length distance = true) {history input : ByteArray} {pos : Nat}
    {bits : List Bool} (hc : Deflate.CompressesAt rules reaches history pos input bits) : Deflate.CompressesAt rules reaches' history pos input bits := by
  have all : ∀ {codes out symbols bits out'}, Deflate.EncodesAll codes reaches history out symbols bits out' → Deflate.EncodesAll codes reaches' history out symbols bits out' := fun ha => by
    induction ha with
    | nil => exact .nil
    | cons hs _ ih =>
      refine .cons ?_ ih
      cases hs with
      | literal h => exact .literal h
      | copy h1 h2 hr hd => exact .copy h1 h2 (h _ _ hr) hd
  have block : ∀ {pos out last bits out'}, Deflate.Block rules reaches history pos out last bits out' → Deflate.Block rules reaches' history pos out last bits out' := fun hb => by
    cases hb with
    | stored h1 h2 => exact .stored h1 h2
    | fixed h1 h2 => exact .fixed (all h1) h2
    | dynamic h1 h2 h3 => exact .dynamic h1 (all h2) h3
  obtain ⟨first, out, last, h1, h2, h3⟩ := hc
  refine ⟨first, out, last, ?_, block h2, h3⟩
  clear h2 h3
  generalize ByteArray.empty = begun at h1 ⊢
  induction h1 with
  | nil => exact .nil
  | cons hb _ ih => exact .cons (block hb) ih

/-- spec 062 FR17: whatever `deflate` has written when it says `Z_STREAM_END` decodes to all that was read, in each format, and the stream ends with the last byte. -/
theorem ended_decodes {rules : Rules} {old all : ByteArray} {s : Stream} (h : s.Good rules (fun _ distance => distance ≤ 32768) old all) (hs : s.status = .finish) (hc : s.isClosed = true)
    (h0 : s.state.out.bytes.size = 0) : s.format.decodes rules (old ++ s.state.given) all := by
  obtain ⟨body, n, h1, h2, h3⟩ := ended_whole h hs hc h0
  rw [← pack_bytesBits (old ++ s.state.given)]
  unfold StreamFormat.decodes
  cases hf : s.format with
  | deflateRaw =>
    rw [hf] at h1 h2 h3
    dsimp only
    have none : bytesBits (headerOf s.level .deflateRaw) = [] := rfl
    have none' : bytesBits (trailerOf (checkOf .deflateRaw all) all.size .deflateRaw) = [] := rfl
    rw [none, none', List.nil_append, List.append_nil] at h1
    rw [none, List.length_nil, Nat.zero_add] at h3
    rw [none, List.length_nil] at h2
    rw [h1, pack_zeros body n h3]
    exact Deflate.encoded_streams_decode_to_their_input (Deflate.Compresses.at_zero.2 h2)
  | deflate =>
    rw [hf] at h1 h2 h3
    dsimp only
    refine Compression.Zlib.compressed_streams_decode (dictionaries := []) ⟨7, .empty, _, body, List.replicate n false, zlib_header s.level, h2, by rw [List.length_replicate]; exact h3, ?_⟩
    rw [h1, zlib_trailer]
    rfl
  | gzip =>
    rw [hf] at h1 h2 h3
    dsimp only
    have ⟨fits, h, header⟩ := gzip_header s.level
    refine Gzip.compressed_members_decode (c := choiceOf s.level) ⟨fits, _, h, body, List.replicate n false, header, ?_, by rw [List.length_replicate]; exact h3, ?_⟩
    · -- gzip says nothing of a window.
      exact wider (fun _ _ _ => rfl) h2
    · rw [h1, gzip_trailer, ← List.append_assoc]
      rfl

/-! ## Calls one after the other -/

/-- What is known of a stream when a browser has written so much of its input: it is right, and with the end not said nothing has been finished. -/
structure Stream.Goes (rules : Rules) (old all : ByteArray) (format : StreamFormat) (s : Stream) : Prop where
  good : s.Good rules (fun _ distance => distance ≤ 32768) old all
  format : s.format = format
  running : s.status ≠ .finish

theorem reaches_all : ReachesAll fun _ distance => decide (distance ≤ 32768) := fun _ _ h => decide_eq_true h

/-- A stream that has not been used is right for nothing at all. -/
theorem start_goes (rules : Rules) (format : StreamFormat) (level : Nat) (config : Config) (endsAtOnce : Bool) :
    ({ format, level, config, endsAtOnce } : Stream).Goes rules .empty .empty format := by
  refine ⟨⟨?_, rfl, ?_⟩, rfl, nofun⟩
  · cases format with
    | gzip => show (0 : UInt32) = Crc32.of .empty; decide +kernel
    | deflate => show (1 : UInt32) = Adler32.of .empty; decide +kernel
    | deflateRaw => rfl
  · exact ⟨rfl, rfl, rfl, ⟨(Array.size_replicate : (Array.replicate 65552 (0 : UInt8)).size = 65552), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Zlib

end Compression.Encoders
