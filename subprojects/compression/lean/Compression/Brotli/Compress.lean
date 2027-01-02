import Compression.Allowed
import Compression.Brotli.Laws
import Compression.Loops

/-!
# What a compressor may write in Brotli (RFC 7932 §1.4, §11, §12)

"A compliant compressor must produce data sets that conform to all the specifications presented here" (§1.4): `Compresses` holds
between an input and the bits of a series of elements that this library reads as such, whatever choices were made for them, and
these are all the streams that there are (`Format.allows_iff`). RFC 7932 has nothing that it forbids to compressors only.

§11 is about what whoever writes a compressor should think of. Its three algorithms are here: a compressor that only stores, meta-blocks that begin where a byte does, and parts of a stream that stand
alone.
-/

namespace Compression.Brotli

open Reader Format

/-- What a compressor may write for an input. "Correspondingly, possible attacks against a system containing a compressor
implementation (e.g., a web server) are to exploit a buffer overflow or cause disproportionately large resource consumption by
providing, e.g., uncompressible data" (§12): of the first there is none in Lean, whose arrays grow, and for the second "The
resource consumption of a compressor implementation for a particular input data depends mostly on the algorithm used to find
backward matches and on the algorithm used to construct context maps and prefix codes and only to a lesser extent on the input
data itself. If the system containing a compressor implementation is overloaded, a possible way to reduce resource usage is to
switch to more simple algorithms for backward reference search and prefix code construction, or to fall back to the trivial
compression algorithm described in Section 11.1" (§12): each of these gives one of the streams here.

This is a rule for who uses a compressor: "A possible attack against a system that sends compressed data over an encrypted channel
is the following. An attacker who can repeatedly mix arbitrary (attacker-supplied) data with secret data (passwords, cookies) and
observe the length of the ciphertext can potentially reconstruct the secret data. To protect against this kind of attack,
applications should not mix sensitive data with non-sensitive, potentially attacker-supplied data in the same compressed stream"
(§12). -/
def Compresses (rules : Rules) (shared : Shared) (input : ByteArray) (bits : List Bool) : Prop := (format rules shared).Elements input bits

/-- spec 062 FR3, FR4: whatever a compressor writes for an input decodes to it, and uses all that it wrote. -/
theorem compressed_streams_decode {rules : Rules} {shared : Shared} {input : ByteArray} {bits : List Bool}
    (h : Compresses rules shared input bits) : decode (pack bits) {} rules shared = ⟨input, (pack bits).size, .done⟩ :=
  h.allows (lawful rules shared)

/-- spec 062 FR3: and there are no other streams for it. The bits after the last element are zeros, which the element has. -/
theorem streams_are_compressed {rules : Rules} {shared : Shared} {input stream : ByteArray} :
    decode stream {} rules shared = ⟨input, stream.size, .done⟩ ↔
      ∃ bits, Compresses rules shared input bits ∧ HasBits stream 0 bits ∧ stream.size = (bits.length + 7) / 8 :=
  allows_iff (lawful rules shared) (steady_next rules shared)

/-! ## Headers of meta-blocks -/

variable {rules : Rules} {shared : Shared}

theorem finds_skip_none (pos : Nat) : Finds (skip 0 : Reader Error Unit) pos [] () := by
  intro data ⟨h, _⟩
  unfold skip
  rw [ite_eq_left (by simpa using h)]
  rfl

/-- The bits of an empty metadata meta-block that ends where a byte does: ISLAST and the bit after MNIBBLES are 0, MNIBBLES has the
pattern 11, MSKIPBYTES is 0, and then come the fill bits (§9.2). -/
def emptyMetadata (pos : Nat) : List Bool :=
  [false, true, true, false, false, false] ++ List.replicate (8 * ((pos + 6 + 7) / 8) - (pos + 6)) false

theorem finds_emptyMetadata (pos : Nat) : Finds readKind pos (emptyMetadata pos) (.metadata false 0) := by
  unfold readKind emptyMetadata
  refine finds_bind (bits := [false]) (finds_flag false pos) ?_
  refine finds_bind (bits := []) (a := false) (finds_pure _ _) ?_
  refine finds_bind (bits := numberBits 2 3) (finds_number (by decide) _) ?_
  refine finds_bind (bits := [false]) (finds_flag false _) ?_
  refine finds_bind (bits := numberBits 2 0) (finds_number (by decide) _) ?_
  refine finds_bind (bits := []) (a := 0) (finds_pure _ _) ?_
  exact finds_map (finds_zeros Error.padding _) (finds_pure _ _)

/-- spec 062 FR3: "As described in Section 9, only those meta-blocks that immediately follow an uncompressed meta-block or a metadata
meta-block are guaranteed to start on a byte boundary. In some applications, it might be required that every non-metadata
meta-block starts on a byte boundary. This can be achieved by appending an empty metadata meta-block after every non-metadata
meta-block that does not end on a byte boundary": wherever a meta-block ends, an empty one of metadata adds nothing, changes
nothing and ends where a byte does (§11.2). -/
theorem metadata_aligns (window : Window) (past : Past) (out : ByteArray) (pos : Nat) :
    Goes (format rules shared) pos out (.header window past) (emptyMetadata pos) out (.header window past) ∧
      (pos + (emptyMetadata pos).length) % 8 = 0 := by
  constructor
  · have h1 : Finds ((format rules shared).next (.header window past) out) pos (emptyMetadata pos)
        (.more .nothing (.metadata window past false 0)) := by
      show Finds (next rules shared (.header window past) out) _ _ _
      unfold next
      exact finds_map (finds_emptyMetadata pos) (finds_pure _ _)
    have h2 (pos : Nat) : Finds ((format rules shared).next (.metadata window past false 0) out) pos []
        (.more .nothing (.header window past)) := by
      show Finds (next rules shared (.metadata window past false 0) out) _ _ _
      unfold next
      exact finds_map (finds_skip_none pos) (finds_pure _ _)
    have := Goes.step h1 (.one (h2 _))
    rwa [List.append_nil] at this
  · unfold emptyMetadata
    rw [List.length_append, List.length_replicate]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The 24 bits before `more + 1` bytes that are not compressed, where a byte begins: ISLAST is 0, MNIBBLES has the pattern 00 for
four nibbles, then MLEN - 1, ISUNCOMPRESSED and four fill bits (§9.2). -/
def uncompressedHead (more : Nat) : List Bool := numberBits 24 (8 * (more + 2 ^ 16))

theorem finds_uncompressed {more pos : Nat} (h : more < 2 ^ 16) (hp : pos % 8 = 0) :
    Finds readKind pos (uncompressedHead more) (.uncompressed (more + 1)) := by
  have parts : uncompressedHead more = [false] ++ (numberBits 2 0 ++ (numberBits 16 more ++ ([true] ++ List.replicate 4 false))) := by
    unfold uncompressedHead
    rw [show 8 * (more + 2 ^ 16) = 0 + 2 ^ 1 * (0 + 2 ^ 2 * (more + 2 ^ 16 * (1 + 2 ^ 1 * 0))) by omega,
      numberBits_add 1 23 _ _ (by decide), numberBits_add 2 21 _ _ (by decide), numberBits_add 16 5 _ _ h,
      numberBits_add 1 4 _ _ (by decide)]
    rfl
  rw [parts]
  unfold readKind
  refine finds_bind (finds_flag false pos) (finds_bind (bits := []) (a := false) (finds_pure _ _) ?_)
  refine finds_bind (finds_number (by decide) _) ?_
  rw [show Gen.Brotli.nibbles[0]! = 4 from by decide]
  dsimp only
  rw [ite_eq_right (by decide)]
  refine finds_bind (a := more + 1) ?_ ?_
  · unfold readLength
    refine finds_map (finds_number (n := 16) h _) ?_
    rw [ite_eq_right (by rw [show decide (Gen.Brotli.MLEN.2 < 4) = false from rfl]; exact Bool.false_ne_true)]
    exact finds_pure _ _
  · refine finds_bind (finds_flag true _) (finds_map (a := ()) ?_ (finds_pure _ _))
    have := finds_zeros (Error.padding) (pos + ([false] : List Bool).length + ([] : List Bool).length + (numberBits 2 0).length +
      (numberBits 16 more).length + ([true] : List Bool).length)
    simp only [numberBits_length, List.length_cons, List.length_nil] at this ⊢
    rwa [show 8 * ((pos + (0 + 1) + 0 + 2 + 16 + (0 + 1) + 7) / 8) - (pos + (0 + 1) + 0 + 2 + 16 + (0 + 1)) = 4 by omega] at this

/-- An uncompressed meta-block. -/
theorem goes_uncompressed (window : Window) (past : Past) {bytes : ByteArray} (h0 : 0 < bytes.size) (h : bytes.size ≤ 2 ^ 16)
    (out : ByteArray) {pos : Nat} (hp : pos % 8 = 0) : Goes (format rules shared) pos out (.header window past)
      (uncompressedHead (bytes.size - 1) ++ bytesBits bytes) (out ++ bytes) (.header window past) := by
  have h1 : Finds ((format rules shared).next (.header window past) out) pos (uncompressedHead (bytes.size - 1))
      (.more .nothing (.uncompressed window past (bytes.size - 1))) := by
    show Finds (next rules shared (.header window past) out) _ _ _
    unfold next
    exact finds_map (finds_uncompressed (by omega) hp) (finds_pure _ _)
  refine .step h1 ?_
  refine goes_all_bytes (F := format rules shared) (.uncompressed window past) (.header window past) (fun more b out pos => ?_)
    (fun _ => rfl) h0 out _
  by_cases hb : b < 2 ^ 8
  · refine .inl ?_
    show Finds (next rules shared (.uncompressed window past more) out) _ _ _
    unfold next
    refine finds_map (finds_number hb pos) ?_
    cases more <;> exact finds_pure _ _
  · exact .inr hb

/-- The end of a stream: ISLAST and ISLASTEMPTY, and fill bits (§9.2). -/
theorem finds_last (window : Window) (past : Past) (out : ByteArray) (pos : Nat) :
    Finds ((format rules shared).next (.header window past) out) pos
      ([true, true] ++ List.replicate (8 * ((pos + 2 + 7) / 8) - (pos + 2)) false) (.last .nothing) := by
  show Finds (next rules shared (.header window past) out) _ _ _
  unfold next
  refine finds_map (a := .none) ?_ (finds_pure _ _)
  unfold readKind
  exact finds_bind (bits := [true]) (finds_flag true pos) (finds_bind (bits := [true]) (finds_flag true _)
    (finds_map (finds_zeros Error.lastPadding _) (finds_pure _ _)))

/-- The header of a stream with the window of 64 KiB, which is one bit. -/
theorem finds_window (out : ByteArray) (pos : Nat) : Finds ((format rules shared).next .start out) pos [false]
    (.more .nothing (.header (.ofBits 16) .start)) := by
  show Finds (next rules shared .start out) _ _ _
  unfold next
  refine finds_map (a := .ofBits 16) ?_ (finds_pure _ _)
  unfold readWindow
  have : windowBits.Leads [false] 16 := by
    have : windowBits = .node (.symbol 16) (match windowBits with | .node _ one => one | _ => .unused) := by decide +kernel
    rw [this]
    rfl
  exact finds_map (Tree.finds_read this pos) (finds_pure _ _)

/-! ## The trivial compressor (§11.1) -/

/-- The header of a full meta-block and of one with `r + 1` bytes, as the text writes them. -/
theorem head_bytes {r : Nat} (h : r < 2 ^ 16) :
    numberBits 8 ((r &&& 31) <<< 3).toUInt8.toNat ++ (numberBits 8 (r >>> 5).toUInt8.toNat ++
      numberBits 8 (8 + r >>> 13).toUInt8.toNat) = uncompressedHead r := by
  have a : ((r &&& 31) <<< 3).toUInt8.toNat = r % 32 * 8 := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.shiftLeft_eq, show r &&& 31 = r % 32 from Nat.and_two_pow_sub_one_eq_mod r 5]
    omega
  have b : (r >>> 5).toUInt8.toNat = r / 32 % 256 := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have c : (8 + r >>> 13).toUInt8.toNat = 8 + r / 8192 := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    omega
  rw [a, b, c]
  unfold uncompressedHead
  rw [show 8 * (r + 2 ^ 16) = r % 32 * 8 + 2 ^ 8 * (r / 32 % 256 + 2 ^ 8 * (8 + r / 8192)) by omega,
    numberBits_add 8 16 _ _ (by omega), numberBits_add 8 8 _ _ (by omega)]

/-- What the loop of the text's function writes: full meta-blocks from a place on. -/
def fullBlocks (u : ByteArray) : (blocks i : Nat) → ByteArray → ByteArray
  | 0, _, c => c
  | blocks + 1, i, c => fullBlocks u blocks (i + 65536) (((c.push 248).push 255).push 15 ++ u.extract i (i + 65536))

theorem loop_writes (u : ByteArray) : ∀ (blocks n i : Nat) (c : ByteArray), i ≤ u.size → (u.size - i) / 65536 = blocks → blocks ≤ n →
    whileUpTo (fun s : Nat × ByteArray => s.1 + 65535 < u.size)
      (fun s => (s.1 + 65536, ((s.2.push 248).push 255).push 15 ++ cut u s.1 65536)) n (i, c) =
        (i + 65536 * blocks, fullBlocks u blocks i c)
  | 0, n, i, c, _, hb, _ => by
    cases n with
    | zero => rfl
    | succ n => rw [whileUpTo, ite_eq_right (by show ¬ i + 65535 < u.size; omega)]; rfl
  | blocks + 1, 0, _, _, _, _, hn => absurd hn (Nat.not_succ_le_zero _)
  | blocks + 1, n + 1, i, c, hi, hb, hn => by
    rw [whileUpTo, ite_eq_left (by show i + 65535 < u.size; omega)]
    dsimp only
    rw [loop_writes u blocks n (i + 65536) _ (by omega) (by omega) (by omega), fullBlocks,
      show cut u i 65536 = u.extract i (i + 65536) from ite_eq_left (by omega)]
    congr 1
    omega

/-- What the text's function gives for some bytes: a stream header with an empty metadata meta-block, all full meta-blocks, one
with what is left, and an empty last one. -/
def trivialStream (u : ByteArray) : ByteArray :=
  let i := 65536 * (u.size / 65536)
  let r := u.size - i - 1
  let c := fullBlocks u (u.size / 65536) 0 (ByteArray.empty.push 12)
  (if i < u.size then ((c.push ((r &&& 31) <<< 3).toUInt8).push (r >>> 5).toUInt8).push (8 + r >>> 13).toUInt8 ++
    u.extract i u.size else c).push 3

theorem trivial_eq {u : ByteArray} (h : u.size ≠ 0) : Gen.Brotli.BrotliCompressTrivial u = trivialStream u := by
  have loop := loop_writes u (u.size / 65536) u.size 0 (ByteArray.empty.push 12) (Nat.zero_le _) (by rw [Nat.sub_zero])
    (Nat.div_le_self _ _)
  rw [← forIn_while, Nat.zero_add] at loop
  unfold Gen.Brotli.BrotliCompressTrivial trivialStream
  simp only [Id.run, h, ite_false]
  show Id.run (do let s ← forIn (m := Id) [0:u.size] (0, ByteArray.empty.push 12) fun _ s =>
    if ¬ s.1 + 65535 < u.size then pure (ForInStep.done s) else pure (ForInStep.yield (s.1 + 65536,
      ((s.2.push 248).push 255).push 15 ++ cut u s.1 65536)); _) = _
  rw [loop]
  dsimp only [Id.run, bind, pure]
  rw [ite_eq_right (by omega)]
  split
  · next hi =>
    have m1 : minus u.size (65536 * (u.size / 65536)) = u.size - 65536 * (u.size / 65536) := minus_eq (by omega)
    rw [m1, minus_eq (by omega : 1 ≤ u.size - 65536 * (u.size / 65536)), show cut u (65536 * (u.size / 65536))
      (u.size - 65536 * (u.size / 65536) - 1 + 1) = u.extract (65536 * (u.size / 65536)) u.size from by
        unfold cut
        rw [ite_eq_left (by omega)]
        congr 1
        omega]
  · rfl

/-- Full meta-blocks are written behind what is there. -/
theorem fullBlocks_eq (u : ByteArray) : ∀ (blocks i : Nat) (c : ByteArray), i + 65536 * blocks ≤ u.size →
    ∃ bits, fullBlocks u blocks i c = c ++ pack bits ∧ bits.length = 8 * (65539 * blocks) ∧
      ∀ (window : Window) (past : Past) (pos : Nat), pos % 8 = 0 → Goes (format rules shared) pos (u.extract 0 i)
        (.header window past) bits (u.extract 0 (i + 65536 * blocks)) (.header window past)
  | 0, i, c, _ => ⟨[], (ByteArray.append_empty).symm, rfl, fun _ _ _ _ => .here⟩
  | blocks + 1, i, c, h => by
    obtain ⟨bits, h1, h2, h3⟩ := fullBlocks_eq u blocks (i + 65536) (((c.push 248).push 255).push 15 ++ u.extract i (i + 65536))
      (by omega)
    have size : (u.extract i (i + 65536)).size = 65536 := by rw [ByteArray.size_extract]; omega
    have head : uncompressedHead 65535 = numberBits 8 248 ++ (numberBits 8 255 ++ numberBits 8 15) := by decide +kernel
    refine ⟨uncompressedHead 65535 ++ bytesBits (u.extract i (i + 65536)) ++ bits, ?_, ?_, fun window past pos hp => ?_⟩
    · rw [fullBlocks, h1, pack_append (a := uncompressedHead 65535 ++ bytesBits (u.extract i (i + 65536))) (by
        rw [List.length_append, bytesBits_length, uncompressedHead, numberBits_length]; omega), ← ByteArray.append_assoc]
      congr 1
      have three : ((c.push 248).push 255).push 15 = c ++ pack (uncompressedHead 65535) := by
        have : pack (uncompressedHead 65535) = [248, 255, 15].toByteArray := by decide +kernel
        rw [this, ← push_append, ← push_append, ← push_append]
        exact (ByteArray.append_empty).symm
      rw [three, ByteArray.append_assoc, pack_append (a := uncompressedHead 65535) (by
        rw [uncompressedHead, numberBits_length]), pack_bytesBits]
    · rw [List.length_append, List.length_append, h2, bytesBits_length, uncompressedHead, numberBits_length, size]
      omega
    · have one := goes_uncompressed (rules := rules) (shared := shared) window past (bytes := u.extract i (i + 65536)) (by omega)
        (by omega) (u.extract 0 i) hp
      rw [size, ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega)] at one
      refine one.trans ?_
      have := h3 window past (pos + (uncompressedHead 65535 ++ bytesBits (u.extract i (i + 65536))).length) (by
        rw [List.length_append, bytesBits_length, uncompressedHead, numberBits_length]; omega)
      rwa [show i + 65536 + 65536 * blocks = i + 65536 * (blocks + 1) by omega] at this

/-- The first byte of the text's function: the window of 64 KiB, and an empty metadata meta-block. -/
theorem trivial_begin : pack (false :: emptyMetadata 1) = [12].toByteArray ∧ (false :: emptyMetadata 1).length = 8 := by
  decide +kernel

/-- spec 062 FR3, FR4: "In this section, we present a very simple algorithm that produces a valid brotli stream representing an
arbitrary sequence of uncompressed bytes in the form of the following C++ language function" (§11.1): whatever the bytes are, the
stream decodes to them. "Note that this simple algorithm does not actually compress data, that is, the brotli representation will always be bigger
than the original, but it shows that every sequence of N uncompressed bytes can be represented with a valid brotli stream that is
not longer than N + (3 * (N >> 16) + 5) bytes" (§11.1). "As described in Section 11.1, an output buffer of" (§12) so many
"bytes is sufficient to hold a valid compressed brotli stream representing an arbitrary sequence of N uncompressed bytes. Therefore,
compressor implementations should allocate at least S(N) bytes of output buffer before compressing N bytes of data with unknown
compressibility and should perform bounds-checking for each write into this output buffer. If their output buffer is full,
compressor implementations should revert to the trivial compression algorithm described in Section 11.1" (§12): the last step always
fits. -/
theorem the_trivial_compressor_stores (u : ByteArray) :
    decode (Gen.Brotli.BrotliCompressTrivial u) {} rules shared = ⟨u, (Gen.Brotli.BrotliCompressTrivial u).size, .done⟩ ∧
      (Gen.Brotli.BrotliCompressTrivial u).size ≤ Gen.Brotli.S u.size := by
  by_cases h : u.size = 0
  · -- The byte 6 is a window and an empty last meta-block.
    have empty : u = .empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero h)
    subst empty
    have six : Gen.Brotli.BrotliCompressTrivial .empty = pack ([false] ++ ([true, true] ++
      List.replicate (8 * ((0 + ([false] : List Bool).length + 2 + 7) / 8) - (0 + ([false] : List Bool).length + 2)) false)) := by
      decide +kernel
    refine ⟨?_, by rw [six]; decide +kernel⟩
    rw [six]
    refine compressed_streams_decode ⟨[false], .empty, .header (.ofBits 16) .start, _, .nothing, .one (finds_window _ 0), ?_, rfl,
      rfl⟩
    exact finds_last _ _ _ _
  · rw [trivial_eq h]
    obtain ⟨bits, h1, h2, h3⟩ := fullBlocks_eq (rules := rules) (shared := shared) u (u.size / 65536) 0 (ByteArray.empty.push 12)
      (by omega)
    have ⟨b1, b2⟩ := trivial_begin
    -- The stream header, and the first meta-block, which is empty.
    have begin : Goes (format rules shared) 0 .empty .start (false :: emptyMetadata 1) .empty (.header (.ofBits 16) .start) :=
      .step (bits := [false]) (finds_window _ 0) (metadata_aligns _ _ _ _).1
    have start : (ByteArray.empty.push 12) = pack (false :: emptyMetadata 1) := by rw [b1]; rfl
    have none : u.extract 0 0 = .empty := ByteArray.extract_eq_empty_iff.2 (by omega)
    have full := h3 (.ofBits 16) .start 8 rfl
    rw [none, Nat.zero_add] at full
    have go := begin.trans (by rwa [b2])
    generalize hi : 65536 * (u.size / 65536) = i at *
    have ends : (false :: emptyMetadata 1 ++ bits).length % 8 = 0 := by rw [List.length_append, b2, h2]; omega
    have three (pos : Nat) (hp : pos % 8 = 0) : numberBits 8 (3 : UInt8).toNat =
        [true, true] ++ List.replicate (8 * ((pos + 2 + 7) / 8) - (pos + 2)) false := by
      rw [show 8 * ((pos + 2 + 7) / 8) - (pos + 2) = 6 by omega]; decide +kernel
    unfold trivialStream
    rw [hi]
    dsimp only
    rw [h1, start, ← pack_append (by omega)]
    split
    · next hlt =>
      -- One more meta-block with the bytes that are left.
      have size : (u.extract i u.size).size = u.size - i := by rw [ByteArray.size_extract]; omega
      have small : u.size - i ≤ 2 ^ 16 := by omega
      have one := goes_uncompressed (rules := rules) (shared := shared) (.ofBits 16) .start (bytes := u.extract i u.size)
        (by omega) (by omega) (u.extract 0 i) ends
      rw [size, ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega), ByteArray.extract_zero_size] at one
      have all := go.trans (by rw [Nat.zero_add]; exact one)
      have whole : (((pack (false :: emptyMetadata 1 ++ bits)).push ((u.size - i - 1 &&& 31) <<< 3).toUInt8).push
          ((u.size - i - 1) >>> 5).toUInt8).push (8 + (u.size - i - 1) >>> 13).toUInt8 ++ u.extract i u.size =
          pack (false :: emptyMetadata 1 ++ bits ++ (uncompressedHead (u.size - i - 1) ++ bytesBits (u.extract i u.size))) := by
        have own (b : UInt8) : (numberBits 8 b.toNat).length = 8 := numberBits_length _ _
        rw [pack_push ends, pack_push (by rw [List.length_append, own]; omega), pack_push (by
          rw [List.length_append, List.length_append, own, own]; omega), ← List.append_assoc, pack_append (b := bytesBits _) (by
          rw [List.length_append, uncompressedHead, numberBits_length]; omega), pack_bytesBits, ← head_bytes (by omega),
          List.append_assoc, List.append_assoc]
      have full8 : (false :: emptyMetadata 1 ++ bits ++ (uncompressedHead (u.size - i - 1) ++
          bytesBits (u.extract i u.size))).length = 8 * (4 + 65539 * (u.size / 65536) + (u.size - i)) := by
        rw [List.length_append, List.length_append, b2, h2, List.length_append, uncompressedHead, numberBits_length,
          bytesBits_length, size]
        omega
      have whole8 : (false :: emptyMetadata 1 ++ bits ++ (uncompressedHead (u.size - i - 1) ++
          bytesBits (u.extract i u.size))).length % 8 = 0 := by rw [full8]; omega
      rw [whole, pack_push whole8]
      refine ⟨compressed_streams_decode ⟨_, _, _, _, .nothing, all, ?_, rfl, rfl⟩, ?_⟩
      · rw [three _ whole8]
        exact finds_last _ _ _ _
      · rw [pack_size, List.length_append, full8, numberBits_length]
        show _ ≤ u.size + (3 * (u.size >>> 16) + 5)
        rw [Nat.shiftRight_eq_div_pow]
        omega
    · next hge =>
      have same : i = u.size := by omega
      rw [same, ByteArray.extract_zero_size] at go
      have full8 : (false :: emptyMetadata 1 ++ bits).length = 8 * (1 + 65539 * (u.size / 65536)) := by
        rw [List.length_append, b2, h2]; omega
      rw [pack_push ends]
      refine ⟨compressed_streams_decode ⟨_, _, _, _, .nothing, go, ?_, rfl, rfl⟩, ?_⟩
      · rw [three _ ends]
        exact finds_last _ _ _ _
      · rw [pack_size, List.length_append, full8, numberBits_length]
        show _ ≤ u.size + (3 * (u.size >>> 16) + 5)
        rw [Nat.shiftRight_eq_div_pow]
        omega

/-! ## Parts that stand alone (§11.3) -/

/-- A part of a stream that begins and ends where a byte does, and gives the same bytes whatever is before it. "In some encoder
implementations, it might be required to make a sequence of bytes within a brotli stream self-contained, that is, such that they
can be decompressed independently from previous parts of the compressed data. This is a useful feature for three reasons. First, if
a large compressed file is damaged, it is possible to recover some of the file after the damage. Second, it is useful when doing
differential transfer of compressed data. If a sequence of uncompressed bytes is unchanged and compressed independently from
previous data, then the compressed representation may also be unchanged and can therefore be transferred very cheaply. Third, if
sequences of uncompressed bytes are compressed independently, it allows for parallel compression of these byte sequences within
the same file, in addition to parallel compression of multiple files" (§11.3).

A compressor gets such a part like this: "When compressing the byte sequence U1 to produce C1, we can use any compressor that
starts a new meta-block at the beginning of U1 within the U0+U1 input stream, with the following two changes. First, backward
distances in C1 must not refer to static dictionary words or uncompressed bytes in U0. Even if a sequence of bytes in U1 would
match a static dictionary word, or a sequence of bytes that overlaps U0, the compressor must represent this sequence of bytes with
a combination of literal insertions and backward references to bytes in U1 instead. Second, the ring buffer of last four distances
must be replenished first with distances in C1 before using it to encode other distances in C1" (§11.3). These two are not enough:
the context of the first two literals of C1 is made of the last bytes of U0 (§7.1), so the prefix codes of these must not depend
on their contexts either (`docs/spec-issues/brotli-parts-that-stand-alone.md`, `Compression.Brotli.ContainerTest.contexts_reach_back`). -/
structure StandsAlone (rules : Rules) (shared : Shared) (window : Window) (bits : List Bool) (bytes : ByteArray) : Prop where
  whole : bits.length % 8 = 0
  same : ∀ pos out past, pos % 8 = 0 → ∃ past', Goes (format rules shared) pos out (.header window past) bits (out ++ bytes)
    (.header window past')

/-- Parts one after the other are such a part, too: "Note that this method can be easily generalized to more than two sequences of
uncompressed bytes" (§11.3). -/
theorem StandsAlone.append {window : Window} {bits bits' : List Bool} {bytes bytes' : ByteArray}
    (h : StandsAlone rules shared window bits bytes) (h' : StandsAlone rules shared window bits' bytes') :
    StandsAlone rules shared window (bits ++ bits') (bytes ++ bytes') where
  whole := by rw [List.length_append]; have := h.whole; have := h'.whole; omega
  same pos out past hp := by
    obtain ⟨p1, h1⟩ := h.same pos out past hp
    obtain ⟨p2, h2⟩ := h'.same (pos + bits.length) (out ++ bytes) p1 (by have := h.whole; omega)
    refine ⟨p2, ?_⟩
    rw [← ByteArray.append_assoc]
    exact h1.trans h2

/-- Bytes that are only stored stand alone, as many as a meta-block with four nibbles has. -/
theorem uncompressed_stands_alone (window : Window) {bytes : ByteArray} (h0 : 0 < bytes.size) (h : bytes.size ≤ 2 ^ 16) :
    StandsAlone rules shared window (uncompressedHead (bytes.size - 1) ++ bytesBits bytes) bytes where
  whole := by rw [List.length_append, uncompressedHead, numberBits_length, bytesBits_length]; omega
  same pos out past hp := ⟨past, goes_uncompressed window past h0 h out hp⟩

/-- The end of a stream after whole bytes. -/
def ending : List Bool := [true, true] ++ List.replicate 6 false

/-- spec 062 FR3: "Given two sequences of uncompressed bytes, U0 and U1, we will now describe how to create two sequences of
compressed bytes, C0 and C1, such that the concatenation of C0 and C1 is a valid brotli stream, and that C0 and C1 (together with
the first byte of C0 that contains the window size) can be decompressed independently from each other to U0 and U1. When
compressing the byte sequence U0 to produce C0, we can use any compressor that works on the complete set of uncompressed bytes U0,
with the following two changes. First, the ISLAST bit of the last meta-block of C0 must not be set. Second, C0 must end at a
byte- boundary, which can be ensured by appending an empty metadata meta-block to it, as in Section 11.2" (§11.3).

Here `c0` is the header of the stream and any meta-blocks for `u0` that end where a byte does, and `c1` is a part that stands
alone. Both with the end of a stream decode to both inputs, `c0` with it to `u0`, and `c1` with it, after the bits `w` of the
window alone and an empty metadata meta-block, to `u1`: "Note that both compressors producing C0 and C1 have to use the same
window size, but the stream header is emitted only by the compressor that produces C0" (§11.3). -/
theorem parts_are_independent {window : Window} {past : Past} {w c0 c1 : List Bool} {u0 u1 : ByteArray}
    (hw : Finds ((format rules shared).next .start .empty) 0 w (.more .nothing (.header window .start)))
    (h0 : Goes (format rules shared) 0 .empty .start c0 u0 (.header window past)) (h8 : c0.length % 8 = 0)
    (h1 : StandsAlone rules shared window c1 u1) :
    decode (pack (c0 ++ c1 ++ ending)) {} rules shared = ⟨u0 ++ u1, (pack (c0 ++ c1 ++ ending)).size, .done⟩ ∧
      decode (pack (c0 ++ ending)) {} rules shared = ⟨u0, (pack (c0 ++ ending)).size, .done⟩ ∧
      decode (pack (w ++ emptyMetadata w.length ++ c1 ++ ending)) {} rules shared =
        ⟨u1, (pack (w ++ emptyMetadata w.length ++ c1 ++ ending)).size, .done⟩ := by
  have ends (past : Past) (out : ByteArray) {pos : Nat} (hp : pos % 8 = 0) :
      Finds ((format rules shared).next (.header window past) out) pos ending (.last .nothing) := by
    have := finds_last (rules := rules) (shared := shared) window past out pos
    rwa [show 8 * ((pos + 2 + 7) / 8) - (pos + 2) = 6 by omega] at this
  have stream {bits : List Bool} {out : ByteArray} {past : Past} (h : Goes (format rules shared) 0 .empty .start bits out
      (.header window past)) (h8 : bits.length % 8 = 0) :
      decode (pack (bits ++ ending)) {} rules shared = ⟨out, (pack (bits ++ ending)).size, .done⟩ :=
    compressed_streams_decode ⟨_, _, _, _, .nothing, h, ends _ _ h8, rfl, rfl⟩
  refine ⟨?_, stream h0 h8, ?_⟩
  · obtain ⟨past', h2⟩ := h1.same (0 + c0.length) u0 past (by omega)
    exact stream (h0.trans h2) (by rw [List.length_append]; have := h1.whole; omega)
  · have aligned := metadata_aligns (rules := rules) (shared := shared) window .start .empty (0 + w.length)
    have begin : Goes (format rules shared) 0 .empty .start (w ++ emptyMetadata (0 + w.length)) .empty (.header window .start) :=
      .step hw aligned.1
    obtain ⟨past', h2⟩ := h1.same (0 + (w ++ emptyMetadata (0 + w.length)).length) .empty .start (by
      rw [List.length_append]; have := aligned.2; omega)
    have := begin.trans h2
    rw [Nat.zero_add, ByteArray.empty_append] at this
    refine stream this ?_
    have a := aligned.2
    have b := h1.whole
    rw [List.length_append, List.length_append]
    rw [Nat.zero_add] at a
    omega

end Compression.Brotli
