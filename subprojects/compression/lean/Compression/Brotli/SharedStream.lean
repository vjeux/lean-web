import Compression.Brotli.Header
import Compression.Brotli.Shared

/-!
# How a shared dictionary is written down (RFC 9841 §4, §5)

"The shared dictionary stream encodes a custom dictionary for brotli, including custom words and/or custom transformations. A
shared dictionary may appear as a standalone or as contents of a resource in a framing format container" (§5). All of it is made of
whole bytes, so a position here is a number of bytes.
-/

namespace Compression.Brotli.SharedStream

/-- What makes some bytes no such stream (RFC 9841 §4, §5): where a stream "must be considered as invalid", or a value is not what it
must be. -/
inductive Error where
  /-- The bytes end before the stream does. -/
  | tooShort
  /-- "2 bytes: File signature in hexadecimal format (bytes 91 and 0)" (§5). -/
  | signature
  /-- "The maximum allowed amount of bits to read is 63 bits; if the 9th byte is present and has its MSB set, then the stream must be
  considered as invalid" (§4). -/
  | varint
  /-- "The maximum allowed value is the maximum possible sliding window size of brotli or large window brotli" (§5). -/
  | bytesTooLong
  /-- NUM_CUSTOM_WORD_LISTS and NUM_CUSTOM_TRANSFORM_LISTS: "May have a value in range 0 to 64" (§5). -/
  | tooManyLists
  /-- SIZE_BITS_BY_LENGTH: "The max allowed length value is 15 bits" (§5). -/
  | sizeBits
  /-- "The 0 entry must be present and must be the last byte of the PREFIX_SUFFIX_LENGTH bytes of prefix/suffix data, else the stream
  must be rejected as invalid", and NUM_PREFIX_SUFFIX "must be in range 1..256" (§5). -/
  | stringlets
  /-- "Index of prefix in prefix/suffix data; must be less than NUM_PREFIX_SUFFIX", and the same for the suffix (§5). -/
  | stringletIndex
  /-- "Operation index; must be an index in the table of operations listed in Section 3.1.1" (§5). -/
  | operation
  /-- "If the transform does not have type ShiftFirst or ShiftAll, the value must be 0" (§5). -/
  | parameter
  /-- NUM_DICTIONARIES: "May have a value in range 1 to 64" (§5). -/
  | dictionaries
  /-- An index into the lists of words or of transformations that is above their number (§5). -/
  | listIndex
  /-- CONTEXT_ENABLED is neither 0 nor 1 (§5). -/
  | contextEnabled
  /-- An index "into the DICTIONARY_MAP" that has no entry there (§5). -/
  | contextMap
  /-- Something follows the stream where it is to be all. -/
  | extraData
deriving Repr, DecidableEq

/-- A reader of whole bytes from a place on: what it finds, and the place behind it. -/
abbrev Bytes (α : Type) := StateT Nat (Except Error) α

/-- `count` bytes. -/
def take (data : ByteArray) (count : Nat) : Bytes ByteArray := fun i =>
  if i + count ≤ data.size then .ok (data.extract i (i + count), i + count) else .error .tooShort

/-- A number in `count` bytes: "All multi-byte numbers in the format described here are unsigned and stored with the least
significant byte first (at the lower memory address)" (§1.5). -/
def number (data : ByteArray) (count : Nat) : Bytes Nat := do return bytesFrom (← take data count) 0 count

/-- "A varint is encoded in base 128 in one or more bytes as follows:" "where the "x" bits of the first byte are the LSBs of the
value and the "x" bits of the last byte are the MSBs of the value. The last byte must have its MSB set to 0 and all other bytes
must have their MSBs set to 1 to indicate there is a next byte" (§4). `left` bytes may follow. -/
def varintFrom (data : ByteArray) : (left : Nat) → Bytes Nat
  | 0 => throw .varint
  | left + 1 => do
    let b ← number data 1
    if b < 128 then return b
    else return b % 128 + 128 * (← varintFrom data left)

/-- A varint has nine bytes at most (§4). -/
def varint (data : ByteArray) (most : Nat := Gen.Brotli.Shared.varintBytes) : Bytes Nat := varintFrom data most

/-! ## Lists of words and of transformations (§5) -/

/-- "NUM_CUSTOM_WORD_LISTS times a word list with the following format for each word list: 28 bytes: SIZE_BITS_BY_LENGTH. An array of
28 unsigned 8-bit integers, indexed by word lengths 4 to 31" and "N bytes: Words dictionary data, where N is OFFSETS_BY_LENGTH[31] +
(SIZE_BITS_BY_LENGTH[31] ? (31 << SIZE_BITS_BY_LENGTH[31]) : 0), with all the words of shortest length first, then all words of the
next length, and so on, where there are either 0 or a positive power of two number of words for each length" (§5). -/
def wordList (data : ByteArray) : Bytes Words := do
  let sizeBits := (← take data Gen.Brotli.Shared.wordLengths).data.map UInt8.toNat
  if sizeBits.any (Gen.Brotli.Shared.mostSizeBits < ·) then throw .sizeBits
  let last := Gen.Brotli.Shared.leastWord + Gen.Brotli.Shared.wordLengths
  return .custom sizeBits (← take data (offsetByLength sizeBits last))

/-- The stringlets in some bytes, which are all of them: "NUM_PREFIX_SUFFIX times: Prefix/suffix stringlet. NUM_PREFIX_SUFFIX is the
number of stringlets parsed and must be in range 1..256" (§5), each with

* "1 byte: STRING_LENGTH. The length of the entry contents. 0 for the last (terminating) entry of the transform list. For other
  entries, STRING_LENGTH must be in range 1..255" and
* "STRING_LENGTH bytes: Contents of the prefix/suffix" (§5).

`fuel` is more than there are bytes. -/
def stringlets : (fuel : Nat) → (bytes : List UInt8) → Option (List (List UInt8))
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, length :: bytes =>
    if length = 0 then if bytes = [] then some [[]] else none
    else if bytes.length < length.toNat then none
    else do return bytes.take length.toNat :: (← stringlets fuel (bytes.drop length.toNat))

/-- "NUM_CUSTOM_TRANSFORM_LISTS times a transform list with the following format for each transform list:" (§5)

* "2 bytes: PREFIX_SUFFIX_LENGTH. The length of prefix/suffix data. Must be at least 1 because the list must always end with a
  zero-length stringlet even if it is empty", and the stringlets;
* "1 byte: NTRANSFORMS. Number of transformation triplets", and "NTRANSFORMS times the data for each transform listed below: 1 byte:
  Index of prefix in prefix/suffix data; must be less than NUM_PREFIX_SUFFIX. 1 byte: Index of suffix in prefix/suffix data; must be less
  than NUM_PREFIX_SUFFIX. 1 byte: Operation index; must be an index in the table of operations listed in Section 3.1.1", of which the last
  two are read the other way round here (`docs/spec-issues/brotli-transform-triplets.md`);
* "If and only if at least one transform has operation index ShiftFirst or ShiftAll, then NTRANSFORMS times the following: 2 bytes:
  Parameters for the transform. If the transform does not have type ShiftFirst or ShiftAll, the value must be 0. ShiftFirst and
  ShiftAll interpret these bytes as an unsigned 16-bit integer" (§5). -/
def transformList (data : ByteArray) : Bytes Transforms := do
  let length ← number data 2
  let some strings := stringlets (length + 1) (← take data length).data.toList | throw .stringlets
  if Gen.Brotli.Shared.mostStringlets < strings.length then throw .stringlets
  let count ← number data 1
  let triplets ← (List.range count).mapM fun _ => do return (← number data 1, ← number data 1, ← number data 1)
  let shifts (operation : Nat) := operation = Gen.Brotli.Shared.ShiftFirst || operation = Gen.Brotli.Shared.ShiftAll
  let parameters ← (if triplets.any fun (_, operation, _) => shifts operation then (List.range count).mapM fun _ => number data 2
    else pure (List.replicate count 0) : Bytes (List Nat))
  let all ← (triplets.zip parameters).mapM fun ((pre, operation, post), parameter) => do
    let some pre := strings[pre]? | throw .stringletIndex
    let some post := strings[post]? | throw .stringletIndex
    if Gen.Brotli.Shared.operationCount ≤ operation then throw .operation
    if !shifts operation && parameter ≠ 0 then throw .parameter
    return { pre, operation, parameter, post }
  return .custom all.toArray

/-! ## The stream (§5) -/

/-- A list by its index: "1 byte: Index into a custom word list or value NUM_CUSTOM_WORD_LISTS to indicate using the brotli [RFC7932] built-in
default word list", and "1 byte: Index into a custom transform list or value NUM_CUSTOM_TRANSFORM_LISTS to indicate using the brotli
[RFC7932] built-in default transform list" (§5). -/
def listAt {α : Type} (lists : List α) (builtIn : α) (i : Nat) : Bytes α :=
  match (lists ++ [builtIn])[i]? with
  | some list => pure list
  | none => throw .listIndex

/-- What follows the lists of words and transformations when there is one: "If NUM_CUSTOM_WORD_LISTS > 0 or
NUM_CUSTOM_TRANSFORM_LISTS > 0 (else implicitly NUM_DICTIONARIES is 1 and points to the brotli built-in and there is no context
map):" (§5)

* "1 byte: NUM_DICTIONARIES. May have a value in range 1 to 64", and "NUM_DICTIONARIES times the DICTIONARY_MAP, which contains:"
  two indices of a byte each;
* "1 byte: CONTEXT_ENABLED. If 0, there is no context map. If 1, a context map used to select the dictionary is encoded as below. If
  CONTEXT_ENABLED is 1, there is a context map for the 64 brotli [RFC7932] literals contexts: 64 bytes: CONTEXT_MAP. Index into the
  DICTIONARY_MAP for the first dictionary to use for this context" (§5). -/
def dictionaries (data : ByteArray) (words : List Words) (transforms : List Transforms) :
    Bytes (List Static × Option (Array Nat)) := do
  let count ← number data 1
  if count = 0 || Gen.Brotli.Shared.mostDictionaries < count then throw .dictionaries
  let all ← (List.range count).mapM fun _ => do
    let words ← listAt words .builtIn (← number data 1)
    return { words, transforms := ← listAt transforms .builtIn (← number data 1) }
  match ← number data 1 with
  | 0 => return (all, none)
  | 1 =>
    let contexts := (← take data Gen.Brotli.literalContexts).data.map UInt8.toNat
    if contexts.any (count ≤ ·) then throw .contextMap
    return (all, some contexts)
  | _ => throw .contextEnabled

/-- "A compliant shared brotli dictionary stream must have the following format: 2 bytes: File signature in hexadecimal format (bytes
91 and 0). varint: LZ77_DICTIONARY_LENGTH. The number of bytes for an LZ77 dictionary, or 0 if there is none." "LZ77_DICTIONARY_LENGTH
bytes: Contents of the LZ77 dictionary. 1 byte: NUM_CUSTOM_WORD_LISTS", the lists, "1 byte: NUM_CUSTOM_TRANSFORM_LISTS", and the
lists of these (§5). -/
def stream (data : ByteArray) (rules : DictionaryStream := {}) : Bytes Shared := do
  if (← take data 2).data.toList ≠ Gen.Brotli.Shared.dictionarySignature then throw .signature
  let length ← varint data rules.varintBytes
  if rules.bytes < length then throw .bytesTooLong
  let bytes ← take data length
  let count ← number data 1
  if Gen.Brotli.Shared.mostWordLists < count then throw .tooManyLists
  let words ← (List.range count).mapM fun _ => wordList data
  let count ← number data 1
  if Gen.Brotli.Shared.mostTransformLists < count then throw .tooManyLists
  let transforms ← (List.range count).mapM fun _ => transformList data
  if words = [] && transforms = [] then return { bytes }
  let (dictionaries, contexts) ← dictionaries data words transforms
  return { bytes, dictionaries, contexts }

/-- The shared dictionary that some bytes are, all of them if the rules say so. -/
def read (data : ByteArray) (rules : DictionaryStream := {}) : Except Error Shared := do
  let (shared, used) ← (stream data rules).run 0
  if rules.isAll && used ≠ data.size then throw .extraData
  return shared

/-! ## Writing one -/

/-- "A varint is encoded in base 128 in one or more bytes" (§4). -/
def writeVarint (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: writeVarint (n / 128)

theorem bind_ok {α β : Type} {r : Bytes α} {f : α → Bytes β} {i j : Nat} {a : α} (h : r i = .ok (a, j)) :
    (r >>= f) i = f a j := by
  show (r i >>= fun (a, j) => f a j) = _
  rw [h]
  rfl

/-- One byte is a number by itself. -/
theorem number_one (before after : List UInt8) (b : UInt8) :
    number (before ++ b :: after).toByteArray 1 before.length = .ok (b.toNat, before.length + 1) := by
  have size : (before ++ b :: after).toByteArray.size = before.length + 1 + after.length := by
    rw [List.size_toByteArray, List.length_append, List.length_cons]; omega
  have own : (before ++ b :: after).toByteArray.extract before.length (before.length + 1) = [b].toByteArray := by
    refine ByteArray.ext_getElem (by rw [ByteArray.size_extract, size, List.size_toByteArray]; simp only [List.length_singleton]
                                     omega) fun i hi hi' => ?_
    rw [ByteArray.size_extract, size] at hi
    have : i = 0 := by omega
    subst this
    rw [ByteArray.getElem_extract, List.getElem_toByteArray, List.getElem_toByteArray, List.getElem_append_right (by omega)]
    simp
  have hs : before.length + 1 ≤ (before ++ b :: after).toByteArray.size := by omega
  refine (bind_ok (r := take _ 1) (j := before.length + 1) (a := [b].toByteArray) ?_).trans ?_
  · unfold take
    rw [ite_eq_left hs, own]
  · show Except.ok ([b].toByteArray[0]!.toNat + 256 * 0, _) = _
    rw [getElem!_pos [b].toByteArray 0 (by rw [List.size_toByteArray]; exact Nat.one_pos), List.getElem_toByteArray]
    rfl

/-- spec 062 FR3, FR9: a varint is read as the number that was written, whatever is before and behind it: with 9 bytes, one of up to
63 bits. -/
theorem varint_written (left n : Nat) (before after : List UInt8) (h : n < 128 ^ left) (h0 : 0 < left) :
    varintFrom (before ++ (writeVarint n ++ after)).toByteArray left before.length =
      .ok (n, before.length + (writeVarint n).length) := by
  induction left generalizing n before with
  | zero => omega
  | succ left ih =>
    unfold writeVarint
    split
    · next hn =>
      have value : n.toUInt8.toNat = n := by rw [Nat.toUInt8, UInt8.toNat_ofNat']; omega
      rw [varintFrom]
      refine (bind_ok (number_one before after n.toUInt8)).trans ?_
      rw [value, ite_eq_left hn]
      rfl
    · next hn =>
      have value : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 := by rw [Nat.toUInt8, UInt8.toNat_ofNat']; omega
      have hl : 0 < left := by
        rcases Nat.eq_zero_or_pos left with h0 | h0
        · subst h0; rw [Nat.zero_add, Nat.pow_one] at h; exact absurd h hn
        · exact h0
      have next := ih (n / 128) (before ++ [(n % 128 + 128).toUInt8]) (by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rwa [Nat.pow_succ] at h) hl
      rw [List.append_assoc, List.length_append, List.length_singleton] at next
      rw [varintFrom]
      refine (bind_ok (number_one before (writeVarint (n / 128) ++ after) (n % 128 + 128).toUInt8)).trans ?_
      rw [value, ite_eq_right (by omega)]
      refine (bind_ok next).trans ?_
      rw [List.length_cons]
      show Except.ok _ = Except.ok _
      congr 2
      · omega
      · omega

/-- What is written of a list of words. -/
def writeWords : Words → List UInt8
  | .builtIn => []
  | .custom sizeBits data => sizeBits.toList.map Nat.toUInt8 ++ data.data.toList

/-- What is written of a list of transformations: each has its own prefix and suffix, and the empty one is the last stringlet. -/
def writeTransforms : Transforms → List UInt8
  | .builtIn => []
  | .custom transforms =>
    let strings := (transforms.toList.flatMap fun t => [t.pre, t.post]).filter (· ≠ [])
    let bytes := strings.flatMap (fun s => s.length.toUInt8 :: s) ++ [0]
    let place (s : List UInt8) := (strings ++ [[]]).idxOf s
    let shifts := transforms.any fun t =>
      t.operation = Gen.Brotli.Shared.ShiftFirst || t.operation = Gen.Brotli.Shared.ShiftAll
    [bytes.length.toUInt8, (bytes.length / 256).toUInt8] ++ bytes ++ [transforms.size.toUInt8] ++
      transforms.toList.flatMap (fun t => [(place t.pre).toUInt8, t.operation.toUInt8, (place t.post).toUInt8]) ++
      if shifts then transforms.toList.flatMap fun t => [t.parameter.toUInt8, (t.parameter / 256).toUInt8] else []

/-- A shared dictionary as a stream: each dictionary has lists of its own, unless they are the built-in ones. -/
def write (s : Shared) : ByteArray :=
  let words := (s.dictionaries.map (·.words)).filter (· ≠ Words.builtIn)
  let transforms := (s.dictionaries.map (·.transforms)).filter (· ≠ Transforms.builtIn)
  let rest := if words = [] ∧ transforms = [] then [] else
    s.dictionaries.length.toUInt8 :: s.dictionaries.flatMap (fun d =>
      [((words ++ [Words.builtIn]).idxOf d.words).toUInt8, ((transforms ++ [Transforms.builtIn]).idxOf d.transforms).toUInt8]) ++
      match s.contexts with
      | none => [0]
      | some contexts => 1 :: contexts.toList.map Nat.toUInt8
  (Gen.Brotli.Shared.dictionarySignature ++ writeVarint s.bytes.size ++ s.bytes.data.toList ++ words.length.toUInt8 ::
    words.flatMap writeWords ++ transforms.length.toUInt8 :: transforms.flatMap writeTransforms ++ rest).toByteArray

end Compression.Brotli.SharedStream
