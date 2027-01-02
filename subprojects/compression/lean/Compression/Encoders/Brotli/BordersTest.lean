import Compression.Brotli.Header
import Compression.Encoders.Brotli.Stream

/-!
# The borders of what Brotli's encoder writes

What an encoder writes has to be read as it is meant, so what is expected here comes from the tables and formulas of RFC 7932: each code of a length with its first length and its last one, and each form of a header where another one begins. What
the encoder chooses among the many streams of a text is in `Compression.Encoders.BrotliTest`.
-/

namespace Compression.Encoders.Brotli.BordersTest

/-- spec 062 FR17: the codes of the lengths (§5), each for its first length, one in the middle and the last one that its extra bits reach, behind which the next code begins. -/
theorem codes_of_lengths :
    let holds (rows : Array (Nat × Nat)) (code : Nat → Nat) := (List.range rows.size).all fun i =>
      let (first, bits) := rows[i]!
      code first == i && code (first + 2 ^ bits / 2) == i && code (first + 2 ^ bits - 1) == i
    holds Gen.Brotli.insertLengths insertCode = true ∧ holds Gen.Brotli.copyLengths copyCode = true := by
  decide +kernel

/-- spec 062 FR17: the symbol of two such codes is one from which the table of §5 gives both again, and it is among the first 128, whose "distance code is implicit zero" (§10), when the last distance is meant and those have the lengths. -/
theorem symbols_of_two_lengths : ∀ insert ∈ List.range 24, ∀ copy ∈ List.range 24, ∀ usesLast ∈ [false, true],
    Compression.Brotli.lengthCodes (combine insert copy usesLast) = (insert, copy) ∧
    decide (combine insert copy usesLast < Gen.Brotli.implicitDistances) = (usesLast && decide (insert < 8) && decide (copy < 16)) := by
  decide +kernel

/-- spec 062 FR17: the symbol and the extra bits of a distance are those from which the formulas of §4 give it, for each NPOSTFIX, with no direct distances, some and the most; a direct distance is its own symbol. The encoder reads the distance from them again. What
it has for a distance is 15 more, behind the 16 codes that stand for one of before, which are their own symbols. -/
def symbols_of_distances : Bool :=
  [0, 1, 2, 3].all fun npostfix => [0, 3, 15].all fun n =>
    let p : DistanceParams := { npostfix, ndirect := n * 2 ^ npostfix }
    let last := p.alphabet - 1
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 60, 61, 100, 119, 120, 121, 122, 1000, 65535, 65536, 4194288].all fun distance =>
      let c := Command.of p 3 4 4 (distance + 15)
      c.distanceCode p == distance + 15 &&
        if distance ≤ p.ndirect then c.distance == distance + 15 && c.extraBits == 0 && c.extra == 0
        else Gen.Brotli.distance npostfix p.ndirect c.distance c.extra == distance && c.extraBits == Gen.Brotli.ndistbits npostfix p.ndirect c.distance && c.extra < 2 ^ c.extraBits) &&
    ((List.range 16).all fun code => (Command.of p 3 4 4 code).distance == code && (Command.of p 3 4 4 code).distanceCode p == code) &&
    -- The largest distance of the alphabet: its last symbol, whose extra bits are all 1.
    p.most == Gen.Brotli.distance npostfix p.ndirect last (2 ^ Gen.Brotli.ndistbits npostfix p.ndirect last - 1)

#guard symbols_of_distances

/-- spec 062 FR17: the context of a distance is 0, 1 or 2 for a copy of 2, 3 or 4 bytes, and 3 for a longer one (§7.2), however many literals come before it. -/
theorem contexts_of_distances : ∀ insert ∈ Gen.Brotli.insertLengths.toList, ∀ copy ∈ Gen.Brotli.copyLengths.toList, ∀ code ∈ [0, 20],
    (Command.of {} insert.1 copy.1 copy.1 code).distanceContext = min (copy.1 - 2) 3 := by
  decide +kernel

/-! ## What the decoder reads of a header -/

/-- What a reader makes of some fields, and whether it takes all of their bits and no more. -/
def readAll {α : Type} (r : Compression.Reader Compression.Brotli.Error α) (fields : List Field) : Option α :=
  let b := sendAll {} (fields ++ [(0x55, 8)])
  match r b.windup.bytes 0 with
  | .ok a pos => if pos + 8 = 8 * b.bytes.size + b.valid then some a else none
  | _ => none

/-- spec 062 FR17: how many types or codes there are, from 1 to 256, as the variable-length code of §9.2 has it. -/
def numbers_of_types : Bool := (List.range 256).all fun n => readAll Compression.Brotli.readCount (countFields (n + 1)) == some (n + 1)

#guard numbers_of_types

/-- spec 062 FR17: the beginning of a meta-block that is the last one or not, with as few nibbles for its length as the text allows (§9.2): four up to 2¹⁶ bytes, five up to 2²⁰, and six up to 2²⁴. -/
def beginnings_of_meta_blocks : Bool :=
  [1, 2, 3, 32768, 32769, 65535, 65536, 65537, 2 ^ 20 - 1, 2 ^ 20, 2 ^ 20 + 1, 2 ^ 23, 2 ^ 24].all fun size => [false, true].all fun isLast =>
    readAll Compression.Brotli.readKind (kindFields isLast size) == some (.compressed isLast size) &&
      (kindFields isLast size).any (· == (size - 1, if size ≤ 2 ^ 16 then 16 else if size ≤ 2 ^ 20 then 20 else 24))

#guard beginnings_of_meta_blocks

/-- spec 062 FR17: a meta-block that is stored has its bytes at the next byte boundary, and the last one an empty one behind it, "An uncompressed meta-block cannot be the last meta-block" (§2): what was written before stays. -/
def stored_meta_blocks : Bool :=
  [1, 2, 7, 300].all fun size => [false, true].all fun isLast => [0, 3, 7].all fun before =>
    let bytes : ByteArray := ⟨(Array.range size).map (·.toUInt8)⟩
    let b := storeUncompressed (Zlib.Bits.send {} 0 before) bytes isLast
    b.valid == 0 && match Compression.Brotli.readKind b.bytes before with
      | .ok (.uncompressed n) pos => n == size && pos % 8 == 0 && b.bytes.extract (pos / 8) (pos / 8 + size) == bytes &&
          b.bytes.size == pos / 8 + size + isLast.toNat && (!isLast || match Compression.Brotli.readKind b.bytes (pos + 8 * size) with | .ok .none _ => true | _ => false)
      | _ => false

#guard stored_meta_blocks

/-- spec 062 FR17: the code of a block's length is the one of the table in §6 in whose range it is. -/
theorem codes_of_block_lengths : (List.range 26).all (fun i =>
    let (first, bits) := Gen.Brotli.blockCounts[i]!
    lengthSymbol first == i && lengthSymbol (first + 2 ^ bits - 1) == i) = true := by
  decide +kernel

/-- Some blocks as a category says them, one symbol after the other: whether the decoder is in the same block at each of them. -/
def readsBlocks (b : Blocks) : Bool := (switchesOf b).any fun (switches, fields) =>
  match readAll Compression.Brotli.readTypes fields with
  | none => false
  | some (types, block) =>
    let start : Category := { switches, codes := #[], walk := b.walk }
    types.count == b.types && ((List.range (b.blocks.map (·.2)).sum).foldl (fun state _ => state.bind fun (c, block) =>
      let (fields, c) := c.next
      match readAll (types.next .standard block) fields with
      | some block => if block.type = c.walk.type then some (c, { block with left := block.left - 1 }) else none
      | none => none) (some (start, block))).isSome

/-- spec 062 FR17: blocks of one type, which say nothing; of the type before, which has the symbol 0, of the next one, which has 1, and of others; of a symbol each; and as many types as there can be, 256 (§2, §6). For one type more there is no header. -/
def blocks_of_types : Bool :=
  [[(0, 5)], [(0, 1), (1, 1)], [(0, 3), (1, 4), (0, 2), (1, 9), (2, 1), (1, 1), (0, 30), (2, 2)], [(0, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (0, 1)], [(0, 200), (1, 5), (2, 41), (3, 1), (1, 176), (3, 177)]].all
      (fun blocks => readsBlocks { types := (blocks.map (·.1)).foldl max 0 + 1, blocks }) &&
    readsBlocks { types := 256, blocks := (List.range 256).map (·, 1) ++ [(3, 2), (255, 1), (3, 1)] } && (switchesOf { types := 257, blocks := (List.range 257).map (·, 1) }).isNone &&
    (switchesOf { types := 1, blocks := [(0, 5)] }).any fun (switches, fields) => switches.isNone && fields == [(0, 1)]

#guard blocks_of_types

/-- spec 062 FR17: a context map is read as it is (§7.3): of one code, of two, with runs of zeros as long as a symbol says them and one longer, and of 256 codes. For one code more there is no map. -/
def context_maps : Bool :=
  let holds (map : List Nat) := let codes := map.foldl max 0 + 1
    (mapFields map codes).any fun fields => readAll (Compression.Brotli.readContextMap .standard map.length) fields == some (codes, map.toArray)
  holds (List.replicate 64 0) && holds [0, 1, 0, 1] && holds [0, 0, 0, 1] && holds [1, 0, 0, 0, 0, 1, 2, 2] && holds (List.range 64) && holds (List.range 256) && (mapFields (List.range 257) 257).isNone &&
    [1, 2, 3, 4, 7, 8, 63, 64, 127, 128, 129, 191, 254, 255, 256, 300].all fun zeros => holds ([0, 1] ++ List.replicate zeros 1 ++ [0, 2]) && holds (List.replicate zeros 0 ++ [1, 2, 1])

#guard context_maps

/-- spec 062 FR17: what describes a prefix code is read as the code of these lengths, for alphabets of several sizes: one of up to four symbols is a simple one (§3.4), and others are complex (§3.5), with lengths and zeros one by one and in runs. -/
def descriptions_of_codes : Bool :=
  let holds (size : Nat) (counts : List Nat) := (codingOf (counts ++ List.replicate (size - counts.length) 0).toArray size).any fun c =>
    (readAll (Compression.Brotli.readCode { size }) c.fields).any fun code => (List.range size).all fun s =>
      let (value, bits) := c.codes[s]!
      (counts.getD s 0 == 0 || (readAll code.read [(value, bits)]) == some s) && (c.codes.size == size)
  [1, 2, 3, 4, 5, 26, 50, 51, 64, 256, 704].all fun size =>
    holds size (List.replicate size 1) && holds size [1] && holds size (List.replicate (size - 1) 0 ++ [3]) &&
      [[1, 1], [5, 2, 1], [5, 2, 1, 1], [3, 3, 3, 3], [1, 2, 4, 8, 16], [9, 0, 0, 0, 9, 9, 9, 9], List.replicate 12 1 ++ List.replicate 11 0 ++ [7, 7, 7], List.replicate 7 1 ++ List.replicate 4 9].all fun counts => size < counts.length || holds size counts

#guard descriptions_of_codes

end Compression.Encoders.Brotli.BordersTest
