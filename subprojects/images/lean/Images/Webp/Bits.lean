import Compression.Bytes

/-!
# Bits and prefix codes of WebP's lossless format (RFC 9649 §3.2, §3.7)

"The bytes are read in the natural order of the stream containing them, and bits of each byte are read in least-significant-bit-first order. When multiple bits are read at the same time, the integer is constructed from the original data in
the original order. The most significant bits of the returned integer are also the most significant bits of the original data." (§3.2)

"Most of the data is coded using a canonical prefix code [Huffman]. Hence, the codes are transmitted by sending the _prefix code lengths_, as opposed to the actual _prefix codes_." (§3.7.1) The codes from these lengths are those of
RFC 1951 §3.2.2, whose bits begin with the highest one.
-/

namespace Images.Webp

/-- What makes an image of the lossless format none. -/
inductive Wrong where
  /-- The data end before the image does. -/
  | end
  /-- The first byte is not the signature (§3.4). -/
  | signature
  /-- "The version_number is a 3-bit code that MUST be set to 0. Any other value MUST be treated as an error." (§3.4) -/
  | version (number : Nat)
  /-- "Each transform is allowed to be used only once." (§3.5) -/
  | transformTwice
  /-- "The range of allowed values for color_cache_code_bits is [1..11]. Compliant decoders MUST indicate a corrupted bitstream for other values." (§3.6.2.3) -/
  | cacheBits (bits : Nat)
  /-- "The described tree must be a complete binary tree." (§3.7.2.1) -/
  | tree
  /-- "If max_symbol is larger than the size of the alphabet for the symbol type, the bitstream is invalid." (§3.7.2.1.2) -/
  | maxSymbol
  /-- A run of code lengths goes on behind the last symbol of the alphabet. The text says nothing of it. -/
  | lengths
  /-- Pixels are to be copied from before the first one, or more of them than are left. The text says nothing of it. -/
  | copy
deriving Repr, DecidableEq

/-- Where somebody who reads bits is. -/
structure Bits where
  data : ByteArray
  /-- How many bits are behind it. -/
  pos : Nat := 0
  /-- Where the data end, in bits. -/
  stop : Nat := 8 * data.size
deriving Inhabited

/-- What reads, and what it gives. -/
abbrev R := EStateM Wrong Bits

/-- The bits from here on, the next one first, as many as there are, but 32 at least where the data go on so far. Behind the end they are 0. -/
@[inline] def Bits.next (b : Bits) : UInt64 :=
  let i := b.pos / 8
  let at_ (k : Nat) : UInt64 := if h : i + k < b.data.size then b.data[i + k].toUInt64 else 0
  (at_ 0 ||| at_ 1 <<< 8 ||| at_ 2 <<< 16 ||| at_ 3 <<< 24 ||| at_ 4 <<< 32) >>> (b.pos % 8).toUInt64

/-- `ReadBits(n)`, for up to 32 bits. -/
@[inline] def readBits (n : Nat) : R Nat := fun b =>
  if b.pos + n ≤ b.stop then .ok (b.next &&& (1 <<< n.toUInt64 - 1)).toNat { b with pos := b.pos + n } else .error .end b

/-! ## Prefix codes -/

/-- How many bits the table of a code has at most: a longer code is found by its length. -/
def mostRootBits : Nat := 8

/-- A prefix code for reading. -/
structure Code where
  /-- What the next bits begin with, for each value that as many of them have as the table is for: a bit that says that it is there, 16 times the symbol, and the length of its code. It is 0 where the code is longer. -/
  root : Array UInt32
  mask : UInt64
  /-- The symbols in the order of their codes: the shorter codes first, and those of one length by their symbols. -/
  symbols : Array UInt32
  /-- For each length from 0 on the first code, how many codes there are, and where their symbols begin. -/
  first : Array Nat
  count : Array Nat
  place : Array Nat
deriving Inhabited

/-- The bits of a code in the other order, for a code begins with its highest bit and a byte with its lowest one. -/
def reversed (bits code : Nat) : Nat := (List.range bits).foldl (fun out i => if code.testBit i then out + 2 ^ (bits - 1 - i) else out) 0

-- From https://github.com/webmproject/libwebp/blob/v1.6.0/src/utils/huffman_utils.c#L137-L146
/-- A code from the lengths of its codes, which are 15 at most, if they are the leaves of a complete tree. "A single leaf node is considered a complete binary tree", and "no bits are consumed when that single leaf node tree is used"
(§3.7.2.1). -/
def Code.of? (lengths : Array Nat) : Option Code :=
  let count := lengths.foldl (fun count l => if l = 0 then count else count.modify l (· + 1)) (Array.replicate 16 0)
  let used := count.foldl (· + ·) 0
  -- The first code of each length, and where its symbols begin.
  let (first, place, _, _) := (List.range 15).foldl (init := (#[0], #[0], 0, 0)) fun (first, place, code, at_) k =>
    let code := (code + count[k]!) * 2
    (first.push code, place.push at_, code, at_ + count[k + 1]!)
  let (symbols, _) := lengths.zipIdx.foldl (init := (Array.replicate used (0 : UInt32), place)) fun (symbols, next) (l, s) =>
    if l = 0 then (symbols, next) else (symbols.set! next[l]! s.toUInt32, next.modify l (· + 1))
  let entry (symbol : UInt32) (length : Nat) : UInt32 := (0x80000000 : UInt32) ||| symbol <<< 4 ||| length.toUInt32
  if used = 1 then some { root := #[entry symbols[0]! 0], mask := 0, symbols, first, count, place }
  else if (List.range 15).foldl (fun sum k => sum + count[k + 1]! * 2 ^ (14 - k)) 0 ≠ 2 ^ 15 then none
  else
    let rootBits := min mostRootBits ((List.range 16).foldl (fun most l => if count[l]! = 0 then most else l) 0)
    let root := (List.range rootBits).foldl (init := Array.replicate (2 ^ rootBits) (0 : UInt32)) fun root k =>
      let l := k + 1
      Nat.fold count[l]! (init := root) fun i _ root =>
        let own := entry symbols[place[l]! + i]! l
        let low := reversed l (first[l]! + i)
        Nat.fold (2 ^ (rootBits - l)) (init := root) fun high _ root => root.set! (low + high * 2 ^ l) own
    some { root, mask := 1 <<< rootBits.toUInt64 - 1, symbols, first, count, place }

/-- A code that is longer than the table: one bit more at a time, until there is one of that length. -/
def Code.readLong (c : Code) (bits : UInt64) : (fuel length code : Nat) → R Nat
  | 0, _, _ => throw .end
  | fuel + 1, length, code => do
    let code := 2 * code + ((bits >>> length.toUInt64) &&& 1).toNat
    let length := length + 1
    let first := c.first[length]!
    if first ≤ code && code - first < c.count[length]! then
      let b ← get
      if b.pos + length ≤ b.stop then
        set { b with pos := b.pos + length }
        return c.symbols[c.place[length]! + (code - first)]!.toNat
      else throw .end
    else c.readLong bits fuel length code

/-- Read a symbol. -/
@[inline] def Code.read (c : Code) : R Nat := fun b =>
  let bits := b.next
  let entry := c.root[(bits &&& c.mask).toNat]!
  if entry = 0 then c.readLong bits 15 0 0 b
  else
    let length := (entry &&& 15).toNat
    if b.pos + length ≤ b.stop then .ok ((entry &&& 0x7fffffff) >>> 4).toNat { b with pos := b.pos + length } else .error .end b

end Images.Webp
