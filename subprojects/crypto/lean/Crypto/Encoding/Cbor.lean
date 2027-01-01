import Crypto.Basic.Bytes

/-!
# CBOR (RFC 8949)

Data items, the encodings that are well formed, and the two orders in which a map can be written so that a value has one encoding only (4.2.1 and 4.2.3). An item keeps how it was written as far as the text lets that vary, so
that whoever needs the deterministic form can ask whether it is one: `Item` is the value, and `encode` writes it in its preferred form.
-/

namespace Crypto.Encoding.Cbor

/-- A data item of "the generic data model" (RFC 8949, 2): "an integer in the range -2^(64)..2^(64)-1 inclusive", "a simple value, identified by a number between 0 and 255", "a floating-point value […] representable by IEEE
754 binary64", "a sequence of zero or more bytes", "Unicode code points", "data items", "a mapping […] from zero or more data items", and "a tagged data item". A number with a point is the bits of a binary64, and
how many bytes it was written with, 2, 4 or 8, which counts for CTAP2 alone (Client to Authenticator Protocol 2.2, 8, message encoding). -/
inductive Item where
  | integer (own : Int)
  | bytes (own : ByteArray)
  | text (own : String)
  | array (own : List Item)
  | map (own : List (Item × Item))
  | tagged (number : Nat) (own : Item)
  | simple (own : Nat)
  | float (bits : UInt64) (written : Nat := 8)
deriving Inhabited

/-- What a simple value stands for, where it stands for something: ""false", "true", "null", and "undefined" (simple values identified by 20..23" (RFC 8949, 2.1, and 3.3, table 4). -/
def meaning? (own : Nat) : Option String := if own < 20 then none else ["false", "true", "null", "undefined"][own - 20]?

/-- The boolean that an item is. -/
def Item.bool? : Item → Option Bool
  | .simple own => if meaning? own = some "true" then some true else if meaning? own = some "false" then some false else none
  | _ => none

/-! ## Numbers with a point -/

/-- The binary64 of a binary16 or a binary32 with a field of `e` bits for its exponent and one of `m` bits for its fraction: the same value, and of one that is no number the same fraction with zeros behind it. -/
def widen (e m : Nat) (own : Nat) : UInt64 :=
  let sign := own >>> (e + m)
  let exponent := own >>> m % 2 ^ e
  let fraction := own % 2 ^ m
  let bias := 2 ^ (e - 1) - 1
  let (exponent, fraction) :=
    if exponent = 2 ^ e - 1 then (2047, fraction <<< (52 - m))
    else if exponent ≠ 0 then (exponent + 1023 - bias, fraction <<< (52 - m))
    else if fraction = 0 then (0, 0)
    -- A number below the least normal one is a normal one here: its first bit goes to the place before the point.
    else let first := fraction.log2; (first + 1024 - bias - m, (fraction <<< (52 - first)) % 2 ^ 52)
  (sign <<< 63 ||| exponent <<< 52 ||| fraction).toUInt64

/-- The narrower form that has the same value, if there is one. -/
def narrow? (e m : Nat) (own : UInt64) : Option Nat :=
  let n := own.toNat
  let (sign, exponent, fraction) := (n >>> 63, n >>> 52 % 2048, n % 2 ^ 52)
  let bias := 2 ^ (e - 1) - 1
  let found :=
    if exponent = 2047 then some ((2 ^ e - 1) <<< m ||| fraction >>> (52 - m))
    else if exponent + bias ≥ 1024 && exponent + bias < 1023 + 2 ^ e - 1 then some ((exponent + bias - 1023) <<< m ||| fraction >>> (52 - m))
    else if n % 2 ^ 63 = 0 then some 0
    else if exponent + bias < 1024 && 1023 < exponent + bias + m + 1 then some ((2 ^ 52 ||| fraction) >>> (52 - m + 1024 - bias - exponent))
    else none
  (found.map (sign <<< (e + m) ||| ·)).filter fun one => widen e m one == own

/-! ## Reading -/

/-- What a reader lets through. -/
structure Rule where
  /-- How many items can be around another one: an attack can "exhaust the stack depth by setting up deeply nested items" (RFC 8949, 10), and no text sets a limit (docs/open-points.md, RFC 8949, 10). -/
  mostDeep : Nat := 256

/-- The head of an item: "The initial byte of each encoded data item contains both information about the major type (the high-order 3 bits […]) and additional information (the low-order 5 bits)", which is the argument itself
below 24, says for 24 to 27 that it is "held in the following 1, 2, 4, or 8 bytes, respectively, in network byte order", is reserved for 28 to 30, "In the present version of CBOR, the encoded item is not well-formed", and
for 31 that no argument is there (RFC 8949, 3). The answer has the major type, the additional information, the argument, and what stands behind it. -/
def head : List UInt8 → Option (Nat × Nat × Nat × List UInt8)
  | [] => none
  | first :: rest =>
    let (major, info) := (first.toNat / 32, first.toNat % 32)
    if info < 24 then some (major, info, info, rest)
    else if info ≤ 27 then
      let size := 2 ^ (info - 24)
      if rest.length < size then none else some (major, info, (rest.take size).foldl (fun n b => 256 * n + b.toNat) 0, rest.drop size)
    else if info = 31 then some (major, 31, 0, rest) else none

/-- "The "break" stop code is encoded with major type 7 and additional information value 31" (RFC 8949, 3.2.1). -/
def stop : UInt8 := 0xFF

/-- The chunks of a string: "zero or more strings of the specified type ("chunks") that have definite lengths, and finished by the "break" stop code" (RFC 8949, 3.2.3). -/
def chunks (major : Nat) : (fuel : Nat) → List UInt8 → Option (List (List UInt8) × List UInt8)
  | 0, _ => none
  | fuel + 1, own => if own.head? == some stop then some ([], own.tail) else do
    let (of, info, size, rest) ← head own
    guard (of = major && info != 31 && size ≤ rest.length)
    let (more, rest') ← chunks major fuel (rest.drop size)
    return (rest.take size :: more, rest')

mutual
/-- One data item from the beginning of some bytes, with what stands behind it: `none` where they are not well formed, "it causes" nothing to be returned: "A decoder MUST NOT return a decoded data item when it encounters
input that is not a well-formed encoded CBOR data item" (RFC 8949, 3), or a text that is no UTF-8, which "is well-formed but invalid" (3.1), or the items are deeper in one another than `fuel` says. -/
def item (fuel : Nat) (own : List UInt8) : Option (Item × List UInt8) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (major, info, argument, rest) ← head own
    let isOpen := info = 31
    match major with
    -- "The value of the encoded item is the argument itself", and for the second "is -1 minus the argument" (RFC 8949, 3.1).
    | 0 => if isOpen then none else some (.integer argument, rest)
    | 1 => if isOpen then none else some (.integer (-1 - (argument : Int)), rest)
    | 2 =>
      if isOpen then do let (all, rest) ← chunks 2 (rest.length + 1) rest; return (.bytes ⟨all.flatten.toArray⟩, rest)
      else if rest.length < argument then none else some (.bytes ⟨(rest.take argument).toArray⟩, rest.drop argument)
    | 3 =>
      -- "If any definite-length text string inside an indefinite-length text string is invalid, the indefinite-length text string is invalid" (RFC 8949, 3.2.3): each chunk has whole characters.
      if isOpen then do
        let (all, rest) ← chunks 3 (rest.length + 1) rest
        let texts ← all.mapM fun one => String.fromUTF8? ⟨one.toArray⟩
        return (.text (String.join texts), rest)
      else if rest.length < argument then none else do return (.text (← String.fromUTF8? ⟨(rest.take argument).toArray⟩), rest.drop argument)
    | 4 => do let (all, rest) ← items fuel (if isOpen then none else some argument) (rest.length + 1) rest; return (.array all, rest)
    | 5 => do let (all, rest) ← pairs fuel (if isOpen then none else some argument) (rest.length + 1) rest; return (.map all, rest)
    | 6 => if isOpen then none else do let (inside, rest) ← item fuel rest; return (.tagged argument inside, rest)
    -- "An encoder MUST NOT issue two-byte sequences that start with 0xf8 (major type 7, additional information 24) and continue with a byte less than 0x20 […]. Such sequences are not well-formed" (RFC 8949, 3.3).
    | _ =>
      if info < 24 then some (.simple argument, rest)
      else if info = 24 then if argument < 32 then none else some (.simple argument, rest)
      else if info = 25 then some (.float (widen 5 10 argument) 2, rest)
      else if info = 26 then some (.float (widen 8 23 argument) 4, rest)
      else if info = 27 then some (.float argument.toUInt64 8, rest)
      else none
termination_by (fuel, 0, 0)

/-- The items of an array, so many of them or up to the "break" stop code (RFC 8949, 3.2.2). `most` is more than the bytes that are left, each item of which has one. -/
def items (fuel : Nat) (count : Option Nat) (most : Nat) (own : List UInt8) : Option (List Item × List UInt8) :=
  match most with
  | 0 => none
  | most + 1 => match count, own with
    | some 0, _ => some ([], own)
    | none, 0xFF :: rest => some ([], rest)
    | _, _ => do
      let (first, rest) ← item fuel own
      let (more, rest) ← items fuel (count.map (· - 1)) most rest
      return (first :: more, rest)
termination_by (fuel, 1, most)

/-- The pairs of a map: "each pair consisting of a key that is immediately followed by a value. […] a map that contains an odd number of items (no value data present after the last key data item) is not well-formed"
(RFC 8949, 3.1). -/
def pairs (fuel : Nat) (count : Option Nat) (most : Nat) (own : List UInt8) : Option (List (Item × Item) × List UInt8) :=
  match most with
  | 0 => none
  | most + 1 => match count, own with
    | some 0, _ => some ([], own)
    | none, 0xFF :: rest => some ([], rest)
    | _, _ => do
      let (key, rest) ← item fuel own
      let (value, rest) ← item fuel rest
      let (more, rest) ← pairs fuel (count.map (· - 1)) most rest
      return ((key, value) :: more, rest)
termination_by (fuel, 1, most)
end

/-! ## Writing -/

/-- The head of an item in its shortest form: "0 to 23 and -1 to -24 MUST be expressed in the same byte as the major type", up to 255 "only with an additional uint8_t", and so on (RFC 8949, 4.2.1). -/
def writeHead (major argument : Nat) : List UInt8 :=
  let first (info : Nat) : UInt8 := (32 * major + info).toUInt8
  if argument < 24 then [first argument]
  else if argument < 2 ^ 8 then first 24 :: (ofNatBE 1 argument).toList
  else if argument < 2 ^ 16 then first 25 :: (ofNatBE 2 argument).toList
  else if argument < 2 ^ 32 then first 26 :: (ofNatBE 4 argument).toList
  else first 27 :: (ofNatBE 8 argument).toList

/-- In which order the keys of a map stand. -/
inductive Order where
  /-- As they are. -/
  | given
  /-- "[S]orted in the bytewise lexicographic order of their deterministic encodings" (RFC 8949, 4.2.1). -/
  | bytewise
  /-- "If two keys have different lengths, the shorter one sorts earlier", and otherwise "the one with the lower value in (bytewise) lexical order" (RFC 8949, 4.2.3), which RFC 7049 called canonical. -/
  | lengthFirst
  /-- CTAP2's own: the major type first, then the length, then the bytes (Client to Authenticator Protocol 2.2, 8). It leaves the size of a number with a point as it was. -/
  | majorFirst
deriving DecidableEq, Repr

/-- Whether one string of bytes comes before another. -/
def isBefore : List UInt8 → List UInt8 → Bool
  | _, [] => false
  | [], _ => true
  | a :: as, b :: bs => a < b || a == b && isBefore as bs

def Order.isSorted (own : Order) (a b : List UInt8) : Bool := match own with
  | .given => true
  | .bytewise => !isBefore b a
  | .lengthFirst => a.length < b.length || a.length = b.length && !isBefore b a
  | .majorFirst =>
    let major (own : List UInt8) : UInt8 := (own.head?.getD 0) >>> 5
    major a < major b || major a = major b && (a.length < b.length || a.length = b.length && !isBefore b a)

mutual
/-- An item in its preferred form (RFC 8949, 4.1): the shortest heads, "Definite-length encoding", and "the shortest floating-point encoding that preserves the value being encoded". With one of the two orders for the keys of maps
that is "a deterministic encoding" (4.2). -/
def written (order : Order := .bytewise) : Item → List UInt8
  | .integer own => if 0 ≤ own then writeHead 0 own.toNat else writeHead 1 (-1 - own).toNat
  | .bytes own => writeHead 2 own.size ++ own.toList
  | .text own => writeHead 3 own.utf8ByteSize ++ own.toUTF8.toList
  | .array own => writeHead 4 own.length ++ writtenAll order own
  | .map own =>
    let pairs := writtenPairs order own
    writeHead 5 own.length ++ ((pairs.mergeSort fun a b => order.isSorted a.1 b.1).flatMap fun (key, value) => key ++ value)
  | .tagged number own => writeHead 6 number ++ written order own
  | .simple own => if own < 24 then writeHead 7 own else [0xF8, own.toUInt8]
  | .float own written => match if order = .majorFirst && written != 2 then none else narrow? 5 10 own, if order = .majorFirst && written = 8 then none else narrow? 8 23 own with
    | some half, _ => 0xF9 :: (ofNatBE 2 half).toList
    | none, some single => 0xFA :: (ofNatBE 4 single).toList
    | none, none => 0xFB :: (ofNatBE 8 own.toNat).toList
def writtenAll (order : Order) : List Item → List UInt8
  | [] => []
  | own :: more => written order own ++ writtenAll order more
def writtenPairs (order : Order) : List (Item × Item) → List (List UInt8 × List UInt8)
  | [] => []
  | (key, value) :: more => (written order key, written order value) :: writtenPairs order more
end

mutual
/-- Whether an item has an encoding: "An encoder MUST produce only well-formed encoded data items" (RFC 8949, 3), and the head of one has an argument below 2^64. Of the simple values "0..23" and "32..255" have one, for an encoder
"MUST NOT issue two-byte sequences that start with 0xf8 […] and continue with a byte less than 0x20" (RFC 8949, 3.3). -/
def Item.hasEncoding : Item → Bool
  | .integer own => -(2 ^ 64 : Int) ≤ own && own < 2 ^ 64
  | .simple own => own < 24 || 32 ≤ own && own < 256
  | .array own => haveEncodings own
  | .map own => pairsHaveEncodings own
  | .tagged number own => number < 2 ^ 64 && own.hasEncoding
  | _ => true
def haveEncodings : List Item → Bool
  | [] => true
  | own :: more => own.hasEncoding && haveEncodings more
def pairsHaveEncodings : List (Item × Item) → Bool
  | [] => true
  | (key, value) :: more => key.hasEncoding && value.hasEncoding && pairsHaveEncodings more
end

/-- The encoding of an item, or `none` for one that has none. -/
def encode (own : Item) (order : Order := .bytewise) : Option ByteArray := if own.hasEncoding then some ⟨(written order own).toArray⟩ else none

/-! ## Whole strings of bytes -/

mutual
/-- An item whose zeros have no sign, in arrays, maps and tags as well: "Within each of these groups, numeric values are distinct unless they are numerically equal (specifically, -0.0 is equal to 0.0)" (RFC 8949, 5.6.1). -/
def Item.unsigned : Item → Item
  | .array own => .array (unsignedAll own)
  | .map own => .map (unsignedPairs own)
  | .tagged number own => .tagged number own.unsigned
  | .float bits written => .float (if bits = 0x8000000000000000 then 0 else bits) written
  | own => own
def unsignedAll : List Item → List Item
  | [] => []
  | own :: more => own.unsigned :: unsignedAll more
def unsignedPairs : List (Item × Item) → List (Item × Item)
  | [] => []
  | (key, value) :: more => (key.unsigned, value.unsigned) :: unsignedPairs more
end

mutual
/-- Whether no map in an item has a key twice: "A map that has duplicate keys may be well-formed, but it is not valid" (RFC 8949, 3.1). Two keys are the same when their deterministic encodings are: "numerically equivalent integer
and floating-point values are distinct from each other", "Two maps are equal if they have the same set of pairs regardless of their order", and values with no number in them are the same with the same fraction and the same sign (erratum 8589). -/
def Item.isValid : Item → Bool
  | .array own => areValid own
  | .map own =>
    let keys := (writtenPairs .bytewise (unsignedPairs own)).map (·.1)
    keys.eraseDups.length = keys.length && pairsAreValid own
  | .tagged _ own => own.isValid
  | _ => true
def areValid : List Item → Bool
  | [] => true
  | own :: more => own.isValid && areValid more
def pairsAreValid : List (Item × Item) → Bool
  | [] => true
  | (key, value) :: more => key.isValid && value.isValid && pairsAreValid more
end

/-- The item that some bytes are, all of them: "If the encoded sequence of bytes still has bytes remaining after the outermost encoded item is decoded, that encoding is not a single well-formed CBOR item" (RFC 8949, 3). -/
def decode (own : ByteArray) (rule : Rule := {}) : Option Item :=
  match item (rule.mostDeep + 1) own.toList with
  | some (one, []) => if one.isValid then some one else none
  | _ => none

/-- Whether some bytes are the deterministic encoding of their item by one of the two orders: "protocols might also have the decoders check that their input is in that deterministic format" (RFC 8949, 4.2). -/
def isDeterministic (own : ByteArray) (order : Order := .bytewise) (rule : Rule := {}) : Bool := (decode own rule).any fun one => encode one order == some own

mutual
/-- How deep items are in one another, arrays and maps alone, and whether there is a tag. -/
def Item.depth : Item → Nat × Bool
  | .array own => let (deep, hasTag) := depthOfAll own; (deep + 1, hasTag)
  | .map own => let (deep, hasTag) := depthOfPairs own; (deep + 1, hasTag)
  | .tagged _ own => (own.depth.1, true)
  | _ => (0, false)
def depthOfAll : List Item → Nat × Bool
  | [] => (0, false)
  | own :: more => let ((a, s), (b, t)) := (own.depth, depthOfAll more); (max a b, s || t)
def depthOfPairs : List (Item × Item) → Nat × Bool
  | [] => (0, false)
  | (key, value) :: more => let ((a, s), (b, t), (c, u)) := (key.depth, value.depth, depthOfPairs more); (max a (max b c), s || t || u)
end

/-- Whether some bytes are in the "CTAP2 canonical CBOR encoding form", which Web Authentication's keys and attestations are in: the shortest heads, definite lengths, its own order of keys, no tag, and at most four levels of
maps and arrays (Client to Authenticator Protocol 2.2, 8). -/
def isCtapCanonical (own : ByteArray) : Bool := (decode own).any fun one => encode one .majorFirst == some own && one.depth.1 ≤ 4 && !one.depth.2

/-- What a map has for a key that is a whole number or a text. -/
def Item.get? (own : Item) (key : Int ⊕ String) : Option Item := match own with
  | .map all => (all.find? fun (one, _) => match one, key with
    | .integer n, .inl m => n = m
    | .text own, .inr other => own == other
    | _, _ => false).map (·.2)
  | _ => none

end Crypto.Encoding.Cbor
