import Crypto.Basic.Bytes

/-!
# Writing DER

The encodings of the values that the algorithms here write themselves, as RSA's DigestInfo: those of BER with the choices that DER makes
among them (X.690, 10). Reading, with all that DER refuses, is spec 063 FR8's.

A comment names a sentence of X.690 by its place among those of its clause that ask for something, with the word `rule` before its number, and says in
other words what it asks for: the text's own may not be here (spec 003 FR14).
-/

namespace Crypto.Der

/-- The bytes of a number, the first the most significant, with as few as it needs: none for 0. -/
def bytesOf (n : Nat) : ByteArray := ofNatBE ((n.log2 + 8) / 8 - if n = 0 then 1 else 0) n

/-- The length octets, always in the definite form and as short as they can be (X.690, 10.1, with rule 1). Below 128 that is one octet,
the number itself (X.690, 8.1.3.4, with rule 1). From 128 on a first octet has the high bit set and says in the other seven how many
octets follow, and those are the number in base 256, the most significant octet first (X.690, 8.1.3.5, rules 1 to 3 and 5). The first
octet is not 255 for any `n` below 256 ^ 126, and no contents are as long as that (X.690, 8.1.3.5, with rule 4). -/
def length (n : Nat) : ByteArray :=
  if n < 128 then ByteArray.empty.push n.toUInt8
  else let b := bytesOf n; ByteArray.empty.push (0x80 ||| b.size.toUInt8) ++ b

/-- A value: which type it is, how long it is, and what it says, in this order, and nothing behind them, since the length is always
definite (X.690, 8.1.1.1, with rule 1). `identifier` is the one octet that a tag number below 31 takes (X.690, 8.1.2.3). -/
def tlv (identifier : UInt8) (contents : ByteArray) : ByteArray := ByteArray.empty.push identifier ++ length contents.size ++ contents

/-- SEQUENCE and SEQUENCE OF (8.9, 8.10): the encodings of the components, one after the other, constructed. -/
def sequence (components : List ByteArray) : ByteArray := tlv 0x30 (components.foldl (· ++ ·) .empty)

/-- NULL: a primitive value (X.690, 8.8.1, rule 1) of no octets at all, `0500` (X.690, 8.8.2, with rule 1). -/
def null : ByteArray := tlv 0x05 .empty

/-- OCTET STRING: its octets as they are (X.690, 8.7.2), and never cut into segments, as BER allows (see X.690, 10.2, rule 1). -/
def octetString (bytes : ByteArray) : ByteArray := tlv 0x04 bytes

/-- A subidentifier in base 128, the most significant group first, with bit 8 set in all octets but the last, and without a group of
zeros in front (X.690, 8.19.2, with rule 2). -/
def subidentifier (n : Nat) : ByteArray :=
  let groups := (n.log2 / 7) + 1
  tabulate groups fun i =>
    let group := (n >>> (7 * (groups - 1 - i))) % 128
    (if i + 1 < groups then 0x80 ||| group else group).toUInt8

/-- An OBJECT IDENTIFIER, which is primitive (X.690, 8.19.1, rule 1): one subidentifier behind the other (X.690, 8.19.2, rule 1), first
one for the two first arcs together, so that there is one less than there are arcs (X.690, 8.19.3, rule 1). That one is 40 × X + Y
(X.690, 8.19.4), and each arc after them is its own (X.690, 8.19.5). Every value of the type has two arcs at least, the first of them 0, 1 or
2, and the second below 40 behind 0 and 1 (see X.690, 8.19.4); what this gives for other lists is the encoding of no value of theirs. -/
def objectIdentifier (arcs : List Nat) : ByteArray :=
  match arcs with
  | x :: y :: rest => tlv 0x06 (rest.foldl (fun bytes arc => bytes ++ subidentifier arc) (subidentifier (40 * x + y)))
  | _ => tlv 0x06 .empty

end Crypto.Der
