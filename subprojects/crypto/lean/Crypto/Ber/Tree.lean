import Crypto.Asn1.Types

/-!
# Encodings as trees

An encoding by BER, CER or DER without the type that it is of: identifier, length, contents and what ends them (X.690, 8.1). A tree keeps each
choice that a sender made for its lengths, so that it writes back the very octets that it was read from.

A comment names a sentence of X.690 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Ber

open Crypto.Asn1

/-- Octets, the first one sent first. Bit 8 of each is the most significant one (X.690, 6.2). -/
abbrev Octets := List UInt8

/-- The three sets of rules: basic ones with choices for the sender, and two that leave none (X.690, 7.3 and 7.4). -/
inductive Rules where
  | basic | canonical | distinguished
deriving Repr, DecidableEq, Inhabited

/-- Whether a value has one encoding only (X.690, 3.1 and 7.4). -/
def Rules.isCanonical (own : Rules) : Bool := own != .basic

/-! ## Numbers -/

/-- So many octets of a number, the most significant one first. -/
def octetsOf : (count n : Nat) → Octets
  | 0, _ => []
  | count + 1, n => (n >>> (8 * count)).toUInt8 :: octetsOf count n

/-- The number that octets are, without a sign. -/
def numberOf (own : Octets) : Nat := own.foldl (fun n b => 256 * n + b.toNat) 0

/-- How many octets a number needs: none for zero. -/
def countOf (n : Nat) : Nat := if n = 0 then 0 else n.log2 / 8 + 1

/-- A number in groups of seven bits, the most significant group first, with bit 8 set in all octets but the last (X.690, 8.1.2.4.2 a and b; 8.19.2,
sentences 3 to 5). -/
def groupsOf : (count n : Nat) → Octets
  | 0, _ => []
  | count + 1, n => ((n >>> (7 * count)) % 128 + if count = 0 then 0 else 128).toUInt8 :: groupsOf count n

/-- In the fewest octets, so that the first group is not zero (X.690, 8.1.2.4.2 c; 8.19.2, sentence 6). -/
def writeGroups (n : Nat) : Octets := groupsOf (n.log2 / 7 + 1) n

/-- The number up to the first octet without bit 8, and what is behind it. -/
def readGroups : (before : Nat) → Octets → Option (Nat × Octets)
  | _, [] => none
  | before, b :: rest => if b < 128 then some (128 * before + b.toNat, rest) else readGroups (128 * before + (b.toNat - 128)) rest

/-- Such a number, whose first octet is not `80` (X.690, 8.1.2.4.2 c; 8.19.2, sentence 6; 8.20.2, sentence 6). -/
def readNumber (own : Octets) : Option (Nat × Octets) :=
  if own.head? == some 0x80 then none else readGroups 0 own

/-! ## Identifier octets -/

/-- Bits 8 and 7 of the identifier (X.690, 8.1.2.2, Table 1). -/
def classBits : TagClass → Nat
  | .universal => 0
  | .application => 64
  | .context => 128
  | .private => 192

/-- The class, bit 6 for a constructed encoding (X.690, 8.1.2.5), and the number: in the same octet below 31 (X.690, 8.1.2.2 c), and else behind an
octet that has 31 there (X.690, 8.1.2.4 to 8.1.2.4.2). All octets of the number but the last one have their first bit set, as the corrected Figure 4 shows it
(X.690, correction 1). -/
def writeTag (isConstructed : Bool) (tag : Tag) : Octets :=
  let first := classBits tag.class + if isConstructed then 32 else 0
  if tag.number < 31 then [(first + tag.number).toUInt8] else (first + 31).toUInt8 :: writeGroups tag.number

/-- The same way back. A number below 31 has one octet only (X.690, 8.1.2.2, sentence 1, and 8.1.2.4). -/
def readTag : Octets → Except Fault (Bool × Tag × Octets)
  | [] => .error ⟨"X.690, 8.1.1.1", "there is no identifier"⟩
  | b :: rest =>
    let own := b.toNat
    let class_ : TagClass := match own / 64 with
      | 0 => .universal
      | 1 => .application
      | 2 => .context
      | _ => .private
    let isConstructed := own / 32 % 2 = 1
    if own % 32 < 31 then .ok (isConstructed, ⟨class_, own % 32⟩, rest)
    else match readNumber rest with
      | none => .error ⟨"X.690, 8.1.2.4.2", "the number of the tag has no end, or begins with zeros"⟩
      | some (n, rest) => if n < 31 then .error ⟨"X.690, 8.1.2.2", "a tag below 31 has more than one octet"⟩ else .ok (isConstructed, ⟨class_, n⟩, rest)

/-! ## Length octets -/

/-- The forms of a length (X.690, 8.1.3.1): in one octet, in so many octets behind the first one, or none, where two zeros end the contents. -/
inductive LengthForm where
  | short
  | long (count : Nat)
  | indefinite
deriving Repr, DecidableEq, Inhabited

/-- One octet below 128 (X.690, 8.1.3.4); one with bit 8 and how many follow, and these (X.690, 8.1.3.5); or bit 8 alone (X.690, 8.1.3.6.1). -/
def writeLength : LengthForm → (n : Nat) → Octets
  | .short, n => [n.toUInt8]
  | .long count, n => (128 + count).toUInt8 :: octetsOf count n
  | .indefinite, _ => [0x80]

/-- The form with the fewest octets (X.690, 9.1, sentence 2, and 10.1). -/
def LengthForm.fewest (n : Nat) : LengthForm := if n < 128 then .short else .long (countOf n)

/-- The first so many, if there are that many. -/
def takeOctets : (count : Nat) → Octets → Option (Octets × Octets)
  | 0, own => some ([], own)
  | _, [] => none
  | count + 1, b :: rest => (takeOctets count rest).map fun (own, rest) => (b :: own, rest)

/-- The form, the length, and what is behind it. The first octet is not `FF` (X.690, 8.1.3.5 c). -/
def readLength : Octets → Except Fault (LengthForm × Nat × Octets)
  | [] => .error ⟨"X.690, 8.1.1.1", "there is no length"⟩
  | b :: rest =>
    if b < 128 then .ok (.short, b.toNat, rest)
    else if b = 128 then .ok (.indefinite, 0, rest)
    else if b = 255 then .error ⟨"X.690, 8.1.3.5 c", "the first octet of a length is FF"⟩
    else match takeOctets (b.toNat - 128) rest with
      | some (own, rest) => .ok (.long (b.toNat - 128), numberOf own, rest)
      | none => .error ⟨"X.690, 8.1.3.5", "the length has no end"⟩

/-! ## Trees -/

/-- An encoding (X.690, 3.6): primitive with octets that are the value (X.690, 3.10), or constructed from other encodings (X.690, 3.2). -/
inductive Tlv where
  | primitive (tag : Tag) (form : LengthForm) (contents : Octets)
  | constructed (tag : Tag) (form : LengthForm) (parts : List Tlv)
deriving Repr, Inhabited

def Tlv.tag : Tlv → Tag
  | .primitive tag _ _ | .constructed tag _ _ => tag

mutual
/-- Identifier, length and contents, in this order, and two zeros behind contents without a length (X.690, 8.1.1.1, 8.1.1.2 and 8.1.5). -/
def Tlv.write : Tlv → Octets
  | .primitive tag form contents => writeTag false tag ++ (writeLength form contents.length ++ contents)
  | .constructed tag form parts =>
    let contents := Tlv.writeAll parts
    writeTag true tag ++ (writeLength form contents.length ++ (contents ++ if form = .indefinite then [0, 0] else []))

/-- One behind the other. -/
def Tlv.writeAll : List Tlv → Octets
  | [] => []
  | own :: more => own.write ++ Tlv.writeAll more
end

/-- The tag that ends contents without a length, which no type has (X.690, 8.1.5). -/
def endTag : Tag := ⟨.universal, 0⟩

mutual
/-- The encoding at the start of some octets, and what is behind it. A primitive one has a length (X.690, 8.1.3.2 a). `fuel` is how many octets there
are at most. -/
def readTlv : (fuel : Nat) → Octets → Except Fault (Tlv × Octets)
  | 0, _ => .error ⟨"X.690, 8.1.1.1", "the octets are over and the encoding is not"⟩
  | fuel + 1, own => do
    let (isConstructed, tag, rest) ← readTag own
    if tag = endTag then throw ⟨"X.690, 8.1.5", "the end of contents stands where none is"⟩
    let (form, n, rest) ← readLength rest
    if form = .indefinite then
      if !isConstructed then throw ⟨"X.690, 8.1.3.2 a", "a primitive encoding has no length"⟩
      let (parts, rest) ← readUntilEnd fuel rest
      return (.constructed tag form parts, rest)
    else
      let some (contents, rest) := takeOctets n rest | throw ⟨"X.690, 8.1.3.3", "the contents end too early"⟩
      if isConstructed then return (.constructed tag form (← readTlvs fuel contents), rest)
      else return (.primitive tag form contents, rest)

/-- All of some octets, one encoding behind the other. -/
def readTlvs : (fuel : Nat) → Octets → Except Fault (List Tlv)
  | _, [] => .ok []
  | 0, _ => .error ⟨"X.690, 8.1.1.1", "the octets are over and the encoding is not"⟩
  | fuel + 1, own => do
    let (first, rest) ← readTlv fuel own
    return first :: (← readTlvs fuel rest)

/-- The encodings up to two zeros (X.690, 8.1.3.6.2 and 8.1.5), and what is behind these. -/
def readUntilEnd : (fuel : Nat) → Octets → Except Fault (List Tlv × Octets)
  | 0, _ => .error ⟨"X.690, 8.1.5", "the contents have no end"⟩
  | _, 0 :: 0 :: rest => .ok ([], rest)
  | fuel + 1, own => do
    let (first, rest) ← readTlv fuel own
    let (more, rest) ← readUntilEnd fuel rest
    return (first :: more, rest)
end

mutual
/-- What a tree has that CER or DER does not allow in lengths: contents in DER have one, in CER no constructed ones have (X.690, 9.1, sentence 1, and 10.1), and
each length has the fewest octets (X.690, 9.1, sentence 2, and 10.1). -/
def Tlv.wrongLength (rules : Rules) : Tlv → Option Fault
  | .primitive _ form contents =>
    if rules.isCanonical && form != .fewest contents.length then
      some ⟨if rules = .canonical then "X.690, 9.1" else "X.690, 10.1", "a length has more octets than it needs"⟩
    else none
  | .constructed _ form parts =>
    let own : Option Fault := match rules with
      | .basic => none
      | .canonical => if form = .indefinite then none else some ⟨"X.690, 9.1", "a constructed encoding has a length"⟩
      | .distinguished =>
        if form = .indefinite then some ⟨"X.690, 10.1", "contents have no length"⟩
        else if form != .fewest (Tlv.writeAll parts).length then some ⟨"X.690, 10.1", "a length has more octets than it needs"⟩
        else none
    own.or (Tlv.wrongLengths rules parts)

def Tlv.wrongLengths (rules : Rules) : List Tlv → Option Fault
  | [] => none
  | own :: more => (own.wrongLength rules).or (Tlv.wrongLengths rules more)
end

/-- An encoding by these rules, with nothing behind it (X.690, 12.1). -/
def read (rules : Rules) (own : Octets) : Except Fault Tlv := do
  let (tree, rest) ← readTlv (own.length + 1) own
  if !rest.isEmpty then throw ⟨"X.690, 12.1", "there is something behind the value"⟩
  match tree.wrongLength rules with
  | some why => throw why
  | none => return tree

/-! ## Order -/

/-- Whether one string of octets is greater than another one: where they first differ, or as it is longer (X.690, 6.3). -/
def isGreater : Octets → Octets → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs => if a = b then isGreater as bs else b < a

/-- Whether one is not greater than another one, the shorter one with zeros behind it (X.690, 11.6). -/
def isUpToPadded (a b : Octets) : Bool :=
  !isGreater (a ++ List.replicate (b.length - a.length) 0) (b ++ List.replicate (a.length - b.length) 0)

end Crypto.Ber
