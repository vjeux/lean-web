import Crypto.Basic.Bytes

/-!
# Base 64, base 32 and base 16 (RFC 4648)

Octets as characters of an alphabet, and back. Each of the four alphabets with a pad takes as many bits as its characters stand for, 6 or 5, from groups of 3 or 5 octets (RFC 4648, 4 to 7), and base 16 is hexadecimal
digits (RFC 4648, 8). What a reader does with characters outside of the alphabet and with pads that are not as they should be is for the text to say that refers to this one: "Implementations MUST reject the encoded data if
it contains characters outside the base alphabet when interpreting base-encoded data, unless the specification referring to this document explicitly states otherwise" (RFC 4648, 3.3).
-/

namespace Crypto.Encoding

/-- An alphabet with how many bits a character stands for, and whether what is written has pads at its end. -/
structure Base where
  bits : Nat
  alphabet : List Char
  hasPads : Bool := true

def upper : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList
def digits : List Char := "0123456789".toList

/-- "This encoding may be referred to as "base64"": 65 characters with the pad (RFC 4648, 4, table 1). -/
def base64 : Base := ⟨6, upper ++ "abcdefghijklmnopqrstuvwxyz".toList ++ digits ++ ['+', '/'], true⟩

/-- "Base 64 Encoding with URL and Filename Safe Alphabet", with `-` and `_` for the last two (RFC 4648, 5, table 2), and with pads: "The pad character "=" is typically percent-encoded when used in an URI", so that a text
that uses it says whether they are there. -/
def base64url (hasPads : Bool := true) : Base := ⟨6, upper ++ "abcdefghijklmnopqrstuvwxyz".toList ++ digits ++ ['-', '_'], hasPads⟩

/-- "This encoding may be referred to as "base32"" (RFC 4648, 6, table 3), and "Base 32 Encoding with Extended Hex Alphabet" (RFC 4648, 7, table 4), one "property" of which is that "encoded data maintains its sort order". -/
def base32 : Base := ⟨5, upper ++ "234567".toList, true⟩
def base32hex : Base := ⟨5, digits ++ "ABCDEFGHIJKLMNOPQRSTUV".toList, true⟩

/-- "Essentially, Base 16 encoding is the standard case-insensitive hex encoding", without a pad (RFC 4648, 8, table 5). -/
def base16 : Base := ⟨4, digits ++ "ABCDEF".toList, false⟩

/-- How many characters a whole group has: 4 for 6 bits, 8 for 5, and 2 for 4: the least number whose bits are whole octets. -/
def Base.group (own : Base) : Nat := Nat.lcm own.bits 8 / own.bits

/-- The characters of some octets. "Proceeding from left to right, a 24-bit input group is formed by concatenating 3 8-bit input groups. These 24 bits are then treated as 4 concatenated 6-bit groups, each of which is
translated into a single character in the base 64 alphabet"; "When fewer than 24 input bits are available in an input group, bits with value zero are added (on the right) to form an integral number of 6-bit groups. Padding
at the end of the data is performed using the '=' character" (RFC 4648, 4, and so 6 with 40 bits in groups of 5). -/
def Base.encode (own : Base) (octets : ByteArray) : String :=
  let count := (8 * octets.size + own.bits - 1) / own.bits
  let n := toNatBE octets <<< (own.bits * count - 8 * octets.size)
  let characters := (List.range count).map fun i => (own.alphabet[n >>> (own.bits * (count - 1 - i)) % 2 ^ own.bits]?).getD '='
  String.ofList (characters ++ if own.hasPads then List.replicate ((own.group - count % own.group) % own.group) '=' else [])

/-- What a reader lets through that no encoder writes. -/
structure Leniency where
  /-- "Such specifications may instead state, as MIME does, that characters outside the base encoding alphabet should simply be ignored" (RFC 4648, 3.3): these ones. -/
  ignores : Char → Bool := fun _ => false
  /-- Bits behind the last octet that are not 0: "These pad bits MUST be set to zero by conforming encoders", and "decoders MAY chose to reject an encoding if the pad bits have not been set to zero" (RFC 4648, 3.5). -/
  takesBits : Bool := false
  /-- Pads that are not there, where the alphabet has them: "In some circumstances, the use of padding ("=") in base-encoded data is not required or used" (RFC 4648, 3.2). -/
  takesMissingPads : Bool := false
  /-- "If more than the allowed number of pad characters is found at the end of the string […], the excess pad characters MAY also be ignored" (RFC 4648, 3.3). -/
  takesMorePads : Bool := false
  /-- Letters in the other case, which base 16 has as the same (RFC 4648, 8). -/
  foldsCase : Bool := false

/-- The octets of some characters, or `none`: where one is outside of the alphabet, where the pads are not those that belong there, where the characters stand for no whole number of octets, and where the bits that are left
over are not 0. -/
def Base.decode (own : Base) (written : String) (rule : Leniency := {}) : Option ByteArray := do
  let characters := written.toList.filter (!rule.ignores ·)
  let data := characters.takeWhile (· != '=')
  let pads := characters.drop data.length
  guard (pads.all (· = '='))
  let wanted := if own.hasPads then (own.group - data.length % own.group) % own.group else 0
  guard (pads.length = wanted ∨ pads.length = 0 ∧ rule.takesMissingPads ∨ wanted < pads.length ∧ rule.takesMorePads)
  let values ← data.mapM fun c => (own.alphabet.findIdx? fun one => one = c || rule.foldsCase && one = c.toUpper).orElse fun _ => none
  let bits := own.bits * data.length
  -- What is left over is less than a character and less than an octet.
  guard (bits % 8 < own.bits)
  let n := values.foldl (fun n value => n <<< own.bits ||| value) 0
  guard (rule.takesBits || n % 2 ^ (bits % 8) = 0)
  return ofNatBE (bits / 8) (n >>> (bits % 8))

end Crypto.Encoding
