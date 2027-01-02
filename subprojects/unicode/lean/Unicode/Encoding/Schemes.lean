import Unicode.Encoding.Forms

/-!
# The seven encoding schemes (chapter 3, §3.10)

Code units as bytes, in one of two orders, and what is made of a byte order mark at the beginning. What the schemes `UTF-16` and `UTF-32` do without one is big-endian order, unless somebody knows better, which is the argument `order`. Definitions are cited by their numbers, `D98`.
-/

namespace Unicode

/-- In which order the bytes of a code unit stand. -/
inductive ByteOrder where
  | bigEndian
  | littleEndian
deriving Repr, DecidableEq, Inhabited

/-- The encoding schemes, D95 to D101. Those without an order in their names can have a byte order mark. [Unicode Standard: 3.10/prose-1] -/
inductive EncodingScheme where
  | utf8
  | utf16be
  | utf16le
  | utf16
  | utf32be
  | utf32le
  | utf32
deriving Repr, DecidableEq, Inhabited

/-- Bytes in the order big-endian or the other way round. -/
def ByteOrder.arrange (order : ByteOrder) (bytes : List Nat) : List Nat := match order with
  | .bigEndian => bytes
  | .littleEndian => bytes.reverse

namespace EncodingForm

/-- How many bytes a code unit has. -/
def width : EncodingForm → Nat
  | utf8 => 1
  | utf16 => 2
  | utf32 => 4

/-- The bytes of a code unit, the highest one first. -/
def bytesOf (form : EncodingForm) (unit : Nat) : List Nat := match form with
  | utf8 => [unit]
  | utf16 => [unit / 0x100, unit % 0x100]
  | utf32 => [unit / 0x1000000, unit / 0x10000 % 0x100, unit / 0x100 % 0x100, unit % 0x100]

/-- Code units as bytes. -/
def serialize (form : EncodingForm) (order : ByteOrder) (units : List Nat) : List Nat := units.flatMap fun unit => order.arrange (form.bytesOf unit)

/-- Bytes as code units, and how many bytes are left at the end that are less than one. -/
def parse (form : EncodingForm) (order : ByteOrder) (bytes : List Nat) : List Nat × Nat :=
  let of (some : List Nat) : Nat := (order.arrange some).foldl (fun n b => n * 0x100 + b) 0
  match form, bytes with
  | utf8, _ => (bytes, 0)
  | utf16, a :: b :: rest => let (units, left) := parse utf16 order rest; (of [a, b] :: units, left)
  | utf32, a :: b :: c :: d :: rest => let (units, left) := parse utf32 order rest; (of [a, b, c, d] :: units, left)
  | _, rest => ([], rest.length)

end EncodingForm

namespace EncodingScheme

/-- The encoding form that a scheme has the units of. -/
def form : EncodingScheme → EncodingForm
  | utf8 => .utf8
  | utf16be | utf16le | utf16 => .utf16
  | utf32be | utf32le | utf32 => .utf32

/-- The order that a scheme has by its name: none for the two that can begin with a byte order mark. That of UTF-8 makes no difference (D95). -/
def order? : EncodingScheme → Option ByteOrder
  | utf8 | utf16be | utf32be => some .bigEndian
  | utf16le | utf32le => some .littleEndian
  | utf16 | utf32 => none

/-- The byte order mark, U+FEFF as a code unit. -/
def mark : Nat := 0xFEFF

/-- Code units as the bytes of a scheme. `order` and `hasMark` say what the schemes UTF-16 and UTF-32 leave open (D98, D101); the others have an order of their own and no mark. [Unicode Standard: 3.10/prose-4, prose-7, prose-10, prose-13, requirement-2/1, prose-18, prose-21, prose-24, requirement-3/1] -/
def serialize (scheme : EncodingScheme) (units : List Nat) (order : ByteOrder := .bigEndian) (hasMark : Bool := false) : List Nat := match scheme.order? with
  | some order => scheme.form.serialize order units
  | none => scheme.form.serialize order (if hasMark then mark :: units else units)

/-- The order that a byte order mark at the beginning says, if there is one: FE FF and FF FE, or with two bytes of zero before or behind them (§3.10/prose-15, §3.10/prose-26). [Unicode Standard: 3.10/prose-15/1, 2, prose-26/1, 2] -/
def markedOrder? (scheme : EncodingScheme) (bytes : List Nat) : Option ByteOrder := match scheme, bytes with
  | utf16, 0xFE :: 0xFF :: _ => some .bigEndian
  | utf16, 0xFF :: 0xFE :: _ => some .littleEndian
  | utf32, 0 :: 0 :: 0xFE :: 0xFF :: _ => some .bigEndian
  | utf32, 0xFF :: 0xFE :: 0 :: 0 :: _ => some .littleEndian
  | _, _ => none

/-- C11, the code units of the bytes of a scheme, without a byte order mark, which is no part of the text, and how many bytes are left. Without a mark the order is the scheme's own, or `order`, which is big-endian unless a protocol says something else (§3.10/requirement-2, §3.10/requirement-3). In the schemes with an order in their names, FE FF
at the beginning is U+FEFF. [Unicode Standard: 3.2.5/requirement-1; 3.10/prose-15/3, requirement-2/2, prose-26/3, requirement-3/2] -/
def parse (scheme : EncodingScheme) (bytes : List Nat) (order : ByteOrder := .bigEndian) : List Nat × Nat := match scheme.order?, scheme.markedOrder? bytes with
  | some order, _ => scheme.form.parse order bytes
  | none, some order => scheme.form.parse order (bytes.drop scheme.form.width)
  | none, none => scheme.form.parse order bytes

/-- The text of some bytes, with U+FFFD for what is ill-formed, and for what is left at the end of them. -/
def decode (scheme : EncodingScheme) (bytes : List Nat) (order : ByteOrder := .bigEndian) : List Nat :=
  let (units, left) := scheme.parse bytes order
  scheme.form.decode units ++ if left = 0 then [] else [EncodingForm.replacement]

end EncodingScheme

end Unicode
