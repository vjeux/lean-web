import Crypto.Encoding.Base

/-!
# Textual encodings of keys and certificates (RFC 7468)

"Textual encoding begins with a line comprising "-----BEGIN ", a label, and "-----", and ends with a line comprising "-----END ", a label, and "-----"", with base 64 between them (RFC 7468, 2). The text has three grammars
for it, which differ in the spaces and lines that they allow (RFC 7468, 3): `strict` is the one that everybody should write, `standard` the usual one, and `lax` takes any space anywhere.
-/

namespace Crypto.Encoding.Pem

/-- A block with its label. -/
structure Block where
  label : String
  octets : ByteArray
deriving DecidableEq

/-- How a block may be written (RFC 7468, 3): by figure 3, 1 or 2, or by no grammar: "parsers SHOULD ignore whitespace and other non-base64 characters" (RFC 7468, 2), which is the lax one with any character between the
boundaries that is none of base 64 passed over. -/
inductive Grammar where
  | strict | standard | lax | loose
deriving DecidableEq, Repr

/-- Whether a string is a label: "zero or more characters", which are any printable one but the hyphen, with single spaces or hyphens between them: "they do not contain consecutive spaces or hyphen-minuses, nor
do they contain spaces or hyphen-minuses at either end" (RFC 7468, 2 and 3). -/
def isLabel (own : String) : Bool :=
  let isLabelChar (c : Char) : Bool := 0x21 ≤ c.toNat && c.toNat ≤ 0x7E && c != '-'
  let rec go : List Char → (isBehind : Bool) → Bool
    | [], isBehind => isBehind
    | c :: more, isBehind => if isLabelChar c then go more true else (c = ' ' || c = '-') && isBehind && go more false
  own.isEmpty || go own.toList false

/-- "eol = CRLF / CR / LF" (RFC 7468, 3): the lines of a text, without their ends. -/
def lines (own : List Char) : List (List Char) :=
  let rec go : List Char → (now : List Char) → List (List Char)
    | [], now => [now.reverse]
    | '\r' :: '\n' :: more, now => now.reverse :: go more []
    | c :: more, now => if c = '\r' || c = '\n' then now.reverse :: go more [] else go more (c :: now)
  go own []

def isBlank (c : Char) : Bool := c = ' ' || c = '\t'
/-- "WSP / CR / LF / %x0B / %x0C" (RFC 7468, 3, `W`). -/
def isSpace (c : Char) : Bool := isBlank c || c = '\r' || c = '\n' || c.toNat = 0x0B || c.toNat = 0x0C

def withoutBlanks (own : List Char) : List Char := (own.reverse.dropWhile isBlank).reverse

/-- The label of a boundary that the characters begin with, `word` being `BEGIN` or `END`, and what is behind it: "There is exactly one space character (SP) separating the "BEGIN" or "END" from the label. There are exactly five
hyphen-minus (also known as dash) characters ("-") on both ends of the encapsulation boundaries, no more, no less" (RFC 7468, 2). The two words are in upper case alone (RFC 7468, 3, erratum 4508). A label has no two hyphens behind
each other, so that the first two end it. -/
def boundary? (word : String) (own : List Char) : Option (String × List Char) := do
  let start := ("-----" ++ word ++ " ").toList
  guard (start.isPrefixOf own)
  let rec label : List Char → (read : List Char) → Option (List Char × List Char)
    | '-' :: '-' :: more, read => if "---".toList.isPrefixOf more then some (read.reverse, more.drop 3) else none
    | c :: more, read => label more (c :: read)
    | [], _ => none
  let (label, rest) ← label (own.drop start.length) []
  guard (isLabel (String.ofList label))
  return (String.ofList label, rest)

/-- The label of a line that is a boundary and nothing else. -/
def boundaryLine? (word : String) (line : List Char) : Option String :=
  (boundary? word line).bind fun (label, rest) => if rest.isEmpty then some label else none

/-- The octets of the lines between the boundaries, by the strict or the standard grammar. In the strict one each line but the last has 64 characters, and the last from 4 to 64 (`strictbase64finl`). In the standard one blanks and empty
lines can be before the first character (`*eolWSP`), a line has any length with blanks at its end, and the last one (`base64finl`) is there even if it has no character; its second pad can stand on a line of its own. -/
def body? (grammar : Grammar) (own : List (List Char)) : Option ByteArray := do
  let last ← own.getLast?
  if grammar = .strict then
    guard ((own.dropLast).all (·.length = 64) && 4 ≤ last.length && last.length ≤ 64)
    base64.decode (String.ofList own.flatten)
  else
    let written := (own.map withoutBlanks).dropWhile (·.all isBlank)
    let written := match written with
      | first :: more => first.dropWhile isBlank :: more
      | [] => []
    guard ((written.dropLast).all (!·.isEmpty) && !(written.any (·.any isBlank)))
    -- Only the last line has pads, or the one before it with one of two.
    let before := written.dropLast
    guard (!(before.dropLast).any (·.contains '=') && (before.getLast?).all fun line => !line.contains '=' || written.getLast? == some ['='])
    base64.decode (String.ofList written.flatten) { takesBits := true }

/-- The blocks by the lax grammar, whose lines mean nothing: `laxtextualmsg = *W preeb laxbase64text posteb *W` (RFC 7468, 3). A block begins where nothing but spaces is before it on its line, for "Textual encoding begins with a line" (RFC 7468, 2). -/
def laxBlocks (isLoose takesOtherEnd : Bool) : (fuel : Nat) → (own : List Char) → (isAtStart : Bool) → List Block
  | 0, _, _ => []
  | _, [], _ => []
  | fuel + 1, c :: more, isAtStart =>
    let next := laxBlocks isLoose takesOtherEnd fuel more (c = '\r' || c = '\n' || isAtStart && isSpace c)
    match if isAtStart then boundary? "BEGIN" (c :: more) else none with
    | none => next
    | some (label, rest) =>
      -- A hyphen is no character of base 64 and no space: the next one begins the end.
      let rec inside : List Char → (read : List Char) → List Char × List Char
        | [], read => (read.reverse, [])
        | c :: more, read => if c = '-' && (!isLoose || (boundary? "END" (c :: more)).isSome || (boundary? "BEGIN" (c :: more)).isSome) then (read.reverse, c :: more) else inside more (c :: read)
      let (written, rest) := inside rest []
      let isData (c : Char) : Bool := c = '=' || base64.alphabet.contains c
      match boundary? "END" rest, base64.decode (String.ofList written) { ignores := if isLoose then (!isData ·) else isSpace, takesBits := true } with
      | some (other, rest), some octets => if label == other || takesOtherEnd then { label, octets } :: laxBlocks isLoose takesOtherEnd fuel rest true else next
      | _, _ => next

/-- All blocks of a text, with everything around them passed over: "Data before the encapsulation boundaries are permitted, and parsers MUST NOT malfunction when processing such data", and "Files MAY contain multiple textual
encoding instances" (RFC 7468, 2). A block that is not whole or whose inside is none is not there. The label at the end has to be the one at the beginning, unless `takesOtherEnd`: "Parsers MAY disregard the label in the
post-encapsulation boundary instead of signaling an error if there is a label mismatch" (RFC 7468, 2). -/
def blocks (own : String) (grammar : Grammar := .standard) (takesOtherEnd : Bool := false) : List Block :=
  let bare (line : List Char) : List Char := if grammar = .strict then line else withoutBlanks line
  let rec go : (fuel : Nat) → List (List Char) → List Block
    | 0, _ => []
    | _, [] => []
    | fuel + 1, line :: more => match boundaryLine? "BEGIN" (bare line) with
      | none => go fuel more
      | some label =>
        let inside := more.takeWhile fun line => (boundaryLine? "END" (bare line)).isNone && (boundaryLine? "BEGIN" (bare line)).isNone
        match more.drop inside.length with
        | [] => []
        | last :: rest => match boundaryLine? "END" (bare last) with
          | none => go fuel (last :: rest)
          | some other =>
            -- The strict grammar ends with the end of a line, which the standard one has or has not.
            let isWhole := grammar != .strict || !rest.isEmpty
            match if isWhole && (label == other || takesOtherEnd) then body? grammar inside else none with
            | some octets => { label, octets } :: go fuel rest
            | none => go fuel rest
  let characters := own.toList
  if grammar = .lax || grammar = .loose then laxBlocks (grammar = .loose) takesOtherEnd characters.length characters true
  else
    let all := lines characters
    go all.length all

/-- The older labels that some programs have written, each with the one that it stands for (RFC 7468, 5.1, 6, 7, 8 and A). -/
def older : List (String × String) := [("X509 CERTIFICATE", "CERTIFICATE"), ("X.509 CERTIFICATE", "CERTIFICATE"), ("CRL", "X509 CRL"), ("NEW CERTIFICATE REQUEST", "CERTIFICATE REQUEST"), ("CERTIFICATE CHAIN", "PKCS7")]

/-- The first block with one of some labels. "Parsers SHOULD NOT treat "X509 CERTIFICATE" or "X.509 CERTIFICATE" as equivalent to "CERTIFICATE", but a valid exception may be for backwards compatibility" (RFC 7468, 5.1), which is `takesOlder`;
and so "CRL" (RFC 7468, 6) and "CERTIFICATE CHAIN" (RFC 7468, 8). The block has the label that it stands for. -/
def find? (own : String) (labels : List String) (grammar : Grammar := .standard) (takesOlder : Bool := false) : Option Block :=
  let named := (blocks own grammar).map fun one => if takesOlder then { one with label := (older.lookup one.label).getD one.label } else one
  named.find? (labels.contains ·.label)

/-- A block in the strict form: "Generators MUST wrap the base64-encoded lines so that each line consists of exactly 64 characters except for the final line, […] and they MUST NOT emit extraneous whitespace", and "put the
same label on the "-----END " line" (RFC 7468, 2). -/
def write (own : Block) : String :=
  let characters := (base64.encode own.octets).toList
  -- Without an octet there is a line, too, which the standard grammar has in any block.
  let count := max 1 ((characters.length + 63) / 64)
  let body := (List.range count).map fun i => String.ofList ((characters.drop (64 * i)).take 64) ++ "\n"
  s!"-----BEGIN {own.label}-----\n{String.join body}-----END {own.label}-----\n"

end Crypto.Encoding.Pem
