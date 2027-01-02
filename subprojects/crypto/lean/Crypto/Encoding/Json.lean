/-!
# JSON

JSON texts by the grammar of ECMA-404, 5 to 9, which RFC 7515, 7517 and 7519 name as that of RFC 7159: "any JSON inputs not conforming to the JSON-text syntax defined in RFC 7159 MUST be rejected in their entirety by JSON
parsers" (RFC 7515, 10.12). A number keeps all of its digits, as `mantissa` times a power of ten, so that nothing is rounded. A string that says half of a surrogate pair by an escape is refused, for no string of Lean has
one (docs/open-points.md, ECMA-404, 9).
-/

namespace Crypto.Encoding

/-- A JSON value. The members of an object stand in their order, with all that have the same name. -/
inductive Json where
  | null
  | bool (own : Bool)
  /-- `mantissa` times ten to the power of `exponent`. -/
  | number (mantissa exponent : Int)
  | string (own : String)
  | array (own : List Json)
  | object (own : List (String × Json))
deriving Repr, Inhabited, BEq

namespace Json

/-- "[I]nsignificant white space": U+0009, U+000A, U+000D and U+0020 (ECMA-404, 4). -/
def skip : List Char → List Char
  | c :: more => if c = '\t' || c = '\n' || c = '\r' || c = ' ' then skip more else c :: more
  | [] => []

def digit? (c : Char) : Option Nat := if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

/-- The digits at the beginning of a text as a number, with how many there are. -/
def digits : List Char → (n count : Nat) → Nat × Nat × List Char
  | c :: more, n, count => match digit? c with
    | some d => digits more (10 * n + d) (count + 1)
    | none => (n, count, c :: more)
  | [], n, count => (n, count, [])

/-- The exponent of a number, 0 without one: `none` where nothing stands behind its letter. -/
def exponent? : List Char → Option (Int × List Char)
  | [] => some (0, [])
  | c :: more =>
    if c != 'e' && c != 'E' then some (0, c :: more)
    else
      let (isDown, more) := match more with
        | '-' :: more => (true, more)
        | '+' :: more => (false, more)
        | _ => (false, more)
      let (e, count, rest) := digits more 0 0
      if count = 0 then none else some (if isDown then -(e : Int) else e, rest)

/-- `JSONNumber`: "a sequence of decimal digits with no superfluous leading zero", with a sign, a fraction and an exponent that need not be there (ECMA-404, 8). -/
def number? (own : List Char) : Option (Json × List Char) := do
  let (isNegative, own) := match own with
    | '-' :: more => (true, more)
    | _ => (false, own)
  let (n, count, rest) := digits own 0 0
  guard (0 < count && (count = 1 || own.head? != some '0'))
  let (n, places, rest) ← match rest with
    | '.' :: more => let (n, places, rest) := digits more n 0; if places = 0 then none else some (n, places, rest)
    | _ => some (n, 0, rest)
  let (exponent, rest) ← exponent? rest
  return (.number (if isNegative then -(n : Int) else n) (exponent - places), rest)

/-- The four hexadecimal digits of an escape. -/
def unit? : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: more => do return (4096 * (← hexDigit? a) + 256 * (← hexDigit? b) + 16 * (← hexDigit? c) + (← hexDigit? d), more)
  | _ => none

/-- The rest of a string behind its quotation mark: every code point stands for itself "except for the code points that must be escaped: quotation mark (U+0022), reverse solidus (U+005C), and the control characters U+0000
to U+001F" (ECMA-404, 9), and "To escape a code point that is not in the Basic Multilingual Plane, the character may be represented as a twelve-character sequence, encoding the UTF-16 surrogate pair". -/
def string? : (fuel : Nat) → List Char → (done : List Char) → Option (String × List Char)
  | 0, _, _ => none
  | _, '"' :: more, done => some (String.ofList done.reverse, more)
  | fuel + 1, '\\' :: 'u' :: more, done => do
    let (first, rest) ← unit? more
    if first < 0xD800 || 0xDFFF < first then string? fuel rest (Char.ofNat first :: done)
    else match rest with
      | '\\' :: 'u' :: more =>
        let (second, rest) ← unit? more
        guard (first < 0xDC00 && 0xDC00 ≤ second && second ≤ 0xDFFF)
        string? fuel rest (Char.ofNat (0x10000 + 0x400 * (first - 0xD800) + (second - 0xDC00)) :: done)
      | _ => none
  | fuel + 1, '\\' :: c :: more, done => do
    let own ← ([('"', '"'), ('\\', '\\'), ('/', '/'), ('b', '\x08'), ('f', '\x0C'), ('n', '\n'), ('r', '\r'), ('t', '\t')] : List (Char × Char)).lookup c
    string? fuel more (own :: done)
  | fuel + 1, c :: more, done => if c.toNat < 0x20 || c = '\\' then none else string? fuel more (c :: done)
  | _, [], _ => none

mutual
/-- `JSONValue`, with the white space in front of it (ECMA-404, 5). `fuel` is more than the characters that are left, one of which every value has, and `deep` how many arrays and objects can still be in one another: no text sets a
limit (docs/open-points.md, ECMA-404, 5). -/
def value? (deep : Nat) : (fuel : Nat) → List Char → Option (Json × List Char)
  | 0, _ => none
  | fuel + 1, own => match skip own with
    | 'n' :: 'u' :: 'l' :: 'l' :: more => some (.null, more)
    | 't' :: 'r' :: 'u' :: 'e' :: more => some (.bool true, more)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: more => some (.bool false, more)
    | '"' :: more => do let (own, rest) ← string? (more.length + 1) more []; return (.string own, rest)
    | '[' :: more => match skip more with
      | ']' :: rest => some (.array [], rest)
      | _ => match deep with
        | 0 => none
        | deep + 1 => do let (all, rest) ← elements? deep fuel more; return (.array all, rest)
    | '{' :: more => match skip more with
      | '}' :: rest => some (.object [], rest)
      | _ => match deep with
        | 0 => none
        | deep + 1 => do let (all, rest) ← members? deep fuel more; return (.object all, rest)
    | own => number? own
/-- `JSONElementList` with the bracket behind it (ECMA-404, 7). -/
def elements? (deep : Nat) : (fuel : Nat) → List Char → Option (List Json × List Char)
  | 0, _ => none
  | fuel + 1, own => do
    let (first, rest) ← value? deep fuel own
    match skip rest with
    | ',' :: more => do let (others, rest) ← elements? deep fuel more; return (first :: others, rest)
    | ']' :: more => return ([first], more)
    | _ => none
/-- `JSONMemberList` with the bracket behind it (ECMA-404, 6). -/
def members? (deep : Nat) : (fuel : Nat) → List Char → Option (List (String × Json) × List Char)
  | 0, _ => none
  | fuel + 1, own => match skip own with
    | '"' :: more => do
      let (name, rest) ← string? (more.length + 1) more []
      match skip rest with
      | ':' :: more =>
        let (own, rest) ← value? deep fuel more
        match skip rest with
        | ',' :: more => do let (others, rest) ← members? deep fuel more; return ((name, own) :: others, rest)
        | '}' :: more => return ([(name, own)], more)
        | _ => none
      | _ => none
    | _ => none
end

/-- `JSONText`: one value with white space around it, and nothing else: "Implementations MUST consider JWSs containing such input to be invalid", that is, with more characters behind the text (RFC 7515, 10.12). -/
def read (own : String) (mostDeep : Nat := 256) : Option Json := do
  let chars := own.toList
  let (found, rest) ← value? mostDeep (chars.length + 1) chars
  guard (skip rest).isEmpty
  return found

/-- The text that some octets are in UTF-8. -/
def readOctets (own : ByteArray) : Option Json := do read (← String.fromUTF8? own)

/-- The member of an object by its name: of several with one name the last, as "a JSON parser that returns only the lexically last duplicate member name" does (RFC 7517, 4; RFC 7515, 4; RFC 7519, 4). -/
def get? (own : Json) (name : String) : Option Json := match own with
  | .object all => (all.reverse.find? (·.1 == name)).map (·.2)
  | _ => none

def text (own : Json) : Option String := match own with | .string own => some own | _ => none
def text? (own : Json) (name : String) : Option String := (own.get? name).bind Json.text

/-- Whether no object has a name twice. The names are compared as they are "after performing any escape processing" (RFC 7515, 10.13). -/
def hasOneOfEach (own : Json) : Bool := match own with
  | .object all => let names := all.map (·.1); names.eraseDups.length = names.length
  | _ => true

/-- How a number stands to a natural one, without writing out its power of ten where that is longer than the other number. -/
def compareNat (mantissa exponent : Int) (n : Nat) : Ordering :=
  if mantissa ≤ 0 then if mantissa = 0 && n = 0 then .eq else .lt
  else if 0 ≤ exponent then if n < 10 ^ min exponent.toNat (n.log2 + 1) then .gt else compare (mantissa * 10 ^ exponent.toNat) (n : Int)
  else
    let places := (-exponent).toNat
    if mantissa.toNat.log2 + 1 < places then if n = 0 then .gt else .lt
    else compare mantissa ((n : Int) * 10 ^ places)

/-- A number with the fewest digits that say it: a whole one "as a JSON number […] without including a fraction part or exponent part" (RFC 7638, 3.3). `fuel` is how many zeros can stand at its end. -/
def shortest : (fuel : Nat) → (mantissa exponent : Int) → Int × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e => if 0 ≤ e then (m * 10 ^ e.toNat, 0) else if m % 10 = 0 then shortest fuel (m / 10) (e + 1) else (m, e)

mutual
/-- An object whose members stand in the order of the code points of their names, with those of the objects in it, and whose whole numbers are written out: what a thumbprint of a key is made of (RFC 7638, 3.3). -/
def sorted : Json → Json
  | .number m e => let (m, e) := shortest (e.natAbs + 1) m e; .number m e
  | .array own => .array (sortedAll own)
  | .object own => .object ((sortedMembers own).mergeSort fun a b => decide (a.1 ≤ b.1))
  | own => own
def sortedAll : List Json → List Json
  | [] => []
  | own :: more => sorted own :: sortedAll more
def sortedMembers : List (String × Json) → List (String × Json)
  | [] => []
  | (name, own) :: more => (name, sorted own) :: sortedMembers more
end

/-! ## Writing -/

def hexDigit (n : Nat) : Char := (("0123456789abcdef".toList)[n % 16]?).getD '0'

/-- A string as `JSON.stringify` writes it (ECMA-262, QuoteJSONString). -/
def quote (own : String) : String :=
  let escape (c : Char) : List Char := match ([('"', '"'), ('\\', '\\'), ('\x08', 'b'), ('\x0C', 'f'), ('\n', 'n'), ('\r', 'r'), ('\t', 't')] : List (Char × Char)).lookup c with
    | some letter => ['\\', letter]
    | none => if c.toNat < 0x20 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit c.toNat] else [c]
  String.ofList ('"' :: own.toList.flatMap escape ++ ['"'])

mutual
/-- A text without white space. -/
def write : Json → String
  | .null => "null"
  | .bool own => if own then "true" else "false"
  | .number mantissa exponent => if exponent = 0 then toString mantissa else s!"{mantissa}e{exponent}"
  | .string own => quote own
  | .array own => "[" ++ ",".intercalate (writeAll own) ++ "]"
  | .object own => "{" ++ ",".intercalate (writeMembers own) ++ "}"
def writeAll : List Json → List String
  | [] => []
  | own :: more => write own :: writeAll more
def writeMembers : List (String × Json) → List String
  | [] => []
  | (name, own) :: more => (quote name ++ ":" ++ write own) :: writeMembers more
end

end Crypto.Encoding.Json
