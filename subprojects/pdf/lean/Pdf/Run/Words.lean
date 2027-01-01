import Pdf.Document
import Pdf.Write
import Protocol.Batch

/-!
# What the answers of `lean-web-pdf` are made of

Numbers of a page are fractions, and JSON has none here, so they are texts with all of their digits.
-/

namespace Pdf.Run

open Protocol (Json)

/-- The name of a value and what it is about, without the types. -/
def nameOf {α : Type} [Repr α] (a : α) : String := ((toString (repr a)).replace "Pdf.Wrong." "").replace "Pdf.Stop." ""

/-- A constructor by its name alone. -/
def wordOf {α : Type} [Repr α] (a : α) : String := (((toString (repr a)).splitOn " ").headD "").splitOn "." |>.getLastD ""

/-- A fraction whose denominator is a power of 10, with no more digits than it needs. -/
def decimal (x : Rat) : String :=
  match Write.real? x with
  | some digits =>
    let text := text digits
    let short := ((text.toList.reverse.dropWhile (· == '0')).dropWhile (· == '.')).reverse
    if x == 0 then "0" else .ofList short
  | none => "?"

/-- Any fraction to six digits behind the point. -/
def near (x : Rat) : String := decimal ((x * 1000000 + 1 / 2).floor / 1000000)

def numbers (all : List Rat) : Json := .str (" ".intercalate (all.map near))

def ofRectangle (r : Rectangle) : Json := numbers [r.left, r.bottom, r.right, r.top]

def ofIdentifier : Option (Nat × Nat) → Json
  | some (number, _) => .num number
  | none => .null

def orNull {α : Type} (of : α → Json) : Option α → Json
  | some a => of a
  | none => .null

def words (all : List String) : Json := .arr (all.map .str)

/-- Why something stopped. -/
def ofStop : Stop → Json
  | .unsupported what => Protocol.unsupported what
  | .limit which => Protocol.limit which
  | .password => .obj [("wrong", .str "password")]
  | .wrong fault => .obj [("wrong", .str (nameOf fault.wrong)), ("place", .num fault.place)]

def orStop {α : Type} (of : α → Json) : Except Stop α → Json
  | .ok a => of a
  | .error stop => ofStop stop

/-- The same where only a fault can be. -/
def orFault {α : Type} (of : α → Json) : Except Fault α → Json
  | .ok a => of a
  | .error fault => ofStop (.wrong fault)

/-- An object as a file would have it, for what is shown of it. -/
def ofObject (object : Object) : Json := .str ((Write.object? object).elim "?" text)

def ofVersion (version : Version) : Json := .str s!"{version.major}.{version.minor}"

/-- Two digits for each byte. -/
def digits (bytes : ByteArray) : String :=
  String.ofList ((bytes.toList.flatMap Write.twoHexadecimal).map fun c => (Char.ofNat c.toNat).toLower)

/-- The bytes of a text that has two digits for each. -/
def bytes? (text : String) : Option ByteArray :=
  let digit? (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none
  let rec go : List Char → ByteArray → Option ByteArray
    | [], out => some out
    | a :: b :: rest, out => do go rest (out.push (16 * (← digit? a) + (← digit? b)).toUInt8)
    | [_], _ => none
  go text.toList .empty

end Pdf.Run
