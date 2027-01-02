import Unicode.Collation.Elements
import Unicode.Gen.Roots

/-!
# The root collation of Unicode's locale data

UTS #35 Part 5, `#Root_Collation`: the default table of UTS #10 with a few entries of its own and with fewer variable
elements, those of spaces and punctuation. Every tailoring begins with it.
-/

namespace Unicode.Collation

/-- The version of the Character Database that a root collation is made of. -/
def RootData.database? (root : RootData) : Option Database := edition? root.unicode

/-- The entry of the root collation for a string: its own one, or that of the default table. [Root_Collation/prose-1/1 to 3] -/
def RootData.entry? (root : RootData) (db : Database) (string : List Nat) : Option (List CollationElement) :=
  match root.own.lookup string with
  | some numbers => some (numbers.map .ofNumber)
  | none => db.collationEntry? string

/-- The elements of a string behind some characters, if the root has an entry for it there. -/
def RootData.behind? (root : RootData) (before string : List Nat) : Option (List CollationElement) :=
  (root.prefixes.find? fun (own, of, _) => own == before && of == string).map fun (_, _, elements) => elements.map .ofNumber

/-- Whether a string is a contraction of the default table that the root has as an entry behind some characters. -/
def RootData.isByPrefix (root : RootData) (string : List Nat) : Bool := root.prefixes.any fun (before, own, _) => before ++ own == string

/-- The first weight of U+FFFE, which is below those of all variable elements. [ufffe/prose-1/1, 2; tailored_noncharacter_weights/prose-3/1, 2] -/
def RootData.separator (root : RootData) (db : Database) : Nat := match root.entry? db [0xFFFE] with
  | some (e :: _) => e.primary
  | _ => 0

/-- The ideograph whose derived weights two elements have (UTS #10 §10.1.3), if they are those of one. -/
def ideograph? (first second : CollationElement) : Option Nat :=
  let base := if Nat.blt first.primary 0xFB80 then 0xFB40 else 0xFB80
  match Nat.ble 0xFB40 first.primary && Nat.blt first.primary 0xFBC0 && second.secondary == 0 && Nat.ble 0x8000 second.primary with
  | true => some ((first.primary - base) * 0x8000 + (second.primary - 0x8000))
  | false => none

/-- Elements with the ideographs in their order by radical and stroke. Characters that are made of an ideograph have its
weights in their entries, so these are changed too. -/
def RootData.byRadical (root : RootData) : List CollationElement → List CollationElement
  | first :: second :: rest => match (ideograph? first second).map root.ideographs.get with
    | some (place + 1) => { first with primary := 0xFB40 } :: { second with primary := 0x8000 + place + 1 } :: root.byRadical rest
    | _ => first :: root.byRadical (second :: rest)
  | elements => elements
termination_by elements => elements.length

/-- The table of a root collation. What is variable is what is between the weight of U+FFFE and the last variable one. The
order of ideographs is left to implementations (UTS #35 Part 5, `#File_Format_FractionalUCA_txt`): that of UTS #10, by blocks
and code points, or the one by radical and stroke. -/
def RootData.table (root : RootData) (db : Database) (isByRadical : Bool := false) : ElementTable where
  db
  find? string := (root.entry? db string).map fun elements =>
    let elements := elements.map fun e =>
      { e with isVariable := Nat.blt (root.separator db) e.primary && Nat.ble e.primary root.lastVariable }
    if isByRadical then root.byRadical elements else elements
  longest := 3
  implicit c := if isByRadical then root.byRadical (implicitElements db c) else implicitElements db c
  separator := some (root.separator db)

end Unicode.Collation
