import Rust.Lexer.Characters

/-!
# What a production of the lexer can begin with

Nearly every alternative that the lexer tries fails at its first character. This finds for each production which characters that can be, from the grammar itself, so that it needs no try. The
sets are only ever too large: an alternative that could match is never left out, and what a try gives is what it gave before.
-/

namespace Rust.Lexer

open Grammar Grammar.Reference

/-- The characters that something can begin with: a bit for each of ASCII, whether any other can be one, and whether it can match without taking one. -/
structure Begins where
  ascii : Nat := 0
  others : Bool := false
  isEmpty : Bool := false
  deriving Inhabited, BEq

def Begins.or (one other : Begins) : Begins := ⟨one.ascii ||| other.ascii, one.others || other.others, one.isEmpty || other.isEmpty⟩

/-- Everything but nothing at all. -/
def Begins.any : Begins := ⟨2 ^ 128 - 1, true, false⟩

/-- Those of ASCII that a question holds for, and all others. -/
def Begins.such (holds : Char → Bool) (others : Bool) : Begins :=
  ⟨(List.range 128).foldl (fun all i => if holds (Char.ofNat i) then all ||| 2 ^ i else all) 0, others, false⟩

section
variable (reads : Reads Char) (known : Name → Begins)

mutual
def beginsOf : Expr Name → Begins
  | .name n => known n
  | .text signs => match signs.toList with
    | c :: _ => if c.toNat < 128 then ⟨2 ^ c.toNat, false, false⟩ else ⟨0, true, false⟩
    | [] => ⟨0, false, true⟩
  | .range first last => .such (fun c => first ≤ c && c ≤ last) (128 ≤ last.toNat)
  | .property p => .such (reads.has p) true
  | .seq parts => beginsOfAll parts
  | .choice ways => beginsOfAny ways
  | .times what least _ | .counted _ what least _ => if least == 0 then { beginsOf what with isEmpty := true } else beginsOf what
  | .such what _ _ => beginsOf what
  | .except _ => .any
  /- Of a number, what comes again, what is only looked at and a cut it says nothing. -/
  | .number _ _ | .again _ _ | .isNext _ | .notNext _ | .cut => { Begins.any with isEmpty := true }

def beginsOfAll : List (Expr Name) → Begins
  | [] => ⟨0, false, true⟩
  | part :: parts =>
    let own := beginsOf part
    if own.isEmpty then Begins.or { own with isEmpty := false } (beginsOfAll parts) else own

def beginsOfAny : List (Expr Name) → Begins
  | [] => {}
  | way :: ways => (beginsOf way).or (beginsOfAny ways)
end

/-- The sets of all productions, which grow until nothing is added. -/
def beginsRounds (rule : Name → Expr Name) : (most : Nat) → Array Begins → Array Begins
  | 0, all => all
  | most + 1, all =>
    let next := names.map fun n => beginsOf reads (fun m => all.getD m.ctorIdx {}) (rule n)
    if next == all then all else beginsRounds rule most next
end

/-- The characters behind an identifier at the start of an input. -/
def behindName (reads : Reads Char) : List Char → List Char
  | c :: rest => if reads.has .xidContinue c then behindName reads rest else c :: rest
  | [] => []

/-- Whether a production can match at the start of an input, as far as its first character says. A reserved prefix needs its sign right behind the name that it begins with. -/
def mayMatch (reads : Reads Char) (all : Array Begins) (n : Name) (input : List Char) : Bool :=
  match input with
  | c :: rest =>
    let own := all.getD n.ctorIdx .any
    (own.isEmpty || (if c.toNat < 128 then own.ascii.testBit c.toNat else own.others)) && match n with
      | .RESERVED_TOKEN_DOUBLE_QUOTE => (behindName reads rest).head? == some '"'
      | .RESERVED_TOKEN_SINGLE_QUOTE => (behindName reads rest).head? == some '\''
      | .RESERVED_TOKEN_POUND => (behindName reads rest).head? == some '#'
      | _ => true
  | [] => true

end Rust.Lexer
