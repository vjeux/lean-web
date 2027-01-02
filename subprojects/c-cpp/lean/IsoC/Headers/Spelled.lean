import IsoC.Text

/-!
# Declarations of the library

A type as a header writes it, and how it is written in C: our headers are made from the names and the types of the functions when a program includes them, so that they go through the same translation as everything else.
-/

namespace IsoC.Headers

/-- A type in a declaration of the library. -/
inductive Spelled where
  /-- A basic type by its words, a structure by its tag, or a name that a header declares. -/
  | name (words : String)
  | qualified (qualifiers : List String) (of : Spelled)
  | pointer (to : Spelled)
  | array (of : Spelled)
  | function (result : Spelled) (parameters : List Spelled) (isVariadic : Bool)
deriving Repr, Inhabited

/-- A function that a header declares. -/
structure Prototype where
  header : String
  /-- The macro that has to be defined for it to be there (C23 7.1.2p2). -/
  condition : String
  place : Place
  /-- Which sentence of that paragraph it is. -/
  number : Nat
  name : String
  type : Spelled
deriving Repr, Inhabited

/-- Whether a pointer needs parentheses in front of what stands behind it. -/
def Spelled.isPointer : Spelled → Bool
  | .pointer _ => true
  | .qualified _ (.pointer _) => true
  | _ => false

mutual

/-- A declarator with a type around it, as C writes it (C23 6.7.7). -/
def Spelled.write (type : Spelled) (declarator : String) : String :=
  match type with
  | .name words => if declarator = "" then words else words ++ " " ++ declarator
  | .qualified qualifiers (.pointer to) => to.write ("*" ++ " ".intercalate qualifiers ++ (if declarator = "" then "" else " ") ++ declarator)
  | .qualified qualifiers of => " ".intercalate qualifiers ++ " " ++ of.write declarator
  | .pointer to =>
    match to with
    | .function .. | .array _ => to.write ("(*" ++ declarator ++ ")")
    | _ => to.write ("*" ++ declarator)
  | .array of => of.write (declarator ++ "[]")
  | .function result parameters isVariadic =>
    let own := Spelled.writeAll parameters
    let list := if isVariadic then own ++ ["..."] else if own.isEmpty then ["void"] else own
    result.write (declarator ++ "(" ++ ", ".intercalate list ++ ")")

/-- Some types as a program writes them. -/
def Spelled.writeAll : List Spelled → List String
  | [] => []
  | first :: rest => first.write "" :: Spelled.writeAll rest

end

end IsoC.Headers
