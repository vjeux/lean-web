import IsoC.Translate.Typed

/-!
# What the parts of a declaration say

And `Parts`: how those parts of a program are translated that can have each other in them, as an expression can have a type name with a structure in it, and that one the size of an array. Each part is given what translates the others, and
`IsoC.Translate.Whole` ties them together.
-/

namespace IsoC

open Grammar (Rule)

/-- Values for the parts of an object (C23 6.7.11). -/
structure Initial where
  /-- The type of the object, whose length an initializer can say (C23 6.7.11p23). -/
  type : Ty
  parts : List Part
  values : List Typed
deriving Repr, Inhabited

/-- The initializer of an object with `constexpr`: its values are computed at translation time (C23 6.7.2p5/2). -/
def Initial.settled (own : Initial) : Initial :=
  { own with values := own.values.map fun value => match value.known.value with | some known => { value with expr := .done (.value known) } | none => value }

/-- C23 6.7.13.2p1, 6.2.1p1/2, 6.2.3p1/6, 6.2.3p1/7 -/
structure Attribute where
  prefix_ : Option String
  name : String
  /-- The tokens in its parentheses. -/
  arguments : Option (List Lexeme)
deriving Repr, Inhabited

/-- What declaration specifiers, or specifiers and qualifiers, say (C23 6.7.1p7/1, 6.7.1p7/2). -/
structure Specifiers where
  /-- None where there is no type specifier, so that the type has to be inferred (C23 6.7.1p12, 6.7.10). -/
  type : Option Ty := none
  /-- Qualifiers for an inferred type. -/
  qualifiers : Qualifiers := {}
  isAtomic : Bool := false
  /-- What `register` and `inline` suggest beside their rules changes nothing here (C23 6.7.2p12/2, 6.7.5p6/3). -/
  storage : List String := []
  isInline : Bool := false
  isNoReturn : Bool := false
  /-- The strictest alignment that is asked for, where there is a specifier (C23 6.7.6p7). -/
  alignment : Option Nat := none
  /-- Whether it declares a tag, or the constants of an enumeration (C23 6.7.1p2). -/
  declares : Bool := false
  /-- Whether the type is `int` without `signed`, which as a bit-field is up to the implementation (C23 6.7.3.1p7). -/
  isPlainInt : Bool := false
  /-- Whether the type is a structure or a union without a tag (C23 6.7.3.2p15). -/
  isUntagged : Bool := false
deriving Repr, Inhabited

/-- Where a declarator stands. -/
inductive Setting where
  | ordinary
  /-- A parameter of a prototype, and one of a function that is defined. -/
  | parameter (isDefinition : Bool)
  /-- The declarator of a function definition (C23 6.9.2p8). -/
  | definition
  | member
  | typeName
deriving DecidableEq, Repr, Inhabited

/-- C23 6.7.7.4p5 -/
structure Parameter where
  name : Option String
  /-- Its adjusted type (C23 6.7.7.4p6, 6.7.7.4p7). -/
  type : Ty
  isRegister : Bool := false
  /-- How many elements an argument has to point to (C23 6.7.7.4p6/2), and the type of them. -/
  atLeast : Option (Expr × Ty) := none
deriving Repr, Inhabited

/-- What a declarator says. -/
structure Declarator where
  name : Option String
  type : Ty
  attributes : List Attribute := []
  /-- The parameters of the function that it declares itself. -/
  parameters : Option (List Parameter) := none
  /-- `static` in the outermost array of a parameter, with the number of elements, and the qualifiers in its brackets. -/
  atLeast : Option Expr := none
  inBrackets : Qualifiers := {}
  /-- Whether it is an identifier and nothing else, but for parentheses (C23 6.7.10p2). -/
  isPlain : Bool := true
deriving Repr, Inhabited

structure Parts where
  /-- Everything of C23 6.5. -/
  expression : Tree Rule → Translate Typed
  /-- A type name (C23 6.7.8), with the alignment that it asks for. The lengths in it stay to be evaluated. -/
  typeName : Tree Rule → Translate (Ty × Option Nat)
  /-- Specifiers; whether nothing but a semicolon follows is the second one (C23 6.7.3.4p11). -/
  specifiers : Tree Rule → Bool → Translate Specifiers
  /-- A declarator, or an abstract one, with the type that stands in front of it. -/
  declarator : Setting → Ty → Tree Rule → Translate Declarator
  /-- An initializer for an object of a type (C23 6.7.11). -/
  initializer : Ty → Tree Rule → Translate Initial
  /-- A declaration in a block, and what it does when it is reached. -/
  declaration : Tree Rule → Translate (List Statement)
  statement : Tree Rule → Translate Statement
  /-- What a name of the library means with these operands, that no function has. -/
  generic : String → List Typed → Translate Typed

/-- A type name that is not that of a compound literal: no alignment specifier stands in it (C23 6.7.6p2/1). -/
def Translate.plainTypeName (parts : Parts) (tree : Tree Rule) : Translate Ty := do
  let (type, alignment) ← parts.typeName tree
  if alignment.isSome then refuse "6.7.6" 2
  return type

end IsoC
