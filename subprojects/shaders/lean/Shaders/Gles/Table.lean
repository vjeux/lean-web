import Std

/-!
# What the tables of OpenGL ES 3.0 are made of

The types that the generated module of `Gen/` has. An enumerant is called by its name, as the text does. A number in brackets is that of a sentence of OpenGL ES 3.0.
-/

namespace Shaders.Gles

/-- A symbolic constant by its name, without the prefix of a language [2.1/47, 48]. -/
abbrev Enumerant := String

/-- The internal data type of a component: the letters in front of its bits [3.8.3.2/29, 43]. -/
inductive Kind where
  | unsignedNormalized
  | signedNormalized
  | unsignedInteger
  | signedInteger
  | float
deriving DecidableEq, Repr, Inhabited

def Kind.isInteger : Kind → Bool
  | .unsignedInteger | .signedInteger => true
  | _ => false

def Kind.isNormalized : Kind → Bool
  | .unsignedNormalized | .signedNormalized => true
  | _ => false

/-- A component of an internal format, with the bits that it has at least [3.8.3.1/2]. -/
structure Component where
  kind : Kind
  bits : Nat
deriving DecidableEq, Repr, Inhabited

/-- A row of table 3.2 or 3.3: a format and a type of pixels, how many bytes one has, and the internal formats that they can be given for. -/
structure Combination where
  format : Enumerant
  type : Enumerant
  bytes : Nat
  internal : List Enumerant
deriving DecidableEq, Repr, Inhabited

/-- A row of table 3.13: red, green, blue and alpha, and the bits of a shared exponent. -/
structure ColorFormat where
  name : Enumerant
  base : Enumerant
  components : List (Option Component)
  shared : Nat
  isRenderable : Bool
  isFilterable : Bool
deriving DecidableEq, Repr, Inhabited

/-- A row of table 3.14. -/
structure DepthFormat where
  name : Enumerant
  base : Enumerant
  depth : Option Component
  stencil : Option Component
deriving DecidableEq, Repr, Inhabited

/-- A row of table 2.7: a parameter of a buffer object with its first value, and the enumerants that it can have, if it is one. -/
structure BufferParameter where
  name : Enumerant
  initial : String
  legal : List Enumerant
deriving DecidableEq, Repr, Inhabited

/-- A row of table 3.11: the components of a base format by their letters, each with the element of a pixel that it gets. -/
structure BaseFormat where
  name : Enumerant
  components : List (Char × Char)
deriving DecidableEq, Repr, Inhabited

/-- A row of table 3.12. -/
structure EffectiveFormat where
  format : Enumerant
  type : Enumerant
  effective : Enumerant
deriving DecidableEq, Repr, Inhabited

/-- A row of table 3.19. -/
structure CompressedFormat where
  name : Enumerant
  base : Enumerant
deriving DecidableEq, Repr, Inhabited

/-- What a parameter of a texture can have (table 3.20). -/
inductive Legal where
  | enumerants (all : List Enumerant)
  /-- An integer that isn't negative. -/
  | natural
  /-- Any number. -/
  | number
deriving DecidableEq, Repr, Inhabited

/-- The type of a datum that a command gets or gives (table 2.2). -/
inductive DataType where
  | enumerant
  | integer
  | unsigned
  | long
  | unsignedLong
  | size
  | longSize
  | offset
  | number
  | truth
  | flags
  | sync
  | character
  /-- Bytes of any type. -/
  | memory
  | nothing
deriving DecidableEq, Repr, Inhabited

/-- How a parameter is given: itself, or a pointer to data that the command reads, or to where it writes some. -/
inductive Passing where
  | itself
  | read
  | written
deriving DecidableEq, Repr, Inhabited

structure Parameter where
  name : String
  type : DataType
  passing : Passing
deriving DecidableEq, Repr, Inhabited

/-- A command as the text declares it: what it returns, and its parameters [2.3/13 to 35]. -/
structure Prototype where
  section_ : String
  name : String
  returns : DataType
  parameters : List Parameter
deriving DecidableEq, Repr, Inhabited

end Shaders.Gles
