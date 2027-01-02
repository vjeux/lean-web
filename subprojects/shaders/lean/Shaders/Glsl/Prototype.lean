/-!
# Built-in functions and variables as the texts write them

What the tables of chapter 8 and the declarations of chapter 7 have, before anything is made of it.
-/

namespace Shaders.Glsl

/-- A parameter of a prototype. -/
structure Written where
  isOut : Bool
  precision : Option String
  type : String
  name : String
  /-- It stands between brackets, `[, float bias]`. -/
  isOptional : Bool
deriving Repr, Inhabited

/-- A prototype, with the number of its section. -/
structure Prototype where
  section_ : String
  precision : Option String
  returns : String
  name : String
  parameters : List Written
deriving Repr, Inhabited

/-- A variable that is there without a declaration. `storage` is the qualifier in front of it, or the name of the structure that it is a member of. -/
structure BuiltInVariable where
  section_ : String
  storage : String
  precision : Option String
  type : String
  name : String
  count : Option String
  value : Option Int
deriving Repr, Inhabited

end Shaders.Glsl
