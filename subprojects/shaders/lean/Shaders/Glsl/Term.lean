import Shaders.Glsl.Number

/-!
# A shader that was checked

Every expression has its type and its precision, every name is the variable that it stands for, and every call the function that it calls. This is what runs. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- The two kinds of shaders [GLSL ES 3.00: 1.2/2; 2.1/2; 2.2/2; 2/1, 3, 4]. -/
inductive Stage where
  | vertex
  | fragment
deriving DecidableEq, Repr, Inhabited

/-- Which variable a name stands for. -/
inductive Variable where
  /-- One of the outermost scope, with its name. -/
  | global (name : String)
  /-- One of a function, with its number there. -/
  | «local» (number : Nat)
  /-- A member of a uniform block without a name of its instance [4.3.7/38], by the names of the block and of the member. -/
  | member (block name : String)
deriving DecidableEq, Repr, Inhabited, BEq, Hashable

/-- A function that somebody has written: its name and the types of its parameters, which are its own together [6.1/29, 30]. -/
abbrev Signature := String × List Ty

inductive Term where
  | constant (type : Ty) (value : Value) (precision : Option Precision := none)
  | variable (is : Variable) (type : Ty) (precision : Option Precision)
  /-- An element, a column or a component. -/
  | index (of at_ : Term) (type : Ty) (precision : Option Precision)
  | member (of : Term) (name : String) (type : Ty) (precision : Option Precision)
  /-- Components of a vector [5.5/13]. -/
  | swizzle (of : Term) (components : List Nat) (type : Ty) (precision : Option Precision)
  /-- `+`, `-`, `!` and `~`. -/
  | unary (operator : String) (of : Term) (type : Ty) (precision : Option Precision)
  /-- `++` and `--`; `isAfter`: the value is that from before [5.9/48, 49]. -/
  | step (isAfter isUp : Bool) (of : Term) (type : Ty) (precision : Option Precision)
  | binary (operator : String) (left right : Term) (type : Ty) (precision : Option Precision)
  | assign (operator : Option String) (left right : Term) (type : Ty) (precision : Option Precision)
  | choose (condition yes no : Term) (type : Ty) (precision : Option Precision)
  | comma (first second : Term) (type : Ty) (precision : Option Precision)
  | construct (type : Ty) (arguments : List Term) (precision : Option Precision)
  | builtin (name : String) (arguments : List Term) (type : Ty) (precision : Option Precision)
  | call (of : Signature) (arguments : List Term) (type : Ty) (precision : Option Precision)
deriving Inhabited

namespace Term

def type : Term → Ty
  | .constant t _ _ | .variable _ t _ | .index _ _ t _ | .member _ _ t _ | .swizzle _ _ t _ | .unary _ _ t _ | .step _ _ _ t _ | .binary _ _ _ t _ | .assign _ _ _ t _ | .choose _ _ _ t _
  | .comma _ _ t _ | .construct t _ _ | .builtin _ _ t _ | .call _ _ t _ => t

/-- Its precision, if it has one by itself [4.5.3/11 to 15]. -/
def precision : Term → Option Precision
  | .constant _ _ p => p
  | .variable _ _ p | .index _ _ _ p | .member _ _ _ p | .swizzle _ _ _ p | .unary _ _ _ p | .step _ _ _ _ p | .binary _ _ _ _ p | .assign _ _ _ _ p | .choose _ _ _ _ p | .comma _ _ _ p
  | .construct _ _ p | .builtin _ _ _ p | .call _ _ _ p => p

end Term

/-- How a parameter is passed [4.4/3 to 6; 6.1.1/5 to 9]. -/
inductive Passing where
  | «in»
  | out
  | inout
deriving DecidableEq, Repr, Inhabited

/-- What runs of a statement. -/
inductive Command where
  /-- A variable of a function with what it begins with, if it has an initializer. -/
  | declare (number : Nat) (type : Ty) (precision : Option Precision) (value : Option Term)
  | expression (is : Term)
  | block (body : List Command)
  | «if» (condition : Term) (yes no : List Command)
  /-- The body has the labels in it. -/
  | switch (selector : Term) (body : List Command)
  | «case» (value : Option Int)
  /-- `condition` has commands in front of it where it declares a variable. `isLate`: the body runs first, as in `do`. -/
  | loop (isLate : Bool) (condition : List Command × Term) (after : Option Term) (body : List Command)
  | «continue»
  | «break»
  | «return» (value : Option Term)
  | discard
deriving Inhabited

structure Routine where
  signature : Signature
  /-- The number of each parameter's variable, how it is passed, its type and its precision. -/
  parameters : List (Nat × Passing × Ty × Option Precision)
  returns : Ty
  precision : Option Precision
  /-- None of a function that is only declared. -/
  body : Option (List Command)
deriving Inhabited

/-- How a value goes from the vertices to a fragment [4.3.9]. [4.3.9/1] -/
structure Interpolation where
  isFlat : Bool := false
  isCentroid : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- What a variable of the outermost scope is for [4.3/4 to 9]. [4.3.1/1; 4.3.5/1] -/
inductive Storage where
  | plain
  | «const»
  | input
  | output
  | uniform
deriving DecidableEq, Repr, Inhabited

/-- [4.6.1/24] -/
structure GlobalVariable where
  name : String
  storage : Storage
  type : Ty
  precision : Option Precision
  interpolation : Interpolation := {}
  /-- Whether there is an interpolation qualifier of its own [4.3.9/2]. -/
  location : Option Nat := none
  isInvariant : Bool := false
  /-- Whether the language has it without a declaration. -/
  isBuiltIn : Bool := false
  initializer : Option Term := none
  place : Nat := 0
deriving Inhabited

/-- How the members of a block lie in memory [4.3.8.3/4, 23, 29]. -/
inductive Packing where
  | shared
  | packed
  | std140
deriving DecidableEq, Repr, Inhabited

/-- [4.3.8.3/5, 6] -/
structure BlockLayout where
  packing : Packing := .shared
  isRowMajor : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- A uniform block [4.3.7/3]. [4.3.7/2] -/
structure Block where
  name : String
  /-- Each member with whether its matrices are stored by rows. -/
  members : List (Field × Bool)
  layout : BlockLayout
  instance_ : Option String
  count : Option Nat
  place : Nat := 0
deriving Inhabited

/-- A shader that was compiled. [3.1/42] -/
structure Shader where
  version : Version
  stage : Stage
  structures : Structures
  variables : List GlobalVariable
  blocks : List Block
  routines : List Routine
  /-- The variables, members of blocks and functions that a statement mentions, wherever it is [3.10.1/1; 4.3.10/15]. -/
  used : List Variable
  warnings : List Wrong
deriving Inhabited

end Shaders.Glsl
