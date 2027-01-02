import Shaders.Glsl.Parse

/-!
# A shader without its punctuation

What the rules of chapter 9 say about a shader, with the place of each part. Nothing is checked here but what the trees of the grammar leave open. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

open Shaders.Syntax

/-- The precision qualifiers, the lowest first [4.5.3/2 to 7; 12.3/7]. -/
inductive Precision where
  | lowp
  | mediump
  | highp
deriving DecidableEq, Repr, Inhabited

/-- What can stand in front of a type, in the order of the text. -/
inductive Qualifier where
  | «const»
  | «in»
  | out
  | inout
  | centroidIn
  | centroidOut
  | uniform
  | «attribute»
  | varying
  | smooth
  | flat
  | invariant
  /-- `layout(…)`, each identifier with its number if it has one [4.3.8/9 to 13]. -/
  | layout (ids : List (String × Option Nat))
deriving DecidableEq, Repr, Inhabited

mutual
/-- An expression, with the number of its first word [5.9/1 to 10]. -/
inductive Expr where
  | name (is : String) (place : Nat)
  | int (is : Nat) (isUnsigned : Bool) (place : Nat)
  /-- Digits, and the power of ten that they are multiplied with. -/
  | float (digits : Nat) (exponent : Int) (place : Nat)
  | bool (is : Bool) (place : Nat)
  | index (of at_ : Expr) (place : Nat)
  | field (of : Expr) (name : String) (place : Nat)
  /-- `a.length()` -/
  | method (of : Expr) (name : String) (arguments : List Expr) (place : Nat)
  | call (name : String) (arguments : List Expr) (place : Nat)
  | construct (type : TypeExpr) (arguments : List Expr) (place : Nat)
  /-- `++a`, `--a`, `+a`, `-a`, `!a`, `~a`, and behind an operand `a++` and `a--` as `p++` and `p--`. -/
  | unary (operator : String) (of : Expr) (place : Nat)
  | binary (operator : String) (left right : Expr) (place : Nat)
  /-- `=`, and for `+=` and its like the operator. -/
  | assign (operator : Option String) (left right : Expr) (place : Nat)
  | choose (condition yes no : Expr) (place : Nat)
  | comma (first second : Expr) (place : Nat)

/-- A type as it is written: its keyword, its name or a structure that is declared there, and behind it perhaps brackets with a size or without one. -/
inductive TypeExpr where
  | mk (precision : Option Precision) (base : BaseType) (array : Option (Option Expr)) (place : Nat)

inductive BaseType where
  | keyword (is : Token)
  | named (name : String)
  | struct (name : Option String) (members : List Member)

/-- A declaration of members: their qualifiers, their type, and each name with its brackets. -/
inductive Member where
  | mk (qualifiers : List Qualifier) (type : TypeExpr) (names : List (String × Option (Option Expr) × Nat))
end

instance : Inhabited Expr := ⟨.bool false 0⟩
instance : Inhabited TypeExpr := ⟨.mk none (.keyword .VOID) none 0⟩
instance : Inhabited Member := ⟨.mk [] default []⟩

def TypeExpr.precision : TypeExpr → Option Precision | .mk p _ _ _ => p
def TypeExpr.array : TypeExpr → Option (Option Expr) | .mk _ _ a _ => a
def TypeExpr.base : TypeExpr → BaseType | .mk _ b _ _ => b
def TypeExpr.place : TypeExpr → Nat | .mk _ _ _ n => n

/-- One name of a declaration, with its brackets and its initializer. -/
structure Declared where
  name : String
  array : Option (Option Expr) := none
  initializer : Option Expr := none
  place : Nat
deriving Inhabited

structure ParameterExpr where
  qualifiers : List Qualifier
  type : TypeExpr
  name : Option String := none
  array : Option (Option Expr) := none
  place : Nat
deriving Inhabited

structure FunctionExpr where
  qualifiers : List Qualifier
  returns : TypeExpr
  name : String
  parameters : List ParameterExpr
  place : Nat
deriving Inhabited

/-- A declaration [GLSL ES 3.00: 4/5; 9/124 to 133]. -/
inductive Declaration where
  | prototype (is : FunctionExpr)
  /-- Variables; without a name there is only a type [4.8/1]. -/
  | variables (qualifiers : List Qualifier) (type : TypeExpr) (names : List Declared) (place : Nat)
  /-- `invariant a, b;` [4.6.1/12]. -/
  | invariant (names : List (String × Nat)) (place : Nat)
  | precision (is : Precision) (type : TypeExpr) (place : Nat)
  /-- An interface block with the name of its instance, if it has one [4.3.7/5 to 15]. -/
  | block (qualifiers : List Qualifier) (name : String) (members : List Member) (instance_ : Option String) (array : Option Expr) (place : Nat)
  /-- Qualifiers alone: `layout(std140) uniform;` [4.3.8/4]. -/
  | qualifiers (all : List Qualifier) (place : Nat)
deriving Inhabited

/-- A condition of `while` and `for`: an expression, or a variable that is declared there [6.3/21; 12.25/5]. -/
inductive ConditionExpr where
  | expression (is : Expr)
  | variable (qualifiers : List Qualifier) (type : TypeExpr) (name : String) (initializer : Expr) (place : Nat)
deriving Inhabited

/-- A statement [GLSL ES 3.00: 6/15 to 19]. [GLSL ES 3.00: 6/14; 6.2/5, 7, 8] -/
inductive Stmt where
  | declare (is : Declaration)
  | expression (is : Option Expr) (place : Nat)
  /-- A compound statement; `isScope`: whether it has a scope of its own. -/
  | block (isScope : Bool) (body : List Stmt) (place : Nat)
  | «if» (condition : Expr) (yes : Stmt) (no : Option Stmt) (place : Nat)
  | switch (selector : Expr) (body : List Stmt) (place : Nat)
  | «case» (value : Option Expr) (place : Nat)
  | «while» (condition : ConditionExpr) (body : Stmt) (place : Nat)
  | doWhile (body : Stmt) (condition : Expr) (place : Nat)
  | «for» (first : Stmt) (condition : Option ConditionExpr) (after : Option Expr) (body : Stmt) (place : Nat)
  | «continue» (place : Nat)
  | «break» (place : Nat)
  | «return» (value : Option Expr) (place : Nat)
  | discard (place : Nat)
deriving Inhabited

/-- What stands at the outermost level [GLSL ES 3.00: 6/7 to 13; 9/344 to 348]. -/
inductive Global where
  | declare (is : Declaration)
  | function (is : FunctionExpr) (body : List Stmt)
deriving Inhabited

end Shaders.Glsl
