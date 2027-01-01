import Rust.Names.World
import Rust.Syntax.Literal

/-!
# What is written, with its names resolved (names.resolution)

"Primary name resolution" gives every path, variable and label of a signature or a body what it refers to, as far as names alone can tell. What comes out is here: types, patterns, expressions and
blocks, without macros, and with what the Reference explains by other Rust (`for`, `while let`, `?`) written as that. What is left of a path then can only be resolved by types
(names.resolution.type-relative).
-/

namespace Rust.Written

open Names Syntax

/-- The number of a variable in its body. -/
abbrev LocalId := Nat
/-- The number of a loop or a labeled block in its body: what `break` leaves. -/
abbrev LabelId := Nat

/-- A lifetime as it's written. -/
inductive Life where
  /-- "The `'static` lifetime" (names.scopes.lifetimes.special). -/
  | static
  /-- None was written. -/
  | elided
  /-- "The placeholder lifetime, `'_`" (lifetime-elision.function.explicit-placeholder). -/
  | placeholder
  /-- A parameter of the item or of what it belongs to, counted from the outermost. -/
  | param (index : Nat) (name : String)
  /-- One that a `for<…>` has bound: how many others stand in between, and which one of it. -/
  | bound (depth index : Nat) (name : String)
  deriving BEq, Repr, Inhabited, DecidableEq

/-- What the names at the beginning of a path refer to. -/
inductive Ref where
  | item (id : ItemId)
  /-- The constructor of a tuple or unit struct, or of such a variant. -/
  | ctor (id : ItemId)
  | primitive (name : String)
  /-- A type parameter, counted from the outermost; `Self` is the first one of a trait. -/
  | typeParam (index : Nat) (name : String)
  | constParam (index : Nat) (name : String)
  /-- `Self` in an implementation, or in the definition of a struct, an enum or a union (names.scopes.self.def-scope). -/
  | selfOf (item : ItemId)
  /-- "The implicit `Self` constructor in the value namespace of an implementation" (names.scopes.self.impl-scope). -/
  | selfCtor (item : ItemId)
  | module (id : ModId)
  deriving BEq, Repr, Inhabited, DecidableEq

/-- The operators with two operands that evaluate both (expr.arith-logic, expr.cmp). -/
inductive BinaryOp where
  | add | sub | mul | div | rem | and | or | xor | shl | shr
  | eq | ne | lt | le | gt | ge
  deriving BEq, Repr, Inhabited, DecidableEq

def BinaryOp.isComparison : BinaryOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- How a closure or an async block was written. -/
structure ClosureHead where
  isMove : Bool := false
  isAsync : Bool := false
  isConst : Bool := false
  deriving BEq, Repr, Inhabited

mutual
/-- A type as it's written. -/
inductive Ty where
  /-- "The never type `!`" (type.never). -/
  | never
  /-- "The inferred type asks the compiler to infer the type if possible" (type.inferred). -/
  | inferred
  | path (own : Path)
  | reference (life : Life) (isMut : Bool) (to : Ty)
  | pointer (isMut : Bool) (to : Ty)
  | slice (of : Ty)
  | array (of : Ty) (length : Const)
  | tuple (parts : List Ty)
  /-- A function pointer type (type.fn-pointer), with the lifetimes that its `for` binds. -/
  | function (binder : List String) (isUnsafe : Bool) (abi : String) (params : List Ty) (isVariadic : Bool) (result : Ty)
  /-- `dyn` with its bounds (type.trait-object). -/
  | object (bounds : List Bound)
  /-- `impl` with its bounds behind `->` or in the value of an associated type: "an abstract return type" (type.impl-trait.return), by its number in the signature. -/
  | opaque (index : Nat) (bounds : List Bound)
  /-- A type of the library whose values a pattern restricts, `pattern_type!(u32 is 1..)`. -/
  | restricted (of : Ty) (by' : Pat)
  /-- `unsafe<'a> &'a T`, which the library can name. -/
  | unsafeBinder (binder : List String) (of : Ty)
  /-- What was refused already. -/
  | wrong

/-- A constant in a type: the length of an array, or a generic argument. -/
inductive Const where
  | literal (value : LiteralValue) (type : LiteralType) (isNegative : Bool)
  | path (own : Path)
  /-- Any other expression, which is an item of its own without a name. -/
  | body (id : ItemId)
  /-- "An inferred const" (items.generics.const.inferred). -/
  | inferred

/-- A path, as far as names tell what it refers to. The segments of `own` stand for the item and what it's in, and `rest` waits for types. -/
inductive Path where
  | resolved (ref : Ref) (own : List Segment) (rest : List Segment)
  /-- `<T>::name` (paths.qualified). -/
  | ofType (type : Ty) (rest : List Segment)
  /-- `<T as Trait>::name`. -/
  | ofTrait (type : Ty) (trait : ItemId) (own : List Segment) (rest : List Segment)

inductive Segment where
  | mk (name : Ident) (args : Option Args)

/-- The generic arguments of a segment. -/
inductive Args where
  /-- `isCalled` is for `Fn(A, B) -> C`: one tuple of types, and `Output` among the associated ones. -/
  | mk (these : List Arg) (associated : List Associated) (isCalled : Bool)

inductive Arg where
  | life (own : Life)
  | type (own : Ty)
  | const (own : Const)

/-- What a path says of an associated item: `Item = T`, `N = 3` or `Item: Bound`. -/
inductive Associated where
  | isType (name : Ident) (args : Option Args) (type : Ty)
  | isConst (name : Ident) (args : Option Args) (value : Const)
  | isBounded (name : Ident) (args : Option Args) (bounds : List Bound)

/-- A bound on a type (bound). -/
inductive Bound where
  /-- `for<'a> Trait<'a>`, which `?` relaxes; `isConst` is the library's `[const] Trait` and `const Trait`. -/
  | trait (binder : List String) (isRelaxed : Bool) (isConst : Bool) (trait : ItemId) (own : List Segment)
  | life (own : Life)
  /-- "Use bounds: certain bounds lists may include a `use<..>` bound to control which generic parameters are captured" (bound.use). -/
  | use (these : List Arg)

inductive Pat where
  | mk (offset : Nat) (is : PatIs)

inductive PatIs where
  | wildcard
  /-- `..` in a tuple, a tuple struct or a slice. -/
  | rest
  /-- A variable: `reference` says whether it's `ref` or `ref mut`. -/
  | variable (id : LocalId) (reference : Option Bool) (isMut : Bool) (inner : Option Pat)
  | literal (isNegative : Bool) (value : LiteralValue) (type : LiteralType)
  | range (from' to : Option Expr) (isInclusive : Bool)
  | reference (isMut : Bool) (to : Pat)
  | struct (path : Path) (fields : List PatField) (hasRest : Bool)
  | tupleStruct (path : Path) (items : List Pat)
  | path (own : Path)
  | tuple (items : List Pat)
  | slice (items : List Pat)
  | any (these : List Pat)
  /-- `deref!(…)` of the library. -/
  | dereferenced (to : Pat)
  /-- `!null` of the library's restricted types. -/
  | notNull
  /-- "Default binding modes do not apply" in it (expr.assign.destructure.default-binding). -/
  | exact (of : Pat)
  | wrong

inductive PatField where
  | mk (name : Ident) (pattern : Pat)

inductive Expr where
  | mk (offset : Nat) (is : ExprIs)

inductive ExprIs where
  | literal (value : LiteralValue) (type : LiteralType)
  | local (id : LocalId)
  | path (own : Path)
  | borrow (isMut : Bool) (of : Expr)
  /-- "`&raw const` and `&raw mut` are the raw borrow operators." (expr.operator.borrow.raw) -/
  | rawBorrow (isMut : Bool) (of : Expr)
  | dereference (of : Expr)
  | not (of : Expr)
  | negate (of : Expr)
  | binary (op : BinaryOp) (left right : Expr)
  /-- `&&` and `||` (expr.bool-logic). -/
  | lazy (isAnd : Bool) (left right : Expr)
  | cast (of : Expr) (to : Ty)
  | assign (place value : Expr)
  | assignWith (op : BinaryOp) (place value : Expr)
  /-- `_` on the left side of an assignment (expr.placeholder). -/
  | placeholder
  | array (items : List Expr)
  | repeated (item : Expr) (length : Const)
  | tuple (items : List Expr)
  | struct (path : Path) (fields : List ExprField) (base : Base)
  | call (function : Expr) (arguments : List Expr)
  | method (receiver : Expr) (name : Segment) (arguments : List Expr)
  /-- A field by its name or its number. -/
  | field (of : Expr) (name : Ident)
  | index (of by' : Expr)
  | closure (head : ClosureHead) (params : List Param) (result : Option Ty) (body : Expr)
  /-- `async { … }` (expr.block.async). -/
  | async (isMove : Bool) (body : Block)
  | await (of : Expr)
  /-- `const { … }` (expr.block.const). -/
  | constant (of : Block)
  | block (label : Option LabelId) (own : Block)
  /-- `isNew`: whether the temporaries of the condition are dropped before the `else` block, as from the 2024 edition on. -/
  | if (condition consequent : Expr) (alternative : Option Expr) (isNew : Bool)
  /-- `let` in a condition. -/
  | let (pattern : Pat) (scrutinee : Expr)
  | loop (label : LabelId) (body : Block)
  | match (scrutinee : Expr) (arms : List Arm)
  | break (label : LabelId) (value : Option Expr)
  | continue (label : LabelId)
  | return (value : Option Expr)
  /-- The offset of a field in a type, by the names that lead to it (core::mem::offset_of). -/
  | offsetOf (type : Ty) (fields : List Ident)
  | ascribed (of : Expr) (type : Ty)
  /-- `asm!`, or `naked_asm!`. -/
  | asm (isNaked : Bool) (own : List Word)
  /-- What a macro has written under a `cfg` that is false. -/
  | absent
  /-- `unsafe` binders of the library, whose values are those of the type behind them. -/
  | wrapBinder (of : Expr) (type : Option Ty)
  | unwrapBinder (of : Expr) (type : Option Ty)
  | wrong

inductive ExprField where
  | mk (name : Ident) (value : Expr)

/-- What fills the fields that a struct expression doesn't name (expr.struct.update). -/
inductive Base where
  | none
  | of (value : Expr)
  /-- `..` without an expression, in the pattern of a destructuring assignment. -/
  | rest

inductive Param where
  | mk (pattern : Pat) (type : Option Ty)

inductive Arm where
  | mk (pattern : Pat) (guard : Option Expr) (body : Expr)

inductive Stmt where
  /-- `isSuper` is the library's `super let`. -/
  | let (pattern : Pat) (type : Option Ty) (initializer : Option Expr) (otherwise : Option Block) (isSuper : Bool)
  /-- `hasSemicolon`: whether its value is thrown away whatever it is. -/
  | expr (own : Expr) (hasSemicolon : Bool)

/-- A block: its statements, and its final operand. `isUnsafe`: "a block of code can be prefixed with the `unsafe` keyword to permit unsafe operations" (expr.block.unsafe.intro).
`isNew`: whether the temporaries of the final operand are dropped before the variables of the block, as from the 2024 edition on. -/
inductive Block where
  | mk (isUnsafe : Bool) (statements : List Stmt) (result : Option Expr) (module : ModId) (isNew : Bool) (offset : Nat)
end

instance : Inhabited Ty := ⟨.wrong⟩
instance : Inhabited Const := ⟨.inferred⟩
instance : Inhabited Path := ⟨.ofType .wrong []⟩
instance : Inhabited Segment := ⟨.mk default none⟩
instance : Inhabited Args := ⟨.mk [] [] false⟩
instance : Inhabited Arg := ⟨.type .wrong⟩
instance : Inhabited Bound := ⟨.life .elided⟩
instance : Inhabited Pat := ⟨.mk 0 .wrong⟩
instance : Inhabited PatIs := ⟨.wrong⟩
instance : Inhabited Expr := ⟨.mk 0 .wrong⟩
instance : Inhabited ExprIs := ⟨.wrong⟩
instance : Inhabited Base := ⟨.none⟩
instance : Inhabited Param := ⟨.mk default none⟩
instance : Inhabited Arm := ⟨.mk default none default⟩
instance : Inhabited Block := ⟨.mk false [] none 0 false 0⟩
instance : Inhabited Stmt := ⟨.expr default false⟩

def Segment.name : Segment → Ident
  | .mk name _ => name

def Segment.args : Segment → Option Args
  | .mk _ args => args

def Expr.offset : Expr → Nat
  | .mk offset _ => offset

def Expr.is : Expr → ExprIs
  | .mk _ is => is

def Pat.offset : Pat → Nat
  | .mk offset _ => offset

def Pat.is : Pat → PatIs
  | .mk _ is => is

/-- A variable of a body. -/
structure Variable where
  name : Ident
  isMut : Bool := false
  deriving Inhabited, Repr

/-- The parameter of a generic item. -/
inductive ParamIs where
  | life
  | type
  | const (type : Ty)
  deriving Inhabited

structure GenericParam where
  name : Ident
  is : ParamIs
  /-- "Generic parameters … may have a default" (items.generics.const.defaults, items.generics.syntax). -/
  default : Option Arg := none
  /-- The bounds that stand behind its name. -/
  bounds : List Bound := []
  /-- Whether it stands for an `impl Trait` in a parameter's type: "an anonymous type parameter" (type.impl-trait.param). -/
  isAnonymous : Bool := false
  deriving Inhabited

/-- An item of a `where` clause (items.generics.where). -/
inductive Where where
  | type (binder : List String) (type : Ty) (bounds : List Bound)
  | life (own : Life) (bounds : List Life)
  deriving Inhabited

/-- The parameters that an item has itself, with what they have to fulfill. `before` says how many there are in front of them: those of the trait or the implementation that it belongs to. -/
structure Generics where
  before : Nat := 0
  params : Array GenericParam := #[]
  wheres : List Where := []
  deriving Inhabited

/-- How the first parameter of a method is written (items.associated.fn.method). -/
inductive SelfParam where
  /-- `self` or `mut self`, and `self: T`. -/
  | value
  /-- "`&'lt self`, `&'lt mut self`" -/
  | reference (life : Life) (isMut : Bool)
  | typed
  deriving Inhabited, BEq, Repr

/-- The signature of a function. -/
structure Signature where
  isConst : Bool := false
  isAsync : Bool := false
  isUnsafe : Bool := false
  /-- "The `safe` function is semantically only allowed when used in an `extern` block" (items.fn.safety-qualifiers). -/
  isSafe : Bool := false
  abi : String := "Rust"
  selfParam : Option SelfParam := none
  params : List Ty := []
  isVariadic : Bool := false
  result : Ty := .tuple []
  /-- The bounds of each `impl Trait` behind `->`. -/
  opaques : Array (List Bound) := #[]
  deriving Inhabited

/-- A body: what a function does, or what gives a constant its value. -/
structure Body where
  params : List Pat := []
  value : Expr := default
  variables : Array Variable := #[]
  labels : Nat := 0
  deriving Inhabited

end Rust.Written
