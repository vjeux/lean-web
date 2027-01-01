import IsoC.Arithmetic
import IsoC.Evaluation

/-!
# A program after translation

Every name is resolved here, every conversion is written out, and each operator has the types that it works with (spec 072, Terms). A run needs nothing else of the program's text.
-/

namespace IsoC

/-- An object that a declaration, a string literal or a compound literal makes: one of the whole program, or one of each execution of a function, by its number there. -/
inductive ObjectId where
  | static (number : Nat)
  | automatic (number : Nat)
deriving DecidableEq, Repr, Inhabited, Hashable

/-- What the pragmas of the standard say where an operation stands (C23 6.10.8p2, 7.3.4, 7.6.2 to 7.6.4, 7.12.3). -/
structure Pragmas where
  contracts : Bool := true
  /-- Whether the program may look at the floating-point environment, and change it. -/
  accesses : Bool := false
  /-- A direction of rounding that is known at translation time; none for the one of the environment. -/
  rounding : Option Floating.Direction := none
  decimalRounding : Option Floating.Direction := none
  limitsRange : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The operation of a compound assignment, `++` or `--` (C23 6.5.17.3, 6.5.3.5, 6.5.4.2). -/
inductive Operation where
  /-- The left operand is converted to this type first, and the right one has been. -/
  | arithmetic (operator : Binary) (type : Ty)
  /-- A pointer goes so many elements forward or back. -/
  | advance (isBack : Bool) (element : Ty)
deriving DecidableEq, Repr, Inhabited

/-- What a generic function of <stdatomic.h> does with an object. Its operands are the object, then what the text gives it behind that, and at last the order, or both orders. -/
inductive AtomicOperation where
  /-- C23 7.17.2.2, which isn't atomic. -/
  | init
  /-- C23 7.17.7.2 to 7.17.7.4 -/
  | store
  | load
  | exchange
  /-- C23 7.17.7.5 -/
  | compareExchange (isWeak : Bool)
  /-- C23 7.17.7.6; for a pointer, the type of what that points to. -/
  | fetch (operator : Binary) (element : Option Ty)
deriving DecidableEq, Repr, Inhabited

inductive Operator where
  /-- The object that an identifier designates (C23 6.5.2p3/1), a string literal or the object of a compound literal. -/
  | object (own : ObjectId) (type : Ty)
  /-- C23 6.5.2p3/2 -/
  | function (number : Nat) (type : Ty)
  /-- The object or the function that a pointer points to (C23 6.5.4.3p4). `type` is that of what is designated. -/
  | indirect (type : Ty)
  /-- A member of an object (C23 6.5.3.4p3). An array without a length at the end of a structure is as long as there is room (C23 6.7.3.2p20/5). `padding` has the bytes of the structure that get unspecified values when something is stored in the
  member, by their places and lengths (C23 6.2.6.1p6, 6.2.6.1p7). `location` has the bytes of the memory location that a bit-field is in (C23 3.17p1). -/
  | member (own : Part) (isFlexible : Bool) (padding : List (Nat × Nat)) (location : Option (Nat × Nat))
  /-- A member of a value that no object has (C23 6.5.3.4p3/2). -/
  | part (own : Part)
  /-- An object with temporary lifetime for a value that has an array in it (C23 6.2.4p8). -/
  | keep (type : Ty)
  /-- The value that an object has (C23 6.3.3.1p2), with the type of the lvalue. -/
  | load (type : Ty)
  /-- The address of an object or a function (C23 6.5.4.3p3/5, 6.3.3.1p4). -/
  | address (type : Ty)
  /-- Where the first element of an array is (C23 6.3.3.1p3); `element` is the type of that. -/
  | decay (element : Ty)
  | convert (from_ to : Ty) (pragmas : Pragmas)
  | unary (operator : Unary) (type : Ty)
  /-- On two operands of this type, which both are converted already; those of a shift have types of their own. -/
  | binary (operator : Binary) (type : Ty) (pragmas : Pragmas)
  /-- C23 6.5.7p9 -/
  | advance (isBack : Bool) (element : Ty)
  /-- C23 6.5.7p10 -/
  | distance (element : Ty)
  /-- Two pointers, which have the same type (C23 6.5.9p6, 6.5.10p7). -/
  | compare (operator : Binary)
  /-- A value goes into an object (C23 6.5.17.2p2). `type` is that of the lvalue. -/
  | assign (type : Ty)
  /-- The same with what was there; `isOld` where the result is the value from before (C23 6.5.3.5p2). `value` is the type of the other operand. -/
  | update (type : Ty) (operation : Operation) (isOld : Bool) (pragmas : Pragmas)
  /-- The function first, and then its arguments; `type` is that of the function, and `more` has the types of the arguments for which it has no parameters (C23 6.5.3.3). What the pragmas say counts for some functions of the library, too
  (C23 7.6.3p4). -/
  | call (type : Ty) (more : List Ty) (pragmas : Pragmas)
  /-- Values for the parts of an object, one for each operand, and zero for everything else of it (C23 6.7.11). The result is the object. -/
  | initialize (own : ObjectId) (type : Ty) (parts : List Part)
  /-- How many elements arrays with a variable length have, by the numbers of these lengths (C23 6.7.7.3p5). -/
  | lengths (numbers : List Nat)
  /-- The size of a type that isn't known before (C23 6.5.4.5p2/4). -/
  | sizeOf (type : Ty)
  /-- Which one of two nobody knows: 0 or 1, as the paragraph leaves it open. -/
  | choose (clause : String) (paragraph : Nat)
  /-- An operation on the atomic object that the first operand points to, with the type of that (C23 7.17.7). -/
  | atomic (own : AtomicOperation) (type : Ty)
  /-- A number in the complex domain from its two parts (C23 7.3.9.3p2). -/
  | complex (type : FloatingType)
  /-- What its operand was is no matter. -/
  | forget
  /-- `kill_dependency` (C23 7.17.3.2p2). -/
  | kill
  /-- Something that has no meaning as soon as it is evaluated. -/
  | stop (why : Stop)
deriving DecidableEq, Repr, Inhabited

/-- What an operand is when it has been evaluated. -/
inductive Operand where
  | value (own : Value)
  /-- An lvalue: a pointer to the first byte of an object, or of what a bit-field is in, with the place of its first bit behind that and the number of its bits; and the bytes beside it that are padding, by address and length. -/
  | place (at_ : Pointer) (bits : Option (Nat × Nat) := none) (beside : List (Nat × Nat) := [])
  | function (number : Nat)
deriving DecidableEq, Repr, Inhabited

abbrev Expr := Expression Operator Operand

/-- C23 6.8 -/
inductive Statement where
  /-- C23 6.8.4p3 -/
  | empty
  /-- C23 6.8.4p2/2 -/
  | expression (own : Expr)
  /-- What `static` in the brackets of a parameter asks of its argument: a pointer to the first one of so many elements (C23 6.7.7.4p6/2). -/
  | atLeast (parameter : Nat) (element : Ty) (count : Expr)
  /-- The declaration of an automatic object is reached: what it had is gone (C23 6.2.4p6/5, 6.2.4p7), and where its length is computed, it begins to exist here. -/
  | declare (own : Nat)
  /-- Statements with a scope of their own, and the objects that begin to exist with it (C23 6.2.4p6, 6.8.1p3). Each block of a function has its own number. -/
  | block (number : Nat) (objects : List Nat) (body : List Statement)
  | if_ (condition : Expr) (whenTrue whenFalse : Statement)
  /-- C23 6.8.6. `isAfter` where the body comes first. `mayEnd` where an implementation may assume that it ends (C23 6.8.6.1p4). -/
  | loop (isAfter : Bool) (condition step : Option Expr) (body : Statement) (mayEnd : Bool)
  /-- The labels of its cases by their values, and that of its default (C23 6.8.5.3p4). -/
  | switch (value : Expr) (cases : List (Int × Nat)) (default : Option Nat) (body : Statement)
  | label (number : Nat) (body : Statement)
  | goto (label : Nat)
  | continue_
  | break_
  | return_ (value : Option Expr)
deriving Repr, Inhabited

/-- Linkage (C23 6.2.2p2). -/
inductive Linkage where
  | external
  | internal
  | none
deriving DecidableEq, Repr, Inhabited

/-- An object that exists as long as the program, or as a thread (C23 6.2.4p3, 6.2.4p4). -/
structure StaticObject where
  name : String
  type : Ty
  alignment : Option Nat := none
  linkage : Linkage := .none
  isThread : Bool := false
  /-- Whether this program defines it, and doesn't only declare it. -/
  isDefined : Bool := true
  /-- A definition that gives way to another one (C23 6.9.3p2). -/
  isTentative : Bool := false
  /-- Its initializer, which is a constant one; where there is none, everything in it is zero (C23 6.7.11p11). -/
  initializer : Option Expr := .none
  /-- The elements of a string literal, which must not be changed (C23 6.4.6p7). -/
  isLiteral : Bool := false
  /-- The function that defines it, where it is one of a block. -/
  owner : Option Nat := none
  /-- Whether it is declared with `constexpr` (C23 6.7.2p5). -/
  isConstexpr : Bool := false
  /-- Where its first declaration is, for messages. -/
  line : Nat := 0
deriving Repr, Inhabited

/-- An object that each execution of a function, or of a block, has anew (C23 6.2.4p5). -/
structure AutomaticObject where
  name : String
  type : Ty
  alignment : Option Nat := none
  /-- Whether nothing in the program takes its address, so that it could have been declared with `register` (C23 6.3.3.1p2/4). -/
  isUntouched : Bool := true
deriving Repr, Inhabited

/-- C23 6.9.2 -/
structure Function where
  name : String
  type : Ty
  linkage : Linkage := .external
  /-- The numbers of the objects that its parameters are. -/
  parameters : List Nat := []
  objects : Array AutomaticObject := #[]
  /-- How many lengths of arrays are computed in it. -/
  lengths : Nat := 0
  /-- The sizes of its parameters, which are evaluated on entry (C23 6.9.2p11/1). -/
  sizes : Option Expr := .none
  /-- None where this program only declares it. -/
  body : Option Statement := .none
  /-- Whether it is an inline definition, beside which there can be an external one (C23 6.7.5p7). -/
  isInline : Bool := false
  /-- The translation unit that defines it. -/
  unit : Nat := 0
  /-- The inline definitions of other units, or of its own, by which these can call it, too, and their numbers (C23 6.7.5p7/5). -/
  inlines : List (Nat × Nat) := []
  isNoReturn : Bool := false
  /-- Whether it defines an object that lasts longer than a call of it, and that isn't only `const` (C23 6.7.13.8.1p5). -/
  isStateful : Bool := false
  line : Nat := 0
deriving Repr, Inhabited

/-- One or more translation units, translated. -/
structure Program where
  tags : Tags := {}
  objects : Array StaticObject := #[]
  functions : Array Function := #[]
  /-- Whether any function type in it has a property (C23 6.7.13.8.1). -/
  hasProperties : Bool := false
deriving Repr, Inhabited

end IsoC
