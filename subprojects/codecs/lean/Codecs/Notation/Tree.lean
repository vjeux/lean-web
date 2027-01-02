/-!
# The notation of the texts about codecs

The standards of video say what a decoder does in a notation close to C: tables of syntax, where each syntax element that is read has its descriptor
beside it, pseudo-code, and tables of numbers. AV1's is in sections 4.4 to 4.10 of its specification, and those of VP9, H.264 and H.265 are of the
same kind. Here are its trees, one type for all of these texts (spec 068 FR21). They have everything that a text writes, parentheses too, so that
`Codecs.Notation.Signs` gives the text's own signs again.

`codecs-notation gen` reads the trees from the pinned texts, and nobody writes one by hand. `Codecs.Notation.Link` makes a program of them,
and `Codecs.Notation.Code` runs it.
-/

namespace Codecs.Notation

/-- A mark before an operand: `-a`, `!a`, `~a`. -/
inductive Before where
  | minus | not | flip
deriving Repr, DecidableEq

/-- A mark between two operands. `real` is `÷`, the division that is not cut to a whole number. -/
inductive Between where
  | times | over | mod | real
  | plus | minus
  | left | right
  | lt | le | gt | ge
  | eq | ne
  | bitAnd | bitXor | bitOr
  | and | or
deriving Repr, DecidableEq

/-- What an assignment does with the value that is there: `=`, `+=`, `-=`, `*=`, `|=`, `&=`, `^=`, `<<=`, `>>=`. -/
inductive Assign where
  | is | plus | minus | times | bitOr | bitAnd | bitXor | left | right
deriving Repr, DecidableEq

/-- [H.264: 5.9/20, 24, 26, 28; VP9: 4.7/5/1, 2; 4.7/6/1 to 5] -/
inductive Expr where
  | num (value : Nat)
  /-- A number with a point: `12.5` is 125 with one digit behind it. Only models of decoders have such numbers. -/
  | decimal (digits places : Nat)
  /-- A variable, a syntax element, a constant or a table. -/
  | name (of : String)
  /-- `a[ i ]` -/
  | at (array index : Expr)
  | call (function : String) (arguments : List Expr)
  | paren (inside : Expr)
  | before (mark : Before) (of : Expr)
  | between (mark : Between) (left right : Expr)
  /-- `a++`, and `a--` when it is not `up`: the value is the one before. -/
  | after (of : Expr) (up : Bool)
  /-- `a ? b : c` -/
  | choice (condition yes no : Expr)
  /-- `{ a, b }` -/
  | list (all : List Expr)
  /-- `a = b` in the middle of another expression. -/
  | set (to value : Expr)
  /-- Whether something has been written there. Only words say it, and so with the next one. -/
  | there (of : Expr)
  /-- An array with this value in all of its places, however many these are. -/
  | every (value : Expr)
deriving Repr, Inhabited

/-- Where an output of a process goes. -/
structure Output where
  /-- What the process calls it; nothing when it gives back a value. -/
  name : Option String
  to : Expr
  /-- Whether only what the process wrote is replaced there. -/
  merged : Bool
deriving Repr, Inhabited

/-- [H.264: 7.1/6; VP9: 4.7/1/1 to 6] -/
inductive Stmt where
  /-- Nothing: the `else` that is not there, and a part of the head of a loop that is empty. -/
  | skip
  /-- A syntax element is read here, by its descriptor: `f(1)`, `S()`. -/
  | read (element : Expr) (descriptor : Option Expr)
  | assign (to : Expr) (mark : Assign) (value : Expr)
  /-- A call, or `a++`. -/
  | step (of : Expr)
  | block (all : List Stmt)
  /-- `if ( condition ) yes else no` -/
  | branch (condition : Expr) (yes no : Stmt)
  /-- `while ( condition ) body` -/
  | whileLoop (condition : Expr) (body : Stmt)
  /-- `do body while ( condition )` -/
  | doLoop (body : Stmt) (condition : Expr)
  /-- `for ( first; condition; next ) body` -/
  | forLoop (first : Stmt) (condition : Expr) (next body : Stmt)
  /-- `return`, with what is given back. -/
  | give (value : Option Expr)
  /-- `break` -/
  | leave
  /-- Words invoke a process: by its name, with its inputs in their order. Only words have this and the next two. -/
  | invoke (process : String) (inputs : List Expr) (outputs : List Output)
  /-- What the text requires of a stream. -/
  | require (condition : Expr)
  /-- What was written there is there no longer. -/
  | forget (of : Expr)
  /-- The first becomes what the second is, and nothing when that is nothing. -/
  | copy (to value : Expr)
  /-- What another place of the text says is done here: `6.8.2/38` is a section and a paragraph. A run that ends in it ends there. -/
  | said (place : String) (all : List Stmt)
deriving Repr, Inhabited

/-- A syntax table, or a function in pseudo-code. [H.264: 5.11/3, 4] -/
structure Function where
  name : String
  /-- The section of its text. -/
  «section» : String
  parameters : List String
  body : List Stmt
deriving Repr, Inhabited

/-- What a table holds. -/
inductive Values where
  /-- As the text writes them: with names, or with expressions. -/
  | written (all : Expr)
  /-- Only numbers, in rows, columns and so on by `sizes`. Each takes `bits` bits after `least` is taken off it, the first ones in the lowest bits,
  and each number of `rows` has 64 of them, but for the last. -/
  | numbers (sizes : List Nat) (bits : Nat) (least : Int) (rows : List Nat)
deriving Repr, Inhabited

/-- A table of numbers: `Name[ sizes ] = { … }`. -/
structure Table where
  name : String
  «section» : String
  sizes : List Expr
  values : Values
deriving Repr, Inhabited

/-- A name for a number, from the table of constants or from one that gives the values of a syntax element their names. [VP9: 4.7/3, 4] -/
structure Constant where
  name : String
  «section» : String
  value : Expr
deriving Repr, Inhabited

end Codecs.Notation
