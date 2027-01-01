import Shaders.Glsl.Preprocess

/-!
# The tree of a shader

What §9 of GLSL ES 3.00 and of GLSL ES 1.00 makes of the tokens of a shader, without its signs. Nothing is resolved here: a name can be a variable, a function or a structure.
-/

namespace Shaders.Glsl

/-- §4.5.3 (GLSL ES 1.00, §4.5.2). -/
inductive Precision where
  | low
  | medium
  | high
deriving DecidableEq, Repr, Inhabited

/-- The storage qualifiers of §4.3 in both versions, with those of parameters (§4.4). -/
inductive Storage where
  | const
  | attribute
  | varying
  | uniform
  | input
  | output
  | inout
deriving DecidableEq, Repr, Inhabited

/-- §4.3.9. -/
inductive Interpolation where
  | smooth
  | flat
  /-- `NV_shader_noperspective_interpolation`. -/
  | noperspective
deriving DecidableEq, Repr, Inhabited

/-- What stands in front of a type (§4.7). -/
structure Qualifiers where
  isInvariant : Bool := false
  interpolation : Option Interpolation := none
  isCentroid : Bool := false
  /-- `OES_shader_multisample_interpolation`. -/
  isSample : Bool := false
  storage : Option Storage := none
  /-- The identifiers of a layout qualifier with their numbers (§4.3.8). -/
  layout : Option (List (String × Option Nat)) := none
  precision : Option Precision := none
deriving Repr, Inhabited

mutual
inductive Expr where
  | int (line : Nat) (is : Nat)
  | uint (line : Nat) (is : Nat)
  /-- A literal with a fraction or an exponent: its digits as a whole number, and the power of ten. -/
  | float (line : Nat) (digits : Nat) (exponent : Int)
  | bool (line : Nat) (is : Bool)
  | name (line : Nat) (is : String)
  /-- `f(x)`, `vec2(x)`, `S(x)`. -/
  | call (line : Nat) (callee : String) (arguments : List Expr)
  /-- `float[2](x, y)`, `S[](x)`. -/
  | arrayOf (line : Nat) (element : String) (count : Option Expr) (arguments : List Expr)
  /-- `a.length()`. -/
  | length (line : Nat) (of : Expr)
  | index (line : Nat) (of index : Expr)
  | field (line : Nat) (of : Expr) (name : String)
  | unary (line : Nat) (operator : String) (of : Expr)
  /-- `x++` and `x--`. -/
  | postfix (line : Nat) (operator : String) (of : Expr)
  | binary (line : Nat) (operator : String) (left right : Expr)
  | choose (line : Nat) (condition yes no : Expr)
  /-- `x = y`, `x += y`. -/
  | assign (line : Nat) (operator : String) (left right : Expr)
  | sequence (line : Nat) (first second : Expr)
  | paren (line : Nat) (is : Expr)
end

instance : Inhabited Expr := ⟨.int 0 0⟩

def Expr.line : Expr → Nat
  | .int n _ | .uint n _ | .float n _ _ | .bool n _ | .name n _ | .call n _ _ | .arrayOf n _ _ _ | .length n _ | .index n _ _ | .field n _ _ | .unary n _ _ | .postfix n _ _ | .binary n _ _ _ | .choose n _ _ _
  | .assign n _ _ _ | .sequence n _ _ | .paren n _ => n

/-- A name with brackets behind it, or without: `none` is without, and `some none` is without a size. -/
structure Declarator where
  line : Nat
  name : String
  array : Option (Option Expr) := none
  initializer : Option Expr := none
deriving Inhabited

mutual
/-- A type as it is written. -/
inductive TypeSpec where
  | named (name : String)
  | struct (name : Option String) (members : List Members)

/-- The members of a structure or a block that are declared together. -/
inductive Members where
  | mk (line : Nat) (qualifiers : Qualifiers) (type : TypeSpec) (array : Option (Option Expr)) (names : List Declarator)
end

instance : Inhabited TypeSpec := ⟨.named ""⟩
instance : Inhabited Members := ⟨.mk 0 {} default none []⟩

/-- A type with its qualifiers and the brackets behind it. -/
structure FullType where
  line : Nat
  qualifiers : Qualifiers := {}
  type : TypeSpec
  array : Option (Option Expr) := none
deriving Inhabited

structure Parameter where
  type : FullType
  /-- `const` in front of the other qualifiers. -/
  isConst : Bool := false
  name : Option Declarator := none
deriving Inhabited

structure Prototype where
  line : Nat
  returns : FullType
  name : String
  parameters : List Parameter
deriving Inhabited

inductive Declaration where
  | variables (type : FullType) (names : List Declarator)
  /-- `invariant a, b;` -/
  | invariant (line : Nat) (names : List String)
  | precision (line : Nat) (is : Precision) (type : TypeSpec)
  | prototype (is : Prototype)
  /-- `uniform B { … } b[2];` -/
  | block (line : Nat) (qualifiers : Qualifiers) (name : String) (members : List Members) (instance_ : Option Declarator)
  /-- `layout(std140) uniform;` -/
  | defaults (line : Nat) (qualifiers : Qualifiers)
deriving Inhabited

mutual
inductive Stmt where
  | empty
  | declare (is : Declaration)
  | expression (is : Expr)
  /-- Whether the braces make a new scope. -/
  | block (body : List Stmt)
  | «if» (line : Nat) (condition : Expr) (yes : Stmt) (no : Option Stmt)
  | switch (line : Nat) (selector : Expr) (body : List Stmt)
  | case (line : Nat) (is : Option Expr)
  | «while» (line : Nat) (condition : Condition) (body : Stmt)
  | doWhile (line : Nat) (body : Stmt) (condition : Expr)
  | «for» (line : Nat) (first : Stmt) (condition : Option Condition) (next : Option Expr) (body : Stmt)
  | «continue» (line : Nat)
  | «break» (line : Nat)
  | «return» (line : Nat) (is : Option Expr)
  | discard (line : Nat)

/-- The condition of a loop, which can declare a variable. -/
inductive Condition where
  | expression (is : Expr)
  | declare (type : FullType) (is : Declarator)
end

instance : Inhabited Stmt := ⟨.empty⟩

inductive External where
  | declare (is : Declaration)
  | function (is : Prototype) (body : List Stmt)
deriving Inhabited

/-! ## Words (§3.7, §3.8) -/

/-- Names that have one middle, and differ before and behind it. -/
private def around (middle : String) (before behind : List String) : List String := before.flatMap fun a => behind.map fun b => a ++ middle ++ b

private def sizes : List String := ["2", "3", "4"]

/-- The names of the types that both versions have. -/
def commonTypes : List String :=
  around "vec" ["", "b", "i"] sizes ++ around "mat" [""] sizes ++ around "sampler" [""] ["2D", "Cube"] ++ ["bool", "float", "int", "void"]

def newTypes : List String :=
  "uint" :: around "vec" ["u"] sizes ++ around "x" (around "mat" [""] sizes) sizes ++ around "sampler" [""] ["2DArray", "2DArrayShadow", "2DShadow", "3D", "CubeShadow"] ++
    around "sampler" ["i", "u"] ["2D", "2DArray", "3D", "Cube"]

def typeNames : Version → List String
  | .es100 => commonTypes
  | .es300 => commonTypes ++ newTypes

def commonKeywords : List String :=
  ["break", "const", "continue", "discard", "do", "else", "false", "for", "highp", "if", "in", "inout", "invariant", "lowp", "mediump", "out", "precision", "return", "struct", "true", "uniform", "while"]

def keywords : Version → List String
  | .es100 => ["attribute", "varying"] ++ commonKeywords ++ commonTypes
  | .es300 => ["case", "centroid", "default", "flat", "layout", "smooth", "switch"] ++ commonKeywords ++ commonTypes ++ newTypes

def commonReserved : List String :=
  ["asm", "cast", "class", "double", "enum", "extern", "external", "fixed", "goto", "half", "inline", "input", "interface", "long", "namespace", "noinline", "output", "public", "short", "sizeof", "static",
    "superp", "template", "this", "typedef", "union", "unsigned", "using", "volatile"] ++ around "vec" ["d", "f", "h"] sizes ++ around "sampler" [""] ["1D", "1DShadow", "2DRect", "2DRectShadow", "3DRect"]

/-- The words that are kept for later, and that no shader can use. Reading (`docs/spec-issues/glsl-slips.md`): `image1DShadow`, `image2DShadow` and both with `Array` are among them, which the list of GLSL ES 3.00 doesn't have. -/
def reserved : Version → List String
  | .es100 => ["default", "flat", "packed", "switch"] ++ around "sampler" [""] ["2DShadow", "3D"] ++ commonReserved
  | .es300 =>
    ["active", "atomic_uint", "attribute", "coherent", "common", "filter", "noperspective", "partition", "patch", "readonly", "resource", "restrict", "sample", "subroutine", "varying", "writeonly"] ++
    around "image" ["", "i", "u"] ["1D", "1DArray", "2D", "2DArray", "3D", "Buffer", "Cube"] ++ around "image" [""] ["1DArrayShadow", "1DShadow", "2DArrayShadow", "2DShadow"] ++
    around "sampler" ["", "i", "u"] ["1DArray", "2DMS", "2DMSArray", "Buffer"] ++ around "sampler" ["i", "u"] ["1D", "2DRect"] ++ around "sampler" [""] ["1DArrayShadow"] ++ commonReserved

end Shaders.Glsl
