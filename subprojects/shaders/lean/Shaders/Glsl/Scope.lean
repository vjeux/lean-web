import Shaders.Glsl.Functions

/-!
# Names and types of a shader

What the checker of GLSL ES knows at a place of a shader: the names that are visible (§4.2 of both versions), the default precisions (GLSL ES 3.00, §4.5.4), and the code that it has made so far.

Every global variable is a variable of the address space `private` for the interpreter. A parameter that is copied out (§6.1.1) is one too: no function is called while it runs already, so one place for each is enough.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Approx)

/-- What a shader gets from the context that compiles it. -/
structure Limits where
  vertexAttribs : Nat := 16
  vertexUniformVectors : Nat := 256
  /-- `MAX_VARYING_VECTORS`. -/
  varyingVectors : Nat := 15
  vertexOutputVectors : Nat := 16
  fragmentInputVectors : Nat := 15
  vertexTextureUnits : Nat := 16
  combinedTextureUnits : Nat := 32
  textureUnits : Nat := 16
  fragmentUniformVectors : Nat := 224
  drawBuffers : Nat := 4
  leastTexelOffset : Int := -8
  greatestTexelOffset : Int := 7
  /-- `MAX_SAMPLES`, for `OES_sample_variables`. -/
  samples : Nat := 4
deriving Repr, Inhabited

structure Options where
  kind : ShaderKind
  /-- Whether it is for a context of WebGL 2. -/
  isNew : Bool := false
  /-- The extensions that the context has enabled, by the names that shaders have for them. -/
  extensions : List String := []
  limits : Limits := {}
  /-- `Rules.isFull`. -/
  isFull : Bool := true
deriving Repr, Inhabited

/-- What a variable is for. -/
inductive Role where
  /-- It belongs to the shader alone, or to a function. -/
  | own
  | const
  /-- An input of a vertex shader (§4.3.4; GLSL ES 1.00, §4.3.3). -/
  | attribute
  /-- An output of a vertex shader, or an input of a fragment shader (§4.3.4, §4.3.6; GLSL ES 1.00, §4.3.5). -/
  | varying
  | uniform
  /-- An output of a fragment shader (§4.3.6). -/
  | output
deriving DecidableEq, Repr, Inhabited

structure Variable where
  name : String
  type : GlslType
  precision : Option Precision := none
  role : Role := .own
  /-- Of a constant. -/
  value : Option Value := none
  /-- The expression that it is: a reference, or a value that nobody can write to. -/
  term : Term
  isReference : Bool := true
  isWritable : Bool := true
  /-- Whether the language has it. -/
  isBuiltin : Bool := false
  /-- The name of the block that it is a member of (§4.3.7). -/
  block : Option String := none
  /-- The counter of a loop, which GLSL ES 1.00, Appendix A, §4 and §5, has rules about. -/
  isLoopIndex : Bool := false
deriving Inhabited

inductive Entry where
  | variable (is : Variable)
  | struct (id : Nat)
  | function
  /-- The name of a uniform block, which nothing else can have. -/
  | block
deriving Inhabited

structure Scope where
  names : List (String × Entry) := []
  precisions : List (GlslType × Precision) := []
deriving Inhabited

/-- A parameter of a function (§6.1.1). -/
structure FormalParameter where
  type : GlslType
  precision : Option Precision := none
  /-- `in`, `out` or `inout`. -/
  direction : Storage := .input
  isConst : Bool := false
deriving DecidableEq, Repr, Inhabited

structure FunctionInfo where
  name : String
  /-- Its name for the interpreter, which the types of its parameters are in. -/
  key : String
  parameters : List FormalParameter
  returns : GlslType
  precision : Option Precision := none
  isDefined : Bool := false
  isDeclared : Bool := false
  line : Nat := 0
  /-- The global variables that it mentions, and those that it writes to. -/
  reads : List String := []
  writes : List String := []
  calls : List String := []
  body : List Command := []
  /-- The parameters that come in, by their numbers. -/
  inputs : List (Nat × GlslType) := []
  hasPrototype : Bool := false
deriving Inhabited

/-- A variable between a shader and what is around it. -/
structure InterfaceVariable where
  name : String
  type : GlslType
  precision : Option Precision := none
  role : Role
  location : Option Nat := none
  interpolation : Interpolation := .smooth
  isCentroid : Bool := false
  isSample : Bool := false
  isInvariant : Bool := false
  line : Nat := 0
deriving Repr, Inhabited

/-- A uniform block (§4.3.7). -/
structure Block where
  name : String
  fields : List Field
  /-- The name that the shader has for it. -/
  instance_ : Option String := none
  /-- How many there are, if it is an array. -/
  count : Option Nat := none
  line : Nat := 0
deriving DecidableEq, Repr, Inhabited

structure State where
  scopes : List Scope := [{}]
  structs : Structs := #[]
  /-- The next number of a value or a variable of a function. -/
  next : Nat := 0
  /-- The code of the statement that is read. -/
  out : Array Command := #[]
  functions : List FunctionInfo := []
  /-- What belongs to all of the shader for the interpreter, with its value at the beginning. -/
  privates : List (String × GlslType × Option Value) := []
  interface : List InterfaceVariable := []
  blocks : List Block := []
  /-- The global variables that the values of other global variables mention. -/
  preludeReads : List String := []
  /-- The function that is read: what it gives, and whether it has a `return`. -/
  current : Option FunctionInfo := none
  hasReturn : Bool := false
  loops : Nat := 0
  switches : Nat := 0
  /-- The default layout of blocks (§4.3.8.3). -/
  isRowMajor : Bool := false
  /-- `#pragma STDGL invariant(all)` (§4.6.1). -/
  isAllInvariant : Bool := false
  /-- The built-in variables that the shader says are invariant. -/
  invariantBuiltins : List String := []
deriving Inhabited

structure Setting where
  options : Options
  version : Version
  enabled : List String
deriving Inhabited

abbrev Check := ReaderT Setting (StateT State (Except Problem))

namespace Check

def fail {α : Type} (line : Nat) (number message : String) : Check α := throw { line, why := .error number message }

def lack {α : Type} (line : Nat) (what : String) : Check α := throw { line, why := .unsupported what }

/-- A value that is worked out now. -/
def worked {α : Type} (line : Nat) : Shaders.Wgsl.Evaluated α → Check α
  | .ok a => pure a
  | .error (.unsupported what) => lack line what
  | .error f => lack line (reprStr f)

def isOld : Check Bool := return (← read).version = .es100

def isFragment : Check Bool := return (← read).options.kind = .fragment

def where_ : Check Where := return { version := (← read).version, kind := (← read).options.kind, enabled := (← read).enabled }

def rules : Check Rules := return { version := (← read).version, isFull := (← read).options.isFull }

def has (extension : String) : Check Bool := return (← read).enabled.contains extension

/-! ## Names (§4.2) -/

def lookup (name : String) : Check (Option Entry) := return (← get).scopes.findSome? fun s => s.names.lookup name

/-- Whether a name is in the innermost scope. -/
def isHere (name : String) : Check Bool := return ((← get).scopes.head?.bind fun s => s.names.lookup name).isSome

def isGlobal : Check Bool := return (← get).scopes.length = 1

def declare (name : String) (entry : Entry) : Check Unit := modify fun s => match s.scopes with
  | first :: rest => { s with scopes := { first with names := (name, entry) :: first.names } :: rest }
  | [] => { s with scopes := [{ names := [(name, entry)] }] }

/-- Something in a scope of its own. -/
def inScope {α : Type} (body : Check α) : Check α := do
  modify fun s => { s with scopes := {} :: s.scopes }
  let a ← body
  modify fun s => { s with scopes := s.scopes.drop 1 }
  return a

/-- What no name of a shader can be: one that the language, or WebGL (1.0, §4.3), keeps, and one that is there already. -/
def checkName (line : Nat) (name : String) (isMember : Bool := false) : Check Unit := do
  if name.startsWith "gl_" then fail line "G0003" s!"{name} is reserved"
  if name.startsWith "webgl_" ∨ name.startsWith "_webgl_" then fail line "G0003" s!"{name} is reserved"
  if !isMember ∧ (← isHere name) then fail line "S0022" s!"{name} is there already"

/-! ## Precisions -/

/-- The type that a default precision is given for (§4.5.4). -/
def precisionKey : GlslType → Option GlslType
  | .scalar .f32 | .vec _ .f32 | .mat _ _ => some (.scalar .f32)
  | .scalar .i32 | .vec _ .i32 | .scalar .u32 | .vec _ .u32 => some (.scalar .i32)
  | .sampler s => some (.sampler s)
  | .array of _ => precisionKey of
  | _ => none

def defaultPrecision (t : GlslType) : Check (Option Precision) := do
  let some key := precisionKey t | return none
  return (← get).scopes.findSome? fun s => s.precisions.lookup key

/-- The precision of something that is declared. Without one and without a default it is an error. -/
def precisionOf (line : Nat) (t : GlslType) (own : Option Precision) : Check (Option Precision) := do
  match own with
  | some p =>
    if !t.takesPrecision then fail line "S0028" "a precision for a type that has none"
    return some p
  | none =>
    match ← defaultPrecision t with
    | some p => return some p
    | none => if (precisionKey t).isSome then fail line "S0032" "no precision is given, and there is no default" else return none

/-- The higher one of two precisions, where one of them can be open. -/
def higher : Option Precision → Option Precision → Option Precision
  | none, p | p, none => p
  | some a, some b => some (if a = .high ∨ b = .high then .high else if a = .medium ∨ b = .medium then .medium else .low)

/-! ## Code -/

def emit (c : Command) : Check Unit := modify fun s => { s with out := s.out.push c }

def number : Check Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

/-- What something makes of code, apart from the rest. -/
def collect {α : Type} (body : Check α) : Check (α × List Command) := do
  let before := (← get).out
  modify fun s => { s with out := #[] }
  let a ← body
  let own := (← get).out
  modify fun s => { s with out := before }
  return (a, own.toList)

def emitAll (all : List Command) : Check Unit := modify fun s => { s with out := s.out ++ all.toArray }

def site : Shaders.Wgsl.Site := { place := 0, filters := [] }

/-- A reference to a variable of the shader. -/
def globalTerm (name : String) (t : GlslType) : Term := .variable (.global name) (.ref (.is .«private») t.lowered (.is .read_write))

def localTerm (n : Nat) (t : GlslType) : Term := .variable (.«local» n) (.ref (.is .function) t.lowered (.is .read_write))

def callTerm (name : String) (all : List Term) (t : Ty) : Term := .call site (.builtin name []) all (some t)

/-- Note that a function mentions a global variable, or writes to one. -/
def note (name : String) (isWrite : Bool) : Check Unit := modify fun s => { s with current := s.current.map fun f =>
  if isWrite then { f with writes := if f.writes.contains name then f.writes else name :: f.writes } else { f with reads := if f.reads.contains name then f.reads else name :: f.reads } }

/-- Add a variable for the interpreter that all of the shader has. -/
def addPrivate (name : String) (t : GlslType) (value : Option Value := none) : Check Unit := modify fun s => { s with privates := (name, t, value) :: s.privates }

def structsNow : Check Structs := return (← get).structs

def nameOf (t : GlslType) : Check String := return t.nameIn (← structsNow)

end Check

/-- An expression whose type is known. -/
structure Typed where
  line : Nat
  type : GlslType
  /-- None where it only comes from what it is used with (§4.5.3). -/
  precision : Option Precision := none
  term : Term
  /-- The value of a constant expression (§4.3.3). -/
  value : Option Value := none
  /-- Whether the term is a reference, which has to be read for its value. -/
  isReference : Bool := false
  /-- The variable that it is a part of, if it can be written to (§5.8). -/
  target : Option String := none
  /-- Why it can't be. -/
  whyNot : String := "it is no variable"
  /-- Whether it is a swizzle with a component twice. -/
  hasRepeated : Bool := false
  /-- A constant-index-expression of GLSL ES 1.00, Appendix A, §5: what has only constants and counters of loops in it. -/
  isIndex : Bool := false
  /-- What kind of variable is indexed, for the same section: a uniform, a sampler and so on. -/
  role : Option Role := none
  isGlobal : Bool := false
  /-- The sides of a block's array can only be asked for with a constant (§4.3.7). -/
  isBlock : Bool := false
deriving Inhabited

namespace Typed

def ofValue (line : Nat) (t : GlslType) (v : Value) (precision : Option Precision := none) : Typed :=
  { line, type := t, term := .constant t.lowered v, value := some v, isIndex := true, precision }

/-- The term for its value. -/
def read (e : Typed) : Term := if e.isReference then .load e.term e.type.lowered else e.term

/-- The integer that it is, if it is a constant one. -/
def integer? (e : Typed) : Option Int := match e.value with
  | some (.scalar _ (.int n _ _)) => some n
  | _ => none

end Typed

end Shaders.Glsl
