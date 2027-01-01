import Shaders.Glsl.Parse
import Shaders.Glsl.Statement
/-!
# A whole shader

What `compileShader` does with a source (OpenGL ES 3.0, §2.11.1): the preprocessor, the grammar, every declaration and every function (§6.1 of GLSL ES 3.00 and of GLSL ES 1.00), and what is asked of all of it together. What needs the other
shader of a program is in `Link.lean`.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Approx)
open Check

/-! ## Functions (§6.1) -/

/-- The parameters of a function with their types. -/
def parametersOf (all : List Parameter) : Check (List FormalParameter) := all.mapM fun p => do
  let line := p.type.line
  let q := p.type.qualifiers
  let base ← typeAt line false p.type.type
  let t ← arrayType line base p.type.array (p.name.bind (·.array))
  if t = .void then fail line "G0001" "a parameter of the type void"
  let direction := q.storage.getD .input
  if direction ≠ .input ∧ direction ≠ .output ∧ direction ≠ .inout then fail line "G0001" "a parameter with a storage qualifier"
  if q.isInvariant ∨ q.interpolation.isSome ∨ q.isCentroid ∨ q.isSample ∨ q.layout.isSome then fail line "G0001" "a parameter with a qualifier that it can't have"
  if p.isConst ∧ direction ≠ .input then fail line "G0001" "a constant parameter that is copied out"
  -- §4.1.7: what is a sampler, or has one, is only copied in.
  if direction ≠ .input ∧ t.hasSampler (← structsNow) then fail line "S0027" "a sampler that is copied out"
  return { type := t, precision := ← precisionOf line t q.precision, direction, isConst := p.isConst }

/-- Declare a function, or find the one that is declared already. -/
def declareFunction (p : Prototype) (isDefinition : Bool) : Check FunctionInfo := do
  let line := p.line
  let isOld ← isOld
  if !(← isGlobal) then fail line "G0001" "a function is declared inside of another one"
  let q := p.returns.qualifiers
  if q.storage.isSome ∨ q.isInvariant ∨ q.interpolation.isSome ∨ q.isCentroid ∨ q.layout.isSome then fail line "G0001" "a function returns something with a qualifier"
  let returns ← arrayType line (← typeAt line false p.returns.type) p.returns.array none
  let structs ← structsNow
  if returns.hasSampler structs then fail line "S0041" "a function returns a sampler"
  if isOld ∧ returns.hasArray structs then fail line "S0041" "a function returns an array"
  let precision ← if returns = .void then pure none else precisionOf line returns q.precision
  let parameters ← parametersOf p.parameters
  let types := parameters.map (·.type)
  checkName line p.name (isMember := true)
  match (← get).scopes.head?.bind fun s => s.names.lookup p.name with
  | some .function | none => pure ()
  | some _ => fail line "S0024" s!"{p.name} is a variable or a structure already"
  if p.name = "main" ∧ (returns ≠ .void ∨ !parameters.isEmpty) then fail line "S0029" "main returns nothing and has no parameters"
  let w ← where_
  -- GLSL ES 1.00 lets a function have the name of a built-in one with other types (§4.2.6).
  if if isOld then (builtin? w p.name types).isSome else (builtinNames w).contains p.name then fail line "S0054" s!"{p.name} is a function of the language"
  match ← find? p.name types with
  | none =>
    let f : FunctionInfo := { name := p.name, key := functionKey p.name types, parameters, returns, precision, isDeclared := true, hasPrototype := !isDefinition, line }
    modify fun s => { s with functions := s.functions ++ [f] }
    if !(← isHere p.name) then declare p.name .function
    return f
  | some f =>
    if f.returns ≠ returns then fail line "S0042" s!"{p.name} returns another type than it did"
    if f.parameters.map (fun p => (p.direction, p.isConst)) ≠ parameters.map fun p => (p.direction, p.isConst) then fail line "S0043" s!"the parameters of {p.name} have other qualifiers than they had"
    if isDefinition ∧ f.isDefined then fail line "S0023" s!"{p.name} has a body already"
    if isOld ∧ !isDefinition then fail line "S0023" s!"{p.name} is declared already"
    return { f with parameters, precision }

/-- A function with its body. What is copied out has a place of its own, and everything else that it can write to is a variable with the value that came in. -/
def defineFunction (p : Prototype) (body : List Stmt) : Check Unit := do
  let f ← declareFunction p true
  let isOld ← isOld
  modify fun s => { s with
    current := some f, hasReturn := false, loops := 0, switches := 0
    functions := s.functions.map fun g => if g.key = f.key then { f with isDefined := true } else g }
  let ((inputs, _), code) ← collect (inScope do
    let inputs ← (f.parameters.zip p.parameters).zipIdx.foldlM (init := ([] : List (Nat × GlslType))) fun inputs ((own, written), i) => do
      let named := written.name.filter (·.name ≠ "")
      let variable_ (term : Term) (isReference isWritable : Bool) : Check Unit := do
        if let some d := named then
          checkName d.line d.name
          declare d.name (.variable { name := d.name, type := own.type, precision := own.precision, term, isReference, isWritable })
      if own.direction = .input then
        let n ← number
        if own.isConst ∨ own.type.hasSampler (← structsNow) ∨ named.isNone then variable_ (.value n own.type.lowered) false false
        else
          let m ← number
          emit (.declare m own.type.lowered (some (.value n own.type.lowered)))
          variable_ (localTerm m own.type) true true
        return inputs ++ [(n, own.type)]
      else
        let name := parameterName f.key i
        addPrivate name own.type (some (← zeroNow own.type))
        if own.direction = .output then emit (.assign (globalTerm name own.type) (.constant own.type.lowered (← zeroNow own.type)))
        variable_ (globalTerm name own.type) true true
        return inputs
    -- The body of a function is a scope of its own in GLSL ES 1.00 (§4.2.2), and the same one as the parameters' in GLSL ES 3.00.
    if isOld then inScope (statements body) else statements body
    return (inputs, ()))
  let s ← get
  if f.returns ≠ .void ∧ !s.hasReturn then fail p.line "S0040" s!"{p.name} returns nothing"
  let zero ← zeroNow f.returns
  -- Behind the last statement of a function that has to return something, nothing says what it returns (§6.1).
  let last : List Command := if f.returns = .void then [] else [.«return» (some (.constant f.returns.lowered zero))]
  let code := code ++ last
  let done : FunctionInfo := s.current.getD f
  set { s with current := none, functions := s.functions.map fun (g : FunctionInfo) => if g.key = f.key then { done with isDefined := true, body := code, inputs } else g }

/-! ## Declarations of the whole shader -/

def externalOf : External → Check Unit
  | .function p body => defineFunction p body
  | .declare d => match d with
    | .prototype p => do let _ ← declareFunction p false
    | .variables type names => do
      let base ← typeAt type.line true type.type
      let role ← roleOf type.line type.qualifiers
      if base = .void ∧ !names.isEmpty then fail type.line "G0001" "a variable of the type void"
      -- What has no name is checked all the same.
      if names.isEmpty then
        let t ← arrayType type.line base type.array none
        checkQualifiers type.line role type.qualifiers t
        if role ≠ .own ∧ role ≠ .const ∧ role ≠ .uniform ∧ t ≠ .void then checkInterface type.line role t
      for d in names do declareGlobal type.qualifiers role base type.array d
    | .block line q name members own => declareBlock line q name members own
    | .defaults line q => do
      if q.storage ≠ some .uniform ∨ q.isInvariant ∨ q.interpolation.isSome ∨ q.precision.isSome then fail line "S0060" "a layout that is for no uniforms"
      let isRowMajor ← layoutWith line (← get).isRowMajor (q.layout.getD [])
      modify fun s => { s with isRowMajor }
    | d => declareHere d

/-- A shader that is compiled. -/
structure Shader where
  version : Version
  kind : ShaderKind
  /-- The extensions that it has enabled. -/
  enabled : List String
  structs : Structs
  /-- The functions that `main` reaches, each before those that it calls. -/
  functions : List FunctionInfo
  /-- What the initial values of global variables need before `main` runs. -/
  start : List Command
  privates : List (String × GlslType × Option Value)
  interface : List InterfaceVariable
  blocks : List Block
  invariantBuiltins : List String
  /-- The global variables that a statement of it mentions, or writes to, whether it runs or not. -/
  mentioned : List String
  written : List String
  /-- Those that the functions which `main` reaches mention or write to. -/
  active : List String
  /-- The next number of a value. -/
  next : Nat
deriving Inhabited

/-! ## All of it together -/

/-- Each function that some functions reach, before those that it calls. `path` is the way to where the search is, which no function is on twice (§6.1.1). -/
def callOrder (all : List FunctionInfo) : (fuel : Nat) → (path : List String) → (done : List FunctionInfo) → List String → Checked (List FunctionInfo)
  | 0, _, done, _ => .ok done
  | _ + 1, _, done, [] => .ok done
  | fuel + 1, path, done, key :: rest => do
    let some f := all.find? (·.key = key) | return done
    if path.contains key then wrong f.line "S0053" s!"{f.name} calls itself"
    if done.any (·.key = key) then callOrder all fuel path done rest
    else
      if !f.isDefined then wrong f.line "G0002" s!"{f.name} has no body"
      let below ← callOrder all fuel (key :: path) done f.calls
      callOrder all fuel path (f :: below) rest

/-- The outputs of a fragment shader: each has a location if there are several, and no two have one (GLSL ES 3.00, §4.3.8.2). -/
def checkOutputs (outputs : List InterfaceVariable) : Checked Unit := do
  let several := outputs.length > 1
  let places ← outputs.flatMapM fun o => do
    if several ∧ o.location.isNone then wrong o.line "S0060" s!"{o.name} needs a location, for there is more than one output"
    let count := match o.type with | .array _ n => n | _ => 1
    return (List.range count).map fun i => o.location.getD 0 + i
  if places.eraseDups.length ≠ places.length then wrong ((outputs.head?.map (·.line)).getD 0) "S0060" "two outputs have one location"

/-- Compile the source of a shader, or say why that can't be done. -/
def compile (o : Options) (source : String) : Checked Shader := do
  let (version, tokens) ← tokensOf source
  if version = .es300 ∧ !o.isNew then wrong 1 "P0007" "GLSL ES 3.00 is for WebGL 2"
  let environment : Environment := { version, kind := o.kind, extensions := o.extensions, longest := if o.isNew then 1024 else 256 }
  let p ← preprocess environment tokens
  let enabled := (p.extensions.filter fun (_, b) => b ≠ .disable).map (·.1)
  let tree ← parse version enabled p.tokens
  let setting : Setting := { options := o, version, enabled }
  let all : Check Unit := do
    declareBuiltins
    modify fun s => { s with isAllInvariant := p.isAllInvariant }
    for e in tree do externalOf e
  let ((), s) ← (all.run setting).run {}
  let some _ := s.functions.find? fun f => f.key = functionKey "main" [] ∧ f.isDefined | wrong 1 "L0009" "there is no main"
  let most := (s.functions.length + 2) * (s.functions.length + 2) + (s.functions.map (·.calls.length)).foldl (· + ·) 0
  -- What can't be reached from `main` is asked for a call of itself, too.
  let _ ← callOrder s.functions most [] [] ((s.functions.filter (·.isDefined)).map (·.key))
  let functions ← callOrder s.functions most [] [] [functionKey "main" []]
  let mentioned := (s.functions.flatMap fun f => f.reads ++ f.writes) ++ s.preludeReads
  let written := s.functions.flatMap (·.writes)
  if written.contains "gl_FragColor" ∧ written.contains "gl_FragData" then wrong 1 "S0000" "gl_FragColor and gl_FragData are both written to"
  if version = .es300 ∧ o.kind = .fragment then checkOutputs (s.interface.filter (·.role = .output))
  return {
    version, kind := o.kind, enabled, structs := s.structs, functions, start := s.out.toList, privates := s.privates.reverse, interface := s.interface, blocks := s.blocks
    invariantBuiltins := s.invariantBuiltins, mentioned, written, active := (functions.flatMap fun f => f.reads ++ f.writes) ++ s.preludeReads, next := s.next }

end Shaders.Glsl
