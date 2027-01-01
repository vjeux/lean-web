import Shaders.Glsl.Evaluate

/-!
# Declarations

§4.1.8, §4.1.9, §4.3, §4.5.4, §4.6 and §4.7 of GLSL ES 3.00 with §7, and the same of GLSL ES 1.00: structures, variables with their qualifiers, uniform blocks, and what the language has declared already.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Approx)
open Check

/-! ## Types -/

/-- The brackets behind a type and behind a name. Only one of them can be there, for no array has arrays (§4.1.9). -/
def arrayType (line : Nat) (t : GlslType) (first second : Option (Option Expr)) (initial : Option GlslType := none) : Check GlslType := do
  match first, second with
  | none, none => return t
  | some _, some _ => fail line "G0001" "an array of arrays"
  | some count, none | none, some count => do
    if let .array .. := t then fail line "G0001" "an array of arrays"
    if t = .void then fail line "G0001" "an array of void"
    match count, initial with
    | some e, _ => return .array t (← countOf (← expression e))
    | none, some (.array _ n) => return .array t n
    | none, _ => fail line "S0018" "the size of an array is missing"

/-- The type of every member of a structure or a block, in their order. `isBlock` is for the members of a uniform block (§4.3.7). -/
def membersOf (isBlock isRowMajor : Bool) (typeOf : Bool → TypeSpec → Check GlslType) : List Members → Check (List Field)
  | [] => return []
  | .mk line q type array names :: rest => do
    let t ← typeOf (!isBlock) type
    if t = .void then fail line "G0001" "a member of the type void"
    if q.isInvariant ∨ q.interpolation.isSome ∨ q.isCentroid ∨ q.isSample ∨ (q.storage.isSome ∧ !(isBlock ∧ q.storage = some .uniform)) ∨ (q.layout.isSome ∧ !isBlock) then
      fail line "G0001" "a member with a qualifier"
    let isRowMajor' ← (q.layout.getD []).foldlM (init := isRowMajor) fun _ (name, value) => match name, value with
      | "row_major", none => pure true
      | "column_major", none => pure false
      | _, _ => fail line "S0059" s!"{name} for a member of a block"
    let own ← names.mapM fun d => do
      checkName d.line d.name (isMember := true)
      let t ← arrayType d.line t array d.array
      if isBlock ∧ t.hasSampler (← structsNow) then fail line "S0060" "a sampler in a block"
      return ({ name := d.name, type := t, precision := ← precisionOf d.line t q.precision, isRowMajor := isRowMajor' } : Field)
    let all := own ++ (← membersOf isBlock isRowMajor typeOf rest)
    return all

/-- A type as it is written. A structure is a new one each time that it is defined (§4.1.8), and can't be defined inside of another one, in a block, or for a parameter. WebGL 1.0 (§6.22) has four of them in each other at most. -/
def typeOf (canDefine : Bool) : TypeSpec → Check GlslType
  | .named name => do
    match ← typeNamed? name with
    | some t => return t
    | none => fail 0 "G0002" s!"{name} is no type"
  | .struct name members => do
    if !canDefine then fail 0 "G0001" "a structure is defined where none can be"
    let fields ← membersOf false false (fun _ t => match t with
      | .named n => do match ← typeNamed? n with
        | some t => return t
        | none => fail 0 "G0002" s!"{n} is no type"
      | .struct .. => fail 0 "G0001" "a structure is defined inside of another one") members
    if (fields.map (·.name)).eraseDups.length ≠ fields.length then fail 0 "S0022" "two members of a structure have one name"
    let id := (← get).structs.size
    modify fun s => { s with structs := s.structs.push { name := name.getD "", fields } }
    if (GlslType.struct id).nesting (← structsNow) GlslType.mostDepth > 4 + 1 then fail 0 "S0000" "structures that are too deep in each other"
    if let some name := name then
      checkName 0 name
      if (← isGlobal) ∧ (← get).functions.any (·.name = name) then fail 0 "S0024" s!"{name} is a function already"
      declare name (.struct id)
    return .struct id

/-- The same, where a problem gets the line of the declaration. -/
def typeAt (line : Nat) (canDefine : Bool) (t : TypeSpec) : Check GlslType := do
  tryCatch (typeOf canDefine t) fun p => throw (if p.line = 0 then { p with line } else p)

/-! ## The values that there are at the beginning -/

/-- Zeros, which WebGL 1.0 (§6.39) has in a variable that is not initialized. -/
def zeroOf (structs : Structs) : (fuel : Nat) → GlslType → Value
  | 0, _ => .array []
  | fuel + 1, t => match t with
    | .scalar s => .scalar s (.zero s)
    | .vec n s => .vec s (List.replicate n (.zero s))
    | .mat c r => .mat .f32 (List.replicate c (List.replicate r (.zero .f32)))
    | .array of n => .array (List.replicate n (zeroOf structs fuel of))
    | .struct id => .struct ((((structs[id]?).map (·.fields)).getD []).map fun f => (f.name, zeroOf structs fuel f.type))
    | .sampler _ => .scalar .i32 (.ofInt 0)
    | .void => .array []

def zeroNow (t : GlslType) : Check Value := return zeroOf (← structsNow) GlslType.mostDepth t

/-! ## Inputs and outputs (§4.3.4, §4.3.6; GLSL ES 1.00, §4.3.3 and §4.3.5) -/

/-- Why a type can't be that of an input or an output, if it can't. -/
def checkInterface (line : Nat) (role : Role) (t : GlslType) : Check Unit := do
  let isOld ← isOld
  let structs ← structsNow
  let isArray : Bool := match t with | .array .. => true | _ => false
  let element := match t with | .array of _ => of | t => t
  let isFloat (t : GlslType) : Bool := t.component? = some .f32
  match role with
  | .attribute =>
    if isArray ∨ (t.component?).isNone ∨ t.component? = some .bool ∨ (isOld ∧ !isFloat t) then fail line "S0049" s!"an input of a vertex shader with the type {← nameOf t}"
  | .varying =>
    if isOld then if !isFloat element then fail line "S0048" s!"a varying with the type {← nameOf t}"
    else
      let isStruct : Bool := match element with | .struct _ => true | _ => false
      let hasInner (p : GlslType → Bool) : Bool := match element with
        | .struct id => (((structs[id]?).map (·.fields)).getD []).any fun f => p f.type
        | _ => false
      if t.hasBool structs ∨ t.hasSampler structs ∨ (isArray ∧ isStruct) ∨ hasInner (fun t => t.hasArray structs ∨ t.hasStruct structs) then
        fail line "S0048" s!"an output of a vertex shader, or an input of a fragment shader, with the type {← nameOf t}"
  | .output =>
    if (element.component?).isNone ∨ element.component? = some .bool ∨ (element matches .mat ..) then fail line "S0058" s!"an output of a fragment shader with the type {← nameOf t}"
  | _ => pure ()

/-- The location that a layout qualifier says (§4.3.8.1, §4.3.8.2). -/
def locationOf (line : Nat) (role : Role) (q : Qualifiers) : Check (Option Nat) := do
  match q.layout with
  | none => return none
  | some ids =>
    if role ≠ .attribute ∧ role ≠ .output then fail line "S0060" "`layout` can't be there"
    match ids with
    | [("location", some n)] => return some n
    | _ => fail line "S0059" "only a location can be there"

/-- What a storage qualifier makes of a global variable. -/
def roleOf (line : Nat) (q : Qualifiers) : Check Role := do
  let isFragment ← isFragment
  let isNew := !(← isOld)
  match q.storage with
  | none => return .own
  | some .const => return .const
  | some .uniform => return .uniform
  | some .attribute => if isFragment then fail line "S0044" "an attribute in a fragment shader" else return .attribute
  | some .varying => return .varying
  | some .input => if isNew then return if isFragment then .varying else .attribute else fail line "G0001" "in is for parameters"
  | some .output => if isNew then return if isFragment then .output else .varying else fail line "G0001" "out is for parameters"
  | some .inout => fail line "G0001" "inout is for parameters"

/-- The qualifiers that something of this role can't have (§4.3.4, §4.3.6, §4.3.9, §4.6.1). -/
def checkQualifiers (line : Nat) (role : Role) (q : Qualifiers) (t : GlslType) : Check Unit := do
  let isOutput := role = .varying ∧ (!(← isFragment) ∨ (← isOld)) ∨ role = .output
  if q.isInvariant ∧ !isOutput then fail line "S0034" "only an output can be invariant"
  if role ≠ .varying ∧ (q.interpolation.isSome ∨ q.isCentroid ∨ q.isSample) then fail line "G0001" "an interpolation qualifier where nothing is interpolated"
  if role = .varying ∧ !(← isOld) ∧ t.hasInteger (← structsNow) ∧ q.interpolation ≠ some .flat then
    fail line (if ← isFragment then "S0056" else "S0055") "integers that are not flat"

/-- What can be made invariant by a statement (§4.6.1). Of GLSL ES 1.00 it's the varyings and the special variables. -/
def invariantOf (line : Nat) (name : String) : Check Unit := do
  if !(← isGlobal) then fail line "S0035" "invariant inside of a function"
  match ← lookup name with
  | some (.variable v) =>
    let isOutput := v.role = .output ∨ (v.role = .varying ∧ (!(← isFragment) ∨ (← isOld)))
    if !isOutput then fail line "S0034" s!"{name} can't be invariant"
    if v.isBuiltin then modify fun s => { s with invariantBuiltins := name :: s.invariantBuiltins }
    else modify fun s => { s with interface := s.interface.map fun i => if i.name = name then { i with isInvariant := true } else i }
  | some _ => fail line "S0034" s!"{name} can't be invariant"
  | none => fail line "G0002" s!"{name} is not declared"

/-! ## Variables -/

/-- One global variable. -/
def declareGlobal (q : Qualifiers) (role : Role) (base : GlslType) (array : Option (Option Expr)) (d : Declarator) : Check Unit := do
  let line := d.line
  let isOld ← isOld
  -- The value comes first, for it can give the size of an array (§4.1.9) and doesn't know the name (§4.2.2).
  -- What the value mentions is asked as of a function that isn't one.
  let before := (← get).current
  modify fun s => { s with current := some default }
  let (initial, code) ← collect (d.initializer.mapM expression)
  let noted := ((← get).current).getD default
  modify fun s => { s with current := before }
  let t ← arrayType line base array d.array (initial.map (·.type))
  checkName line d.name
  if (← get).functions.any (·.name = d.name) then fail line "S0024" s!"{d.name} is a function already"
  let structs ← structsNow
  let precision ← precisionOf line t q.precision
  checkQualifiers line role q t
  if role ≠ .uniform ∧ t.hasSampler structs then fail line "S0060" "a sampler that is no uniform"
  if let some e := initial then
    match role with
    | .attribute => fail line "S0050" "an initializer for an input"
    | .varying => fail line (if ← isFragment then "S0050" else "S0051") "an initializer for an output or an input"
    | .output => fail line "S0051" "an initializer for an output"
    | .uniform => fail line "S0052" "an initializer for a uniform"
    | _ => pure ()
    checkOperand e
    if e.type ≠ t then fail line "S0001" s!"{← nameOf e.type} for {← nameOf t}"
    if isOld ∧ t.hasArray structs then fail line "S0013" "an array can't be initialized"
  match role with
  | .const =>
    let some e := initial | fail line "S0031" s!"{d.name} has no value"
    let some v := e.value | fail line "S0013" s!"the value of {d.name} is no constant"
    declare d.name (.variable { name := d.name, type := t, precision, role, value := some v, term := .constant t.lowered v, isReference := false, isWritable := false })
  | .own =>
    let value ← match initial with
      | none => zeroNow t
      | some e => match e.value with
        | some v => pure v
        -- WebGL 1.0 (§6.33): another global variable and a uniform can be in it, but no input and no call of a function. Only GLSL ES 1.00 has that.
        | none =>
          if !isOld then fail line "S0013" s!"the value of {d.name} is no constant"
          if !noted.writes.isEmpty ∨ !noted.calls.isEmpty then fail line "S0013" s!"the value of {d.name} calls a function or writes to a variable"
          for name in noted.reads do if let some (.variable v) := ← lookup name then
            if v.isBuiltin ∨ v.role = .attribute ∨ v.role = .varying then fail line "S0013" s!"{name} in the value of a global variable"
          modify fun s => { s with preludeReads := noted.reads ++ s.preludeReads }
          emitAll code
          emit (.assign (globalTerm d.name t) (← rounded { e with precision }).read)
          zeroNow t
    addPrivate d.name t (some value)
    declare d.name (.variable { name := d.name, type := t, precision, role, term := globalTerm d.name t })
  | _ =>
    checkInterface line role t
    let location ← locationOf line role q
    if let some n := location then
      let limits := (← read).options.limits
      let count := match t with | .array _ n => n | .mat c _ => c | _ => 1
      if role = .output ∧ n + count > limits.drawBuffers then fail line "S0059" "a location behind the last draw buffer"
      if role = .attribute ∧ n + count > limits.vertexAttribs then fail line "S0059" "a location behind the last one"
    addPrivate d.name t (some (← zeroNow t))
    let isWritable := role = .output ∨ (role = .varying ∧ !(← isFragment))
    let s ← get
    let one : InterfaceVariable := {
      name := d.name, type := t, precision, role, location, interpolation := q.interpolation.getD .smooth, isCentroid := q.isCentroid, isSample := q.isSample
      isInvariant := q.isInvariant || (s.isAllInvariant && isWritable), line }
    set { s with interface := s.interface ++ [one] }
    declare d.name (.variable { name := d.name, type := t, precision, role, term := globalTerm d.name t, isWritable })

/-- One variable of a function (§4.3). Without a value it has zeros (WebGL 1.0, §6.39). -/
def declareLocal (q : Qualifiers) (base : GlslType) (array : Option (Option Expr)) (d : Declarator) (isLoopIndex : Bool := false) : Check Unit := do
  let line := d.line
  let isConst := q.storage = some .const
  if q.storage.isSome ∧ !isConst then
    fail line (match q.storage with | some .uniform => "S0046" | some .varying | some .output => "S0047" | _ => "S0045") s!"{d.name} can't be declared inside of a function"
  if q.isInvariant then fail line "S0035" "invariant inside of a function"
  if q.interpolation.isSome ∨ q.isCentroid ∨ q.isSample ∨ q.layout.isSome then fail line "G0001" "a qualifier that a variable of a function can't have"
  let initial ← d.initializer.mapM expression
  let t ← arrayType line base array d.array (initial.map (·.type))
  checkName line d.name
  let structs ← structsNow
  if t.hasSampler structs then fail line "S0060" "a sampler that is no uniform"
  let precision ← precisionOf line t q.precision
  if let some e := initial then
    checkOperand e
    if e.type ≠ t then fail line "S0001" s!"{← nameOf e.type} for {← nameOf t}"
    if (← isOld) ∧ t.hasArray structs then fail line "S0013" "an array can't be initialized"
  if isConst then
    let some e := initial | fail line "S0031" s!"{d.name} has no value"
    let some v := e.value | fail line "S0013" s!"the value of {d.name} is no constant"
    declare d.name (.variable { name := d.name, type := t, precision, role := .const, value := some v, term := .constant t.lowered v, isReference := false, isWritable := false })
  else
    let value ← initial.mapM fun e => return (← rounded { e with precision }).read
    let n ← number
    emit (.declare n t.lowered (some (value.getD (.constant t.lowered (← zeroNow t)))))
    declare d.name (.variable { name := d.name, type := t, precision, term := localTerm n t, isLoopIndex, isWritable := !isLoopIndex })

/-! ## Uniform blocks (§4.3.7, §4.3.8.3) -/

/-- Whether matrices lie by rows, after the identifiers of a layout. WebGL 2.0 (§6.25) has only the layout std140, which a block has without a word about it too. -/
def layoutWith (line : Nat) (before : Bool) (ids : List (String × Option Nat)) : Check Bool :=
  ids.foldlM (init := before) fun isRowMajor (name, value) => match name, value with
    | "row_major", none => pure true
    | "column_major", none => pure false
    | "std140", none => pure isRowMajor
    | "shared", none | "packed", none => fail line "S0059" s!"WebGL 2.0 doesn't have the layout {name}"
    | _, _ => fail line "S0059" s!"{name} in the layout of a block"

/-- A block. Its members are in a structure of their own, which the interpreter has one variable for, or an array of them. -/
def declareBlock (line : Nat) (q : Qualifiers) (name : String) (members : List Members) (own : Option Declarator) : Check Unit := do
  if q.storage ≠ some .uniform then fail line "S0060" "only uniforms can be in a block"
  if q.isInvariant ∨ q.interpolation.isSome ∨ q.isCentroid ∨ q.precision.isSome then fail line "G0001" "a block with a qualifier"
  let isRowMajor ← layoutWith line (← get).isRowMajor (q.layout.getD [])
  let fields ← membersOf true isRowMajor (fun _ t => typeAt line false t) members
  if (fields.map (·.name)).eraseDups.length ≠ fields.length then fail line "S0022" "two members of a block have one name"
  checkName line name
  declare name .block
  let count ← match own with
    | some d => do match ← arrayType d.line (.scalar .i32) none d.array with
      | .array _ n => pure (some n)
      | _ => pure none
    | none => pure none
  let id := (← get).structs.size
  modify fun s => { s with structs := s.structs.push { name, fields }, blocks := s.blocks ++ [{ name, fields, instance_ := own.map (·.name), count, line }] }
  let one : GlslType := .struct id
  let t := match count with | some n => .array one n | none => one
  let variableName := s!"block {name}"
  addPrivate variableName t (some (← zeroNow t))
  match own with
  | some d =>
    checkName d.line d.name
    declare d.name (.variable { name := d.name, type := t, role := .uniform, term := globalTerm variableName t, isWritable := false, block := some d.name })
  | none =>
    for f in fields do
      checkName line f.name
      declare f.name (.variable {
        name := f.name, type := f.type, precision := f.precision, role := .uniform, isWritable := false, block := some name
        term := .member (globalTerm variableName t) f.name (.ref (.is .«private») f.type.lowered (.is .read_write)) })

/-! ## What the language has declared (§7; the default precisions of §4.5.4) -/

/-- A variable that the language has. `name` is for the interpreter the same. -/
private def builtin (name : String) (t : GlslType) (precision : Option Precision) (role : Role) (isWritable : Bool) : Check Unit := do
  addPrivate name t (some (← zeroNow t))
  declare name (.variable { name, type := t, precision, role, term := globalTerm name t, isWritable, isBuiltin := true })

def declareBuiltins : Check Unit := do
  let setting ← read
  let isOld ← isOld
  let isFragment ← isFragment
  let limits := setting.options.limits
  let float : GlslType := .scalar .f32
  let samplers : List (GlslType × Precision) := [(.sampler {}, .low), (.sampler { dimension := .cube }, .low)]
  modify fun s => { s with scopes := [{ precisions := (if isFragment then [(.scalar .i32, .medium)] else [(.scalar .i32, .high), (float, .high)]) ++ samplers }] }
  let constant (name : String) (n : Int) : Check Unit :=
    let v : Value := .scalar .i32 (.ofInt n)
    declare name (.variable { name, type := .scalar .i32, precision := some .medium, role := .const, value := some v, term := .constant (.scalar .i32) v, isReference := false, isWritable := false, isBuiltin := true })
  constant "gl_MaxVertexAttribs" limits.vertexAttribs
  constant "gl_MaxVertexUniformVectors" limits.vertexUniformVectors
  constant "gl_MaxVertexTextureImageUnits" limits.vertexTextureUnits
  constant "gl_MaxCombinedTextureImageUnits" limits.combinedTextureUnits
  constant "gl_MaxTextureImageUnits" limits.textureUnits
  constant "gl_MaxFragmentUniformVectors" limits.fragmentUniformVectors
  if isOld then constant "gl_MaxVaryingVectors" limits.varyingVectors
  else
    constant "gl_MaxVertexOutputVectors" limits.vertexOutputVectors
    constant "gl_MaxFragmentInputVectors" limits.fragmentInputVectors
    constant "gl_MinProgramTexelOffset" limits.leastTexelOffset
    constant "gl_MaxProgramTexelOffset" limits.greatestTexelOffset
  -- `WEBGL_draw_buffers` lets a shader of WebGL 1 write to more than one; WebGL 2.0 (§6.13) lets none of GLSL ES 1.00.
  let hasSeveral ← has "GL_EXT_draw_buffers"
  let buffers := if !isOld ∨ hasSeveral then limits.drawBuffers else 1
  constant "gl_MaxDrawBuffers" buffers
  let member (name : String) : Field := { name, type := float, precision := some .high }
  modify fun s => { s with structs := s.structs.push { name := "gl_DepthRangeParameters", fields := ["near", "far", "diff"].map member } }
  declare "gl_DepthRangeParameters" (.struct 0)
  builtin "gl_DepthRange" (.struct 0) none .uniform false
  if isFragment then
    builtin "gl_FragCoord" (.vec 4 .f32) (some (if isOld then .medium else .high)) .varying false
    builtin "gl_FrontFacing" (.scalar .bool) none .varying false
    builtin "gl_PointCoord" (.vec 2 .f32) (some .medium) .varying false
    if isOld then
      builtin "gl_FragColor" (.vec 4 .f32) (some .medium) .output true
      builtin "gl_FragData" (.array (.vec 4 .f32) buffers) (some .medium) .output true
      if ← has "GL_EXT_frag_depth" then builtin "gl_FragDepthEXT" float (some .high) .output true
    else
      builtin "gl_FragDepth" float (some .high) .output true
      if ← has "GL_OES_sample_variables" then
        builtin "gl_SampleID" (.scalar .i32) (some .low) .varying false
        builtin "gl_SamplePosition" (.vec 2 .f32) (some .medium) .varying false
        builtin "gl_SampleMaskIn" (.array (.scalar .i32) 1) (some .high) .varying false
        builtin "gl_SampleMask" (.array (.scalar .i32) 1) (some .high) .output true
        builtin "gl_NumSamples" (.scalar .i32) (some .low) .uniform false
        constant "gl_MaxSamples" limits.samples
  else
    builtin "gl_Position" (.vec 4 .f32) (some .high) .varying true
    builtin "gl_PointSize" float (some (if isOld then .medium else .high)) .varying true
    if !isOld then
      builtin "gl_VertexID" (.scalar .i32) (some .high) .attribute false
      builtin "gl_InstanceID" (.scalar .i32) (some .high) .attribute false
  -- The shader's own names are in a scope of their own in GLSL ES 1.00 only (§4.2.5), but no name that is here can be one of them.

end Shaders.Glsl
