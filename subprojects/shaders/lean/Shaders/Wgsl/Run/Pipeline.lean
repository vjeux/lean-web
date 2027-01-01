import Shaders.Wgsl.Check.EntryPoint
import Shaders.Wgsl.Pure

/-!
# Creating a pipeline

What WGSL §2.1 says for the creation of a pipeline: the code that an entry point reaches is taken, “any API-provided values are substituted for
override-declarations” (§8.1.2), and what can be worked out then is worked out, with the errors that this has.
-/

namespace Shaders.Wgsl

/-- §2.2: “A pipeline-creation error is an error detectable at pipeline creation time.” -/
inductive PipelineError where
  /-- There is no function with this name that has a stage (§13.2). -/
  | noEntryPoint (name : String)
  /-- §7.2.2: “If no initializer is specified, it is a pipeline-creation error if a value is not provided at pipeline-creation time.” -/
  | noValue (override_ : String)
  /-- An override-expression has no value that it can have. -/
  | fault (is : Fault)
  /-- §6.2.9: “If N is not greater than zero: […] Otherwise, it is a pipeline-creation error.” -/
  | countNotPositive
  /-- §6.3, of the size of a buffer: “Otherwise, It is a pipeline-creation error.” -/
  | bufferSize
  /-- §12.15: “A pipeline-creation error results if any specified parameter evaluates to a non-positive value or exceeds an upper bound specified by the WebGPU API, or if the product of the parameter values
  exceeds the upper bound specified by the WebGPU API”. -/
  | workgroupSize
  /-- §12.14: “If the value is not a power of two, then: […] It is a pipeline-creation error if the expression is an override-expression.” “A pipeline-creation error results if
  the x-dimension of the entry point’s workgroup_size is not a multiple of the subgroup_size value.” “A pipeline-creation error results if the value is greater than subgroupMaxSize or smaller than
  subgroupMinSize.” -/
  | subgroupSize
  /-- §13.3.3: “It is a pipeline-creation error if a WGSL variable in a resource interface is bound to an incompatible WebGPU binding member or binding type”. -/
  | binding (variable_ : String)
  /-- §13.3.1.4: “Interstage interface validation checks that, within a render pipeline, the interpolation properties of each user-defined fragment input match the interpolation properties of a vertex
  output with the same location assignment. If not, a pipeline-creation error will result.” -/
  | interstage (location : Nat)
  /-- §6.6: “It is a pipeline-creation error if a filtering sampler (i.e. any sampler using interpolative filtering) is used with texture that has a non-filterable format.” -/
  | filtering (texture sampler : String)
deriving DecidableEq, Repr

/-! ## Bindings (§13.3.3) -/

/-- What a resource variable is for the table of §13.3.3: “WebGPU requires that a shader's resource interface match the layout of the pipeline using the shader.” -/
def GlobalVariable.resource? (v : GlobalVariable) : Option WgslResource := match v.space, v.store with
  | .uniform, _ => some .uniformBuffer
  | .storage, _ => some (.storageBuffer v.access)
  | .handle, .sampler => some .sampler
  | .handle, .comparisonSampler => some .comparisonSampler
  | .handle, .texture (.sampled ..) => some .sampledTexture
  | .handle, .texture (.depth ..) => some .depthTexture
  | .handle, .texture (.multisampled _) | .handle, .texture .depthMultisampled => some .multisampledTexture
  | .handle, .texture (.storage _ _ _ (.is access)) => some (.storageTexture access)
  | .handle, .texture .external => some .externalTexture
  | _, _ => none

/-- What a pipeline's layout has at a group and a binding: the “WebGPU binding member” and the “WebGPU binding type” by their names there, and for a texture or a sampler whether it can be filtered. -/
structure LayoutEntry where
  group : Nat
  binding : Nat
  member : String
  type : Option String
deriving DecidableEq, Repr

/-- Whether a variable can be bound to what an entry has, by the table. -/
def LayoutEntry.isFor (e : LayoutEntry) (v : GlobalVariable) : Bool :=
  v.resource?.any fun r => Gen.resourceBindings.any fun (resources, member, _, type) => resources.contains r && member = e.member && type = e.type

/-- The variables whose entry in a layout is not there or not one for them. -/
def checkLayout (variables : List GlobalVariable) (layout : List LayoutEntry) : Option PipelineError := variables.findSome? fun v => match v.binding with
  | none => none
  | some (group, binding) =>
    if layout.any fun e => e.group = group && e.binding = binding && e.isFor v then none else some (.binding v.name)

/-- A texture or a sampler in a function: a variable of the module by its name, or a formal parameter by its place. -/
inductive HandleSource where
  | variable (name : String)
  | parameter (place : Nat)
deriving DecidableEq, Repr

/-- The texture or the sampler that an expression is. `names` has what each parameter and each let-declaration of the function is, by its number. -/
def Term.handle? (names : List (Nat × HandleSource)) : Term → Option HandleSource
  | .load e _ => e.handle? names
  | .variable (.global name) _ => some (.variable name)
  | .value n _ => names.lookup n
  | _ => none

/-- What the parameters and the let-declarations of a function are, if they are textures or samplers. -/
def Routine.handles (f : Routine) : List (Nat × HandleSource) :=
  (commandsOf f.body).foldl (init := f.parameters.zipIdx.map fun (p, i) => (p.number, .parameter i)) fun names c => match c with
    | .bind n e => match e.handle? names with
      | some is => (n, is) :: names
      | none => names
    | _ => names

/-- The textures and samplers that a function uses together, in a built-in function or in the functions that it calls, of which `others` has the pairs. -/
def Routine.sampled (f : Routine) (others : List (String × List (HandleSource × HandleSource))) : List (HandleSource × HandleSource) :=
  let names := f.handles
  (f.terms.flatMap fun
    | .call _ (.builtin _ _) arguments _ =>
      let texture := arguments.find? fun e => match e.type? with | some (.texture _) => true | _ => false
      let sampler := arguments.find? fun e => match e.type? with | some .sampler | some .comparisonSampler => true | _ => false
      match texture.bind (·.handle? names), sampler.bind (·.handle? names) with
      | some t, some s => [(t, s)]
      | _, _ => []
    | .call _ (.function name) arguments _ =>
      let here : HandleSource → Option HandleSource
        | .parameter i => arguments[i]?.bind (·.handle? names)
        | is => some is
      ((others.lookup name).getD []).filterMap fun (t, s) => do return (← here t, ← here s)
    | _ => []).eraseDups

/-- A texture and a sampler that a shader uses together where the sampler filters and the format cannot be filtered. Each function comes after those that it calls. -/
def checkFiltering (functions : List Routine) (variables : List GlobalVariable) (layout : List LayoutEntry) : Option PipelineError :=
  let type (name : String) : Option String := do
    let v ← variables.find? (·.name = name)
    let (group, binding) ← v.binding
    (← layout.find? fun e => e.group = group ∧ e.binding = binding).type
  let pairs := functions.foldl (init := []) fun all f => (f.name, f.sampled all) :: all
  (pairs.flatMap (·.2)).findSome? fun
    | (.variable texture, .variable sampler) =>
      if type sampler = some "filtering" ∧ type texture ≠ some "float" ∧ type texture ≠ some "depth" then some (.filtering texture sampler) else none
    | _ => none

/-! ## From one stage to the next (§13.3.1.4) -/

/-- The interpolation of a user-defined input or output with what is assumed where nothing is written: “For user-defined IO of scalar or vector floating-point type: If the interpolation attribute is not
specified, then @interpolate(perspective, center) is assumed. If the interpolation attribute is specified with an interpolation type: If the interpolation type is flat, then: […] Otherwise, first is assumed.
If the interpolation type is perspective or linear, then: […] Otherwise, center is assumed.” -/
def IoAttributes.interpolates (io : IoAttributes) : InterpolationType × InterpolationSampling := match io.interpolation with
  | none => (.perspective, .center)
  | some (type, some sampling) => (type, sampling)
  | some (.flat, none) => (.flat, .first)
  | some (type, none) => (type, .center)

/-- The user-defined inputs of an entry point, or its outputs, by their locations. -/
def locatedOf (Γ : Types) (f : Routine) (direction : Direction) : List (Nat × Datum) :=
  let all : List Datum := match direction with
    | .input => f.parameters.flatMap fun p => dataOf Γ p.name p.type p.io
    | .output => (f.returns.map fun t => dataOf Γ f.name t f.returnIo).getD []
  all.filterMap fun d => d.io.location.map (·, d)

/-- The names of the functions that const-expressions can have. -/
def constFunctions : Thunk (Std.HashSet String) := Thunk.mk fun _ =>
  .ofList (builtinFunctions.flatMap fun f => (f.signatures.filter (·.attributes.isConst)).map (·.name))

/-- Whether a function can be in a const-expression, and in an override-expression. -/
def isConstFunction (profile : Profile) (name : String) : Bool := constFunctions.get.contains name && (profile.runtimeOnly.lookup name).isNone

/-- A type whose element counts are known. -/
def Ty.withCounts (counts : List (String × Nat)) : Ty → Ty
  | .array of (some (.param name)) => .array (of.withCounts counts) (some (match counts.lookup name with
      | some n => .is n
      | none => .param name))
  | .array of n => .array (of.withCounts counts) n
  | .buffer (some (.param name)) => .buffer (some (match counts.lookup name with
      | some n => .is n
      | none => .param name))
  | .ref s t a => .ref s (t.withCounts counts) a
  | .ptr s t a => .ptr s (t.withCounts counts) a
  | t => t

/-- What is put into the code of a pipeline. -/
structure Specialization where
  types : Types := {}
  /-- The values of the overrides, in the types that they are declared with. -/
  values : List (String × Value) := []
  counts : List (String × Nat) := []
  /-- The names of `let` in front of this place whose values are known, for a profile that puts these in too. -/
  lets : List (Nat × Value) := []

namespace Specialization

private def known : Term → Option Value
  | .constant _ v => some v
  | _ => none

/-- The scalar type of an operand, for `refuse`. -/
private def scalarOf (e : Term) : Scalar := match e.type? with
  | some (.scalar s) | some (.vec _ (.is s)) => s
  | _ => .bool

private def check (s : Specialization) (name : String) (operands : List Term) (template : List TemplateArgument := []) : Evaluated Unit :=
  match refuseCall s.types ((operands.head?.map scalarOf).getD .bool) name template (operands.map (·.type?)) (operands.map known) with
  | some f => .error f
  | none => .ok ()

mutual
/-- §8.1.2: “An expression is an override-expression if all its identifiers resolve to” overrides, constants and what const-expressions can have. -/
def isEarly (profile : Profile) : Term → Bool
  | .constant _ _ | .override _ _ => true
  | .variable _ _ | .value _ _ | .load _ _ | .address _ _ | .content _ _ => false
  | .convert e _ | .unary _ e _ | .component e _ _ | .swizzle e _ _ | .member e _ _ => isEarly profile e
  | .binary _ a b _ | .index a b _ => isEarly profile a && isEarly profile b
  | .call _ callee arguments _ => (match callee with
    | .builtin name _ => isConstFunction profile name
    | .function _ => false
    | _ => true) && areEarly profile arguments

def areEarly (profile : Profile) : List Term → Bool
  | [] => true
  | e :: rest => isEarly profile e && areEarly profile rest
end

mutual
/-- An expression where every part that is an override-expression is its value. “Override-expressions other than const-expressions are only validated or evaluated during pipeline
creation, and only after any API-provided values are substituted for override-declarations.” -/
def fold (s : Specialization) : Term → Evaluated Term
  | .constant t v => .ok (.constant t v)
  | .override name t => match s.values.lookup name with
    | some v => .ok (.constant t v)
    | none => .error (.unsupported s!"the override {name}")
  | .variable v t => .ok (.variable v (t.withCounts s.counts))
  | .value n t => match s.lets.lookup n with
    | some v => .ok (.constant t v)
    | none => .ok (.value n (t.withCounts s.counts))
  | .load e t => do return .load (← fold s e) (t.withCounts s.counts)
  | .convert e t => do match ← fold s e with
    | .constant _ v => return .constant t (← v.convert true t)
    | e => return .convert e (t.withCounts s.counts)
  | .unary op e t => do match ← fold s e with
    | .constant _ v => return .constant t (← evaluate { isEarly := true, profile := s.types.features.profile } (if op = "-" then "neg" else op) [v])
    | e => return .unary op e t
  | .binary op a b t => do
    let a ← fold s a
    -- “E is a subexpression of an expression OuterE, and OuterE will be evaluated, and evaluation of OuterE requires E to be evaluated”.
    let isDecided := match op, a with
      | "&&", .constant _ (.scalar _ (.bool false _)) | "||", .constant _ (.scalar _ (.bool true _)) => !s.types.features.profile.putsInWhole
      | _, _ => false
    -- With a variable on the right the whole is a runtime expression, so nothing around it is refused for its value.
    if isDecided then return if isEarly s.types.features.profile b then a else .binary op a b t
    let b ← fold s b
    check s op [a, b]
    match a, b with
    | .constant _ x, .constant _ y =>
      if s.types.features.profile.putsInWhole ∧ (op = "&&" ∨ op = "||") then return .binary op a b t
      return .constant t (← evaluate { isEarly := true, profile := s.types.features.profile } op [x, y])
    | a, b => return .binary op a b t
  | .component e i t => do match ← fold s e with
    | .constant _ v => return .constant t (← v.at i)
    | e => return .component e i (t.withCounts s.counts)
  | .swizzle e indices t => do match ← fold s e with
    | .constant _ v => return .constant t (← v.select indices)
    | e => return .swizzle e indices t
  | .member e name t => do match ← fold s e with
    | .constant _ v => return .constant t (← v.member name)
    | e => return .member e name (t.withCounts s.counts)
  | .index e i t => do
    let e ← fold s e
    let i ← fold s i
    -- “It is a pipeline-creation error if i is an override-expression.”
    match known i with
    | some (.scalar _ (.int n _ _)) =>
      if n < 0 ∨ (e.type?.bind Ty.partCount?).any (· ≤ n) then throw .outOfBounds
      match e with
      | .constant _ v => return .constant t (← v.at n.toNat)
      | e => return .index e i (t.withCounts s.counts)
    | _ => return .index e i (t.withCounts s.counts)
  | .address e t => do return .address (← fold s e) (t.withCounts s.counts)
  | .content e t => do return .content (← fold s e) (t.withCounts s.counts)
  | .call site callee arguments t => do
    let arguments ← foldAll s arguments
    let t := t.map (·.withCounts s.counts)
    match callee, arguments.mapM known, t with
    | .builtin name template, all, _ =>
      check s name arguments template
      match all, t with
      | some values, some result =>
        if isConstFunction s.types.features.profile name then return .constant result (← callBuiltin { isEarly := true, profile := s.types.features.profile } name result values)
        else return .call site callee arguments t
      | _, _ => return .call site callee arguments t
    | _, _, _ => return .call site callee arguments t

def foldAll (s : Specialization) : List Term → Evaluated (List Term)
  | [] => .ok []
  | e :: rest => do return (← fold s e) :: (← foldAll s rest)
end

private def foldOption (s : Specialization) : Option Term → Evaluated (Option Term)
  | none => .ok none
  | some e => do return some (← fold s e)

mutual
/-- A statement with the values of the overrides. -/
def command (s : Specialization) : Command → Evaluated Command
  | .declare n t e => do return .declare n t (← foldOption s e)
  | .bind n e => do return .bind n (← fold s e)
  | .assign a b => do return .assign (← fold s a) (← fold s b)
  | .update a op b t => do
    let b ← fold s b
    check s op [.value 0 t, b]
    return .update (← fold s a) op b t
  | .phony e => do return .phony (← fold s e)
  | .call e => do return .call (← fold s e)
  | .«if» e yes no => do return .«if» (← fold s e) (← commands s yes) (← commands s no)
  | .switch e all => do return .switch (← fold s e) (← cases s all)
  | .loop body continuing e => do return .loop (← commands s body) (← commands s continuing) (← foldOption s e)
  | .block body => do return .block (← commands s body)
  | .«return» e => do return .«return» (← foldOption s e)
  | .«break» => .ok .«break»
  | .«continue» => .ok .«continue»
  | .discard => .ok .discard

def commands (s : Specialization) : List Command → Evaluated (List Command)
  | [] => .ok []
  | c :: rest => do
    let c ← command s c
    let s := match c with
      | .bind n (.constant _ v) => if s.types.features.profile.putsInWhole then { s with lets := (n, v) :: s.lets } else s
      | _ => s
    return c :: (← commands s rest)

def cases (s : Specialization) : List Case → Evaluated (List Case)
  | [] => .ok []
  | .mk selectors body :: rest => do return .mk selectors (← commands s body) :: (← cases s rest)
end

/-- A function with the values of the overrides. -/
def routine (s : Specialization) (f : Routine) : Evaluated Routine := do
  return { f with
    parameters := f.parameters.map fun p => { p with type := p.type.withCounts s.counts }
    body := ← commands s f.body
    workgroupSize := ← foldAll s f.workgroupSize
    subgroupSize := ← foldOption s f.subgroupSize }

end Specialization

/-- The code of one stage of a pipeline. -/
structure ShaderStage where
  types : Types
  stage : Stage
  /-- The entry point, and all functions that it reaches, each before those that it calls. -/
  entry : Routine
  functions : List Routine
  /-- The variables of the module that they use: “The union is applied repeatedly until it stabilizes.” -/
  variables : List GlobalVariable
  /-- “(workgroup_size_x, workgroup_size_y, workgroup_size_z)” (§15.3). -/
  workgroupSize : Nat × Nat × Nat := (1, 1, 1)
  subgroupSize : Option Nat := none
  language : Language := {}

/-- What is wrong between the vertex and the fragment stage of a render pipeline: each input of the second has to be an output of the first with the same type and interpolation. -/
def checkInterstage (vertex fragment : ShaderStage) : Option PipelineError :=
  let outputs := locatedOf vertex.types vertex.entry .output
  (locatedOf fragment.types fragment.entry .input).findSome? fun (location, d) => match outputs.lookup location with
    | some o => if o.type = d.type ∧ o.io.interpolates = d.io.interpolates then none else some (.interstage location)
    | none => some (.interstage location)

/-- The integer that an expression is, if it is one. -/
private def integerOf : Term → Option Int
  | .constant _ (.scalar _ (.int n _ _)) => some n
  | _ => none

/-- What a device allows an entry point of a compute stage (WebGPU §3.6.2, §3.6.2.4), with the defaults that WebGPU has for each. -/
structure ComputeLimits where
  /-- `maxComputeWorkgroupSizeX`, `maxComputeWorkgroupSizeY` and `maxComputeWorkgroupSizeZ`. -/
  workgroupSize : Nat × Nat × Nat := (256, 256, 64)
  /-- `maxComputeInvocationsPerWorkgroup`. -/
  invocations : Nat := 256
  /-- `subgroupMinSize` and `subgroupMaxSize`. -/
  subgroupSizes : Nat × Nat := (4, 128)
deriving DecidableEq, Repr

/-- Create the stage of a pipeline for an entry point. `constants` has “the value […] provided by the WebGPU pipeline-creation method”, by “the base-10 representation of the
pipeline constant ID if specified, and otherwise the declared name of the constant.” (§7.2.2) `layout` is that of the pipeline, if it is known: “When constructing the WebGPU pipeline, the texture
variable's store type and binding must be compatible with the corresponding bind group layout entry.” (§6.6) -/
def createStage (p : Program) (name : String) (constants : List (String × Value) := []) (layout : Option (List LayoutEntry) := none)
    (limits : ComputeLimits := {}) : Except PipelineError ShaderStage := do
  let some entry := p.functions.find? fun f => f.name = name ∧ f.stage.isSome | throw (.noEntryPoint name)
  let some stage := entry.stage | throw (.noEntryPoint name)
  let early {α : Type} (e : Evaluated α) : Except PipelineError α := e.mapError .fault
  let functions := reach p.functions name
  let variables := staticVariables p functions
  if let some layout := layout then
    if let some e := (checkLayout variables layout).or (checkFiltering functions variables layout) then throw e
  -- “An identifier resolving to D is used to define a type for a statically accessed declaration. An identifier resolving to D is used in the initializer for a statically
  -- accessed declaration. An identifier resolving to D is used by an attribute used by a statically accessed declaration.” (§13.3)
  let counts := variables.filterMap fun v => match v.store with
    | .array _ (some (.param key)) | .buffer (some (.param key)) => p.counts.lookup key
    | _ => none
  let overridesIn (all : List Term) : List String := all.filterMap fun
    | .override name _ => some name
    | _ => none
  let others := entry.workgroupSize ++ entry.subgroupSize.toList ++ variables.filterMap (·.initializer) ++ counts
  let own := overridesIn (functions.flatMap Routine.terms ++ partsOfAll others)
  -- Each override comes after those that its initializer has.
  let used := p.overrides.foldr (init := own) fun o used => if used.contains o.name then overridesIn (partsOfAll o.initializer.toList) ++ used else used
  -- “code unrelated to the entry point is effectively stripped before compilation” (§2.1), so an initializer is only evaluated where it “forms part of the shader for the entry point” (§8.1.2). The overrides
  -- come after those that they mention.
  let values ← (p.overrides.filter (used.contains ·.name)).foldlM (init := ([] : List (String × Value))) fun values o => do
    let key := match o.id with
      | some id => toString id
      | none => o.name
    match constants.lookup key, o.initializer with
    | some v, _ => return (o.name, v.settled) :: values
    | none, none => return values
    | none, some e => match Specialization.fold { types := p.types, values } e with
      | .ok (.constant _ v) => return (o.name, v.settled) :: values
      | .ok _ | .error (.unsupported _) => return values
      | .error f => throw (.fault f)
  if let some missing := used.find? fun name => (values.lookup name).isNone then throw (.noValue missing)
  -- The counts in the types of variables.
  let mut counts : List (String × Nat) := []
  for v in variables do
    let (key, isBuffer) := match v.store with
      | .array _ (some (.param key)) => (some key, false)
      | .buffer (some (.param key)) => (some key, true)
      | _ => (none, false)
    if let some key := key then
      let some e := p.counts.lookup key | throw (.fault (.unsupported "a count"))
      match Specialization.fold { types := p.types, values } e with
      | .ok e => match integerOf e with
        | some n =>
          if n ≤ 0 then throw .countNotPositive
          if isBuffer ∧ n % (if p.types.features.enabled.contains .f16 then 2 else 4) ≠ 0 then throw .bufferSize
          counts := (key, n.toNat) :: counts
        | none => throw (.fault (.unsupported "a count"))
      | .error (.unsupported _) => throw (.noValue key)
      | .error f => throw (.fault f)
  let s : Specialization := { types := p.types, values, counts }
  -- docs/disagreements.md, `wgsl/pipelines-without-constants`.
  let isUntouched := p.types.features.profile.putsInWhole ∧ own.isEmpty ∧ counts.isEmpty
  let functions ← if isUntouched then pure functions else early (functions.mapM s.routine)
  if let some (_, why) := refuseViews p.types functions then throw (.fault why)
  let some entry := functions.find? (·.name = name) | throw (.noEntryPoint name)
  let variables ← early (variables.mapM fun v => do
    let initializer ← match v.initializer with
      | none => pure none
      | some e => return { v with initializer := some (← s.fold e), store := v.store.withCounts counts }
    return { v with store := v.store.withCounts counts, initializer })
  -- “The second parameter, if provided, specifies the y dimension, otherwise is assumed to be 1.”
  let sizes ← entry.workgroupSize.mapM fun e => match integerOf e with
    | some n => if n ≤ 0 then throw .workgroupSize else pure n.toNat
    | none => throw .workgroupSize
  let workgroupSize := (sizes.getD 0 1, sizes.getD 1 1, sizes.getD 2 1)
  let (x, y, z) := workgroupSize
  if stage = .compute ∧ (x > limits.workgroupSize.1 ∨ y > limits.workgroupSize.2.1 ∨ z > limits.workgroupSize.2.2 ∨ x * y * z > limits.invocations) then throw .workgroupSize
  let subgroupSize ← entry.subgroupSize.mapM fun e => match integerOf e with
    | some n =>
      if n < limits.subgroupSizes.1 ∨ n > limits.subgroupSizes.2 ∨ n ≤ 0 ∨ 2 ^ n.toNat.log2 ≠ n ∨ workgroupSize.1 % n.toNat ≠ 0 then throw .subgroupSize else pure n.toNat
    | none => throw .subgroupSize
  return { types := p.types, stage, entry, functions := functions.reverse, variables, workgroupSize, subgroupSize }

end Shaders.Wgsl
