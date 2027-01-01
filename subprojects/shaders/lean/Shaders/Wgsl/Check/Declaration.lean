import Shaders.Wgsl.Check.Statement

/-!
# Declarations at module scope

What WGSL asks of directives (§4), of the declarations of types, values, variables and functions (§6.2.10, §6.8, §7, §11.1), and of the order that they
need: “no cycles can exist among the declarations” (§5).
-/

namespace Shaders.Wgsl

/-! ## Directives (§4) -/

/-- What a module is checked for: the profile, and the extensions that are there. A device has an enable-extension when it was asked for the feature
that it belongs to. -/
structure Support where
  profile : Profile := .standard
  enable : List EnableExtension := EnableExtension.all
  language : List LanguageExtension := LanguageExtension.all
deriving Repr, Inhabited

namespace Support

/-- Chromium 159.0.8154.112 on a device with every feature. Its `wgslLanguageFeatures` has all language extensions of the text. -/
def chromium : Support := { profile := .chromium }

/-- Firefox 162.0.2 on a device with every feature. Its `wgslLanguageFeatures` has three language extensions, and it says of the enable-extensions
`subgroups` and `subgroup_size_control` that they are not supported yet, and of `atomic_vec2u_min_max` that it does not know it. -/
def firefox : Support where
  profile := .firefox
  enable := [.f16, .clip_distances, .dual_source_blending, .primitive_index]
  language := [.readonly_and_readwrite_storage_textures, .packed_4x8_integer_dot_product, .pointer_composite_access]

end Support

/-- The features of a module, and its global filters. -/
def checkDirectives (support : Support) (all : List Directive) : Check Env := do
  let mut enabled : List EnableExtension := []
  let mut filters : List (Severity × List String × Option TriggeringRule) := []
  for directive in all do
    match directive with
    | .enable _ names => for name in names do
        let some extension := support.enable.find? (·.name = name.text) | reject name.place (.unknownExtension name.text)
        enabled := extension :: enabled
        -- “The subgroups will be automatically enabled when subgroup_size_control is enabled.”
        if extension = .subgroup_size_control then enabled := .subgroups :: enabled
    -- “It does not change the functionality exposed by the implementation.”
    | .requires _ names => for name in names do
        if !support.language.any (·.name = name.text) then reject name.place (.unknownExtension name.text)
    | .diagnostic place severity rule =>
      let own ← filterOf place (severity :: rule)
      -- “Two diagnostic filters DF(AR1,NS1,TR1) and DF(AR2,NS2,TR2) conflict when: (AR1 = AR2), and (TR1 = TR2), and (NS1 ≠ NS2). Diagnostic filters must not
      -- conflict.”
      if filters.any fun f => f.2.1 = own.2.1 ∧ f.1 ≠ own.1 then reject place .conflictingFilters
      filters := own :: filters
  let own := filters.filterMap fun (severity, _, rule) => rule.map (·, severity)
  return { types := { features := { enabled, supported := support.language, profile := support.profile } }, filters := own ++ Gen.triggeringRules }

/-! ## The order of declarations (§5) -/

/-- A declaration after those that it mentions. `path` is what needs this one, and `fuel` is more than there are declarations. -/
def visit (all : Std.HashMap String (Name × Declaration × List String)) : (fuel : Nat) → (path : List String) → (name : String) →
    (Std.HashSet String × List Declaration) → Check (Std.HashSet String × List Declaration)
  | 0, _, _, done => return done
  | fuel + 1, path, name, done => do
    if done.1.contains name then return done
    match all[name]? with
    | none => return done
    | some (own, declaration, mentions) =>
      if path.contains name then reject own.place (.recursive name)
      let (names, before) ← mentions.foldlM (fun done next => visit all fuel (name :: path) next done) done
      return (names.insert name, declaration :: before)

/-- All declarations with a name, each after those that it mentions. -/
def ordered (all : List Declaration) : Check (List Declaration) := do
  let mut named : Std.HashMap String (Name × Declaration × List String) := {}
  for d in all do
    if let some name := d.name? then
      if named.contains name.text then reject name.place (.declaredTwice name.text)
      named := named.insert name.text (name, d, d.mentions)
  let names := all.filterMap fun d => d.name?.map (·.text)
  let (_, reversed) ← names.foldlM (fun done name => visit named (names.length + 1) [] name done) (({}, []) : Std.HashSet String × List Declaration)
  return reversed.reverse

/-! ## Structures (§6.2.10) -/

/-- Whether an object can have a location: “numeric scalar or numeric vector type”. -/
def isLocated (Γ : Types) (t : Ty) : Bool := (Γ.isIn t .numericScalar || Γ.isIn t .numericVector) && Γ.isIn t .concrete

/-- What §13.3.1.3 asks of the locations of the members of every structure. -/
def checkLocations (place : Place) (members : List Member) : Check Unit := do
  let located := members.filterMap fun m => m.io.location.map fun l => (l, m)
  if members.any (·.io.blendSource.isSome) then
    let sources := located.map fun (l, m) => (l, m.io.blendSource)
    let types := (located.map fun (_, m) => m.type).eraseDups
    if !((sources = [(0, some 0), (0, some 1)] ∨ sources = [(0, some 1), (0, some 0)]) ∧ types.length = 1) then reject place .blendSource
  else
    let all := located.map (·.1)
    if let some l := all.find? fun l => (all.filter (· = l)).length > 1 then reject place (.locationTwice l)

/-- A member: its type, its attributes, and what they have to do with each other. -/
def checkMember (env : Env) (f : Field) (isLast : Bool) : Check Member := do
  let Γ := env.types
  let name := f.name.text
  let place := f.name.place
  let type ← checkType env f.type
  let isAllowed := isElement Γ type || (match type with | .array _ none => isLast | _ => false)
  if !isAllowed then reject place (.memberType name)
  let a ← checkAttributes env (.align :: .size :: .blend_src :: ioAttributes) f.attributes
  if a.io.location.isSome ∧ !isLocated Γ type then reject place .locationType
  if let some size := a.size then
    match Γ.measure type with
    | some (_, least) => if size < least then reject place (.memberSize name)
    | none => reject place (.memberSize name)
  if let some align := a.align then
    if let some least := Γ.requiredAlign .storage type then
      if align % least ≠ 0 then reject place (.memberAlign name)
  return { name, type, io := a.io, align := a.align, size := a.size }

def checkStructure (env : Env) (name : Name) (fields : List Field) : Check Structure := do
  let count := fields.length
  let members ← fields.zipIdx.mapM fun (f, i) => checkMember env f (i + 1 = count)
  for (f, i) in fields.zipIdx do
    if (fields.take i).any (·.name.text = f.name.text) then reject f.name.place (.memberTwice f.name.text)
  checkLocations name.place members
  return env.types.declare name.text members

/-! ## Values and variables (§7) -/

/-- “If the declaration has an id attribute applied, the literal operand is known as the pipeline constant ID, and must be a unique integer between 0 and
65535 inclusive.” -/
def checkOverride (env : Env) (b : Binding) (others : List OverrideDeclaration) : Check OverrideDeclaration := do
  let place := b.name.place
  let a ← checkAttributes env [.id] b.attributes
  if let some id := a.id then
    if id > 65535 then reject place (.idTooGreat id)
    if others.any (·.id = some id) then reject place (.sameId id)
  let (type, e) ← checkInitializer env b.name b.type b.initializer false
  if let some e := e then
    if e.kind = .runtime then reject e.place .initializerNotEarly
  if !isDeclarable env.types .override type then reject place .declaredType
  return { name := b.name.text, id := a.id, type, initializer := e.map (·.term) }

/-- The address space and the access mode that `var` and its template list say. -/
def checkSpace (env : Env) (place : Place) (template : Option (List Expr)) : Check (AddressSpace × AccessMode) := do
  let default (space : AddressSpace) : AccessMode := ((Gen.addressSpaces.lookup space).map (·.2)).getD .read
  match template with
  -- “The handle address space must not be specified.”
  | none => return (.handle, default .handle)
  | some all => match ← checkTemplate env all with
    | [.enumerant (.space .function)] | [.enumerant (.space .function), _] => reject place .addressSpace
    | [.enumerant (.space space)] => return (space, default space)
    -- “For the storage address space, the access mode is optional, and defaults to read. For other address spaces, the access mode must not be written.”
    | [.enumerant (.space .storage), .enumerant (.access mode)] =>
      if Asked.isValidAccess .storage mode then return (.storage, mode) else reject place .variableTemplate
    | [.enumerant (.space _), .enumerant (.access _)] => reject place .accessWritten
    | _ => reject place .variableTemplate

/-- A variable at module scope. -/
def checkVariable (env : Env) (b : Binding) (template : Option (List Expr)) : Check GlobalVariable := do
  let Γ := env.types
  let place := b.name.place
  let name := b.name.text
  let a ← checkAttributes env [.group, .binding] b.attributes
  let (space, access) ← checkSpace env place template
  -- “Variables in address spaces other than function or private must not have an initializer.”
  if b.initializer.isSome ∧ space ≠ .«private» then reject place .initializerNotAllowed
  let (store, e) ← checkInitializer env b.name b.type b.initializer false
  if let some e := e then
    if e.kind = .runtime then reject e.place .initializerNotEarly
  if let some why := refusesVariable Γ space access store then reject place why
  let isResource := space = .storage ∨ space = .uniform ∨ space = .handle
  let binding ← match a.group, a.binding with
    | some g, some n => if isResource then pure (some (g, n)) else reject place (.bindingNotAllowed name)
    | none, none => if isResource then reject place (.bindingMissing name) else pure none
    | _, _ => reject place (if isResource then .bindingMissing name else .bindingNotAllowed name)
  return { name, space, store, access, binding, initializer := e.map (·.term) }

/-! ## Functions (§11.1) -/

/-- “A function parameter must be one the following types: a constructible type; a pointer type; a texture type; a sampler type”. -/
def isParameterType (Γ : Types) (t : Ty) : Bool :=
  Γ.isIn t .constructible || Γ.isIn t .pointer || Γ.isIn t .texture || Γ.isIn t .sampler

def checkRoutine (env : Env) (f : FunctionDeclaration) : Check (Header × Routine) := do
  let Γ := env.types
  let place := f.name.place
  -- docs/disagreements.md, `wgsl/sizes-without-an-entry-point`.
  let isPassedOver (a : Attribute) : Bool := Γ.features.profile.passesOverSizes ∧ a.name = some .workgroup_size ∧ !f.attributes.any fun a => a.name = some .vertex ∨ a.name = some .fragment ∨ a.name = some .compute
  let attributes := f.attributes.map fun a => if isPassedOver a then { a with arguments := [] } else a
  let a ← checkAttributes env [.must_use, .vertex, .fragment, .compute, .workgroup_size, .subgroup_size, .diagnostic, .const] attributes
  if a.mustUse ∧ f.returns.isNone then reject place (.functionAttribute .must_use)
  if !a.workgroupSize.isEmpty ∧ a.stage ≠ some .compute then reject place (.functionAttribute .workgroup_size)
  if a.subgroupSize.isSome ∧ a.stage ≠ some .compute then reject place (.functionAttribute .subgroup_size)
  if a.stage = some .compute ∧ a.workgroupSize.isEmpty then reject place .workgroupSizeMissing
  let isEntryPoint := a.stage.isSome
  -- “If the function is an entry point, then the parameters may have attributes, to specify the parameters as shader stage inputs.”
  let allowed := if isEntryPoint then ioAttributes else []
  let parameters ← f.parameters.zipIdx.mapM fun (p, i) => do
    let type ← checkType env p.type
    if !isParameterType Γ type then reject p.name.place (.parameterType p.name.text)
    -- “For user-defined functions, a parameter of pointer type must be in one of the following address spaces: function, private”.
    match type with
    | .ptr (.is .function) _ _ | .ptr (.is .«private») _ _ => pure ()
    | .ptr _ _ _ => needsLanguage env p.name.place .unrestricted_pointer_parameters
    | _ => pure ()
    let own ← checkAttributes env allowed p.attributes
    if own.io.location.isSome ∧ !isLocated Γ type then reject p.name.place .locationType
    -- “Two formal parameters for a given function must not have the same name.”
    if (f.parameters.take i).any (·.name.text = p.name.text) then reject p.name.place (.declaredTwice p.name.text)
    return ({ number := i, name := p.name.text, type, io := own.io } : Parameter)
  let returns ← f.returns.mapM fun e => do
    let t ← checkType env e
    if !Γ.isIn t .constructible then reject e.place .returnType
    return t
  let returnIo ← checkAttributes env allowed f.returnAttributes
  if returnIo.io.location.isSome ∧ !(returns.any (isLocated Γ)) then reject place .locationType
  modify fun notes => { notes with next := parameters.length }
  let .mk bodyAttributes _ statements := f.body
  -- “The scope of the identifier is the function body.”, where its own declarations end as well.
  let scope := (parameters.map fun p => (p.name, Object.value p.number p.type)).reverse
  let inner ← withFilters (← withFilters { env with locals := [scope], isInFunction := true } a.filters) bodyAttributes
  let (_, body) ← checkStmts { env := inner, returns } statements
  let header : Header := { parameters := parameters.map (·.type), returns, isEntryPoint, mustUse := a.mustUse }
  return (header, {
    name := f.name.text, place, parameters, returns, returnIo := returnIo.io, body, count := (← get).next, mustUse := a.mustUse
    stage := a.stage, workgroupSize := a.workgroupSize.map (·.term), subgroupSize := a.subgroupSize.map (·.term) })

/-! ## All declarations -/

/-- What is known of a module after some of its declarations. -/
structure Declared where
  env : Env
  overrides : List OverrideDeclaration := []
  variables : List GlobalVariable := []
  functions : List Routine := []

/-- One declaration more. -/
def declare (all : Declared) (d : Declaration) : Check Declared := do
  let env := all.env
  let add (name : Name) (is : Object) : Env := { env with globals := env.globals.insert name.text is }
  match d with
  | .alias name type => return { all with env := add name (.type (← checkType env type)) }
  | .struct name fields =>
    let s ← checkStructure env name fields
    let env := add name (.type (.struct name.text))
    return { all with env := { env with types := { env.types with structures := s :: env.types.structures } } }
  | .binding b => match b.keyword with
    | .const =>
      let _ ← checkAttributes env [] b.attributes
      let (t, e) ← checkInitializer env b.name b.type b.initializer true
      let some e := e | reject b.name.place .initializerMissing
      if e.kind ≠ .constant then reject e.place .initializerNotConst
      if !isDeclarable env.types .const t then reject b.name.place .declaredType
      return { all with env := add b.name (.constant t (e.value.map Value.settled)) }
    | .override =>
      let o ← checkOverride env b all.overrides
      return { all with env := add b.name (.override o.type), overrides := o :: all.overrides }
    | .var template =>
      let v ← checkVariable env b template
      return { all with env := add b.name (.variable (.global v.name) v.space v.store v.access), variables := v :: all.variables }
    | .«let» => reject b.name.place .declaredType
  | .function f =>
    let (header, routine) ← checkRoutine env f
    return { all with env := add f.name (.function header), functions := routine :: all.functions }
  | .assert place condition => do checkAssert env place condition; return all

/-- All declarations of a module, each after those that it needs, and its assertions. -/
def declareAll (support : Support) (m : Module) : Check Program := do
  let env ← checkDirectives support m.directives
  let declarations ← ordered m.declarations
  let all ← declarations.foldlM declare { env }
  let all ← (m.declarations.filter (·.name?.isNone)).foldlM declare all
  let notes ← get
  return { types := all.env.types, counts := notes.counts.reverse, overrides := all.overrides.reverse, variables := all.variables.reverse
           functions := all.functions.reverse, unsure := notes.unsure }

end Shaders.Wgsl
