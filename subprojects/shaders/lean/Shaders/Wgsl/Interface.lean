import Shaders.Wgsl.Check.Program
import Shaders.Wgsl.Run.Pipeline

/-!
# What an API asks of a module

WGSL §13.2 to §13.4: the entry points of a module with the interface of each, “the set of all shader stage inputs, shader stage outputs, pipeline-overridable constants and resources” that it uses. WebGPU
validates pipelines, layouts and bindings by it (WebGPU §10.1.1, §10.1.2, §10.3), and makes the default layout of a pipeline from it.

It is plain data with the names of the text, so whoever asks needs to know none of the types here.
-/

namespace Shaders.Wgsl

/-! ## Types, as an API sees them -/

/-- A type as WebGPU asks about it. -/
structure TypeInfo where
  /-- “`sampler`”, “`texture_2d`”, “`vec4`”, “`array`”: the name without its template list. -/
  name : String
  /-- The scalar of a scalar or a vector, and the sampled type of a texture: “`f32`”. -/
  scalar : String := ""
  components : Nat := 1
  /-- `SizeOf` (§14.4.1), and `MinTypeSize` (§17.14) for what ends in an array whose size a buffer decides. -/
  size : Nat := 0
  /-- `AccessibleSlots` (§14.4): the words of 4 bytes that have a byte of a value in them. -/
  slots : List Nat := []
  count : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- The name of a scalar type (§6.2). -/
def Scalar.wgslName : Scalar → String
  | .bool => "bool"
  | .abstractInt => "abstract-int"
  | .abstractFloat => "abstract-float"
  | .i32 => "i32"
  | .u32 => "u32"
  | .f32 => "f32"
  | .f16 => "f16"

/-- `2d_array`: how the dimensions of a texture stand in the names of its types (§6.6). -/
def Dimension.suffix (d : Dimension) (arrayed : Bool) : String :=
  (match d with | .d1 => "1d" | .d2 => "2d" | .d3 => "3d" | .cube => "cube") ++ if arrayed then "_array" else ""

/-- `GPUTextureViewDimension`: “2d-array”. -/
def Dimension.view (d : Dimension) (arrayed : Bool) : String := ((d.suffix arrayed).replace "_" "-")

/-- The bytes of a type that a value of it has, from `start` on: §14.4, “`AccessibleBytes(T)`”, which “exclude padding bytes”. -/
def bytesWithin (Γ : Types) : (fuel : Nat) → (start : Nat) → Ty → List Nat
  | 0, _, _ => []
  | fuel + 1, start, t => match t with
    | .struct name => match Γ.structure? name with
      | some s => (s.members.zip s.offsets).flatMap fun (m, offset) => bytesWithin Γ fuel (start + offset) m.type
      | none => []
    | .array of (some (.is n)) => match Γ.strideOf of with
      | some stride => (List.range n).flatMap fun i => bytesWithin Γ fuel (start + i * stride) of
      | none => []
    | .mat (.is columns) (.is rows) of => match Γ.strideOf (.vec (.is rows) of) with
      | some stride => (List.range columns).flatMap fun i => bytesWithin Γ fuel (start + i * stride) (.vec (.is rows) of)
      | none => []
    | t => (List.range ((Γ.sizeOf t).getD 0)).map (start + ·)

/-- `AccessibleSlots(T)`: “the set of integers i such that the intersection of the interval [4*i, 4*i+4) and AccessibleBytes(T) is not empty”. -/
def accessibleSlots (Γ : Types) (t : Ty) : List Nat := ((bytesWithin Γ (2 * (Γ.traits t).depth + 4) 0 t).map (· / 4)).eraseDups

/-- A type as WebGPU asks about it. -/
def Ty.info (Γ : Types) (t : Ty) : TypeInfo :=
  let slot : Slot Scalar → String
    | .is s => s.wgslName
    | .param _ => ""
  let size := match t with
    | .struct _ | .array _ _ => leastSize Γ t
    | t => (Γ.sizeOf t).getD 0
  let one : TypeInfo := match t with
    | .scalar s => { name := s.wgslName, scalar := s.wgslName }
    | .vec (.is n) of => { name := s!"vec{n}", scalar := slot of, components := n }
    | .atomic (.scalar s) => { name := "atomic", scalar := s.wgslName }
    | .array _ (some (.is n)) => { name := "array", count := n }
    | .array _ _ => { name := "array" }
    | .struct name => { name }
    | .buffer _ => { name := "buffer" }
    | .sampler => { name := "sampler" }
    | .comparisonSampler => { name := "sampler_comparison" }
    | .texture (.sampled d arrayed of) => { name := "texture_" ++ d.suffix arrayed, scalar := slot of }
    | .texture (.multisampled of) => { name := "texture_multisampled_2d", scalar := slot of }
    | .texture .depthMultisampled => { name := "texture_depth_multisampled_2d", scalar := "f32" }
    | .texture .external => { name := "texture_external", scalar := "f32" }
    | .texture (.storage d arrayed _ _) => { name := "texture_storage_" ++ d.suffix arrayed }
    | .texture (.depth d arrayed) => { name := "texture_depth_" ++ d.suffix arrayed, scalar := "f32" }
    | _ => { name := "" }
  { one with size, slots := accessibleSlots Γ t }

/-- `vertex`, `fragment`, `compute`: the attributes of an entry point (§12.12). -/
def Stage.wgslName : Stage → String
  | .vertex => "vertex"
  | .fragment => "fragment"
  | .compute => "compute"

/-! ## Variables and constants -/

/-- A variable of the module that an entry point uses: a resource, the immediate data, or memory of the workgroup. -/
structure VariableInfo where
  name : String
  /-- `uniform`, `storage`, `handle`, `immediate`, `workgroup`, `private`. -/
  space : String
  access : String
  group : Option Nat
  binding : Option Nat
  type : TypeInfo
  /-- Of a storage texture its texel format, and of any texture its `GPUTextureViewDimension`. -/
  format : String := ""
  viewDimension : String := ""
  /-- Whether the text calls it so: “sampled texture”, “depth texture”, “multisampled texture”, “storage texture” (§6.6). -/
  isSampled : Bool := false
  isDepth : Bool := false
  isMultisampled : Bool := false
  isStorageTexture : Bool := false
  /-- The largest `MinTypeSize` of what `bufferView` and `bufferArrayView` see in it, where it is a buffer without a size. -/
  viewSize : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- A pipeline-overridable constant (§7.2.2) by its “pipeline-overridable constant identifier string”. -/
structure ConstantInfo where
  key : String
  type : String
  hasDefault : Bool
deriving DecidableEq, Repr, Inhabited

/-- A shader stage input or output (§13.3.1). -/
structure DatumInfo where
  name : String
  type : TypeInfo
  builtin : String := ""
  location : Option Nat := none
  blendSource : Option Nat := none
  interpolation : String := ""
  sampling : String := ""
deriving DecidableEq, Repr, Inhabited

/-- A call of a built-in function with a texture (§17.7), and the variables that are its texture and its sampler. -/
structure TextureCall where
  function : String
  texture : String
  sampler : Option String
deriving DecidableEq, Repr, Inhabited

/-- An entry point (§13.2). -/
structure EntryPointInfo where
  name : String
  stage : String
  variables : List VariableInfo := []
  constants : List String := []
  inputs : List DatumInfo := []
  outputs : List DatumInfo := []
  calls : List TextureCall := []
  /-- The built-in functions that its functions call. -/
  functions : List String := []
  /-- §15.4: whether all of its located outputs are in one structure and have a `blend_src`. -/
  hasDualSource : Bool := false
deriving Repr, Inhabited

/-- A message of the creation of a module (§2.3), at a place that is counted in UTF-16 code units, lines and columns from 1. A message about the whole module has 0 for them. -/
structure MessageInfo where
  severity : String
  text : String
  offset : Nat := 0
  line : Nat := 0
  column : Nat := 0
  /-- How many UTF-16 code units it is about: 0 for a position. The checks know where something begins, and not where it ends. -/
  length : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- A module, or what is wrong with it. -/
structure ModuleInfo where
  isValid : Bool
  messages : List MessageInfo := []
  entryPoints : List EntryPointInfo := []
  constants : List ConstantInfo := []
  /-- The names of the enable-extensions that it asks for. -/
  extensions : List String := []
deriving Repr, Inhabited

def GlobalVariable.info (Γ : Types) (viewed : List (String × Nat)) (v : GlobalVariable) : VariableInfo :=
  let one : VariableInfo := {
    name := v.name, space := v.space.name, access := v.access.name, group := v.binding.map (·.1), binding := v.binding.map (·.2)
    type := v.store.info Γ, viewSize := (viewed.filterMap fun (name, size) => if name = v.name then some size else none).foldl max 0 }
  match v.store with
  | .texture (.sampled d arrayed _) => { one with viewDimension := d.view arrayed, isSampled := true }
  | .texture (.depth d arrayed) => { one with viewDimension := d.view arrayed, isDepth := true }
  | .texture (.multisampled _) => { one with viewDimension := "2d", isSampled := true, isMultisampled := true }
  | .texture .depthMultisampled => { one with viewDimension := "2d", isDepth := true, isMultisampled := true }
  | .texture (.storage d arrayed format access) =>
    { one with
      viewDimension := d.view arrayed, isStorageTexture := true
      format := match format with | .is f => f.name | .param _ => ""
      access := match access with | .is a => a.name | .param _ => "" }
  | .texture .external => { one with viewDimension := "2d" }
  | _ => one

def Datum.info (Γ : Types) (d : Datum) : DatumInfo :=
  let (type, sampling) := d.io.interpolates
  { name := d.name, type := d.type.info Γ, builtin := (d.io.builtin.map (·.name)).getD "", location := d.io.location, blendSource := d.io.blendSource
    interpolation := type.name, sampling := sampling.name }

def OverrideDeclaration.info (Γ : Types) (o : OverrideDeclaration) : ConstantInfo where
  key := match o.id with | some id => toString id | none => o.name
  type := (o.type.info Γ).name
  hasDefault := o.initializer.isSome

/-- The variable that a texture or a sampler is, where a function that is called names a parameter: each caller says what it gives. `others` has the calls of the functions before this one, so the ones of an
entry point, which has no such parameter, name variables only. -/
private def callsOf (f : Routine) (others : List (String × List (String × HandleSource × Option HandleSource))) : List (String × HandleSource × Option HandleSource) :=
  let names := f.handles
  (f.terms.flatMap fun
    | .call _ (.builtin name _) arguments _ =>
      let find (is : Ty → Bool) := (arguments.find? fun e => e.type?.any is).bind (·.handle? names)
      match find fun | .texture _ => true | _ => false with
      | some texture => [(name, texture, find fun | .sampler | .comparisonSampler => true | _ => false)]
      | none => []
    | .call _ (.function name) arguments _ =>
      let here : HandleSource → Option HandleSource
        | .parameter i => arguments[i]?.bind (·.handle? names)
        | is => some is
      ((others.lookup name).getD []).filterMap fun (function, t, s) => do
        let sampler ← match s with
          | none => some none
          | some s => (here s).map some
        return (function, ← here t, sampler)
    | _ => [])

/-- The types that `bufferView` and `bufferArrayView` see in what a pointer comes from (§17.14), each by its smallest size: “where the buffer variable is the originating variable for the pointer argument” (WebGPU
§10.1.2). A pointer that a function gets comes from where its caller has it from, as in `callsOf`. A number of a parameter is its place among them. -/
private def viewsOf (Γ : Types) (f : Routine) (others : List (String × List (RootIdentifier × Nat))) : List (RootIdentifier × Nat) :=
  let names := f.roots
  let rootOf (e : Term) : Option RootIdentifier := match e.root names with
    | some (.parameter n) => (f.parameters.findIdx? (·.number = n)).map .parameter
    | is => is
  f.terms.flatMap fun
    | .call _ (.builtin name template) arguments _ =>
      if name ∈ ["bufferView", "bufferArrayView"] then
        match template.head?, (arguments.head?).bind rootOf with
        | some (.type t), some root => [(root, leastSize Γ t)]
        | _, _ => []
      else []
    | .call _ (.function name) arguments _ => ((others.lookup name).getD []).filterMap fun (root, size) => match root with
      | .parameter i => do return (← arguments[i]?.bind rootOf, size)
      | is => some (is, size)
    | _ => []

/-- What stands in a type for element counts and sizes that are only known when the pipeline is created. -/
def Ty.countNames : Ty → List String
  | .array of count => of.countNames ++ match count with
    | some (.param name) => [name]
    | _ => []
  | .buffer (some (.param name)) => [name]
  | .ref _ t _ | .ptr _ t _ => t.countNames
  | _ => []

/-- The overrides that some functions use, by their names. §13.3: “A declaration D is statically accessed by a shader when: An identifier resolving to D appears in the declaration of any of the functions in the shader
stage. An identifier resolving to D is used to define a type for a statically accessed declaration. An identifier resolving to D is used in the initializer for a statically accessed declaration. An identifier resolving
to D is used by an attribute used by a statically accessed declaration.” Of a type these are element counts: “any override-declaration used in an override-expression that is the element count of an array type for a
variable in the workgroup address space, when that variable itself is statically accessed.” An initializer names overrides that are declared before it. -/
def staticOverrides (p : Program) (functions : List Routine) : List String :=
  let variables := staticVariables p functions
  let overridesIn (all : List Term) : List String := all.filterMap fun | .override name _ => some name | _ => none
  let types := variables.map (·.store) ++ functions.flatMap fun f => f.parameters.map (·.type) ++ f.terms.filterMap Term.type?
  let counts := (types.flatMap Ty.countNames).eraseDups.filterMap (p.counts.lookup ·)
  let attributes := functions.flatMap fun f => f.workgroupSize ++ f.subgroupSize.toList
  let own := overridesIn (functions.flatMap Routine.terms ++ partsOfAll (attributes ++ variables.filterMap (·.initializer) ++ counts))
  p.overrides.foldr (init := own) fun o used => if used.contains o.name then overridesIn (partsOfAll o.initializer.toList) ++ used else used

def Routine.info (p : Program) (f : Routine) (stage : Stage) : EntryPointInfo :=
  let functions := reach p.functions f.name
  let variables := staticVariables p functions
  let calls := ((functions.foldl (init := []) fun all g => (g.name, callsOf g all) :: all).lookup f.name).getD []
  let views := ((functions.foldl (init := []) fun all g => (g.name, viewsOf p.types g all) :: all).lookup f.name).getD []
  let viewed := views.filterMap fun | (.variable (.global name), size) => some (name, size) | _ => none
  let terms := functions.flatMap Routine.terms
  let used := staticOverrides p functions
  let outputs := (f.returns.map fun t => dataOf p.types f.name t f.returnIo).getD []
  let located := outputs.filter (·.io.location.isSome)
  { name := f.name, stage := stage.wgslName
    variables := variables.map (·.info p.types viewed)
    constants := (p.overrides.filter (used.contains ·.name)).map fun o => (o.info p.types).key
    inputs := (f.parameters.flatMap fun q => dataOf p.types q.name q.type q.io).map (·.info p.types)
    outputs := outputs.map (·.info p.types)
    calls := (calls.filterMap fun
      | (function, .variable texture, some (.variable sampler)) => some { function, texture, sampler := some sampler : TextureCall }
      | (function, .variable texture, _) => some { function, texture, sampler := none }
      | _ => none).eraseDups
    functions := (terms.filterMap fun | .call _ (.builtin name _) _ _ => some name | _ => none).eraseDups
    hasDualSource := !located.isEmpty && located.all (·.io.blendSource.isSome) && match f.returns with | some (.struct _) => true | _ => false }

/-! ## Messages -/

/-- Where a code point of a text is: its number in UTF-16 code units, its line and its column. The line breaks are those of §3.2: line feed, vertical tab, form feed, next line, line separator, paragraph separator,
“carriage return (U+000D) when not also followed by line feed (U+000A)”, and “carriage return (U+000D) followed by line feed (U+000A)”, which is one. -/
def position (text : String) (place : Nat) : Nat × Nat × Nat := go place 0 1 1 text.toList
where
  go : (left offset line column : Nat) → List Char → Nat × Nat × Nat
    | 0, offset, line, column, _ | _, offset, line, column, [] => (offset, line, column)
    | left + 1, offset, line, column, c :: rest =>
      let units := if c.toNat < 0x10000 then 1 else 2
      let isBreak : Bool := c.toNat ∈ [0x0A, 0x0B, 0x0C, 0x85, 0x2028, 0x2029] ∨ c.toNat = 0x0D ∧ (rest.head?).all fun next => next.toNat ≠ 0x0A
      if isBreak then go left (offset + units) (line + 1) 1 rest else go left (offset + units) line (column + units) rest

private def messageAt (text severity what : String) (place : Nat) : MessageInfo :=
  let (offset, line, column) := position text place
  { severity, text := what, offset, line, column }

/-- The end of a module whose text breaks off. -/
private def endOf (text : String) : Nat := text.length

private def errorOf (text : String) : ModuleError → MessageInfo
  | .syntax e => match e with
    | .nullCodePoint n | .openComment n | .noToken n | .unexpected n _ | .reserved n _ | .underscores n _ => messageAt text "error" (reprStr e) n
    | .unfinished => messageAt text "error" (reprStr e) (endOf text)
    | .broken => { severity := "error", text := reprStr e }
  | .rejected ⟨place, why, _⟩ => messageAt text "error" (reprStr why) place

/-- What an API asks of a module, from its text. -/
def describe (text : String) (support : Support := {}) : ModuleInfo := match createModule text support with
  | .error e => { isValid := false, messages := [errorOf text e] }
  | .ok m =>
    let p := m.program
    { isValid := true
      messages := m.diagnostics.map (fun d => messageAt text d.severity.name (reprStr d.trigger.rule) d.trigger.place) ++
        m.unknownRules.map fun (place, name) => messageAt text "warning" s!"the rule {name} is not known" place
      entryPoints := p.functions.filterMap fun f => f.stage.map (f.info p)
      constants := p.overrides.map (·.info p.types)
      extensions := p.types.features.enabled.map (·.name) }

end Shaders.Wgsl
