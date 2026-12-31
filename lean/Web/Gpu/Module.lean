import Shaders.Wgsl.Interface
import Web.Ops

/-!
# What WebGPU's steps ask of a shader

The steps of WebGPU (spec 026) ask a module for its entry points, their inputs, outputs, resources and constants (WebGPU §10.1). `Shaders.Wgsl.describe` has all of it as data, and `TheInterfaceOfAModule`
makes Records of that, so that the steps read them as they read everything else. The names of the fields are the ones of the data.
-/

namespace Web.Gpu

open Ecma Shaders.Wgsl

variable {M : Model}

/-- A value that is made in the store. -/
abbrev Made (M : Model) := M.Store → Value M × M.Store

def given (v : Value M) : Made M := fun σ => (v, σ)

def ofNat (n : Nat) : Value M := .math (.int (.ofNat n))

/-- A number, or ~none~. -/
def ofNat? : Option Nat → Value M
  | some n => ofNat n
  | none => .enum n%"none"

/-- A String, or ~none~. -/
def ofString? : Option String → Value M
  | some s => str s
  | none => .enum n%"none"

/-- Each of some values, one after the other. -/
def each : List (Made M) → M.Store → List (Value M) × M.Store
  | [], σ => ([], σ)
  | f :: fs, σ => match f σ with
    | (v, σ) => match each fs σ with
      | (vs, σ) => (v :: vs, σ)

def list (all : List (Made M)) : Made M := fun σ => match each all σ with
  | (vs, σ) => newList vs σ

def fields : List (Ecma.Name × Made M) → M.Store → List (Ecma.Name × Value M) × M.Store
  | [], σ => ([], σ)
  | (n, f) :: fs, σ => match f σ with
    | (v, σ) => match fields fs σ with
      | (vs, σ) => ((n, v) :: vs, σ)

def record (kind : Ecma.Name) (all : List (Ecma.Name × Made M)) : Made M := fun σ => match fields all σ with
  | (vs, σ) => match M.alloc σ kind vs with
    | (r, σ) => (.record r, σ)

def ofType (t : TypeInfo) : Made M := record n%"WGSL type" [
  (n%"name", given (str t.name)), (n%"scalar", given (str t.scalar)), (n%"components", given (ofNat t.components)), (n%"size", given (ofNat t.size)),
  (n%"slots", list (t.slots.map fun n => given (ofNat n))), (n%"count", given (ofNat t.count))]

def ofVariable (v : VariableInfo) : Made M := record n%"WGSL variable" [
  (n%"name", given (str v.name)), (n%"space", given (str v.space)), (n%"access", given (str v.access)), (n%"group", given (ofNat? v.group)),
  (n%"binding", given (ofNat? v.binding)), (n%"type", ofType v.type), (n%"format", given (str v.format)), (n%"dimension", given (str v.viewDimension)),
  (n%"is sampled", given (.bool v.isSampled)), (n%"is depth", given (.bool v.isDepth)), (n%"is multisampled", given (.bool v.isMultisampled)),
  (n%"is a storage texture", given (.bool v.isStorageTexture)), (n%"view size", given (ofNat v.viewSize))]

def ofConstant (c : ConstantInfo) : Made M := record n%"WGSL constant" [
  (n%"key", given (str c.key)), (n%"type", given (str c.type)), (n%"has a default", given (.bool c.hasDefault))]

def ofDatum (d : DatumInfo) : Made M := record n%"WGSL datum" [
  (n%"name", given (str d.name)), (n%"type", ofType d.type), (n%"builtin", given (str d.builtin)), (n%"location", given (ofNat? d.location)),
  (n%"blend_src", given (ofNat? d.blendSource)), (n%"interpolation", given (str d.interpolation)), (n%"sampling", given (str d.sampling))]

def ofCall (c : TextureCall) : Made M := record n%"WGSL texture call" [
  (n%"function", given (str c.function)), (n%"texture", given (str c.texture)), (n%"sampler", given (ofString? c.sampler))]

def ofEntryPoint (e : EntryPointInfo) : Made M := record n%"entry point of WGSL" [
  (n%"name", given (str e.name)), (n%"stage", given (str e.stage)), (n%"variables", list (e.variables.map ofVariable)),
  (n%"constants", list (e.constants.map fun s => given (str s))), (n%"inputs", list (e.inputs.map ofDatum)), (n%"outputs", list (e.outputs.map ofDatum)),
  (n%"calls", list (e.calls.map ofCall)), (n%"functions", list (e.functions.map fun s => given (str s))), (n%"has a dual source", given (.bool e.hasDualSource))]

def ofMessage (m : MessageInfo) : Made M := record n%"WGSL message" [
  (n%"severity", given (str m.severity)), (n%"text", given (str m.text)), (n%"offset", given (ofNat m.offset)), (n%"line", given (ofNat m.line)),
  (n%"column", given (ofNat m.column)), (n%"length", given (ofNat m.length))]

def ofModule (m : ModuleInfo) : Made M := record n%"WGSL module" [
  (n%"is valid", given (.bool m.isValid)), (n%"messages", list (m.messages.map ofMessage)), (n%"entry points", list (m.entryPoints.map ofEntryPoint)),
  (n%"constants", list (m.constants.map ofConstant)), (n%"extensions", list (m.extensions.map fun s => given (str s)))]

/-- `TheInterfaceOfAModule ( code )`: “shader module creation” (WGSL §2.1) of a source, with all that WebGPU asks of the module, or the errors that it has. -/
def theInterfaceOfAModule (code : M.Str) : StoreOp M := fun σ => match ofModule (describe (text code)) σ with
  | (v, σ) => .value v σ ()

/-- `TheLanguageExtensionsOfWGSL ( )`: the names of the language extensions of WGSL (WGSL §4.1.2) that a module can use here, which are all of the text, in its order. -/
def theLanguageExtensionsOfWGSL : StoreOp M := fun σ =>
  match (list (Shaders.Wgsl.LanguageExtension.all.map fun e => given (str e.name)) : Made M) σ with
  | (v, σ) => .value v σ ()

/-! ## A stage with its constants -/

/-- A scalar of a WGSL value of the steps, `{ [[type]], [[components]] }`, as the value that the shader has: the number is exact. -/
def scalarOf (σ : M.Store) (v : Ref) : Option Shaders.Wgsl.Value :=
  match M.field σ v n%"type", M.field σ v n%"components" with
  | .str type, .list r => match text type, M.elems σ r with
    | "bool", [.bool b] => some (.scalar .bool (.ofBool b))
    | "i32", [n] => (integerOf n).map fun n => .scalar .i32 (.ofInt n)
    | "u32", [n] => (integerOf n).map fun n => .scalar .u32 (.ofInt n)
    | "f32", [n] => (dyadicOf n).map fun x => .scalar .f32 (.ofFloat x)
    | "f16", [n] => (dyadicOf n).map fun x => .scalar .f16 (.ofFloat x)
    | _, _ => none
  | _, _ => none
where
  integerOf : Value M → Option Int
    | .math (.int n) => some n
    | _ => none
  /-- A Number, or a mathematical value whose denominator is a power of 2. -/
  dyadicOf : Value M → Option Dyadic
    | .math x => ofMath x
    | .num x => (Ecma.Machine.extendedValue x).bind ofMath
    | _ => none
  ofMath : Math → Option Dyadic
    | .int n => some (.ofInt n)
    | .frac q _ =>
      let places := q.den.log2
      if q.den = 2 ^ places then some (.ofInt q.num * Raster.Real.twoTo (-places)) else none
    | _ => none

/-- The constants of a stage: « key, value » for each. -/
def constantsOf (σ : M.Store) : List (Value M) → Option (List (String × Shaders.Wgsl.Value))
  | [] => some []
  | .list pair :: rest => match M.elems σ pair, constantsOf σ rest with
    | [.str key, .record v], some rest => (scalarOf σ v).map fun v => (text key, v) :: rest
    | _, _ => none
  | _ => none

/-- A stage of a pipeline (WGSL §13.4, “pipeline creation”), whose sizes the device has checked by its own limits: these are the greatest that a limit can have. -/
def stageOf (code : M.Str) (name : M.Str) (constants : List (String × Shaders.Wgsl.Value)) : Except String ShaderStage :=
  match createModule (text code) with
  | .error _ => .error "the module is invalid"
  | .ok m =>
    let most := 0xFFFFFFFF
    match createStage m.program (text name) constants none { workgroupSize := (most, most, most), invocations := most * most * most } with
    | .ok stage => .ok stage
    | .error why => .error (reprStr why)

/-- `TheErrorOfAStage ( code, name, constants )`: “pipeline-creation program errors … from the rules of the specification” (WebGPU §10.1.2): what is wrong, or ~none~. -/
def theErrorOfAStage (code name : M.Str) (constants : Ref) : StoreOp M := fun σ => match constantsOf σ (M.elems σ constants) with
  | none => .stop (.stuck n%"TheErrorOfAStage" 0 n%"argument types")
  | some constants => match stageOf code name constants with
    | .ok _ => .value (.enum n%"none") σ ()
    | .error why => .value (str why) σ ()

/-- `TheWorkgroupSizeOf ( code, name, constants )`: “(workgroup_size_x, workgroup_size_y, workgroup_size_z)” (WGSL §15.3) of a compute stage, or ~none~ for one with an error. -/
def theWorkgroupSizeOf (code name : M.Str) (constants : Ref) : StoreOp M := fun σ => match constantsOf σ (M.elems σ constants) with
  | none => .stop (.stuck n%"TheWorkgroupSizeOf" 0 n%"argument types")
  | some constants => match stageOf code name constants with
    | .error _ => .value (.enum n%"none") σ ()
    | .ok stage =>
      let (x, y, z) := stage.workgroupSize
      match newList [ofNat x, ofNat y, ofNat z] σ with
      | (v, σ) => .value v σ ()

/-- `TheSizesOfWorkgroupVariables ( code, name, constants )`: “SizeOf(_T_) over each type _T_ of all variables with address space *"workgroup"* statically used by _entryPoint_” (WebGPU §10.2.1),
where a constant can say how many elements an array has. A stage with an error has none. -/
def theSizesOfWorkgroupVariables (code name : M.Str) (constants : Ref) : StoreOp M := fun σ => match constantsOf σ (M.elems σ constants) with
  | none => .stop (.stuck n%"TheSizesOfWorkgroupVariables" 0 n%"argument types")
  | some constants =>
    let sizes := match stageOf code name constants with
      | .error _ => []
      | .ok stage => (stage.variables.filter fun (v : GlobalVariable) => v.space = AddressSpace.workgroup).filterMap fun (v : GlobalVariable) => stage.types.sizeOf v.store
    match newList (sizes.map ofNat) σ with
    | (v, σ) => .value v σ ()

/-- The operations of WebGPU on the store, by their names and arguments. -/
def storeOps : StoreOps M
  | alg, [] => find alg [(n%"TheLanguageExtensionsOfWGSL", theLanguageExtensionsOfWGSL)]
  | alg, [.str code] => find alg [(n%"TheInterfaceOfAModule", theInterfaceOfAModule code)]
  | alg, [.str code, .str name, .list constants] =>
    find alg [(n%"TheErrorOfAStage", theErrorOfAStage code name constants), (n%"TheWorkgroupSizeOf", theWorkgroupSizeOf code name constants),
      (n%"TheSizesOfWorkgroupVariables", theSizesOfWorkgroupVariables code name constants)]
  | _, _ => none
where
  find (alg : AlgId) : List (Ecma.Name × StoreOp M) → Option (StoreOp M)
    | [] => none
    | (n, f) :: fs => match Nat.beq alg n with
      | true => some f
      | false => find alg fs

end Web.Gpu
