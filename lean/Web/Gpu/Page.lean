import Ecma.Gen.Es2026.Program
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model
import EcmaParse.Es2026.Parser
import Web.Gen.Html.R202607.Program
import Web.Gen.HrTime.R20261106.Program
import Web.Gen.Infra.R202607.Program
import Web.Gen.Webgpu.R20261116.Program
import Web.Gen.Webidl.R202609.Program
import Web.Gpu.Draw
import Web.Laws

/-!
# A page for the steps of WebGPU, without JavaScript

The steps of WebGPU (spec 026) make objects of its interfaces, dictionaries with the values that members have by default, promises and tasks. What of this the host of a page gives comes from the
declarations in the IDL (`TheInterface`, `TheIDLType`) and from HTML's event loop (`QueueAGlobalTask`). For the tests this file has a page of its own: its interfaces are the ones that WebGPU's entries of
the kind `fields` name, its dictionaries are written out below, and a task runs when the script asks for it. A script is a list of calls of the steps; no program of JavaScript is there. The bitmaps of
canvases, frames and images are HTML's, with its steps for them, in objects that have a size and a bitmap and nothing else of their interfaces.
-/

namespace Web.Gpu.Page

open Ecma Machine Notation

set_option exponentiation.threshold 100000

abbrev M : Model := EcmaEngine.model .v8

/-! ## The declarations -/

/-- The interfaces and what each inherits from. -/
def interfaces : List (Name × List Name) := [
  (n%"GPU", []), (n%"GPUAdapter", []), (n%"GPUAdapterInfo", []), (n%"GPUSupportedLimits", []), (n%"GPUSupportedFeatures", []), (n%"WGSLLanguageFeatures", []), (n%"GPUDeviceLostInfo", []),
  (n%"GPUDevice", [n%"EventTarget", n%"GPUObjectBase"]), (n%"GPUQueue", [n%"GPUObjectBase"]), (n%"GPUBuffer", [n%"GPUObjectBase"]), (n%"GPUTexture", [n%"GPUObjectBase"]),
  (n%"GPUTextureView", [n%"GPUObjectBase"]), (n%"GPUExternalTexture", [n%"GPUObjectBase"]), (n%"GPUSampler", [n%"GPUObjectBase"]), (n%"GPUBindGroupLayout", [n%"GPUObjectBase"]),
  (n%"GPUBindGroup", [n%"GPUObjectBase"]), (n%"GPUPipelineLayout", [n%"GPUObjectBase"]), (n%"GPUShaderModule", [n%"GPUObjectBase"]), (n%"GPUQuerySet", [n%"GPUObjectBase"]),
  (n%"GPUComputePipeline", [n%"GPUObjectBase", n%"GPUPipelineBase"]), (n%"GPURenderPipeline", [n%"GPUObjectBase", n%"GPUPipelineBase"]), (n%"GPUCommandBuffer", [n%"GPUObjectBase"]),
  (n%"GPUCommandEncoder", [n%"GPUObjectBase", n%"GPUCommandsMixin", n%"GPUDebugCommandsMixin"]),
  (n%"GPUComputePassEncoder", [n%"GPUObjectBase", n%"GPUCommandsMixin", n%"GPUDebugCommandsMixin", n%"GPUBindingCommandsMixin"]),
  (n%"GPURenderPassEncoder", [n%"GPUObjectBase", n%"GPUCommandsMixin", n%"GPUDebugCommandsMixin", n%"GPUBindingCommandsMixin", n%"GPURenderCommandsMixin"]),
  (n%"GPURenderBundle", [n%"GPUObjectBase"]),
  (n%"GPURenderBundleEncoder", [n%"GPUObjectBase", n%"GPUCommandsMixin", n%"GPUDebugCommandsMixin", n%"GPUBindingCommandsMixin", n%"GPURenderCommandsMixin"]),
  (n%"GPUError", []), (n%"GPUValidationError", [n%"GPUError"]), (n%"GPUOutOfMemoryError", [n%"GPUError"]), (n%"GPUInternalError", [n%"GPUError"]),
  (n%"GPUPipelineError", [n%"DOMException"]), (n%"DOMException", []), (n%"GPUCompilationInfo", []), (n%"GPUCompilationMessage", []), (n%"GPUCanvasContext", [])]

/-- The value of a member that is not given. -/
inductive Default where
  | value (v : Lit)
  | emptySequence
  /-- `{}`, for a member whose type is this dictionary -/
  | dictionary (name : Name)

private def s (text : Utf16) : Default := .value (.string text)
private def n (i : Int) : Default := .value (.math i 1)
private def d (i : Int) : Default := .value (.number (.rational i 1))
private def f : Default := .value (.bool false)

/-- The dictionaries: what each inherits from, and the members with a default value. -/
def dictionaries : List (Name × Option Name × List (Utf16 × Default)) := [
  (n%"GPUObjectDescriptorBase", none, [(u%"label", s u%"")]),
  (n%"GPURequestAdapterOptions", none, [(u%"featureLevel", s u%"core"), (u%"forceFallbackAdapter", f), (u%"xrCompatible", f)]),
  (n%"GPUDeviceDescriptor", some n%"GPUObjectDescriptorBase", [(u%"requiredFeatures", .emptySequence), (u%"requiredLimits", .dictionary n%"record"), (u%"defaultQueue", .dictionary n%"GPUQueueDescriptor")]),
  (n%"GPUQueueDescriptor", some n%"GPUObjectDescriptorBase", []),
  (n%"GPUBufferDescriptor", some n%"GPUObjectDescriptorBase", [(u%"mappedAtCreation", f)]),
  (n%"GPUTextureDescriptor", some n%"GPUObjectDescriptorBase",
    [(u%"mipLevelCount", n 1), (u%"sampleCount", n 1), (u%"dimension", s u%"2d"), (u%"viewFormats", .emptySequence)]),
  (n%"GPUTextureViewDescriptor", some n%"GPUObjectDescriptorBase",
    [(u%"usage", n 0), (u%"aspect", s u%"all"), (u%"baseMipLevel", n 0), (u%"baseArrayLayer", n 0), (u%"swizzle", s u%"rgba")]),
  (n%"GPUSamplerDescriptor", some n%"GPUObjectDescriptorBase",
    [(u%"addressModeU", s u%"clamp-to-edge"), (u%"addressModeV", s u%"clamp-to-edge"), (u%"addressModeW", s u%"clamp-to-edge"), (u%"magFilter", s u%"nearest"),
     (u%"minFilter", s u%"nearest"), (u%"mipmapFilter", s u%"nearest"), (u%"lodMinClamp", d 0), (u%"lodMaxClamp", d 32), (u%"maxAnisotropy", n 1)]),
  (n%"GPUBindGroupLayoutDescriptor", some n%"GPUObjectDescriptorBase", []), (n%"GPUBindGroupLayoutEntry", none, []),
  (n%"GPUBufferBindingLayout", none, [(u%"type", s u%"uniform"), (u%"hasDynamicOffset", f), (u%"minBindingSize", n 0)]),
  (n%"GPUSamplerBindingLayout", none, [(u%"type", s u%"filtering")]),
  (n%"GPUTextureBindingLayout", none, [(u%"sampleType", s u%"float"), (u%"viewDimension", s u%"2d"), (u%"multisampled", f)]),
  (n%"GPUStorageTextureBindingLayout", none, [(u%"access", s u%"write-only"), (u%"viewDimension", s u%"2d")]), (n%"GPUExternalTextureBindingLayout", none, []),
  (n%"GPUBindGroupDescriptor", some n%"GPUObjectDescriptorBase", []), (n%"GPUBindGroupEntry", none, []), (n%"GPUBufferBinding", none, [(u%"offset", n 0)]),
  (n%"GPUPipelineLayoutDescriptor", some n%"GPUObjectDescriptorBase", [(u%"immediateSize", n 0)]),
  (n%"GPUShaderModuleDescriptor", some n%"GPUObjectDescriptorBase", [(u%"compilationHints", .emptySequence)]),
  (n%"GPUPipelineDescriptorBase", some n%"GPUObjectDescriptorBase", []), (n%"GPUProgrammableStage", none, [(u%"constants", .dictionary n%"record")]),
  (n%"GPUComputePipelineDescriptor", some n%"GPUPipelineDescriptorBase", []),
  (n%"GPURenderPipelineDescriptor", some n%"GPUPipelineDescriptorBase", [(u%"primitive", .dictionary n%"GPUPrimitiveState"), (u%"multisample", .dictionary n%"GPUMultisampleState")]),
  (n%"GPUPrimitiveState", none, [(u%"topology", s u%"triangle-list"), (u%"frontFace", s u%"ccw"), (u%"cullMode", s u%"none"), (u%"unclippedDepth", f)]),
  (n%"GPUMultisampleState", none, [(u%"count", n 1), (u%"mask", n 0xFFFFFFFF), (u%"alphaToCoverageEnabled", f)]),
  (n%"GPUFragmentState", some n%"GPUProgrammableStage", []), (n%"GPUColorTargetState", none, [(u%"writeMask", n 15)]), (n%"GPUBlendState", none, []),
  (n%"GPUBlendComponent", none, [(u%"operation", s u%"add"), (u%"srcFactor", s u%"one"), (u%"dstFactor", s u%"zero")]),
  (n%"GPUDepthStencilState", none, [(u%"stencilFront", .dictionary n%"GPUStencilFaceState"), (u%"stencilBack", .dictionary n%"GPUStencilFaceState"), (u%"stencilReadMask", n 0xFFFFFFFF),
    (u%"stencilWriteMask", n 0xFFFFFFFF), (u%"depthBias", n 0), (u%"depthBiasSlopeScale", d 0), (u%"depthBiasClamp", d 0)]),
  (n%"GPUStencilFaceState", none, [(u%"compare", s u%"always"), (u%"failOp", s u%"keep"), (u%"depthFailOp", s u%"keep"), (u%"passOp", s u%"keep")]),
  (n%"GPUVertexState", some n%"GPUProgrammableStage", [(u%"buffers", .emptySequence)]), (n%"GPUVertexBufferLayout", none, [(u%"stepMode", s u%"vertex")]), (n%"GPUVertexAttribute", none, []),
  (n%"GPUTexelCopyBufferLayout", none, [(u%"offset", n 0)]), (n%"GPUTexelCopyBufferInfo", some n%"GPUTexelCopyBufferLayout", []),
  (n%"GPUTexelCopyTextureInfo", none, [(u%"mipLevel", n 0), (u%"origin", .dictionary n%"GPUOrigin3DDict"), (u%"aspect", s u%"all")]), (n%"GPUOrigin3DDict", none, [(u%"x", n 0), (u%"y", n 0), (u%"z", n 0)]),
  (n%"GPUExtent3DDict", none, [(u%"height", n 1), (u%"depthOrArrayLayers", n 1)]),
  (n%"GPUCommandEncoderDescriptor", some n%"GPUObjectDescriptorBase", []), (n%"GPUCommandBufferDescriptor", some n%"GPUObjectDescriptorBase", []),
  (n%"GPUComputePassDescriptor", some n%"GPUObjectDescriptorBase", []),
  (n%"GPURenderPassDescriptor", some n%"GPUObjectDescriptorBase", [(u%"maxDrawCount", n 50000000)]), (n%"GPURenderPassColorAttachment", none, []),
  (n%"GPURenderPassDepthStencilAttachment", none, [(u%"depthReadOnly", f), (u%"stencilClearValue", n 0), (u%"stencilReadOnly", f)]),
  (n%"GPURenderPassLayout", some n%"GPUObjectDescriptorBase", [(u%"sampleCount", n 1)]),
  (n%"GPURenderBundleEncoderDescriptor", some n%"GPURenderPassLayout", [(u%"depthReadOnly", f), (u%"stencilReadOnly", f)]), (n%"GPURenderBundleDescriptor", some n%"GPUObjectDescriptorBase", []),
  (n%"GPUQuerySetDescriptor", some n%"GPUObjectDescriptorBase", []), (n%"GPUComputePassTimestampWrites", none, []), (n%"GPURenderPassTimestampWrites", none, []),
  (n%"GPUCanvasConfiguration", none, [(u%"usage", n 16), (u%"viewFormats", .emptySequence), (u%"colorSpace", s u%"srgb"), (u%"toneMapping", .dictionary n%"CanvasToneMapping"), (u%"alphaMode", s u%"opaque")]),
  (n%"CanvasToneMapping", none, [(u%"mode", s u%"standard")]), (n%"GPUExternalTextureDescriptor", some n%"GPUObjectDescriptorBase", [(u%"colorSpace", s u%"srgb")]),
  (n%"GPUCopyExternalImageDestInfo", some n%"GPUTexelCopyTextureInfo", [(u%"colorSpace", s u%"srgb"), (u%"premultipliedAlpha", f)]),
  (n%"GPUCopyExternalImageSourceInfo", none, [(u%"origin", .dictionary n%"GPUOrigin2DDict"), (u%"flipY", f)]), (n%"GPUOrigin2DDict", none, [(u%"x", n 0), (u%"y", n 0)])]

/-! ## What the host of a page would give -/

private def x (name : Name) : Expr := .var name
private def str (text : Utf16) : Expr := .lit (.string text)
private def enum (name : Name) : Expr := .lit (.enum name)

private def alg (id : Name) (params : List Name) (body : List Step) (optional : List Name := []) : Alg :=
  { id, clause := n%"page", params := params.map ({ name := · }) ++ optional.map ({ name := ·, mode := .optional }), body := .steps body }

/-- One case for each name of a list, the names compared with `name`. -/
private def cases (names : List (Name × List Step)) : List Step := match names with
  | [] => []
  | (one, body) :: more => .if_ 1 (.is (x n%"name") (str (.ofString one.toString))) body [] :: cases more

/-- `TheInterface ( name )`: here only the name, by which `NewObject` finds what the objects have. -/
def theInterface : Alg := alg n%"TheInterface" [n%"name"] [.return_ 1 (.record n%"interface" [n%"identifier"] [x n%"name"])]

/-- What each object of an interface has, with what it inherits and includes: the entries of the kind `fields` of the texts. -/
def fieldsOf (program : Notation.Program) (name : Name) (above : List Name) : List Member :=
  ((name :: above).flatMap fun one => (program.members.find? one).getD []) ++
    -- "readonly setlike<DOMString>" (§3.6.2.2, §3.6.2.3)
    if name == n%"GPUSupportedFeatures" || name == n%"WGSLLanguageFeatures" then [{ name := n%"set entries" }] else []

/-- `NewObject ( interface [ , realm ] )` (Web IDL §3.8): an object with a slot for its interface and for each that it inherits from, by which `is an Object with slot [[GPUBuffer]]` knows it, and with the slots
of the texts, each with its first value. -/
def newObject (program : Notation.Program) : Alg :=
  let make (name : Name) (above : List Name) : List Step :=
    let fields := fieldsOf program name above
    let slots := [n%"Prototype", n%"Extensible", n%"Realm", n%"interface", name] ++ above ++ fields.map (·.name)
    [.let_ 1 n%"object" (.call n%"MakeBasicObject" [.list (slots.map fun slot => .lit (.field slot))]), .set 2 (.field (x n%"object") n%"Prototype") (.lit .null),
     .set 3 (.field (x n%"object") n%"Realm") (x n%"realm"), .set 4 (.field (x n%"object") n%"interface") (x n%"name")] ++
    (fields.filterMap fun one => match one.default, one.steps with
      | some value, _ => some (.set 5 (.field (x n%"object") one.name) (.lit value))
      | none, some steps => some (.set 5 (.field (x n%"object") one.name) (.call steps []))
      | none, none => none) ++ [.return_ 6 (x n%"object")]
  alg n%"NewObject" [n%"interface"] ([.let_ 1 n%"name" (.field (x n%"interface") n%"identifier"),
    .if_ 2 (.not (.isPresent (x n%"realm"))) [.let_ 3 n%"realm" (.prim .currentRealm [])] []] ++
    cases (interfaces.map fun (name, above) => (name, make name above)) ++ [.return_ 4 (enum n%"not-declared")]) [n%"realm"]

/-- `ANewDictionary ( name )`: a map with the default values of its members, those of the dictionaries above it first. -/
def aNewDictionary : Alg :=
  let value : Default → Expr
    | .value v => .lit v
    | .emptySequence => .list []
    | .dictionary name => if name == n%"record" then .call n%"MapOf" [] else .call n%"ANewDictionary" [str (.ofString name.toString)]
  let entries (parent : Option Name) (members : List (Utf16 × Default)) : List Step :=
    [.let_ 1 n%"map" (match parent with | some up => .call n%"ANewDictionary" [str (.ofString up.toString)] | none => .call n%"MapOf" [])] ++
      members.map (fun (key, default) => .perform 2 (.call n%"MapSet" [x n%"map", str key, value default])) ++
      [.set 3 (.field (x n%"map") n%"dictionary") (x n%"name"), .return_ 4 (x n%"map")]
  alg n%"ANewDictionary" [n%"name"] (cases (dictionaries.map fun (name, parent, members) => (name, entries parent members)) ++ [.return_ 5 (enum n%"not-declared")])

/-- `NewDictionary ( name, members )`: the members over the default values. -/
def newDictionary : Alg := alg n%"NewDictionary" [n%"name", n%"members"] [
  .let_ 1 n%"map" (.call n%"ANewDictionary" [x n%"name"]),
  .forEach 2 n%"entry" (.field (x n%"members") n%"entries") [.perform 3 (.call n%"MapSet" [x n%"map", .field (x n%"entry") n%"key", .field (x n%"entry") n%"value"])],
  .return_ 4 (x n%"map")]

/-- The types that WebGPU's steps ask for by their names (§8.2.1, §24.1). -/
def theIDLType : Alg :=
  let type (written : Utf16) (kind : Name) (attributes : List Utf16) : Step := .if_ 1 (.is (x n%"name") (str written))
    [.return_ 2 (.record n%"Record" [n%"kind", n%"dictionary", n%"annotations"] [enum kind, x n%"name", .list (attributes.map str)])] []
  alg n%"TheIDLType" [n%"name"] [type u%"GPUBufferBinding" n%"dictionary type" [], type u%"any" n%"any" [], type u%"boolean" n%"boolean" [], type u%"float" n%"float" [], type u%"unrestricted float" n%"unrestricted float" [],
    type u%"[EnforceRange] long" n%"long" [u%"EnforceRange"], type u%"[EnforceRange] unsigned long" n%"unsigned long" [u%"EnforceRange"], .return_ 3 (enum n%"not-declared")]

/-- `IsAValueOfTheIDLType ( value, type )`, for the dictionaries of this page. -/
def isAValueOfTheIDLType : Alg := alg n%"IsAValueOfTheIDLType" [n%"value", n%"type"] [
  .if_ 1 (.and [.isA (x n%"value") (.record n%"ordered map"), .is (.field (x n%"value") n%"dictionary") (.field (x n%"type") n%"dictionary")]) [.return_ 2 (.lit (.bool true))] [],
  .return_ 3 (.lit (.bool false))]

/-- `QueueAGlobalTask ( source, global, steps )` (HTML §8.1.7.2): the task waits in the realm, in the order in which they come. -/
def queueAGlobalTask : Alg := alg n%"QueueAGlobalTask" [n%"source", n%"global", n%"steps"] [.act 1 .append [x n%"steps", .field (.prim .currentRealm []) n%"tasks"], .return_ 2 (enum n%"unused")]

/-- Runs the tasks that wait, and those that they queue. -/
def runTheTasks : Alg := alg n%"RunTheTasks" [] [
  .while_ 1 (.not (.pred .isEmpty [.field (.prim .currentRealm []) n%"tasks"])) [
    .let_ 2 n%"task" (.prim .first [.field (.prim .currentRealm []) n%"tasks"]), .act 3 .removeFirst [.field (.prim .currentRealm []) n%"tasks"], .perform 4 (.apply (x n%"task") [])], .return_ 5 (enum n%"unused")]

/-- `APicture ( name, width, height, bytes )`: an object with a bitmap of HTML, in the slots that HTML's steps have for it. A canvas element has its size in its content attributes alone. -/
def aPicture : Alg :=
  let make (interface : Name) (slots : List (Name × Expr)) : Name × List Step := (interface,
    [.let_ 3 n%"object" (.call n%"MakeBasicObject" [.list (([n%"Prototype", n%"Extensible", n%"interface", interface, n%"bitmap"] ++ slots.map (·.1)).map fun slot => .lit (.field slot))]),
      .set 4 (.field (x n%"object") n%"interface") (x n%"name"), .set 5 (.field (x n%"object") n%"bitmap") (x n%"bitmap")] ++
      slots.map fun (slot, value) => .set 6 (.field (x n%"object") slot) value)
  alg n%"APicture" [n%"name", n%"width", n%"height", n%"bytes"] ([
    .let_ 1 n%"bitmap" (.call n%"NewTransparentBlackBitmap" [x n%"width", x n%"height", str u%"unorm8", str u%"srgb"]),
    .act 2 .storeBytes [x n%"bytes", .field (x n%"bitmap") n%"data", .lit (.math 0 1)]] ++ cases [
    make n%"HTMLCanvasElement" [(n%"canvas context mode", enum n%"webgpu"), (n%"content attributes", .list [x n%"width", x n%"height"])],
    make n%"OffscreenCanvas" [(n%"context mode", enum n%"2d"), (n%"width", x n%"width"), (n%"height", x n%"height")],
    make n%"VideoFrame" [(n%"Detached", .lit (.bool false)), (n%"display width", x n%"width"), (n%"display height", x n%"height"), (n%"steps when it is closed", .list [])]] ++ [.return_ 7 (x n%"object")])

/-- `TheNumericValueOf ( element, name )` (HTML §4.12.5), for a canvas element of this page. -/
def theNumericValueOf : Alg := alg n%"TheNumericValueOf" [n%"element", n%"name"] [
  .if_ 1 (.is (x n%"name") (str u%"width")) [.return_ 2 (.index (.field (x n%"element") n%"content attributes") (.lit (.math 0 1)))] [],
  .return_ 3 (.index (.field (x n%"element") n%"content attributes") (.lit (.math 1 1)))]

/-- A list of names and algorithms in place of those of ECMA-262, Web IDL, DOM, HTML and Infra with the same names: what a page's host would be asked for, and the realm of ECMA-262 with nothing of a page in it. -/
def own (program : Notation.Program) : List Alg := [
  theInterface, newObject program, aNewDictionary, newDictionary, theIDLType, isAValueOfTheIDLType, queueAGlobalTask, runTheTasks, aPicture, theNumericValueOf,
  alg n%"ThePixelDataOfAVideoFrame" [n%"frame"] [.return_ 1 (.field (x n%"frame") n%"bitmap")],
  alg n%"NewObjectImplementing" [n%"interface", n%"realm"] [.return_ 1 (.call n%"NewObject" [x n%"interface"])],
  alg n%"HostRequiresGlobalObject" [n%"realm"] [.return_ 1 (.lit (.bool false))], alg n%"HostRequiresGlobalThis" [n%"realm"] [.return_ 1 (.lit (.bool false))],
  alg n%"HostDefineGlobalProperties" [n%"global"] [.return_ 1 (enum n%"unused")], alg n%"HostPromiseRejectionTracker" [n%"promise", n%"operation"] [.return_ 1 (enum n%"unused")]]

/-! ## A script -/

/-- A value of a script. -/
inductive J where
  | n (i : Int)
  /-- a `double` or a `float`: a numerator, and the exponent of 2 of the denominator -/
  | d (i : Int) (places : Nat := 0)
  | b (b : Bool)
  | s (text : String)
  | null
  | undefined
  /-- what a line before has called so -/
  | x (name : String)
  | xs (items : List J)
  /-- a dictionary with these members, and the default values of the others -/
  | m (dictionary : String) (members : List (String × J))

instance (i : Nat) : OfNat J i := ⟨.n i⟩
instance : Coe Nat J := ⟨fun i => .n i⟩
instance : Coe String J := ⟨.s⟩
instance : Coe Bool J := ⟨.b⟩

mutual
def J.expr : J → Expr
  | .n i => .lit (.math i 1)
  | .d i places => .lit (.number (.rational i (2 ^ places)))
  | .b b => .lit (.bool b)
  | .s text => str (.ofString text)
  | .null => .lit .null
  | .undefined => .lit .undefined
  | .x name => .var (.ofString name)
  | .xs items => .list (exprs items)
  | .m dictionary members => .call n%"NewDictionary" [str (.ofString dictionary), .call n%"MapOf" (entries members)]

def exprs : List J → List Expr
  | [] => []
  | one :: more => one.expr :: exprs more

def entries : List (String × J) → List Expr
  | [] => []
  | (key, value) :: more => .list [str (.ofString key), value.expr] :: entries more
end

/-- A line of a script. -/
inductive Line where
  /-- `to = object.method(…)`: the steps of a method, and with `get …` those of a getter; what they throw stands in the place of the result by its name -/
  | call (to method object : String) (args : List J := [])
  /-- what a promise is fulfilled with when all tasks have run, or by its name what it is rejected with -/
  | await (to promise : String)
  /-- a new ArrayBuffer with these bytes -/
  | bytes (to : String) (bytes : List Nat)
  /-- writes bytes into an ArrayBuffer -/
  | store (target : String) (offset : Nat) (bytes : List Nat)
  /-- `APicture`: an object of this interface with a bitmap, so wide and so high, and the bytes of its pixels: red, green and blue multiplied by the alpha, and the alpha -/
  | picture (to interface : String) (width height : Nat) (bytes : List Nat)
  /-- what an attribute without steps gives -/
  | slot (to object name : String)
  /-- what a slot has from now on -/
  | put (object name : String) (value : J)
  /-- `to = object[i]` for a List that an attribute gives -/
  | item (to list : String) (i : Nat)

private def v (name : String) : Expr := .var (.ofString name)

private def nameOfAnError (value : Expr) (to : Name) : List Step := [
  .if_ 1 (.isA value (.withSlot n%"GPUPipelineError")) [.let_ 2 to (.prim .stringConcat [str u%"GPUPipelineError", str u%" for ", .field value n%"reason"])] [
    .if_ 2 (.isA value (.withSlot n%"DOMException")) [.let_ 3 to (.field value n%"name")] [
      .if_ 4 (.isA value (.withSlot n%"ErrorData")) [.let_ 5 to (.mustBeNormal (.call n%"Get" [value, str u%"name"]))] [.let_ 6 to value]]]]

private def Line.steps : Line → List Step
  | .call to method object args =>
    let to := Name.ofString to
    [.let_ 1 n%"outcome" (.call (.ofString method) (v object :: exprs args)),
      .if_ 2 (.isA (x n%"outcome") (.completion .throw_ .any)) (.let_ 3 n%"thrown" (.field (x n%"outcome") n%"Value") :: nameOfAnError (x n%"thrown") to)
        [.if_ 4 (.isA (x n%"outcome") (.completion .normal .any)) [.let_ 5 to (.mustBeNormal (x n%"outcome"))] [.let_ 6 to (x n%"outcome")]]]
  | .await to promise =>
    let to := Name.ofString to
    [.perform 1 (.call n%"RunTheTasks" []), .let_ 2 n%"settled" (.field (v promise) n%"Promise"),
      .if_ 3 (.is (.field (x n%"settled") n%"PromiseState") (enum n%"fulfilled")) [.let_ 4 to (.field (x n%"settled") n%"PromiseResult")] [
        .if_ 5 (.is (.field (x n%"settled") n%"PromiseState") (enum n%"rejected")) (.let_ 6 n%"thrown" (.field (x n%"settled") n%"PromiseResult") :: nameOfAnError (x n%"thrown") to)
          [.let_ 7 to (str u%"pending")]]]
  | .bytes to data => [.let_ 1 (.ofString to) (.mustBeNormal (.call n%"AllocateArrayBuffer" [.lit (.intrinsic n%"ArrayBuffer"), .lit (.math data.length 1)])),
      .act 2 .storeBytes [.list (data.map fun (b : Nat) => .lit (.math b 1)), .field (v to) n%"ArrayBufferData", .lit (.math 0 1)]]
  | .store target offset data => [.act 1 .storeBytes [.list (data.map fun (b : Nat) => .lit (.math b 1)), .field (v target) n%"ArrayBufferData", .lit (.math offset 1)]]
  | .picture to interface width height data => [.let_ 1 (.ofString to)
      (.call n%"APicture" [str (.ofString interface), .lit (.math width 1), .lit (.math height 1), .list (data.map fun (b : Nat) => .lit (.math b 1))])]
  | .slot to object name => [.let_ 1 (.ofString to) (.field (v object) (.ofString name))]
  | .put object name value => [.set 1 (.field (v object) (.ofString name)) value.expr]
  | .item to list i => [.let_ 1 (.ofString to) (.index (v list) (.lit (.math i 1)))]

/-- `Main ( )`: a realm, and then the script, which returns what it has called by these names. An ArrayBuffer is given by its bytes. -/
def main (script : List Line) (results : List String) : Alg := alg n%"Main" [] (
  [.perform 1 (.mustBeNormal (.call n%"InitializeHostDefinedRealm" [])), .set 2 (.field (.prim .currentRealm []) n%"tasks") (.list []),
   .let_ 3 n%"gpu" (.call n%"NewObject" [.call n%"TheInterface" [str u%"GPU"]])] ++ script.flatMap Line.steps ++
    results.map (fun result => .if_ 4 (.isA (v result) (.withSlot n%"ArrayBufferData"))
      [.if_ 5 (.is (.field (v result) n%"ArrayBufferData") (.lit .null)) [.set 6 (v result) (str u%"detached")]
        [.set 6 (v result) (.prim .bytesAt [.field (v result) n%"ArrayBufferData", .lit (.math 0 1), .field (v result) n%"ArrayBufferByteLength"])]] []) ++
    [.return_ 9 (.list (results.map v))])

/-- ECMA-262, Infra, Web IDL, HTML, High Resolution Time and WebGPU, with what this page has in place of its host. A Number of a dictionary stands beside a mathematical value in WebGPU's steps (`Notation.Alg.quantities`). -/
def notationOf (script : List Line) (results : List String) : Notation.Program :=
  let es := Ecma.Gen.Es2026.program
  let webgpu := Gen.Webgpu.R20261116.program
  let others := [Gen.Webidl.R202609.program, Gen.Infra.R202607.program, Gen.Html.R202607.program, Gen.HrTime.R20261106.program, webgpu]
  let own := main script results :: own { webgpu with members := .ofEntries (webgpu.members.toList ++ Gen.Webidl.R202609.program.members.toList) }
  let all := es.algs.toList ++ (others.flatMap (·.algs.toList)).map fun (id, a) => (id, { a with quantities := true })
  { es with
    algs := .ofEntries (own.map (fun a => (a.id, a)) ++ all.filter fun (id, _) => !own.any fun one => Nat.beq one.id id)
    schemas := .ofEntries ((es :: others).flatMap (·.schemas.toList)), tables := .ofEntries ((es :: others).flatMap (·.tables.toList)), fills := [] }

def host : HostOps M := (Web.host M gpuOps).toOps

/-- What a script gives, or why it stops, after how many steps and where. `clock` has what time it is, in nanoseconds, each time that somebody asks. -/
def gives (script : List Line) (results : List String) (budget : Nat := 1000000000) (clock : List Nat := []) : Except String (List (Value M) × M.Store × Nat) :=
  let program := lower (notationOf script results) EcmaParse.Es2026.edition.ops
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match activate program n%"Main" [] σ with
    | .error why => .error s!"no start: {reprStr why}"
    | .ok (frame, σ) => match Machine.run budget program host ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ (clock.map .now) with
      | .done (.list r) c _ => .ok (M.elems c.store r, c.store, c.steps)
      | .done .. => .error "no List"
      | .stop why c _ => .error s!"{describe why} after {c.steps} steps, in {String.intercalate " < " (c.frames.filterMap called)}"
      | .needsChoice c => .error s!"a choice after {c.steps} steps"
      | .outOfSteps .. => .error "out of steps"
where
  /-- The algorithm of a frame, and the place in its program. -/
  called : Frame M.toSorts → Option String
    | .alg alg at_ .. => some s!"{Name.toString alg}:{at_}"
    | _ => none
  describe : Stop → String
    | .assertionFailed alg step => s!"assertion failed: {Name.toString alg}, step {step}"
    | .limit which => s!"limit: {Name.toString which}"
    | .invalidChoice => "a choice"
    | .unsupported what => s!"unsupported: {Name.toString what}"
    | .stuck alg step why => s!"stuck: {Name.toString alg}, step {step}: {Name.toString why}"

/-! ## What comes out, as text -/

/-- A value as JSON: an object by the name of its interface. -/
def shown (σ : M.Store) : (fuel : Nat) → Value M → String
  | 0, _ => "\"…\""
  | _ + 1, .math (.int i) => toString i
  | _ + 1, .num z => match Prim.intOfNum z with
    | some i => toString i
    | none => "\"a number\""
  | _ + 1, .bool b => toString b
  | _ + 1, .str s => (String.ofUnits (M.strUnits s)).quote
  | _ + 1, .enum name => s!"\"~{Name.toString name}~\""
  | _ + 1, .null => "null"
  | _ + 1, .undefined => "\"undefined\""
  | fuel + 1, .list r => "[" ++ String.intercalate "," ((M.elems σ r).map (shown σ fuel)) ++ "]"
  | _ + 1, .obj r => match M.field σ r n%"interface" with
    | .str s => (String.ofUnits (M.strUnits s)).quote
    | _ => "\"object\""
  | _ + 1, _ => "\"something\""
where
  String.ofUnits (units : List Nat) : String := String.ofList (units.map Char.ofNat)

/-- What a script gives, as one line of JSON. -/
def answer (script : List Line) (results : List String) (clock : List Nat := []) : String := match gives script results (clock := clock) with
  | .error why => why
  | .ok (vs, σ, _) => "[" ++ String.intercalate "," (vs.map (shown σ 6)) ++ "]"

end Web.Gpu.Page
