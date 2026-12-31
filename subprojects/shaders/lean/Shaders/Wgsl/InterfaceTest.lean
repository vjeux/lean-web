import Shaders.Wgsl.Interface

/-!
# Examples of what an API asks of a module

By hand from WGSL §13.2 to §13.4, §14.4 and §17.14, and from what WebGPU §8.1.1 and §10.1.1 ask of them.
-/

namespace Shaders.Wgsl

/-- A module with each kind of resource, two entry points and an override. -/
private def text : String := "
struct Light { color : vec3<f32>, power : f32, at : vec3<f32> }
struct Out { @builtin(position) p : vec4f, @location(0) uv : vec2f, @location(2) @interpolate(flat) id : u32 }
@group(0) @binding(1) var<uniform> light : Light;
@group(0) @binding(2) var picture : texture_2d<f32>;
@group(0) @binding(3) var look : sampler;
@group(1) @binding(0) var<storage, read_write> all : array<vec4f>;
@group(1) @binding(7) var made : texture_storage_2d_array<rgba8unorm, write>;
@id(12) override scale : f32 = 1.5;
override unused : u32;
var<workgroup> w : array<u32, 4>;
fn colorAt(t : texture_2d<f32>, uv : vec2f) -> vec4f { return textureSample(t, look, uv); }
@vertex fn v(@location(3) a : vec2f, @builtin(vertex_index) i : u32) -> Out { return Out(vec4f(a * scale, 0, 1), a, i); }
@fragment fn f(in : Out) -> @location(1) vec4f { return colorAt(picture, in.uv) * light.power; }
@compute @workgroup_size(2) fn c() { w[0] = 1; all[0] = vec4f(); textureStore(made, vec2u(), 0, vec4f()); }
"

private def module : ModuleInfo := describe text

private def entry (name : String) : EntryPointInfo := (module.entryPoints.find? (·.name = name)).getD { name := "", stage := "" }

/-- spec 067 FR1: each entry point has the variables that its functions mention, with what WebGPU asks about each, and no others. -/
def variablesHaveTheirKinds : Bool :=
  module.isValid && module.entryPoints.map (·.name) = ["v", "f", "c"] &&
  (entry "v").variables = [] &&
  (entry "f").variables.map (fun v => (v.name, v.space, v.group, v.binding, v.type.name, v.viewDimension)) =
    [("light", "uniform", some 0, some 1, "Light", ""), ("picture", "handle", some 0, some 2, "texture_2d", "2d"), ("look", "handle", some 0, some 3, "sampler", "")] &&
  (entry "c").variables.map (fun v => (v.name, v.space, v.access, v.format, v.viewDimension, v.type.size)) =
    [("all", "storage", "read_write", "", "", 16), ("made", "handle", "write", "rgba8unorm", "2d-array", 0), ("w", "workgroup", "read_write", "", "", 16)]

#guard variablesHaveTheirKinds

/-- spec 067 FR1: a texture that a function takes is the variable that its caller gives it (WebGPU §10.1.2: “used together with”). -/
def aTextureOfACalledFunctionIsItsCallers : Bool := (entry "f").calls = [{ function := "textureSample", texture := "picture", sampler := some "look" }]

#guard aTextureOfACalledFunctionIsItsCallers

/-- spec 067 FR1: in a call of a function the variables are the ones of each caller, and a call whose sampler is a parameter is none without a sampler. A view of a buffer that a function makes through a pointer is one of
the variable that its caller has it from (WebGPU §10.1.2: “the originating variable for the pointer argument”). -/
def callsAreThoseOfTheirCallers : Bool :=
  let calling := describe "
@group(0) @binding(0) var t1 : texture_2d<f32>; @group(0) @binding(1) var t2 : texture_2d<f32>; @group(0) @binding(2) var s1 : sampler; @group(0) @binding(3) var s2 : sampler;
fn a(t : texture_2d<f32>, s : sampler) -> vec4f { return textureSample(t, s, vec2f()); }
fn b(t : texture_2d<f32>, s : sampler) -> vec4f { return a(t, s2) + a(t2, s); }
@fragment fn f() -> @location(0) vec4f { return b(t1, s1) + textureLoad(t1, vec2u(), 0); }"
  let viewing := describe "
@group(0) @binding(0) var<storage> x : buffer; @group(0) @binding(1) var<storage> y : buffer;
fn a(p : ptr<storage, buffer>) -> u32 { return bufferView<vec4u>(p, 0)[0]; }
fn b(n : u32, p : ptr<storage, buffer>) -> u32 { return a(p) + a(&y) + *bufferView<u32>(p, n); }
@compute @workgroup_size(1) fn f() { _ = b(1, &x); }"
  let sizes (m : ModuleInfo) : List (String × Nat) := m.entryPoints.flatMap fun e => e.variables.map fun v => (v.name, v.viewSize)
  (calling.entryPoints.flatMap (·.calls)).mergeSort (fun a b => reprStr a ≤ reprStr b) =
    ([⟨"textureLoad", "t1", none⟩, ⟨"textureSample", "t1", some "s2"⟩, ⟨"textureSample", "t2", some "s1"⟩] : List TextureCall).mergeSort (fun a b => reprStr a ≤ reprStr b) ∧
  sizes viewing = [("x", 16), ("y", 16)]

#guard callsAreThoseOfTheirCallers

/-- spec 067 FR1: the overrides of an entry point are all that it needs a value of: also those in the element count of a variable of the workgroup (§13.3), and those that their initializers name. -/
def constantsAreAllThatAreNeeded : Bool :=
  let of (text : String) : List (List String) := (describe text).entryPoints.map (·.constants)
  of "override n : u32; var<workgroup> w : array<u32, n>; @compute @workgroup_size(1) fn c() { w[0] = 1; }" = [["n"]] ∧
  of "override n : u32; override m = n * 2; override k : u32; var<workgroup> w : array<array<u32, 4>, m + 1>; fn g() { w[0][1] = 1; } @compute @workgroup_size(1) fn c() { g(); } @compute @workgroup_size(k) fn d() { }" =
    [["n", "m"], ["k"]] ∧
  -- The order in the text does not matter: what an initializer names is there, too, when it is declared behind it.
  of "override m = n * 2; override n : u32; var<workgroup> w : array<u32, m>; @compute @workgroup_size(1) fn c() { w[0] = 1; }" = [["n", "m"]] ∧
  of "override n : u32; var<workgroup> w : array<u32, n>; @compute @workgroup_size(1) fn c() { }" = [[]]

#guard constantsAreAllThatAreNeeded

/-- spec 067 FR1: inputs and outputs with their locations and what is assumed where no `interpolate` stands; a constant by its id. -/
def inputsAndOutputsHaveTheirLocations : Bool :=
  (entry "v").inputs.map (fun d => (d.builtin, d.location, d.type.name)) = [("", some 3, "vec2"), ("vertex_index", none, "u32")] &&
  (entry "v").outputs.map (fun d => (d.builtin, d.location, d.interpolation, d.sampling)) =
    [("position", none, "perspective", "center"), ("", some 0, "perspective", "center"), ("", some 2, "flat", "first")] &&
  (entry "v").constants = ["12"] && (entry "f").constants = [] &&
  module.constants = [⟨"12", "f32", true⟩, ⟨"unused", "u32", false⟩]

#guard inputsAndOutputsHaveTheirLocations

/-- spec 067 FR1: the slots of a structure leave out the padding behind its last member: `Light` has 28 bytes of values and a size of 32 (WGSL §14.4). -/
def slotsLeaveOutPadding : Bool := match (entry "f").variables with
  | light :: _ => light.type.size = 32 ∧ light.type.slots = [0, 1, 2, 3, 4, 5, 6]
  | [] => false

#guard slotsLeaveOutPadding

/-- spec 067 FR1 (WGSL §3.2): a carriage return with a line feed behind it is one line break, and each of them alone is one. -/
def aCarriageReturnAndALineFeedAreOneLineBreak : Bool :=
  position "a\r\nb" 3 = (3, 2, 1) ∧ position "a\rb" 2 = (2, 2, 1) ∧ position "a\nb" 2 = (2, 2, 1) ∧ position "a\n\rb" 3 = (3, 3, 1) ∧ position "\u2028𝄞b" 2 = (3, 2, 3)

#guard aCarriageReturnAndALineFeedAreOneLineBreak

/-- spec 067 FR1: a module with an error has its place in UTF-16 code units, with the line and the column, and so has a warning; where the text breaks off, that is its end. -/
def anErrorHasItsPlace : Bool :=
  let place (text : String) : Option (Bool × String × Nat × Nat) := match describe text with
    | { isValid, messages := [m], .. } => some (isValid, m.severity, m.line, m.column)
    | _ => none
  (match describe "/*𝄞*/\nfn f() { let x = 1u + 1i; }" with
    | { isValid := false, messages := [m], .. } => m.severity = "error" ∧ m.line = 2 ∧ m.offset ≥ 7
    | _ => false : Bool) ∧
  place "fn f() {\n  let x = 1" = some (false, "error", 2, 12) ∧
  place "diagnostic(warning, derivative_uniformity);\n@fragment fn f(@location(0) y : f32) {\n  if y > 1 {\n    _ = dpdx(y);\n  }\n}" = some (true, "warning", 4, 9)

#guard anErrorHasItsPlace

end Shaders.Wgsl
