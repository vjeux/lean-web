import Shaders.Glsl.Link
import Shaders.Wgsl.Run.Dispatch

/-!
# A linked shader for the interpreter

A shader of GLSL ES as a stage of `Shaders.Wgsl.Run`: its `main` with the inputs as parameters and the outputs as a structure that it returns. The inputs are written to the global variables that the shader has for them, and the outputs are
read from theirs when `main` is through (GLSL ES 3.00, §4.3.4 and §4.3.6). Uniforms are global variables whose value is known before a draw.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Approx ShaderStage Routine IoAttributes)

/-- What GLSL ES has beside the functions of WGSL. -/
def language (r : Rules) : Shaders.Wgsl.Language := { call := fun name t all => if name.startsWith "glsl:" then some (call r name t all) else none }

/-- The structure that `main` returns. -/
def outputsName : String := "outputs"

/-- The location between the stages for each output of the vertex shader, one for each part of it. -/
abbrev Places := List (String × List (List Step × GlslType × Nat))

/-- The parts of the outputs of a vertex shader, each with a location: those that the fragment shader has too, and those that are captured. -/
def placesOf (e : Executable) : Places :=
  let wanted := (e.vertex.interface.filter (·.role = .varying)).filter fun v => (e.fragment.interface.any fun i => i.role = .varying ∧ i.name = v.name) ∨ e.captured.any (·.root = v.name)
  (wanted.foldl (init := (([] : Places), 0)) fun (done, n) v =>
    let parts := leaves e.vertex.structs true GlslType.mostDepth v.type
    (done ++ [(v.name, parts.zipIdx.map fun ((path, t), i) => (path, t, n + i))], n + parts.length)).1

/-- The part of a variable at the end of a way. `store` is the type of the variable, for each reference has the type of what it is to. -/
def partOf (structs : Structs) : (fuel : Nat) → (e : Term) → (isReference : Bool) → GlslType → List Step → Term
  | 0, e, _, _, _ => e
  | fuel + 1, e, isReference, t, path =>
    let own (t : GlslType) : Ty := if isReference then refTo t else t.lowered
    match path with
    | [] => if isReference then .load e t.lowered else e
    | .element i :: rest =>
      let inner : GlslType := match t with
        | .array of _ => of
        | .mat _ r => .vec r .f32
        | .vec _ s => .scalar s
        | t => t
      partOf structs fuel (.index e (.constant (.scalar .i32) (.scalar .i32 (.ofInt i))) (own inner)) isReference inner rest
    | .field name :: rest =>
      let inner := match t with
        | .struct id => ((((structs[id]?).map (·.fields)).getD []).find? (·.name = name)).map (·.type) |>.getD .void
        | t => t
      partOf structs fuel (.member e name (own inner)) isReference inner rest

/-- The reference to such a part, to write to it. -/
def placeOf (structs : Structs) (name : String) (t : GlslType) (path : List Step) : Term × Ty := match partOf structs (path.length + 1) (Check.globalTerm name t) true t path with
  | .load e t => (e, t)
  | e => (e, t.lowered)

/-- An input: how the stage gets it, its type there, and what is done with the value before it is in its variable. -/
structure InputPart where
  name : String
  io : IoAttributes
  type : Ty
  target : Term
  value : Term → Term := id

/-- An output: a member of the structure that `main` returns. -/
structure OutputPart where
  name : String
  io : IoAttributes
  type : Ty
  value : Term

private def located (n : Nat) (io : IoAttributes := {}) : IoAttributes := { io with location := some n }

private def interpolationOf (i : InterfaceVariable) : Shaders.Wgsl.InterpolationType × Option Shaders.Wgsl.InterpolationSampling :=
  let sampling : Shaders.Wgsl.InterpolationSampling := if i.isSample then .sample else if i.isCentroid then .centroid else .center
  match i.interpolation with
  | .flat => (.flat, some .first)
  | .smooth => (.perspective, some sampling)
  | .noperspective => (.linear, some sampling)

private def asInt (e : Term) : Term := Check.callTerm "i32" [e] (.scalar .i32)

/-- What a vertex shader gets: a matrix takes a location for each of its columns (§2.12.5). -/
def vertexInputs (e : Executable) : List InputPart :=
  let s := e.vertex
  let own := e.attributes.flatMap fun a => match a.location with
    | none => []
    | some n => (leaves s.structs true GlslType.mostDepth a.type).zipIdx.map fun ((path, t), i) =>
      ({ name := s!"{a.name} {i}", io := located (n + i), type := t.lowered, target := (placeOf s.structs a.name a.type path).1 } : InputPart)
  let builtin (name : String) (is : Shaders.Wgsl.BuiltinValue) : List InputPart :=
    if s.active.contains name then [{ name, io := { builtin := some is }, type := .scalar .u32, target := Check.globalTerm name (.scalar .i32), value := asInt }] else []
  own ++ builtin "gl_VertexID" .vertex_index ++ builtin "gl_InstanceID" .instance_index

/-- The location behind those of the shader's own variables that `gl_PointSize` and `gl_PointCoord` have, for WGSL has neither. -/
def pointSizeLocation : Nat := 1000
def pointCoordLocation : Nat := 1001

/-- The outputs of a vertex shader. -/
def vertexOutputs (e : Executable) (places : Places) : List OutputPart :=
  let s := e.vertex
  let own := places.flatMap fun (name, parts) => match s.interface.find? (·.name = name) with
    | none => []
    | some v => parts.map fun (path, t, n) =>
      let value := partOf s.structs (path.length + 1) (Check.globalTerm name v.type) true v.type path
      ({ name := s!"out {n}", io := located n { interpolation := some (interpolationOf v) }, type := t.lowered, value } : OutputPart)
  let position : GlslType := .vec 4 .f32
  let isInvariant := s.invariantBuiltins.contains "gl_Position"
  own ++ [{ name := "position", io := { builtin := some .position, invariant := isInvariant }, type := position.lowered, value := .load (Check.globalTerm "gl_Position" position) position.lowered }] ++
    if s.active.contains "gl_PointSize" then [{ name := "size", io := located pointSizeLocation, type := .scalar .f32, value := .load (Check.globalTerm "gl_PointSize" (.scalar .f32)) (.scalar .f32) }] else []

/-- The inputs of a fragment shader, at the locations that the outputs of the vertex shader have. What the vertex shader doesn't have keeps its zeros. -/
def fragmentInputs (e : Executable) (places : Places) : List InputPart :=
  let s := e.fragment
  let own := (s.interface.filter fun i => i.role = .varying ∧ s.active.contains i.name).flatMap fun i => match places.lookup i.name with
    | none => []
    | some parts => (parts.zip (leaves s.structs true GlslType.mostDepth i.type)).map fun ((_, _, n), (path, t)) =>
      ({ name := s!"in {n}", io := located n { interpolation := some (interpolationOf i) }, type := t.lowered, target := (placeOf s.structs i.name i.type path).1 } : InputPart)
  let builtin (name : String) (is : Shaders.Wgsl.BuiltinValue) (type : Ty) (t : GlslType) (value : Term → Term := id) : List InputPart :=
    if s.active.contains name then [{ name, io := { builtin := some is }, type, target := Check.globalTerm name t, value }] else []
  own ++ builtin "gl_FragCoord" .position (.vec (.is 4) (.is .f32)) (.vec 4 .f32) ++ builtin "gl_FrontFacing" .front_facing (.scalar .bool) (.scalar .bool) ++
    builtin "gl_SampleID" .sample_index (.scalar .u32) (.scalar .i32) asInt ++
    (if s.active.contains "gl_SampleMaskIn" then
      [{ name := "gl_SampleMaskIn", io := { builtin := some .sample_mask }, type := .scalar .u32, target := (placeOf s.structs "gl_SampleMaskIn" (.array (.scalar .i32) 1) [.element 0]).1, value := asInt }] else []) ++
    if s.active.contains "gl_PointCoord" then [{ name := "gl_PointCoord", io := located pointCoordLocation, type := .vec (.is 2) (.is .f32), target := Check.globalTerm "gl_PointCoord" (.vec 2 .f32) }] else []

/-- The outputs of a fragment shader by the number of their color (§3.9.2.3). One of GLSL ES 1.00 that writes to neither of its two has none. With `WEBGL_draw_buffers`, `gl_FragColor` goes to every draw buffer. -/
def fragmentOutputs (e : Executable) (drawBuffers : Nat) : List OutputPart :=
  let s := e.fragment
  let color : GlslType := .vec 4 .f32
  let one (name : String) (t : GlslType) (path : List Step) (type : GlslType) (n : Nat) : OutputPart :=
    { name := s!"color {n}", io := located n, type := type.lowered, value := partOf s.structs (path.length + 1) (Check.globalTerm name t) true t path }
  let own := if s.version = .es300 then (s.interface.filter (·.role = .output)).flatMap fun i =>
      let first := i.location.getD 0
      match i.type with
      | .array of n => (List.range n).map fun k => one i.name i.type [.element k] of (first + k)
      | t => [one i.name t [] t first]
    else if s.written.contains "gl_FragColor" then (List.range (if s.enabled.contains "GL_EXT_draw_buffers" then drawBuffers else 1)).map fun n => one "gl_FragColor" color [] color n
    else if s.written.contains "gl_FragData" then match s.privates.find? (·.1 = "gl_FragData") with
      | some (_, .array of n, _) => (List.range n).map fun k => one "gl_FragData" (.array of n) [.element k] of k
      | _ => []
    else []
  let depth := (["gl_FragDepth", "gl_FragDepthEXT"].find? s.written.contains).map fun name =>
    ({ name := "depth", io := { builtin := some .frag_depth }, type := .scalar .f32, value := .load (Check.globalTerm name (.scalar .f32)) (.scalar .f32) } : OutputPart)
  let mask := if s.written.contains "gl_SampleMask" then
      let part := partOf s.structs 2 (Check.globalTerm "gl_SampleMask" (.array (.scalar .i32) 1)) true (.array (.scalar .i32) 1) [.element 0]
      [({ name := "mask", io := { builtin := some .sample_mask }, type := .scalar .u32, value := Check.callTerm "u32" [part] (.scalar .u32) } : OutputPart)]
    else []
  own ++ depth.toList ++ mask

/-- A stage from its inputs and outputs. `uniforms` has the values of the variables that the application gives. -/
def stageOf (s : Shader) (r : Rules) (inputs : List InputPart) (outputs : List OutputPart) (uniforms : List (String × Value)) : ShaderStage :=
  let Γ := typesOf s.structs
  let members : List Shaders.Wgsl.Member := outputs.map fun o => { name := o.name, type := o.type, io := o.io }
  let traits := Shaders.Wgsl.Types.ofMembers (members.map fun m => Γ.traits m.type)
  let types := { Γ with structures := Γ.structures ++ [{ name := outputsName, members, traits, layout := none, offsets := members.map fun _ => 0 }] }
  let returns : Option Ty := if outputs.isEmpty then none else some (.struct outputsName)
  let numbered := inputs.zipIdx.map fun (i, k) => (i, s.next + k)
  let body := numbered.map (fun (i, n) => Command.assign i.target (i.value (.value n i.type))) ++ s.start ++
    [.call (.call Check.site (.function (functionKey "main" [])) [] none)] ++
    (match returns with
      | none => []
      | some t => [.«return» (some (.call Check.site (.struct outputsName) (outputs.map (·.value)) (some t)))])
  let routine (name : String) (parameters : List Shaders.Wgsl.Parameter) (returns : Option Ty) (body : List Command) (stage : Option Shaders.Wgsl.Stage) : Routine :=
    { name, place := 0, parameters, returns, returnIo := {}, body, count := s.next + inputs.length, mustUse := false, stage, workgroupSize := [], subgroupSize := none }
  let stage : Shaders.Wgsl.Stage := if s.kind = .vertex then .vertex else .fragment
  let entry := routine "entry" (numbered.map fun (i, n) => { number := n, name := i.name, type := i.type, io := i.io }) returns body (some stage)
  let functions := s.functions.map fun f =>
    routine f.key (f.inputs.zipIdx.map fun ((n, t), i) => { number := n, name := s!"{i}", type := t.lowered, io := {} }) (if f.returns = .void then none else some f.returns.lowered) f.body none
  let variables := s.privates.map fun (name, t, v) =>
    ({ name, space := .«private», store := t.lowered, access := .read_write, binding := none, initializer := ((uniforms.lookup name).or v).map (.constant t.lowered) } : Shaders.Wgsl.GlobalVariable)
  { types, stage, entry, functions := entry :: functions, variables, language := language r }

def vertexStage (e : Executable) (uniforms : List (String × Value)) (isFull : Bool := true) : ShaderStage :=
  stageOf e.vertex { version := e.vertex.version, isFull } (vertexInputs e) (vertexOutputs e (placesOf e)) uniforms

def fragmentStage (e : Executable) (uniforms : List (String × Value)) (drawBuffers : Nat) (isFull : Bool := true) : ShaderStage :=
  stageOf e.fragment { version := e.fragment.version, isFull } (fragmentInputs e (placesOf e)) (fragmentOutputs e drawBuffers) uniforms

end Shaders.Glsl
