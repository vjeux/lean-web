import Shaders.Glsl.Pack
import Shaders.Glsl.Shader

/-!
# Linking

What `linkProgram` does with two shaders (OpenGL ES 3.0, §2.12.3 to §2.12.8; GLSL ES 3.00, §4.3.4 to §4.3.10 and §10.4; GLSL ES 1.00, §4.3.4, §4.3.5, §4.6.4 and §11.4): what both have to agree on, and the lists of the
variables that a program has.
-/

namespace Shaders.Glsl

/-- What a program was told before it is linked, and what its context allows. -/
structure LinkOptions where
  isNew : Bool := false
  limits : Limits := {}
  /-- `bindAttribLocation`. -/
  bindings : List (String × Nat) := []
  /-- `transformFeedbackVaryings`. -/
  captured : List String := []
  isInterleaved : Bool := true
  /-- `MAX_TRANSFORM_FEEDBACK_SEPARATE_COMPONENTS` and `MAX_TRANSFORM_FEEDBACK_INTERLEAVED_COMPONENTS`. -/
  separateComponents : Nat := 4
  interleavedComponents : Nat := 64
  /-- `MAX_VERTEX_UNIFORM_BLOCKS`, `MAX_FRAGMENT_UNIFORM_BLOCKS` and `MAX_COMBINED_UNIFORM_BLOCKS`. -/
  vertexBlocks : Nat := 12
  fragmentBlocks : Nat := 12
  combinedBlocks : Nat := 24
  /-- `MAX_UNIFORM_BLOCK_SIZE`. -/
  blockSize : Nat := 16384
deriving Repr, Inhabited

/-- An attribute that is active (§2.12.5). -/
structure Attribute where
  name : String
  type : GlslType
  /-- None of `gl_VertexID` and `gl_InstanceID`. -/
  location : Option Nat := none
deriving DecidableEq, Repr, Inhabited

/-- One entry in the list of the active uniforms (§2.12.3): a scalar, a vector, a matrix or a sampler, or an array of them. -/
structure Uniform where
  /-- With `[0]` behind it for an array. -/
  name : String
  type : GlslType
  size : Nat := 1
  isArray : Bool := false
  /-- The variable that it is a part of, and the way to it there. -/
  root : String
  path : List Step := []
  /-- The index of its block, and where it is in there. -/
  block : Option Nat := none
  offset : Nat := 0
  arrayStride : Nat := 0
  matrixStride : Nat := 0
  isRowMajor : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- A uniform block, or one of an array of them (§2.12.6.2). -/
structure ActiveBlock where
  name : String
  /-- The variable that the shaders have for it, and which of its elements this one is. -/
  root : String
  element : Option Nat := none
  /-- How many bytes it has. -/
  size : Nat
  uniforms : List Nat
  isInVertex : Bool
  isInFragment : Bool
deriving DecidableEq, Repr, Inhabited

/-- An output of the vertex shader that transform feedback writes to a buffer (§2.12.8). -/
structure Captured where
  name : String
  type : GlslType
  size : Nat := 1
  root : String
  path : List Step := []
deriving DecidableEq, Repr, Inhabited

/-- A program that is linked. -/
structure Executable where
  vertex : Shader
  fragment : Shader
  attributes : List Attribute
  uniforms : Array Uniform
  blocks : Array ActiveBlock
  captured : List Captured
  isInterleaved : Bool
deriving Inhabited

private def refuse {α : Type} (number message : String) : Except Why α := .error (.error number message)

/-! ## Types of two shaders -/

/-- Whether types of two shaders are one: a structure needs the same name, and members with the same names, types and, for uniforms, precisions (GLSL ES 3.00, §4.2.5). -/
def sameType (a b : Structs) (withPrecision : Bool) : (fuel : Nat) → GlslType → GlslType → Bool
  | 0, _, _ => false
  | fuel + 1, t, u => match t, u with
    | .array t n, .array u m => n = m && sameType a b withPrecision fuel t u
    | .struct i, .struct j => match a[i]?, b[j]? with
      | some s, some s' => s.name = s'.name && s.fields.length = s'.fields.length && (s.fields.zip s'.fields).all fun (f, g) =>
          f.name = g.name && (!withPrecision || f.precision = g.precision) && sameType a b withPrecision fuel f.type g.type
      | _, _ => false
    | t, u => t = u

/-! ## The entries of a variable (§2.12.3) -/

/-- The entries that a variable has in a list: each member of a structure is one, and an array is only if its elements are no structures. -/
def entriesOf (structs : Structs) : (fuel : Nat) → (name : String) → (path : List Step) → GlslType → List (String × GlslType × Nat × Bool × List Step)
  | 0, _, _, _ => []
  | fuel + 1, name, path, t => match t with
    | .struct id => ((structs[id]?.map (·.fields)).getD []).flatMap fun f => entriesOf structs fuel s!"{name}.{f.name}" (path ++ [.field f.name]) f.type
    | .array of n => match of with
      | .struct _ => (List.range n).flatMap fun i => entriesOf structs fuel s!"{name}[{i}]" (path ++ [.element i]) of
      | _ => [(s!"{name}[0]", of, n, true, path)]
    | .void => []
    | t => [(name, t, 1, false, path)]

/-- The entries of a member of a block, with their places (§2.12.6.4). -/
def blockEntries (structs : Structs) (isRowMajor : Bool) : (fuel : Nat) → (name : String) → (path : List Step) → (offset : Nat) → GlslType → List Uniform
  | 0, _, _, _, _ => []
  | fuel + 1, name, path, offset, t =>
    let matrixStride (t : GlslType) : Nat := match t with | .mat .. => 16 | _ => 0
    let isRow (t : GlslType) : Bool := isRowMajor && matrixStride t ≠ 0
    match t with
    | .struct id =>
      let fields := (structs[id]?.map (·.fields)).getD []
      let (offsets, _) := offsetsOf structs fields (some isRowMajor)
      (fields.zip offsets).flatMap fun (f, at_) => blockEntries structs isRowMajor fuel s!"{name}.{f.name}" (path ++ [.field f.name]) (offset + at_) f.type
    | .array of n =>
      let (align, size) := layoutOf structs isRowMajor GlslType.mostDepth of
      let stride := roundUp size (roundUp align 16)
      match of with
      | .struct _ => (List.range n).flatMap fun i => blockEntries structs isRowMajor fuel s!"{name}[{i}]" (path ++ [.element i]) (offset + i * stride) of
      | _ => [{ name := s!"{name}[0]", type := of, size := n, isArray := true, root := "", path, offset, arrayStride := stride, matrixStride := matrixStride of, isRowMajor := isRow of }]
    | .void => []
    | t => [{ name, type := t, root := "", path, offset, matrixStride := matrixStride t, isRowMajor := isRow t }]

/-! ## Attributes (§2.12.5) -/

/-- How many locations an attribute takes. -/
def locationCount : GlslType → Nat
  | .mat c _ => c
  | _ => 1

/-- The location of each attribute: that of its layout, or the one that it was bound to, or the first that is free. Two attributes at one location are refused (GLSL ES 3.00, §12.46, for all that are declared; WebGL 1.0, §6.31, for those that
are active). -/
def placeAttributes (o : LinkOptions) (vertex : Shader) : Except Why (List Attribute) := do
  let declared := vertex.interface.filter (·.role = .attribute)
  let isActive (name : String) : Bool := vertex.active.contains name
  let asked := if vertex.version = .es300 then declared else declared.filter (isActive ·.name)
  let fixed (i : InterfaceVariable) : Option Nat := i.location.orElse fun _ => o.bindings.lookup i.name
  let mut taken : List Nat := []
  let mut places : List (String × Nat) := []
  for i in asked do if let some n := fixed i then
    let own := (List.range (locationCount i.type)).map (n + ·)
    if own.any (o.limits.vertexAttribs ≤ ·) then refuse "L0003" s!"{i.name} needs a location that isn't there"
    if own.any taken.contains then refuse "L0000" s!"{i.name} has the location of another attribute"
    taken := taken ++ own
    places := (i.name, n) :: places
  for i in asked do if isActive i.name ∧ (fixed i).isNone then
    let count := locationCount i.type
    let free (n : Nat) : Bool := (List.range count).all fun k => n + k < o.limits.vertexAttribs && !taken.contains (n + k)
    let some n := (List.range o.limits.vertexAttribs).find? free | refuse "L0003" s!"there is no location left for {i.name}"
    taken := taken ++ (List.range count).map (n + ·)
    places := (i.name, n) :: places
  let builtins := ["gl_VertexID", "gl_InstanceID"].filter isActive
  return (declared.filter (isActive ·.name)).map (fun i => { name := i.name, type := i.type, location := places.lookup i.name }) ++ builtins.map fun name => { name, type := .scalar .i32 }

/-! ## What goes from one shader to the other -/

/-- What a built-in variable of a fragment shader takes in the grid, if the shader mentions it. -/
private def builtinInputs (fragment : Shader) : List Packed :=
  [("gl_FragCoord", GlslType.vec 4 .f32), ("gl_FrontFacing", .scalar .f32), ("gl_PointCoord", .vec 2 .f32)].filterMap fun (name, t) => if fragment.mentioned.contains name then some (packedOf t 1 false) else none

/-- Each input of the fragment shader that it uses is an output of the vertex shader with the same type and interpolation (GLSL ES 3.00, §4.3.9, §4.3.10; GLSL ES 1.00, §4.3.5). -/
def checkVaryings (o : LinkOptions) (vertex fragment : Shader) : Except Why Unit := do
  let isOld := vertex.version = .es100
  let outputs := vertex.interface.filter (·.role = .varying)
  let inputs := fragment.interface.filter (·.role = .varying)
  for i in inputs do match outputs.find? (·.name = i.name) with
    | none => if fragment.mentioned.contains i.name then refuse "L0007" s!"the vertex shader has no output {i.name}"
    | some out =>
      if !sameType vertex.structs fragment.structs false GlslType.mostDepth out.type i.type then refuse "L0008" s!"{i.name} has two types"
      if out.interpolation ≠ i.interpolation then refuse "L0008" s!"{i.name} has two interpolations"
      -- GLSL ES 1.00, §4.6.4.
      if isOld ∧ out.isInvariant ≠ i.isInvariant then refuse "L0008" s!"{i.name} is invariant in one of the shaders only"
  if isOld then
    for (here, there) in [("gl_FragCoord", "gl_Position"), ("gl_PointCoord", "gl_PointSize")] do
      if fragment.invariantBuiltins.contains here ∧ !vertex.invariantBuiltins.contains there then refuse "L0008" s!"{here} is invariant and {there} isn't"
  let packed (s : Shader) (all : List InterfaceVariable) : List Packed := all.flatMap fun i => flattenedFor s.structs (i.interpolation = .flat) GlslType.mostDepth 1 i.type
  if isOld then
    let both := outputs.filter fun v => vertex.mentioned.contains v.name ∧ fragment.mentioned.contains v.name
    if !fits o.limits.varyingVectors (packed vertex both ++ builtinInputs fragment) then refuse "L0006" "too many varyings"
  else
    if !fits o.limits.vertexOutputVectors (packed vertex (outputs.filter fun v => vertex.mentioned.contains v.name)) then refuse "L0004" "too many outputs of the vertex shader"
    if !fits o.limits.fragmentInputVectors (packed fragment (inputs.filter fun v => fragment.mentioned.contains v.name) ++ builtinInputs fragment) then refuse "L0003" "too many inputs of the fragment shader"

/-- The outputs that transform feedback takes: a whole variable, an element of an array, or a part of a structure (§2.12.8). -/
def captures (o : LinkOptions) (vertex : Shader) : Except Why (List Captured) := do
  let outputs := (vertex.interface.filter (·.role = .varying)).map (fun i => (i.name, i.type)) ++ [("gl_Position", .vec 4 .f32), ("gl_PointSize", .scalar .f32)]
  let all ← o.captured.mapM fun name => do
    let found := outputs.findSome? fun (root, t) => (entriesOf vertex.structs GlslType.mostDepth root [] t).findSome? fun (own, type, size, isArray, path) =>
      if !isArray then if own = name then some { name, type, root, path } else none
      else
        let base := (own.dropEnd 3).toString
        if base = name then some ({ name, type, size, root, path } : Captured)
        else ((List.range size).find? fun i => s!"{base}[{i}]" = name).map fun i => { name, type, root, path := path ++ [.element i] }
    match found with
    | some c => return c
    | none => refuse "L0000" s!"{name} is nothing to capture"
  let places := all.map fun c => (c.root, c.path)
  let isTwice := places.eraseDups.length ≠ places.length ∨ all.any fun c => all.any fun d => c.size = 1 ∧ d.size > 1 ∧ c.root = d.root ∧ c.path.dropLast = d.path
  if isTwice then refuse "L0000" "an output is captured twice"
  let counts := all.map fun c => c.size * (c.type.count?).getD 0
  if o.isInterleaved then if counts.foldl (· + ·) 0 > o.interleavedComponents then refuse "L0000" "too much is captured"
  if !o.isInterleaved ∧ counts.any (o.separateComponents < ·) then refuse "L0000" "too much of one output is captured"
  return all

/-! ## Uniforms (§2.12.6, §2.12.7) -/

/-- A uniform that both shaders have is one variable, so it has one type and one precision. -/
def checkUniforms (o : LinkOptions) (vertex fragment : Shader) : Except Why Unit := do
  let uniforms (s : Shader) : List InterfaceVariable := s.interface.filter (·.role = .uniform)
  for u in uniforms vertex do if let some other := (uniforms fragment).find? (·.name = u.name) then
    if !sameType vertex.structs fragment.structs true GlslType.mostDepth u.type other.type then refuse "L0001" s!"the uniform {u.name} has two types"
    if u.precision ≠ other.precision then refuse "L0001" s!"the uniform {u.name} has two precisions"
  -- The members of a block without a name of its own are in the same name space.
  let open_ (s : Shader) : List String := (s.blocks.filter (·.instance_.isNone)).flatMap fun b => b.fields.map (·.name)
  for (a, b) in [(vertex, fragment), (fragment, vertex)] do
    if let some name := (open_ a).find? fun n => (uniforms b).any (·.name = n) then refuse "L0001" s!"{name} is a uniform in one shader and in a block in the other"
  -- WebGL 1.0, §6.41.
  if let some a := vertex.interface.find? fun i => i.role = .attribute ∧ vertex.mentioned.contains i.name ∧ (uniforms vertex ++ uniforms fragment).any (·.name = i.name) then
    refuse "L0000" s!"{a.name} is an attribute and a uniform"
  for (s, rows) in [(vertex, o.limits.vertexUniformVectors), (fragment, o.limits.fragmentUniformVectors)] do
    let used := (uniforms s).filter fun u => s.mentioned.contains u.name
    if !fits rows (used.flatMap fun u => flattenedFor s.structs false GlslType.mostDepth 1 u.type) then refuse "L0005" "its uniforms need more registers than there are"
  let samplers (s : Shader) : Nat := ((uniforms s).filter fun u => s.active.contains u.name).foldl (init := 0) fun n u =>
    n + ((entriesOf s.structs GlslType.mostDepth u.name [] u.type).foldl (init := 0) fun n (_, t, size, _, _) => if t matches .sampler _ then n + size else n)
  let (v, f) := (samplers vertex, samplers fragment)
  if v > o.limits.vertexTextureUnits ∨ f > o.limits.textureUnits ∨ v + f > o.limits.combinedTextureUnits then refuse "L0005" "too many samplers"

/-- A block that both shaders have is declared in one way (GLSL ES 3.00, §4.3.7; WebGL 2.0, §6.25 and §6.28). -/
def checkBlocks (o : LinkOptions) (vertex fragment : Shader) : Except Why Unit := do
  for b in vertex.blocks do if let some other := fragment.blocks.find? (·.name = b.name) then
    let isSame := b.fields.length = other.fields.length ∧ b.count = other.count ∧ b.instance_.isSome = other.instance_.isSome ∧ (b.fields.zip other.fields).all fun (f, g) =>
      f.name = g.name && f.precision = g.precision && f.isRowMajor = g.isRowMajor && sameType vertex.structs fragment.structs true GlslType.mostDepth f.type g.type
    if !isSame then refuse "L0001" s!"the block {b.name} is declared in two ways"
  let count (s : Shader) : Nat := s.blocks.foldl (init := 0) fun n b => n + b.count.getD 1
  if count vertex > o.vertexBlocks ∨ count fragment > o.fragmentBlocks ∨ count vertex + count fragment > o.combinedBlocks then refuse "L0005" "too many blocks"
  for s in [vertex, fragment] do for b in s.blocks do if (offsetsOf s.structs b.fields).2 > o.blockSize then refuse "L0005" s!"the block {b.name} is too large"

/-- The lists of the uniforms and the blocks: numbers, samplers, and the members of blocks, which all are active in the layout std140. -/
def listUniforms (vertex fragment : Shader) : Array Uniform × Array ActiveBlock :=
  let roots (s : Shader) : List (String × GlslType) :=
    let declared := (s.interface.filter fun i => i.role = .uniform ∧ s.active.contains i.name).map fun i => (i.name, i.type)
    declared ++ if s.active.contains "gl_DepthRange" then [("gl_DepthRange", .struct 0)] else []
  let own (s : Shader) : List Uniform := (roots s).flatMap fun (root, t) =>
    (entriesOf s.structs GlslType.mostDepth root [] t).map fun (name, type, size, isArray, path) => { name, type, size, isArray, root, path }
  let first := own vertex
  let all := first ++ (own fragment).filter fun u => !(first.any (·.name = u.name))
  let isSampler (u : Uniform) : Bool := u.type matches .sampler _
  let start := (all.filter (!isSampler ·) ++ all.filter isSampler).toArray
  let blocks := vertex.blocks.map (vertex, ·) ++ (fragment.blocks.filter fun b => !(vertex.blocks.any (·.name = b.name))).map (fragment, ·)
  blocks.foldl (init := (start, #[])) fun (uniforms, done) (s, b) =>
    let (offsets, size) := offsetsOf s.structs b.fields
    let root := s!"block {b.name}"
    let members := (b.fields.zip offsets).flatMap fun (f, at_) =>
      blockEntries s.structs f.isRowMajor GlslType.mostDepth (if b.instance_.isSome then s!"{b.name}.{f.name}" else f.name) [.field f.name] at_ f.type
    let members := members.map fun u => { u with root, block := some done.size }
    let places := (List.range members.length).map (uniforms.size + ·)
    let uses (s : Shader) : Bool := s.active.contains root
    let one (name : String) (element : Option Nat) : ActiveBlock :=
      { name, root, element, size := roundUp size 16, uniforms := places, isInVertex := uses vertex, isInFragment := uses fragment }
    let instances := match b.count with
      | none => [one b.name none]
      | some n => (List.range n).map fun i => one s!"{b.name}[{i}]" (some i)
    (uniforms ++ members.toArray, done ++ instances.toArray)

/-- Link two shaders, or say why that can't be done. -/
def link (o : LinkOptions) (vertex fragment : Shader) : Except Why Executable := do
  if vertex.version ≠ fragment.version then refuse "L0000" "the shaders are in two versions of the language"
  checkVaryings o vertex fragment
  checkUniforms o vertex fragment
  checkBlocks o vertex fragment
  let attributes ← placeAttributes o vertex
  let captured ← captures o vertex
  let (uniforms, blocks) := listUniforms vertex fragment
  return { vertex, fragment, attributes, uniforms, blocks, captured, isInterleaved := o.isInterleaved }

end Shaders.Glsl
