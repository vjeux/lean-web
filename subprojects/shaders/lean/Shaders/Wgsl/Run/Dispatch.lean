import Shaders.Wgsl.Run.Group
import Shaders.Wgsl.Run.Pipeline

/-!
# Running the invocations of a shader

What a dispatch command executes (WGSL §15.3): “The work to be performed by a compute shader dispatch is to execute exactly one invocation of the entry point for each point in
the compute shader grid.” And a single invocation of any stage, for vertices.
-/

namespace Shaders.Wgsl

/-- What is not said by the text or by the module, and is chosen. -/
structure Choices where
  /-- Which invocation goes on, for the number of each request: “you cannot assume that workgroups are launched in a particular order.” -/
  order : Nat → Option Nat := fun _ => none
  /-- “The actual size depends on the shader, device properties, and the device compiler.” (§15.5) -/
  subgroupSize : Nat := 4
  mostIterations : Nat := 100000
  /-- The run stops after this many requests. -/
  mostRequests : Nat := 10000000
  /-- The pairs of variables whose buffers or textures overlap, which whoever binds them knows. -/
  overlaps : List (String × String) := []

/-- What stops a run after `Choices.mostRequests`. It is a limit of ours and nothing that is missing. -/
def tooManyRequests : String := "the number of requests"

/-- What a run gives. -/
structure Outcome where
  /-- The contents of the buffers, by the names of their variables. -/
  buffers : List (String × Buffer)
  /-- The textures, by the names of their variables. -/
  textures : List (String × Image) := []
  /-- The results of the entry point, for each invocation. -/
  results : List (Option Value)
  /-- Whether each invocation is a helper invocation at its end. -/
  helpers : List Bool := []
  /-- §2.2: if there is one, “the program may not behave as described in the rest of this specification.” -/
  errors : List DynamicError
  /-- Whether control flow could have gone another way, so that other results are allowed than those between the bounds. -/
  isUnsure : Bool
  /-- What nobody has written yet, if a shader needs it. -/
  stopped : Option String

/-- The value of a built-in input, by its name. -/
abbrev Inputs := List (BuiltinValue × Value)

private def u32 (n : Nat) : Value := .scalar .u32 (.ofInt n)
private def vec3u (v : Nat × Nat × Nat) : Value := .vec .u32 [.ofInt v.1, .ofInt v.2.1, .ofInt v.2.2]

/-- The values of the parameters of an entry point: “A built-in input for stage S with name X and type T_X is accessed via a formal parameter to an entry point for shader
stage S”, or via a member of one. `located` has the user-defined inputs by their locations. -/
def argumentsOf (Γ : Types) (f : Routine) (builtins : Inputs) (located : List (Nat × Value)) : Option (List Item) :=
  let of (io : IoAttributes) : Option Value := match io.builtin, io.location with
    | some b, _ => builtins.lookup b
    | none, some n => located.lookup n
    | none, none => none
  f.parameters.mapM fun p => match p.type, of p.io with
    | _, some v => some (.value v)
    | .struct name, none => do
      let s ← Γ.structure? name
      return .value (.struct (← s.members.mapM fun m => (of m.io).map (m.name, ·)))
    | _, none => none

/-- What the variables at module scope are for an invocation: those of the address space `private` with their initial values. -/
def privatesOf (stage : ShaderStage) : List (String × Value) := stage.variables.filterMap fun v =>
  if v.space ≠ .«private» then none
  else match v.initializer with
    | some (.constant _ x) => some (v.name, x.settled)
    -- “The zero value of the store type, if the variable declaration did not specify an initializer.”
    | _ => (Value.zeroWith (fun name => (stage.types.structure? name).map fun s => s.members.map fun m => (m.name, m.type)) (stage.types.depthOf v.store) v.store).map
      (v.name, ·)

/-- The variables that invocations share, and the memory of the buffers. A storage buffer that nobody can write to has no races. -/
def sharedOf (stage : ShaderStage) (buffers : List (String × Buffer)) (handles : List (String × Handle)) (choices : Choices) : Shared :=
  let mostIterations := choices.mostIterations
  -- “For write-only storage textures and read-write storage textures, the underlying texels are mutable, and by convention we say the texture variable is mutable.”
  let isMutable (name : String) : Bool := (stage.variables.find? (·.name = name)).any fun v => match v.store with
    | .texture (.storage _ _ _ (.is mode)) => mode ≠ .read
    | _ => v.access ≠ .read
  let variables := stage.variables.filterMap fun v => match v.space with
    | .workgroup => some (v.name, ({ kind := .workgroup, bytes := (stage.types.sizeOf v.store).getD 0 } : SharedVariable))
    | .storage | .uniform | .immediate =>
      some (v.name, { kind := if v.access = .read then .constant else .storage, bytes := 2 * ((buffers.lookup v.name).map Array.size).getD 0 })
    | _ => none
  let bytes : Std.HashMap String SharedVariable := .ofList variables
  { world := { types := stage.types, sizes := fun name => ((bytes[name]?).map (·.bytes)).getD 0, mostIterations, language := stage.language }
    variables := bytes
    handles := .ofList handles
    errors := (choices.overlaps.filter fun (a, b) => isMutable a || isMutable b).map fun (a, b) => .overlap a b
    memory := .ofList (buffers.map fun (name, buffer) => ((name, none), { buffer })) }

/-- An invocation of the entry point. -/
def begin (stage : ShaderStage) (world : World) (privates : List (String × Value)) (arguments : List Item) : Task (Option Item × Private) :=
  (callFunction world stage.functions stage.entry.name arguments).run { privates := .ofList privates }

/-- What all invocations gave. -/
def outcomeOf (stage : ShaderStage) (s : Machine) : Outcome :=
  let results := s.members.toList.map fun m => match m.status with
    | .finished (some (.value v)) _ => some v
    | _ => none
  { buffers := stage.variables.filterMap fun v => match v.space with
      | .storage | .uniform | .immediate => some (v.name, (s.shared.region v.name 0).buffer)
      | _ => none
    textures := stage.variables.filterMap fun v => match s.shared.handles.get? v.name with
      | some (.texture t) | some (.external t) => some (v.name, t)
      | _ => none
    results
    helpers := s.members.toList.map fun m => match m.status with
      | .finished _ own => own.isHelper
      | _ => false
    errors := s.shared.errors.reverse
    isUnsure := s.shared.isUnsure || s.members.any fun m => match m.status with
      | .finished _ own => own.isUnsure
      | _ => false
    stopped := s.members.toList.findSome? fun m => match m.status with
      | .stopped what => some what
      | .running _ | .waiting .. => some tooManyRequests
      | .finished .. => none }

/-- Run a compute shader for “(group_count_x, group_count_y, group_count_z)” workgroups. -/
def dispatch (stage : ShaderStage) (count : Nat × Nat × Nat) (buffers : List (String × Buffer)) (choices : Choices := {}) (handles : List (String × Handle) := []) : Outcome :=
  let shared := sharedOf stage buffers handles choices
  let privates := privatesOf stage
  let (x, y, z) := stage.workgroupSize
  let (gx, gy, gz) := count
  let size := x * y * z
  let subgroupSize := max (stage.subgroupSize.getD choices.subgroupSize) 1
  let members := (List.range (gx * gy * gz)).flatMap fun g => (List.range size).map fun i =>
    let w := (g % gx, g / gx % gy, g / (gx * gy))
    -- “i + (j × workgroup_size_x) + (k × workgroup_size_x × workgroup_size_y)”
    let l := (i % x, i / x % y, i / (x * y))
    let id := (w.1 * x + l.1, w.2.1 * y + l.2.1, w.2.2 * z + l.2.2)
    let builtins : Inputs := [
      (.local_invocation_id, vec3u l), (.local_invocation_index, u32 i), (.global_invocation_id, vec3u id), (.workgroup_id, vec3u w),
      (.num_workgroups, vec3u count),
      -- “WGi + ( WGj × group_count_x ) + ( WGk × group_count_x × group_count_y )”
      (.workgroup_index, u32 (w.1 + w.2.1 * gx + w.2.2 * gx * gy)),
      -- “CSi + ( CSj × workgroup_size_x × group_count_x ) + ( CSk × workgroup_size_x × group_count_x × workgroup_size_y × group_count_y )”
      (.global_invocation_index, u32 (id.1 + id.2.1 * x * gx + id.2.2 * x * gx * y * gy)),
      (.subgroup_invocation_id, u32 (i % subgroupSize)), (.subgroup_size, u32 subgroupSize), (.subgroup_id, u32 (i / subgroupSize)),
      (.num_subgroups, u32 ((size + subgroupSize - 1) / subgroupSize))]
    let status : Status := match argumentsOf stage.types stage.entry builtins [] with
      | some arguments => .running (begin stage shared.world privates arguments)
      | none => .stopped "an input"
    ({ group := g, «local» := i, subgroup := g * size + i / subgroupSize, inSubgroup := i % subgroupSize, status } : Invocation)
  let groups := (List.range (gx * gy * gz)).map fun g => (List.range size).map (g * size + ·)
  outcomeOf stage (Machine.run choices.order groups choices.mostRequests 0 0 { shared, members := members.toArray })

/-- What one invocation of a vertex or a fragment shader is given. -/
structure Input where
  builtins : Inputs := []
  /-- “user-defined inputs”, by their locations. -/
  located : List (Nat × Value) := []
  /-- §15.4: “fragment processing will create a helper invocation for each unpopulated position in the quad.” -/
  isHelper : Bool := false
  /-- Whether only another rasterizer has the invocation, for a sample on an edge that two triangles share: its output is one of those that are allowed, and what it would write is not there. -/
  isElsewhere : Bool := false

/-- Run the invocations of a vertex shader, or those of a fragment shader, where four that follow each other are a quad: “ID 0 is the upper-left invocation. ID 1 is the
upper-right invocation. ID 2 is the lower-left invocation. ID 3 is the lower-right invocation.” Each quad is a subgroup here. -/
def invoke (stage : ShaderStage) (inputs : List Input) (buffers : List (String × Buffer)) (choices : Choices := {}) (handles : List (String × Handle) := []) : Outcome :=
  let shared := sharedOf stage buffers handles choices
  let privates := privatesOf stage
  let width := if stage.stage = .fragment then 4 else 1
  let members := inputs.zipIdx.map fun (input, i) =>
    let builtins : Inputs := (.subgroup_invocation_id, u32 (i % width)) :: (.subgroup_size, u32 4) :: input.builtins
    let status : Status := match argumentsOf stage.types stage.entry builtins input.located with
      | some arguments => .running ((callFunction shared.world stage.functions stage.entry.name arguments).run
          { privates := .ofList privates, isHelper := input.isHelper, isElsewhere := input.isElsewhere })
      | none => .stopped "an input"
    ({ group := i / width, «local» := i % width, subgroup := i / width, inSubgroup := i % width, status } : Invocation)
  let groups := (List.range ((inputs.length + width - 1) / width)).map fun g =>
    ((List.range width).map (g * width + ·)).filter (· < inputs.length)
  outcomeOf stage (Machine.run choices.order groups choices.mostRequests 0 0 { shared, members := members.toArray })

/-! ## What a run allows -/

/-- What is known of an output (spec 067 FR13). -/
inductive Verdict where
  /-- It is not among the outputs that are allowed: the scalar at this byte is none that is. -/
  | outside (offset : Nat)
  /-- It is the only one. -/
  | exactInside
  /-- No scalar is outside of its bounds. The bounds of one scalar do not say what another one was, so this is no proof that the output is allowed. -/
  | consistentWithBounds
deriving DecidableEq, Repr

/-- Whether some bits can be a scalar. -/
def Approx.allows (s : Scalar) (bits : Nat) : Approx → Bool
  | .bool b isSure => !isSure || (bits ≠ 0) = b
  | .int _ low high => let n := ofBits s bits; low ≤ n ∧ n ≤ high
  | .float _ none _ => true
  | .float _ (some i) _ => match s.format?.bind (·.ofBits bits) with
    | some x => i.has x
    | none => false

/-- Compare a buffer with the bytes that something else wrote, two in each number. A padding that nobody writes is what it was. -/
def Buffer.compare (b : Buffer) (output : Array Nat) : Verdict :=
  let cells := List.range b.size
  let isInside (i : Nat) : Bool := match b.getD i (.bits 0) with
    | .bits n => output.getD i 0 = n
    | .first s x => x.allows s (output.getD i 0 + 2 ^ 16 * output.getD (i + 1) 0)
    | .half x => x.allows .f16 (output.getD i 0)
    | .second => true
  match cells.find? fun i => !isInside i with
  | some i => .outside (2 * i)
  | none => if cells.all fun i => (b.bitsAt i).within.all fun (low, high) => low = high then .exactInside else .consistentWithBounds

/-- Compare a level of a texture with the texels that something else has there, each as one number whose first byte is the last. -/
def Image.compare (t : Image) (level : Nat) (output : Array Nat) : Verdict := match t.levels[level]? with
  | none => .outside 0
  | some l =>
    let all := List.range l.texels.size
    match all.find? fun i => !t.layout.allows (l.texels.getD i default) (output.getD i 0) with
    | some i => .outside i
    | none => if all.all fun i => (t.layout.codes (l.texels.getD i default)).all fun c => c.low = c.high then .exactInside else .consistentWithBounds

/-- What is known of the contents of the buffers after a run. After a dynamic error, or where control flow could have gone another way, no output is outside. -/
def Outcome.check (o : Outcome) (name : String) (output : Array Nat) : Verdict :=
  if !o.errors.isEmpty ∨ o.isUnsure ∨ o.stopped.isSome then .consistentWithBounds
  else match o.buffers.lookup name with
    | some b => b.compare output
    | none => .consistentWithBounds

end Shaders.Wgsl
