import Shaders.Run.Textures

/-!
# What runs are asked with, and what is known of them

A test fills each layer of a texture by drawing, from the same bytes again and again, and dispatches one shader for each of many results; the next test of the suite does the same. So all that a run hangs on is a
part of its question, without the numbers of the objects: what a shader, a texture or a buffer is made of. What a run leaves is kept for the same question, and types and theorems say that it is what a run leaves that
works out everything.
-/

namespace Shaders.Run

open Protocol (Json)
open Shaders.Wgsl Shaders.Render Raster.Real

/-! ## What is bound -/

/-- What a shader finds at a place. -/
inductive Given where
  | buffer (is : Marked Buffer)
  | view (is : Marked Sight)
  | sampler (is : SamplerState)
deriving DecidableEq, Hashable

/-- What is bound, by the group and the binding, and the immediate data. -/
structure Around where
  bound : List ((Nat × Nat) × Given) := []
  immediates : ByteArray := .empty
deriving DecidableEq, Hashable

/-- What shaders see of views that are only read, where it is worked out. -/
abbrev Seen := Kept fun s : Marked Sight => s.is.seen?

/-- Whether a variable at this place is a storage texture, whose texels stay as they are in memory. -/
def isStorage (stages : List ShaderStage) (place : Nat × Nat) : Bool := stages.any fun stage => stage.variables.any fun v => v.binding = some place && match v.store with
  | .texture (.storage ..) => true
  | _ => false

/-- The views that some stages only read. -/
def Around.sights (a : Around) (stages : List ShaderStage) : List (Marked Sight) := a.bound.filterMap fun (place, given) => match given with
  | .view s => if isStorage stages place then none else some s
  | _ => none

/-- What some stages find at the places. -/
def Around.bindings? (a : Around) (stages : List ShaderStage) (seen : Seen) : Option Bindings := a.bound.mapM fun (place, given) =>
  let resource : Option Resource := match given with
    | .buffer b => some (.buffer b.is)
    | .view s => (if isStorage stages place then s.is.image? else seen.give s).map fun image => .handle (.texture image)
    | .sampler s => some (.handle (.sampler s))
  resource.map (place, ·)

/-- spec 067 FR9, FR15: what a shader reads of a view is what its texture has now, though a view is worked out only once for all runs in between. -/
theorem views_are_read (seen : Seen) (s : Marked Sight) (image : Image) (h : seen.give s = some image) : ∃ own, s.is.image? = some own ∧ ∀ a, image.read? a = own.read? a := by
  rw [seen.give_eq] at h
  exact s.is.is_read image h

/-- What is bound hangs on what shaders see of the views, and not on which of them was worked out before. -/
theorem Around.bindings_eq (a : Around) (stages : List ShaderStage) (seen : Seen) : a.bindings? stages seen = a.bindings? stages {} := by
  unfold Around.bindings?
  congr 1
  funext (place, given)
  cases given <;> simp only [Kept.give_eq]

/-- What a run has left at a place. -/
inductive Written where
  | buffer (is : Marked Buffer)
  /-- By the level, and then by the layer. -/
  | view (planes : List (List (Marked Plane)))

/-- What some stages have left at the places that they could write to. -/
def Around.after (a : Around) (stages : List ShaderStage) (after : Bindings) : List ((Nat × Nat) × Written) := (a.bound.zip after).filterMap fun ((place, _), (_, r)) =>
  let isWritten : Bool := stages.any fun stage => stage.variables.any fun v => v.binding = some place && match v.store with
    | .texture (.storage _ _ _ (.is mode)) => mode ≠ .read
    | _ => v.space = .storage ∧ v.access ≠ .read
  if !isWritten then none
  else match r with
    | .buffer b => some (place, .buffer { is := b })
    | .handle (.texture t) => some (place, .view (planesOf t))
    | .handle _ => none

/-- What a run leaves beside the attachments of a pass. -/
structure Left where
  errors : List DynamicError := []
  isUnsure : Bool := false
  stopped : Option String := none
  written : List ((Nat × Nat) × Written) := []

/-- Why nothing ran. -/
def nothingIsBound : String := "what is bound"

/-! ## A dispatch -/

/-- All that a dispatch hangs on. -/
structure Dispatching where
  stage : StageOf
  count : Nat × Nat × Nat
  /-- The places whose parts of buffers overlap. -/
  overlaps : List ((Nat × Nat) × (Nat × Nat)) := []
  around : Around
deriving DecidableEq, Hashable

/-- The variables of a stage at places that overlap. -/
def overlapsOf (stage : ShaderStage) (places : List ((Nat × Nat) × (Nat × Nat))) : List (String × String) := places.flatMap fun (x, y) =>
  let named (place : Nat × Nat) : List String := stage.variables.filterMap fun v => if v.binding = some place then some v.name else none
  (named x).flatMap fun a => (named y).map fun b => (a, b)

def Dispatching.runWith (d : Dispatching) (stage : ShaderStage) (seen : Seen) : Left := match d.around.bindings? [stage] seen with
  | none => { stopped := some nothingIsBound }
  | some bindings =>
    let (buffers, handles) := resourcesOf stage bindings (writeBytes (.zero d.around.immediates.size) 0 d.around.immediates)
    let o := dispatch stage d.count buffers { overlaps := overlapsOf stage d.overlaps } handles
    { errors := o.errors, isUnsure := o.isUnsure, stopped := o.stopped, written := d.around.after [stage] (bindings.after stage o) }

/-- What the dispatch leaves. -/
def Dispatching.run (d : Dispatching) : Left := match d.stage.made with
  | .ok stage => d.runWith stage {}
  | .error _ => {}

/-- spec 067 FR15: a dispatch whose stage is there, and some of whose views are, leaves what one leaves that works out everything. -/
theorem Dispatching.runWith_eq (d : Dispatching) (stage : ShaderStage) (seen : Seen) (h : d.stage.made = .ok stage) : d.runWith stage seen = d.run := by
  simp only [Dispatching.run, h, Dispatching.runWith, d.around.bindings_eq _ seen]

/-! ## A draw -/

/-- The attachments of a pass, by what they are made of. -/
structure Pass where
  colors : List (Option Ground) := []
  depth : Option Ground := none
  stencil : Option Ground := none
deriving DecidableEq, Hashable

/-- All that a draw hangs on. -/
structure Drawing where
  pipeline : PipelineOf StageOf
  /-- What is set when it is issued, but for what is bound and the contents of the buffers of vertices and indices. -/
  state : RenderState
  streams : List (Marked Buffer) := []
  indices : Marked Buffer := default
  call : DrawCall
  pass : Pass
  around : Around
deriving DecidableEq, Hashable

/-- What a draw leaves. -/
structure DrawingLeft extends Left where
  attachments : Attachments := { colors := [] }
  /-- The planes of the color attachments, of the depth and of the stencil. -/
  colors : List (Option (Marked Plane)) := []
  depth : Option (Marked Plane) := none
  stencil : Option (Marked Plane) := none

def Drawing.runWith (d : Drawing) (p : RenderPipeline) (seen : Seen) : DrawingLeft :=
  let stages := p.vertex :: p.fragment.toList
  match d.around.bindings? stages seen with
  | none => { stopped := some nothingIsBound }
  | some bindings =>
    let of (g : Option Ground) : Option Attachment := g.bind Ground.attachment?
    let state := { d.state with
      bindings, immediates := writeBytes (.zero d.around.immediates.size) 0 d.around.immediates
      vertexBuffers := (d.state.vertexBuffers.zip d.streams).map fun (b, contents) => { b with contents := contents.is }
      indexBuffer := d.state.indexBuffer.map fun b => { b with contents := d.indices.is } }
    let o := Render.draw p state d.call { colors := d.pass.colors.map of, depthStencil := { depth := of d.pass.depth, stencil := of d.pass.stencil } }
    let after (g : Option Ground) (a : Option Attachment) : Option (Marked Plane) := g.bind fun g => a.map g.after
    { errors := o.errors, isUnsure := o.isUnsure, stopped := o.stopped, written := d.around.after stages o.bindings, attachments := o.attachments
      colors := (d.pass.colors.zip o.attachments.colors).map fun (g, a) => after g a, depth := after d.pass.depth o.attachments.depthStencil.depth, stencil := after d.pass.stencil o.attachments.depthStencil.stencil }

/-- A pipeline, when its stages are made. -/
def _root_.Shaders.Render.PipelineOf.of (p : PipelineOf StageOf) (vertex : Except NoStage ShaderStage) (fragment : Option (Except NoStage ShaderStage)) : Except NoStage RenderPipeline := do
  let vertex ← vertex
  let fragment ← match fragment with
    | none => .ok none
    | some f => f.map some
  return { p with vertex, fragment }

def _root_.Shaders.Render.PipelineOf.made (p : PipelineOf StageOf) : Except NoStage RenderPipeline := p.of p.vertex.made (p.fragment.map StageOf.made)

/-- What the draw leaves. -/
def Drawing.run (d : Drawing) : DrawingLeft := match d.pipeline.made with
  | .ok p => d.runWith p {}
  | .error _ => {}

/-- spec 067 FR15: a draw whose pipeline is there, and some of whose views are, leaves what one leaves that works out everything. -/
theorem Drawing.runWith_eq (d : Drawing) (p : RenderPipeline) (seen : Seen) (h : d.pipeline.made = .ok p) : d.runWith p seen = d.run := by
  simp only [Drawing.run, h, Drawing.runWith, d.around.bindings_eq _ seen]

/-! ## What is kept -/

/-- What is known from before, for whatever device it was: a `reset` leaves it. -/
structure Known where
  /-- The planes, so that those with the same texels are one in memory: a test writes the bytes that it draws a layer from into a new texture each time. -/
  planes : Keeping fun p : Marked Plane => p := {}
  /-- How many texels are in the planes that are new since the last run was kept, which holds them. -/
  fresh : Nat := 0
  modules : Keeping fun m : Marked ModuleOf => m.is.made := {}
  stages : Keeping StageOf.made := {}
  seen : Keeping fun s : Marked Sight => s.is.seen? := {}
  dispatches : Keeping Dispatching.run := {}
  draws : Keeping Drawing.run := {}

/-- What is made once for a value and equal to it. -/
abbrev Same {α : Type} (a : α) := { b : α // b = a }

/-- How many characters of modules are kept, how many stages, how many texels as shaders see them, and how many as they are in memory and halves of scalars, each at most twice. A test goes through all layers and levels
of its texture before it draws the first one again, which are some hundred draws. What a shader sees of a texel is some twenty times as large as the texel. -/
def mostText : Nat := 400000
def mostStages : Nat := 200
def mostSeen : Nat := 100000
def mostTexels : Nat := 1500000

private def sumOf (all : List Nat) : Nat := all.foldl (· + ·) 0

private def texelsOf (planes : List (List (Marked Plane))) : Nat := sumOf (planes.map fun layers => sumOf (layers.map (·.is.texels.size)))

private def Left.size (l : Left) : Nat := sumOf (l.written.map fun (_, w) => match w with
  | .buffer b => b.is.size
  | .view planes => texelsOf planes)

private def Around.size (a : Around) : Nat := sumOf (a.bound.map fun (_, given) => match given with
  | .buffer b => b.is.size
  | _ => 1)

namespace Known

/-- A plane, which is the one with these texels that there is already. -/
def plane (k : Known) (p : Marked Plane) : Marked Plane × Known := match k with
  | { planes, fresh, modules, stages, seen, dispatches, draws } => match planes.find? mostTexels (·.is.texels.size + 1) p with
    | (some own, planes) => (own.1, { planes, fresh, modules, stages, seen, dispatches, draws })
    | (none, planes) => (p, { planes := planes.add mostTexels (·.is.texels.size + 1) p ⟨p, rfl⟩, fresh := fresh + p.is.texels.size, modules, stages, seen, dispatches, draws })

def module (k : Known) (m : Marked ModuleOf) : Same m.is.made × Known := match k with
  | { planes, fresh, modules, stages, seen, dispatches, draws } => match modules.give mostText (fun _ => m.is.code.length + 1) m with
    | (own, modules) => (own, { planes, fresh, modules, stages, seen, dispatches, draws })

def stage (k : Known) (s : StageOf) : Same s.made × Known := match k with
  | { planes, fresh, modules, stages, seen, dispatches, draws } => match stages.find? mostStages (fun _ => 1) s with
    | (some own, stages) => (own, { planes, fresh, modules, stages, seen, dispatches, draws })
    | (none, stages) => match ({ planes, fresh, modules, stages, seen, dispatches, draws } : Known).module s.module with
      | (m, { planes, fresh, modules, stages, seen, dispatches, draws }) =>
        let own : Same s.made := ⟨stageIn m.1 s, by rw [m.2]; rfl⟩
        (own, { planes, fresh, modules, stages := stages.add mostStages (fun _ => 1) s own, seen, dispatches, draws })

def pipeline (k : Known) (p : PipelineOf StageOf) : Same p.made × Known := match k.stage p.vertex with
  | (v, k) => match h : p.fragment with
    | none => (⟨p.of v.1 none, by rw [v.2, PipelineOf.made, h]; rfl⟩, k)
    | some s => match k.stage s with
      | (f, k) => (⟨p.of v.1 (some f.1), by rw [v.2, f.2, PipelineOf.made, h]; rfl⟩, k)

def dispatch (k : Known) (d : Dispatching) (stage : ShaderStage) (h : d.stage.made = .ok stage) : Same d.run × Known := match k with
  | { planes, fresh, modules, stages, seen, dispatches, draws } =>
    let weight (l : Left) : Nat := fresh + d.around.size + l.size + 1
    match dispatches.find? mostTexels weight d with
    | (some own, dispatches) => (own, { planes, fresh, modules, stages, seen, dispatches, draws })
    | (none, dispatches) => match seen.giveAll mostSeen (fun s _ => texelsOf s.is.planes) (d.around.sights [stage]) with
      | (views, seen) =>
        let own : Same d.run := ⟨d.runWith stage views, d.runWith_eq stage views h⟩
        (own, { planes, fresh := 0, modules, stages, seen, dispatches := dispatches.add mostTexels weight d own, draws })

def draw (k : Known) (d : Drawing) (p : RenderPipeline) (h : d.pipeline.made = .ok p) : Same d.run × Known := match k with
  | { planes, fresh, modules, stages, seen, dispatches, draws } =>
    let weight (l : DrawingLeft) : Nat :=
      fresh + d.around.size + l.toLeft.size + sumOf (d.streams.map (·.is.size)) + d.indices.is.size + sumOf ((l.depth.toList ++ l.stencil.toList ++ l.colors.filterMap id).map (·.is.texels.size)) + 1
    match draws.find? mostTexels weight d with
    | (some own, draws) => (own, { planes, fresh, modules, stages, seen, dispatches, draws })
    | (none, draws) => match seen.giveAll mostSeen (fun s _ => texelsOf s.is.planes) (d.around.sights (p.vertex :: p.fragment.toList)) with
      | (views, seen) =>
        let own : Same d.run := ⟨d.runWith p views, d.runWith_eq p views h⟩
        (own, { planes, fresh := 0, modules, stages, seen, dispatches, draws := draws.add mostTexels weight d own })

end Known

end Shaders.Run
