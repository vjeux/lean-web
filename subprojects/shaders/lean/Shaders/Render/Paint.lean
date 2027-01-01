import Shaders.Render.Merge

/-!
# Painting a primitive

The last stages of `render` (WebGPU §23.2) for one primitive: “Rasterize.” “Process fragments.” “Write pixels.” A draw paints its primitives one after the other: “the order of primitives affects later stages, such as
depth/stencil operations and pixel writes.” (§23.2.5) No shader sees what is written to an attachment of its own pass, and nothing of a fragment is needed when it is written, so a draw with a million of them keeps
none. OpenGL ES has the same stages (`Shaders.Render.Gl`).
-/

namespace Shaders.Render

open Shaders.Wgsl

/-- What the fragment shader of a draw is given, and how it runs. -/
structure Shading where
  stage : ShaderStage
  input : Primitive → Place → Input
  choices : Choices := {}

/-- What is the same for all primitives of a draw. Without a shader “fragment.colors is empty” (§10.3.5). -/
structure Painting where
  state : MergeState
  samples : Nat := 1
  scissor : (Int × Int) × (Int × Int)
  shading : Option Shading := none

/-- What the primitives up to now have left: in the attachments, and by the fragment shader in everything else. -/
structure Painted where
  attachments : Attachments
  ran : Option Ran := none

/-- Paint another primitive. WGSL §13.1: “Typically, one fragment shader invocation is created for each rasterization fragment. More than one fragment invocation may be created if the rasterization fragment covers multiple samples.” “If the
rasterization fragment is near the boundary of the primitive, then additional helper invocations may also be created.” -/
def Painted.and (painted : Painted) (p : Painting) (one : Primitive) : Painted :=
  let covered := rasterize one.shape p.samples p.scissor.1 p.scissor.2
  let paint (all : Attachments) (fragments : List Fragment) : Attachments := fragments.foldl (fun all f => merge p.state one f all) all
  match p.shading, painted with
  | some shading, { attachments, ran := some ran } =>
    if ran.stopped.isSome then { attachments, ran := some ran }
    else
      let places := (quadsOf one.shape p.samples (isPerSample shading.stage) covered).toArray
      let ran := ran.invoke shading.stage shading.choices places.size fun n => ((places[n]?).map (shading.input one)).getD {}
      let fragments := (places.toList.zip (ran.results.toList.zip ran.helpers.toList)).filterMap fun (place, result, isHelper) => if isHelper then none else some (fragmentOf shading.stage place result)
      { attachments := paint attachments fragments, ran := some ran }
  | _, { attachments, ran } => { attachments := paint attachments (covered.map fun c => { pixel := c.pixel, samples := c.samples }), ran }

end Shaders.Render
