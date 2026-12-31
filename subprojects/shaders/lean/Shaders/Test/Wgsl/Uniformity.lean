import Shaders.Wgsl.Check.Program

/-!
# Tests of the uniformity analysis (WGSL §15.2)
-/

namespace Shaders.Test.Wgsl.Uniformity

open Shaders.Wgsl

/-- The rules that a compute shader with this body breaks, or none if it is no module for another reason. `i` is another number in each invocation, `w` is the
same in all of a workgroup, `u` is a uniform buffer and `s` a storage buffer that can be written. -/
def broken (declarations body : String) : Option (List (Option TriggeringRule)) :=
  let text := s!"enable subgroups; var<workgroup> counter: atomic<u32>; var<private> own: u32;
    @group(0) @binding(0) var<uniform> u: u32; @group(0) @binding(1) var<storage, read_write> s: array<u32>; {declarations}
    @compute @workgroup_size(4) fn main(@builtin(local_invocation_index) i: u32, @builtin(workgroup_id) w: vec3u) \{ {body} }"
  match createModule text with
  | .ok _ => some []
  | .error (.rejected ⟨_, .notUniform rule, _⟩) => some [rule]
  | _ => none

/-- Bodies in which every barrier is reached by all invocations or by none of a workgroup, as far as the rules can tell. -/
def uniform : List (String × String) := [
    ("", "workgroupBarrier();"),
    ("", "if u > 0 { workgroupBarrier(); }"),
    ("", "if w.x > 0 { workgroupBarrier(); }"),
    ("", "if i > 0 { own = 1; } workgroupBarrier();"),
    ("", "var x = i; x = 1; if x > 0 { workgroupBarrier(); }"),
    ("", "var x = vec2u(i); x = vec2u(1); if x.x > 0 { workgroupBarrier(); }"),
    ("", "var x = vec2u(i); x.yx = vec2u(1); if x.x > 0 { workgroupBarrier(); }"),
    ("", "for (var j = 0u; j < 4; j++) { workgroupBarrier(); }"),
    ("", "var x = 0u; loop { x = 1; break; } if x > 0 { workgroupBarrier(); }"),
    ("", "var x = 0u; if u > 0 { x = 1; } else { x = 2; } if x > 0 { workgroupBarrier(); }"),
    ("", "let x = workgroupUniformLoad(&w2); if x > 0 { workgroupBarrier(); }"),
    ("fn f(x: u32) { if x > 0 { workgroupBarrier(); } }", "f(u);"),
    ("fn f(x: u32) -> u32 { return u; }", "if f(i) > 0 { workgroupBarrier(); }"),
    ("fn f(p: ptr<function, u32>) { *p = 1; }", "var x = i; f(&x); if x > 0 { workgroupBarrier(); }"),
    ("fn f(p: ptr<function, u32>) { if *p > 0 { workgroupBarrier(); } }", "var x = u; f(&x);"),
    ("", "var x = array(u, 1); let p = &x; if (*p)[0] > 0 { workgroupBarrier(); }"),
    ("", "_ = subgroupAdd(i);"),
    ("", "if subgroupAdd(1u) > 0 { _ = subgroupAdd(1u); }")
  ]

/-- Bodies in which some barrier or some function may be reached by a part of the invocations only. -/
def notUniform : List (String × String × Option TriggeringRule) := [
    ("", "if i > 0 { workgroupBarrier(); }", none),
    ("", "if s[0] > 0 { workgroupBarrier(); }", none),
    ("", "if own > 0 { workgroupBarrier(); }", none),
    ("", "if atomicLoad(&counter) > 0 { workgroupBarrier(); }", none),
    ("", "if atomicAdd(&counter, 1) > 0 { workgroupBarrier(); }", none),
    ("", "if u > 0 && i > 0 { workgroupBarrier(); }", none),
    ("", "let x = i > 0 || g(); } fn g() -> bool { workgroupBarrier(); return true;", none),
    ("", "var x = 0u; if i > 0 { x = 1; } if x > 0 { workgroupBarrier(); }", none),
    ("", "var x = vec2u(i); x.y = 1; if x.x > 0 { workgroupBarrier(); }", none),
    ("", "var x = array(1u, 2u); x[i] = 1; if x[0] > 0 { workgroupBarrier(); }", none),
    ("", "var x = array(1u, 2u); if x[i] > 0 { workgroupBarrier(); }", none),
    ("", "if i > 0 { return; } workgroupBarrier();", none),
    ("", "for (var j = 0u; j < i; j++) { workgroupBarrier(); }", none),
    ("", "loop { if i > 0 { break; } workgroupBarrier(); }", none),
    ("", "var x = 0u; loop { if x > 0 { workgroupBarrier(); } x = i; if u > 0 { break; } }", none),
    ("", "var x = 0u; loop { continuing { x = i; break if u > 0; } } if x > 0 { workgroupBarrier(); }", none),
    ("", "loop { workgroupBarrier(); continuing { break if i > 0; } }", none),
    ("", "switch i { case 1 { workgroupBarrier(); } default {} }", none),
    ("", "var x = 0u; switch i { case 1 { x = 1; } default {} } if x > 0 { workgroupBarrier(); }", none),
    ("fn f(x: u32) { if x > 0 { workgroupBarrier(); } }", "f(i);", none),
    ("fn f(x: u32) -> u32 { return x + 1; }", "if f(i) > 0 { workgroupBarrier(); }", none),
    ("fn f(x: u32) -> u32 { if x > 0 { return 1; } return 2; }", "if f(i) > 0 { workgroupBarrier(); }", none),
    ("fn f(p: ptr<function, u32>, x: u32) { *p = x; }", "var x = 0u; f(&x, i); if x > 0 { workgroupBarrier(); }", none),
    ("fn f(p: ptr<function, u32>) { if *p > 0 { workgroupBarrier(); } *p = 0; }", "var x = i; f(&x);", none),
    ("fn f(p: ptr<function, u32>) -> u32 { return *p; }", "var x = i; if f(&x) > 0 { workgroupBarrier(); }", none),
    ("fn f(p: ptr<function, u32>) { *p = own; }", "var x = 0u; f(&x); if x > 0 { workgroupBarrier(); }", none),
    -- What a function writes is only written where it is called (`docs/spec-issues/wgsl-uniformity.md`).
    ("fn f(p: ptr<function, u32>) { *p = 1; }", "var x = 0u; if i > 0 { f(&x); } if x > 0 { workgroupBarrier(); }", none),
    ("fn f() { workgroupBarrier(); }", "if i > 0 { f(); }", none),
    ("", "var x = i; let p = &x; if *p > 0 { workgroupBarrier(); }", none),
    ("", "var a = array(1u, 2u); var x = i; let p = &a[x]; x = 0; if *p > 0 { workgroupBarrier(); }", none),
    ("", "if subgroupElect() { _ = subgroupAdd(1u); }", some .subgroup_uniformity),
    ("", "_ = subgroupShuffleUp(1u, i);", some .subgroup_uniformity)
  ]

/-- spec 067 FR1: where control flow is uniform by the rules of §15.2, the functions that need it can be called. -/
def uniform_control_flow_is_seen : Bool := uniform.all fun (declarations, body) =>
  broken (declarations ++ " var<workgroup> w2: u32;") body = some []

#guard uniform_control_flow_is_seen

/-- spec 067 FR1: where it may not be, each of these is refused, with the rule of the diagnostic. -/
def other_control_flow_is_refused : Bool := notUniform.all fun (declarations, body, rule) => broken declarations body = some [rule]

#guard other_control_flow_is_refused

/-- spec 067 FR1: a filter changes the severity of a diagnostic in its range (§2.3.3), and what cannot be filtered stays an error. -/
def filters_change_severities : Bool :=
  let shader (directive own : String) := s!"{directive} @fragment fn f(@location(0) a: f32) \{ if a > 0 {own} \{ _ = dpdx(a); } }"
  let severities (text : String) : Option (List Severity) := (createModule text).toOption.map fun c => c.diagnostics.map (·.severity)
  severities (shader "" "") = none ∧
  severities (shader "" "@diagnostic(warning, derivative_uniformity)") = some [.warning] ∧
  severities (shader "diagnostic(info, derivative_uniformity);" "") = some [.info] ∧
  severities (shader "diagnostic(info, derivative_uniformity);" "@diagnostic(off, derivative_uniformity)") = some [] ∧
  severities (shader "" "@diagnostic(off, subgroup_uniformity)") = none

#guard filters_change_severities

/-- spec 067 FR1: a filter for a rule that nobody knows is no error, and is warned of if the name is one token (§2.3.2). -/
def unknown_rules_are_warned_of : Bool :=
  let warned (text : String) : Option (List String) := (createModule text).toOption.map fun m => m.unknownRules.map (·.2)
  warned "diagnostic(off, somebody_knows); @diagnostic(error, nobody) fn f() {}" = some ["somebody_knows", "nobody"] ∧
  warned "diagnostic(off, theirs.own); diagnostic(off, derivative_uniformity);" = some []

#guard unknown_rules_are_warned_of

end Shaders.Test.Wgsl.Uniformity
