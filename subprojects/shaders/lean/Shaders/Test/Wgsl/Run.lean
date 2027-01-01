import Shaders.Wgsl.Check.Program
import Shaders.Wgsl.Run.Dispatch

/-!
# Tests of running shaders
-/

namespace Shaders.Test.Wgsl.Run

open Shaders.Wgsl Raster.Real

/-- The 32-bit numbers of a buffer. -/
def wordsOf (b : Buffer) : List Nat := (List.range (b.size / 2)).map fun i => (b.bitsAt (2 * i)).value + 2 ^ 16 * (b.bitsAt (2 * i + 1)).value

/-- A buffer with these 32-bit numbers. -/
def bufferOf (words : List Nat) : Buffer := (words.flatMap fun n => [Cell.bits (n % 2 ^ 16), .bits (n / 2 ^ 16)]).toArray

/-- What a compute shader does to the storage buffer `a`, which has these words before; `body` is the body of its entry point. -/
def outcome (declarations body : String) (before : List Nat) (size : String := "1") (count : Nat × Nat × Nat := (1, 1, 1)) (type : String := "array<u32>")
    (choices : Choices := {}) : Option Outcome :=
  let text := s!"enable subgroups; @group(0) @binding(0) var<storage, read_write> a: {type}; {declarations}
    @compute @workgroup_size({size}) fn main(@builtin(global_invocation_id) id: vec3u, @builtin(local_invocation_index) i: u32, @builtin(workgroup_id) w: vec3u) \{ {body} }"
  match createModule text with
  | .error _ => none
  | .ok c => (createStage c.program "main").toOption.map fun stage => dispatch stage count [("a", bufferOf before)] choices

/-- The words of `a` after a run in which nothing went wrong. -/
def after (o : Option Outcome) : Option (List Nat) := o.bind fun o =>
  if o.errors.isEmpty ∧ !o.isUnsure ∧ o.stopped.isNone then (o.buffers.lookup "a").map wordsOf else none

/-- Bodies of one invocation, and what they leave in `a`, which has eight zeros before. -/
def programs : List (String × String × List Nat) := [
    ("", "var x = 0u; var y = 1u; for (var j = 0u; j < 30; j++) { let t = x + y; x = y; y = t; } a[0] = x;", [832040]),
    ("", "var x = 27u; var n = 0u; while x != 1 { if x % 2 == 0 { x /= 2; } else { x = 3 * x + 1; } n++; } a[0] = n;", [111]),
    ("", "var x = 0u; loop { if x == 3 { x += 10; continue; } x++; continuing { a[0] += x; break if x > 12; } } a[1] = x;", [19, 13]),
    ("", "for (var j = 0u; j < 5; j++) { switch j { case 1, 2: { continue; } case 3: { break; } default: { a[j] = j + 1; } } a[j] += 10; }", [11, 0, 0, 10, 15]),
    ("fn f(p: ptr<function, u32>, n: u32) -> u32 { *p += n; return *p * 2; }", "var x = 1u; a[0] = f(&x, 2) + f(&x, 3); a[1] = x;", [18, 6]),
    ("struct S { v: vec3u, m: mat2x2f, n: array<u32, 3> }",
      "var s: S; s.v = vec3u(1, 2, 3); s.v.zx += vec2u(4); s.m[1].y = 5; let p = &s.n[2]; *p = 6; let t = s; s.v.y = 9; a[0] = t.v.x; a[1] = t.v.y; a[2] = t.v.z; a[3] = u32(t.m[1][1]); a[4] = t.n[2];",
      [5, 2, 7, 5, 6]),
    ("", "var v = vec4u(1, 2, 3, 4); v.xy = v.yx; v.wz = v.xy; a[0] = v.x; a[1] = v.y; a[2] = v.z; a[3] = v.w;", [2, 1, 1, 2]),
    ("var<private> n = 5u; fn next() -> u32 { n += 1; return n; }", "a[0] = next() * 100 + next(); a[next() - 7] = 1; { let n = 3u; a[2] = n; }", [607, 1, 3]),
    ("", "var x = array(1u, 2u, 3u); var y = x; y[1] = 7; a[0] = x[1]; a[1] = y[1]; x = y; a[2] = x[1];", [2, 7, 7]),
    ("", "a[0] = u32(-1i); a[1] = bitcast<u32>(1.5f); a[2] = 7u / a[7]; a[3] = 7u % a[7]; a[4] = 1u << (33u + a[7]);", [4294967295, 0x3FC00000, 7, 0, 2]),
    ("fn g() -> bool { a[1] = 1; return true; }", "let x = a[0] == 0 || g(); let y = a[0] != 0 && g(); let z = a[0] == 0 && g(); a[2] = u32(x) + u32(y) + u32(z);", [0, 1, 2]),
    -- What a built-in function returns is a structure whose members can be changed, too.
    ("", "var x = frexp(1.23); x.exp += 4; x.fract = 0.5; let p = &x.exp; *p += 1; a[0] = u32(x.exp); a[1] = u32(x.fract * 2);", [6, 1]),
    -- A buffer in the memory of a workgroup, and one that is as large as its type and no larger (§17.14.3).
    ("var<workgroup> b: buffer<32>;", "*bufferView<u32>(&b, 4) = 7; (*bufferArrayView<array<u32>>(&b, 8, 8))[1] = 9; a[0] = (*bufferView<array<u32, 4>>(&b, 0))[1]; a[1] = *bufferView<u32>(&b, 12); a[2] = bufferLength(&b);",
      [7, 9, 32])
  ]

/-- spec 067 FR2: statements, assignments, calls and conversions do what §8 and §9 say. -/
def programs_leave_their_results : Bool := programs.all fun (declarations, body, words) =>
  after (outcome declarations body (List.replicate 8 0)) = some (words ++ List.replicate (8 - words.length) 0)

#guard programs_leave_their_results

/-- spec 067 FR15, spec 004 FR4: a run that has more requests than it may stops, and says that it is at this limit, which is no part of the language that is missing. With as many as it needs it ends. -/
def runs_stop_at_their_limit : Bool :=
  let body := "for (var j = 0u; j < 100u; j++) { a[0] += 1u; }"
  let stopped (mostRequests : Nat) : Option (Option String) := (outcome "" body [0] (choices := { mostRequests })).map (·.stopped)
  -- Workgroups after each other have as many requests each.
  let count (groups atOnce : Nat) : Option (Option String) := match createModule "@group(0) @binding(0) var<storage, read_write> a: array<atomic<u32>>; @compute @workgroup_size(1) fn main() { atomicAdd(&a[0], 1); atomicAdd(&a[0], 1); }" with
    | .error _ => none
    | .ok c => (createStage c.program "main").toOption.map fun stage => (dispatch stage (groups, 1, 1) [("a", bufferOf [0])] { mostRequests := 10, atOnce }).stopped
  stopped 50 = some (some tooManyRequests) ∧ stopped 1000 = some none ∧ count 20 2 = some none ∧ count 20 20 = some (some tooManyRequests)

#guard runs_stop_at_their_limit

/-- spec 067 FR2: a buffer has the least size of the types that a pointer to it went through, also where more is bound to it (§17.14.3, and its example). -/
def buffers_have_the_size_of_their_types : Bool :=
  let text := "@group(0) @binding(0) var<storage, read_write> a: array<u32>; @group(0) @binding(1) var<storage> b: buffer<20>; @group(0) @binding(2) var<storage> c: buffer;
    fn all(p: ptr<storage, buffer>) -> u32 { return bufferLength(p); } fn some(p: ptr<storage, buffer<16>>) -> u32 { return all(p) + 100 * bufferLength(p); }
    @compute @workgroup_size(1) fn main() { a[0] = bufferLength(&b); a[1] = all(&b); a[2] = some(&b); a[3] = bufferLength(&c); a[4] = all(&c); }"
  let words := match createModule text with
    | .error _ => none
    | .ok c => (createStage c.program "main").toOption.bind fun stage => after (some (dispatch stage (1, 1, 1) [("a", bufferOf (List.replicate 5 0)), ("b", bufferOf (List.replicate 8 0)), ("c", bufferOf (List.replicate 8 0))]))
  words = some [20, 20, 1616, 32, 32]

#guard buffers_have_the_size_of_their_types

/-! ## Several invocations -/

/-- An order in which another invocation goes on after each request. -/
def turns (count : Nat) : Choices := { order := fun k => some (k % count) }

/-- An order that begins with the last invocation. -/
def backwards (count : Nat) : Choices := { order := fun k => some (count - 1 - k / 3 % count) }

/-- Shaders whose result is the same in every order: the declarations, the body, the size of a workgroup, how many there are, the type of `a`, and what is in it at the end. -/
def groups : List (String × String × String × (Nat × Nat × Nat) × String × List Nat) := [
    ("", "a[id.x + 4 * id.y] = id.x + 10 * id.y;", "2, 2", (2, 1, 1), "array<u32>", [0, 1, 2, 3, 10, 11, 12, 13]),
    ("var<workgroup> n: atomic<u32>;", "atomicAdd(&n, i); workgroupBarrier(); if i == 0 { a[w.x] = atomicLoad(&n); }", "4", (2, 1, 1), "array<u32>", [6, 6]),
    ("var<workgroup> t: array<u32, 4>;", "t[i] = i + 1; workgroupBarrier(); a[i] = t[(i + 1) % 4];", "4", (1, 1, 1), "array<u32>", [2, 3, 4, 1]),
    ("var<workgroup> n: u32;", "if i == 2 { n = 7; } let m = workgroupUniformLoad(&n); a[i] = m;", "4", (1, 1, 1), "array<u32>", [7, 7, 7, 7]),
    ("", "atomicMax(&a[0], id.x); atomicMin(&a[1], id.x); atomicOr(&a[2], 1u << id.x); atomicSub(&a[3], 1);", "4", (2, 1, 1), "array<atomic<u32>>", [7, 0, 255, 4294967288]),
    ("", "let old = atomicCompareExchangeWeak(&a[0], 5, 1); if !old.exchanged { atomicAdd(&a[1], 1 + old.old_value); }", "4", (2, 1, 1), "array<atomic<u32>>", [0, 8]),
    ("", "a[i] = subgroupAdd(i) + 100 * subgroupExclusiveAdd(1u);", "8", (1, 1, 1), "array<u32>", [6, 106, 206, 306, 22, 122, 222, 322]),
    ("", "a[i] = subgroupBroadcastFirst(i) + 10 * subgroupMax(i) + 100 * u32(subgroupElect());", "4", (1, 1, 1), "array<u32>", [130, 30, 30, 30]),
    ("", "a[i] = subgroupShuffle(i, 3 - i) + 10 * quadSwapX(i) + 100 * quadSwapDiagonal(i);", "4", (1, 1, 1), "array<u32>", [313, 202, 131, 20]),
    ("", "a[i] = subgroupBallot(i % 2 == 1).x; let x = subgroupAll(i < 4); let y = subgroupAny(i > 3); if x { a[i] += 100; } if y { a[i] = 0; }", "4", (1, 1, 1), "array<u32>", [110, 110, 110, 110]),
    -- The first of a subgroup counts it while the others are at the barrier.
    ("var<workgroup> n: atomic<u32>;", "if subgroupElect() { atomicAdd(&n, 1); } workgroupBarrier(); a[i] = atomicLoad(&n);", "8", (1, 1, 1), "array<u32>", [2, 2, 2, 2, 2, 2, 2, 2])
  ]

/-- spec 067 FR2: barriers, atomic functions and those of subgroups do what §17.8, §17.11 and §17.12 say, in three orders of the invocations. -/
def invocations_work_together : Bool := groups.all fun (declarations, body, size, count, type, words) =>
  let n := if count.1 = 2 then 8 else words.length
  let before := if type = "array<u32>" then List.replicate words.length 0 else (List.replicate words.length 0).set 1 (if words[1]? = some 0 then 9 else 0)
  [{}, turns n, backwards n].all fun choices => after (outcome declarations body before size count type choices) = some words

#guard invocations_work_together

/-- spec 067 FR2: accesses that nothing orders are found, in every order, and those that a barrier or a workgroup orders are not. -/
def races_are_found : Bool :=
  let races (declarations body : String) (count : Nat × Nat × Nat := (1, 1, 1)) : List Bool := [{}, turns 4, backwards 4].map fun choices =>
    (outcome declarations body (List.replicate 4 0) "4" count (choices := choices)).any fun o => o.errors.any fun | .dataRace _ => true | _ => false
  races "" "a[0] = i;" = [true, true, true] ∧
  races "" "if i == 0 { a[0] = 1; } a[1 + i] = a[0];" = [true, true, true] ∧
  races "var<workgroup> n: u32;" "if i == 0 { n = 1; } a[i] = n;" = [true, true, true] ∧
  races "" "if i == 0 { a[0] = 1; } workgroupBarrier(); a[i] = a[0];" = [true, true, true] ∧
  races "" "if i == 0 { a[3] = 1; } storageBarrier(); if i < 3 { a[i] = a[3]; }" = [false, false, false] ∧
  races "" "a[i] = i; storageBarrier(); a[(i + 1) % 4] = i;" = [false, false, false] ∧
  races "" "a[i] = i;" (2, 1, 1) = [true, true, true] ∧
  -- Whoever writes a component may write the whole vector.
  races "var<workgroup> v: vec4u;" "v[i] = i;" = [true, true, true] ∧
  races "var<workgroup> v: vec4u;" "if i == 1 { v.y = i; } workgroupBarrier(); if i == 2 { v.x = i; }" = [false, false, false] ∧
  races "var<workgroup> v: vec4u;" "a[i] = v[i];" = [false, false, false]

#guard races_are_found

/-- spec 067 FR2: an access behind the end of an array is a dynamic error, and leaves the other variables as they are (§6.5.7). -/
def accesses_out_of_bounds_are_errors : Bool :=
  let run (body : String) : Option (List DynamicError × List Nat) :=
    (outcome "" body [0, 5, 0, 0]).map fun o => (o.errors, ((o.buffers.lookup "a").map wordsOf).getD [])
  run "var x = array(1u, 2u); let n = a[1]; x[n] = 3; a[2] = 7;" = some ([.outOfBounds], [0, 5, 7, 0]) ∧
  (run "a[a[1] + 1] = 3;").map (·.1) = some [.outOfBounds] ∧
  run "let x = array(1u, 2u); a[0] = x[0];" = some ([], [1, 5, 0, 0])

#guard accesses_out_of_bounds_are_errors

/-! ## What is allowed -/

/-- What the outcome says of an output of the shader. -/
def verdict (body : String) (before output : List Nat) : Option Verdict :=
  (outcome "" body before (type := "array<f32>")).map fun o => o.check "a" ((output.flatMap fun n => [n % 2 ^ 16, n / 2 ^ 16]).toArray)

/-- spec 067 FR13: 1 / 3 can be any of the four numbers within 2.5 units in the last place, a sum of small integers is one number, and no other output is allowed. -/
def outputs_are_checked : Bool :=
  let one := 0x3F800000
  let three := 0x40400000
  let run (body : String) (n : Nat) := verdict body [one, three] [n, three]
  [0x3EAAAAA9, 0x3EAAAAAA, 0x3EAAAAAB, 0x3EAAAAAC, 0x3EAAAAAD].all (run "a[0] = a[0] / a[1];" · = some .consistentWithBounds) ∧
  [0x3EAAAAA8, 0x3EAAAAAE, 0x3F800000, 0x7FC00000].all (run "a[0] = a[0] / a[1];" · = some (.outside 0)) ∧
  run "a[0] = a[0] + a[1];" 0x40800000 = some .exactInside ∧
  run "a[0] = a[0] + a[1];" 0x40800001 = some (.outside 0) ∧
  -- A condition that depends on what is allowed: both ways are.
  [one, 0x40000000].all (run "var y = 0f; if a[0] / a[1] * 3 < 1 { y = 1; } else { y = 2; } a[0] = y;" · = some .consistentWithBounds) ∧
  run "var y = 0f; if a[0] / a[1] * 3 < 1 { y = 1; } else { y = 2; } a[0] = y;" three = some (.outside 0) ∧
  run "if a[0] / a[1] < 1 { a[0] = 1; } else { a[0] = 2; }" one = some .exactInside

#guard outputs_are_checked

/-- spec 067 FR13: §17.8.5 lets the comparison fail where its numbers are the same, and the variable has either number then. -/
def exchanges_can_fail : Bool :=
  let run (body : String) (n : Nat) : Option Verdict :=
    (outcome "" body [0, 3] (type := "array<atomic<u32>>")).map fun o => o.check "a" #[n, 0, 3, 0]
  let exchange := "let x = atomicCompareExchangeWeak(&a[0], 0, 1);"
  [0, 1].all (run exchange · = some .consistentWithBounds) ∧ run exchange 2 = some (.outside 0) ∧
  -- Whoever looks at the answer can go either way.
  run s!"{exchange} if x.exchanged \{ atomicStore(&a[0], 7); }" 7 = some .consistentWithBounds ∧
  run "let x = atomicCompareExchangeWeak(&a[0], 2, 1); if x.exchanged { atomicStore(&a[0], 7); }" 0 = some .exactInside

#guard exchanges_can_fail

/-- spec 067 FR13: a sum can be made in every order (§15.7.5), so that one of its numbers can be lost. -/
def sums_have_every_order : Bool :=
  let run (body : String) (words : List Nat) (n : Nat) : Option Verdict :=
    (outcome "" body words (type := "array<f32>")).map fun o => o.check "a" (((n :: words.drop 1).flatMap fun n => [n % 2 ^ 16, n / 2 ^ 16]).toArray)
  let (one, much, less) := (0x3F800000, 0x7149F2CA, 0xF149F2CA)
  -- 1 is the sum as it stands, and 0 is that of `a[0] + (a[1] + a[2])`.
  [one, 0].all (run "a[0] = a[0] + a[1] + a[2];" [much, less, one] · = some .consistentWithBounds) ∧
  run "a[0] = a[0] + a[1] + a[2];" [much, less, one] much = some (.outside 0) ∧
  -- What a declaration names is no part of the expression that it stands in.
  run "let x = a[0] + a[1]; a[0] = x + a[2];" [much, less, one] one = some .exactInside ∧
  run "let x = a[0] + a[1]; a[0] = x + a[2];" [much, less, one] 0 = some (.outside 0) ∧
  -- 1 + 2 + 3 + 4 is 10 in every order, and so is 24 the product.
  run "a[0] = a[0] + a[1] + a[2] + a[3];" [one, 0x40000000, 0x40400000, 0x40800000] 0x41200000 = some .exactInside ∧
  run "a[0] = a[0] * a[1] * a[2] * a[3];" [one, 0x40000000, 0x40400000, 0x40800000] 0x41C00000 = some .exactInside

#guard sums_have_every_order

/-! ## Fragment shaders -/

/-- spec 067 FR2: the invocations of a quad have the derivatives that §17.6 gives, helper invocations write nothing, and `discard` makes a helper invocation of any other. -/
def quads_have_derivatives : Bool :=
  let text := "@group(0) @binding(0) var<storage, read_write> a: array<atomic<u32>>;
    @fragment fn main(@builtin(position) p: vec4f, @location(1) x: f32) -> @location(0) vec4f {
      if x > 30 { discard; }
      atomicAdd(&a[0], 1);
      return vec4f(dpdxFine(x), dpdyFine(x), fwidthCoarse(x), 0);
    }"
  let values : List Int := [1, 3, 20, 35]
  let input (n : Int) (i : Nat) : Input :=
    { builtins := [(.position, .vec .f32 (List.replicate 4 (.ofFloat 0)))], located := [(1, .scalar .f32 (.ofFloat (n : Dyadic)))], isHelper := i = 2 }
  match createModule text with
  | .error _ => false
  | .ok c => match createStage c.program "main" with
    | .error _ => false
    | .ok stage =>
      let o := invoke stage (values.zipIdx.map fun (n, i) => input n i) [("a", bufferOf [0])]
      let results := o.results.map fun
        | some (.vec _ all) => all.map fun | .float (.finite x) _ _ => (floor x).toNat | _ => 0
        | _ => ([] : List Nat)
      results = #[[2, 19, 21, 0], [2, 32, 21, 0], [15, 19, 21, 0], [15, 32, 21, 0]] ∧ o.helpers = #[false, false, true, true] ∧
        (o.buffers.lookup "a").map wordsOf = some [2] ∧ o.errors.isEmpty

#guard quads_have_derivatives

/-- spec 067 FR2: how many workgroups begin before others are over changes nothing that a workgroup does alone: each has its own memory and its own barriers, and what all of them add to a buffer is there at the end. -/
def workgroups_run_in_parts : Bool :=
  let run (atOnce : Nat) : Option (List Nat) := after (outcome "var<workgroup> n: atomic<u32>;"
    "atomicAdd(&n, i + 1); workgroupBarrier(); if i == 0 { a[w.x] = atomicLoad(&n) + w.x; }" (List.replicate 5 0) "2" (5, 1, 1) "array<u32>" { atOnce })
  [1, 2, 3, 5, 1024].all fun atOnce => run atOnce = some [3, 4, 5, 6, 7]

#guard workgroups_run_in_parts

/-! ## Pipelines -/

/-- What becomes of a module with overrides when its pipeline is created. -/
def pipeline (text : String) (constants : List (String × Value) := []) : Option (Except PipelineError ShaderStage) :=
  (createModule text).toOption.map fun c => createStage c.program "main" constants

/-- spec 067 FR2: `true || v` is true and no const-expression, since `v` is a variable (§8.1.1). So a division by what is made of it is not refused, and gives its left operand when the shader runs (§8.7). -/
def decided_is_not_known : Bool :=
  let shader (condition : String) := "override n: i32 = 1; @group(0) @binding(0) var<storage, read_write> a: array<i32, 1>;" ++
    s!" @compute @workgroup_size(1) fn main() \{ var v = a[0] == 1; a[0] = 5 / select(3, 0, {condition}); }"
  let error (condition : String) : Option PipelineError := match pipeline (shader condition) with
    | some (.error e) => some e
    | _ => none
  error "true || v" = none && error "n == 1 || v" = none && error "!(n != 1 && v)" = none && error "n == 1" = some (.fault .divisionByZero) && error "n == 1 || n == 2" = some (.fault .divisionByZero) &&
  (match pipeline (shader "n == 1 || v") with
    | some (.ok stage) => ((dispatch stage (1, 1, 1) [("a", bufferOf [7])]).buffers.lookup "a").map wordsOf = some [5]
    | _ => false)

#guard decided_is_not_known

/-- spec 067 FR2: overrides have the values that they are given, and what depends on them is checked when the pipeline is created (§8.1.2). -/
def overrides_are_put_in : Bool :=
  let shader (body : String) := s!"override n: i32 = 2; @id(7) override m = 2 * n; var<workgroup> t: array<u32, m>; @compute @workgroup_size(n) fn main() \{ {body} }"
  let error (text : String) (constants : List (String × Value) := []) : Option PipelineError := match pipeline text constants with
    | some (.error e) => some e
    | _ => none
  let int (n : Int) : Value := .scalar .i32 (.ofInt n)
  (match pipeline (shader "t[0] = 1;") [("n", int 3)] with
    | some (.ok stage) => stage.workgroupSize = (3, 1, 1) && stage.variables.map (·.store) = [.array (.scalar .u32) (some (.is 6))]
    | _ => false) &&
  error (shader "t[0] = 1;") [("7", int 0)] = some .countNotPositive &&
  error (shader "") [("n", int (-1))] = some .workgroupSize &&
  error (shader "_ = 1 / (n - 2);") = some (.fault .divisionByZero) &&
  error (shader "_ = n > 5 && 1 / (n - 2) > 0;") = none &&
  error (shader "t[m] = 1;") = some (.fault .outOfBounds) &&
  error "override n: i32; @compute @workgroup_size(1) fn main() { _ = n; }" = some (.noValue "n") &&
  error "override n: i32; @compute @workgroup_size(1) fn main() {}" = none &&
  -- An override is asked for as well where another one has it in its initializer, or a type, or an attribute.
  error "override n: i32; override m = n; @compute @workgroup_size(m) fn main() {}" = some (.noValue "n") &&
  error "override n: i32; override m = n; @compute @workgroup_size(1) fn main() { _ = m; }" [("m", int 1)] = some (.noValue "n") &&
  error "override n: i32; var<workgroup> t: array<u32, n>; @compute @workgroup_size(1) fn main() { t[0] = 1; }" = some (.noValue "n") &&
  error "enable subgroups; override n = 200u; @compute @workgroup_size(1) fn main() { _ = subgroupShuffle(1, n); }" = some (.fault (.argumentsOf "subgroupShuffle")) &&
  error "override n = 12u; @group(0) @binding(0) var<storage> b: buffer; @compute @workgroup_size(1) fn main() { _ = bufferView<vec2f>(&b, n); }" =
    some (.fault (.argumentsOf "bufferView"))

#guard overrides_are_put_in

/-- spec 067 FR2: of an override that a shader does not use, the initializer is not evaluated (§2.1, §8.1.2), and an index of a swizzle view that an override gives is within the view. -/
def only_the_code_of_the_shader_counts : Bool :=
  let error (text : String) (constants : List (String × Value) := []) : Option PipelineError := match pipeline text constants with
    | some (.error e) => some e
    | _ => none
  let main (body : String) := "@compute @workgroup_size(1) fn main() {" ++ body ++ "}"
  error ("override y: u32 = 0; override x = 1u / y; " ++ main "") = none &&
  error ("override y: u32 = 0; override x = 1u / y; fn g() -> u32 { return x; } " ++ main "") = none &&
  error ("override y: u32 = 0; override x = 1u / y; " ++ main "_ = x;") = some (.fault .divisionByZero) &&
  error ("override y: u32 = 0; override x = 1u / y; " ++ main "_ = x;") [("x", .scalar .u32 (.ofInt 1))] = none &&
  error ("override i = 3; " ++ main "var v: vec4f; v.xy[i] = 1;") = some (.fault .outOfBounds) &&
  error ("override i = 1; " ++ main "var v: vec4f; v.xy[i] = 1;") = none

#guard only_the_code_of_the_shader_counts

/-- spec 067 FR2: the size of a workgroup and that of a subgroup are within what the device allows (§12.14, §12.15). -/
def sizes_are_within_the_limits : Bool :=
  let error (attributes : String) (limits : ComputeLimits := {}) : Option PipelineError :=
    match createModule ("enable subgroups, subgroup_size_control; @compute " ++ attributes ++ " fn main() {}") with
    | .error _ => some (.noEntryPoint "main")
    | .ok c => match createStage c.program "main" [] none limits with
      | .error e => some e
      | .ok _ => none
  let large : ComputeLimits := { workgroupSize := (1024, 1024, 1024), invocations := 1024, subgroupSizes := (8, 16) }
  error "@workgroup_size(256)" = none && error "@workgroup_size(257)" = some .workgroupSize && error "@workgroup_size(16, 17)" = some .workgroupSize &&
  error "@workgroup_size(1, 1, 65)" = some .workgroupSize && error "@workgroup_size(1, 1, 65)" large = none && error "@workgroup_size(32, 33)" large = some .workgroupSize &&
  error "@workgroup_size(64) @subgroup_size(4)" = none && error "@workgroup_size(64) @subgroup_size(4)" large = some .subgroupSize &&
  error "@workgroup_size(64) @subgroup_size(16)" large = none && error "@workgroup_size(64) @subgroup_size(32)" large = some .subgroupSize &&
  error "@workgroup_size(256) @subgroup_size(256)" = some .subgroupSize

#guard sizes_are_within_the_limits

/-- spec 067 FR2: a sampler that filters is not used with a texture that cannot be filtered, also where both go through a function or a let-declaration (§6.6). -/
def filtering_needs_a_format_for_it : Bool :=
  let text (body : String) := "@group(0) @binding(0) var t: texture_2d<f32>; @group(0) @binding(1) var s: sampler; @group(0) @binding(2) var u: texture_2d<f32>;
    fn f(a: vec2f, x: texture_2d<f32>, y: sampler) -> vec4f { return textureSampleLevel(x, y, a, 0); }
    fn g(y: sampler, x: texture_2d<f32>) -> vec4f { return f(vec2f(), x, y); }
    @compute @workgroup_size(1) fn main() { _ = textureLoad(u, vec2u(), 0); " ++ body ++ " }"
  let error (body sampler : String) : Option PipelineError := match createModule (text body) with
    | .error _ => some (.noEntryPoint "main")
    | .ok c => match createStage c.program "main" [] (some [⟨0, 0, "texture", some "unfilterable-float"⟩, ⟨0, 1, "sampler", some sampler⟩, ⟨0, 2, "texture", some "float"⟩]) with
      | .error e => some e
      | .ok _ => none
  ["_ = textureSampleLevel(t, s, vec2f(), 0);", "_ = f(vec2f(), t, s);", "_ = g(s, t);", "let a = t; _ = textureSampleLevel(a, s, vec2f(), 0);", "let r = s; _ = textureSampleLevel(t, r, vec2f(), 0);",
    "let r = s; let q = r; let a = t; _ = textureSampleLevel(a, q, vec2f(), 0);", "let a = t; let r = s; _ = g(r, a);"].all fun body =>
    error body "filtering" = some (.filtering "t" "s") && error body "non-filtering" = none &&
      error (body.replace "(t," "(u," |>.replace ", t" ", u" |>.replace "= t;" "= u;") "filtering" = none

#guard filtering_needs_a_format_for_it

end Shaders.Test.Wgsl.Run
