import Shaders.Wgsl.Check.Program
import Shaders.Wgsl.Gen.ExamplesTest

/-!
# Tests of what WGSL asks of a module
-/

namespace Shaders.Test.Wgsl.Check

open Shaders.Wgsl

/-- Why a text is refused, if it is. A text that is no module by the grammar is refused with none. -/
def refusal (text : String) : Option (Option Rejection) := match createModule text with
  | .ok _ => none
  | .error (.rejected r) => some (some r.why)
  | .error (.syntax _) => some none

/-- Whether a text is a module. -/
def isModule (text : String) : Bool := (refusal text).isNone

/-! ## The examples of the text -/

/-- An example as a module: statements are put into a function, and a type behind an `alias`. -/
def refusalOf (e : Gen.Example) : Option (Option Rejection) :=
  let asFunction := "fn f() {\n" ++ e.code ++ "\n}"
  match e.scope with
  | some "module" => refusal e.code
  | some "function" => refusal asFunction
  | some "type" => refusal ("alias T = " ++ e.code ++ "\n;")
  | _ => if refusal e.code = some none then refusal asFunction else refusal e.code

/-- The examples that are no module, and why. First those with an error that the text speaks of, and then those that are only a part of a module: what
they mention is not there, or an extension is not enabled. The last ones break a rule of the text by accident
(`docs/spec-issues/wgsl-examples.md`). -/
def refusedExamples : List (String × Option Rejection) := [
    ("4.1.1/1", some (.unknownExtension "arbitrary_precision_float")),
    ("5/1", some (.declaredTwice "bar")),
    ("6.5.4/3", some .sameComponent),
    ("9.4.6/1", some .breakFromContinuing),
    ("9.4.8/1", some (.continuePast "step")),
    ("9.7.3/7", some (.behavior "invalid_infinite_loop")),
    ("9.7.3/8", some (.behavior "invalid_infinite_loop")),
    ("9.7.3/12", some (.behavior "missing_return")),
    ("9.7.3/13", some .continuePlace),
    ("10.1/1", some .assertNotConst),
    ("11.4/1", some .addressSpace),
    ("13.2.1/1", some .workgroupSizeMissing),
    ("13.3.1.3/3", some (.locationTwice 0)),
    ("15.2.10.1/1", some (.notUniform (some .derivative_uniformity))),
    ("15.2.10.2/1", some (.notUniform none)),
    ("15.2.10.3/1", some (.notUniform none)),
    ("15.2.10.4/1", some (.notUniform none)),
    ("15.2.10.5/1", some (.notUniform (some .derivative_uniformity))),
    ("2.3.3/1", some (.unresolved "t")),
    ("2.3.3/2", some (.unresolved "t")),
    ("3.5.2/3", some .f16NotEnabled),
    ("3.5.2/4", some .f16NotEnabled),
    ("6.2.6/2", some (.unresolved "a")),
    ("7.3/4", some (.unresolved "Buffer")),
    ("8.20/1", some (.unresolved "x")),
    ("9.4.2/1", some (.unresolved "generateValue")),
    ("9.4.2/2", some (.unresolved "generateValue")),
    ("13.3.1.1/1", some (.extensionNotEnabled .clip_distances)),
    ("14.4.3/2", some (.bindingMissing "directions")),
    ("17.8.3.1/1", some (.unresolved "AS")),
    ("17.8.3.2/1", some (.unresolved "AS")),
    ("17.8.3.3/1", some (.unresolved "AS")),
    ("17.8.3.4/1", some (.unresolved "AS")),
    ("17.8.3.5/1", some (.unresolved "AS")),
    ("17.8.3.6/1", some (.unresolved "AS")),
    ("17.8.3.7/1", some (.unresolved "AS")),
    ("17.8.4/1", some (.unresolved "AS")),
    ("6.5.9/1", some (.declaredTwice "p_m_col2")),
    ("9.2.1/1", some .addressOfComponent),
    ("9.2.3/2", some .atomicPlace),
    ("11.4.1.2/1", some (.noValue "f6")),
    ("13.3.1.3/1", some (.behavior "fragShader")),
    ("13.3.1.3/2", some (.behavior "fragShader")),
    ("17.7.3/1", some (.arguments "textureGatherCompare")),
    ("17.14.3/1", some (.bindingTwice 0 0)),
    ("17.8.5/1", none)
  ]

/-- spec 067 FR1: the examples of the text are modules, but for those that are refused for the reason that the text gives for them, and for those that are
only a part of a module or have a slip. -/
def examples_are_checked : Bool :=
  Gen.examples.all (fun e => refusalOf e = refusedExamples.lookup e.place) ∧ refusedExamples.length = 46

#guard examples_are_checked

/-! ## Refusals -/

private def statement (s : String) : String := s!"fn f() \{ {s} }"
private def sampling (s : String) : String :=
  s!"@group(0) @binding(0) var t: texture_2d<f32>; @group(0) @binding(1) var s: sampler; fn f(c: vec2f) \{ {s} }"
private def viewing (s : String) : String := s!"@group(0) @binding(0) var<storage> b: buffer<32>; fn f(n: u32) \{ {s} }"

/-- For each thing that WGSL asks of a module, one that does not do it. -/
def refusals : List (String × Rejection) := [
    (statement "x = 1;", .unresolved "x"),
    ("const a = 1; const a = 2;", .declaredTwice "a"),
    (statement "let a = 1; let a = 2;", .declaredTwice "a"),
    ("fn f(a: i32, a: i32) {}", .declaredTwice "a"),
    ("fn f(a: i32) { let a = 1; }", .declaredTwice "a"),
    ("const a = b; const b = a;", .recursive "a"),
    ("fn f() { g(); } fn g() { f(); }", .recursive "f"),
    ("struct A { b: array<A, 2> }", .recursive "A"),
    ("const a = 1u + 2.5;", .noRule),
    ("const a = true + false;", .noRule),
    ("const a = vec2(1, 2) + vec3(1, 2, 3);", .noRule),
    ("const a = 9223372036854775807 + 1;", .fault .abstractOverflow),
    ("const a = 1e308 * 10;", .fault .floatOverflow),
    ("const a = 1.0f / 0;", .fault .floatOverflow),
    ("const a = 1 / 0;", .fault .divisionByZero),
    ("fn f(x: i32) -> i32 { return x % 0; }", .fault .divisionByZero),
    ("const a = i32(-2147483648) / -1;", .fault .quotientOverflow),
    ("const a = 1u << 32;", .fault .shiftTooFar),
    ("fn f(x: u32) -> u32 { return x >> 32; }", .fault .shiftTooFar),
    ("const a = 1i << 31;", .fault .shiftOverflow),
    ("const a = 1 << 63;", .fault .abstractOverflow),
    ("const a = i32(2147483648);", .fault .notRepresentable),
    ("const a = 2147483648i;", .fault .notRepresentable),
    ("const a = 0x1.0000001p0f;", .fault .notRepresentable),
    ("const a = u32(-1);", .fault .notRepresentable),
    ("const a = vec2(1, 2)[2];", .fault .outOfBounds),
    (statement "var a = array(1, 2); a[-1] = 1;", .fault .outOfBounds),
    ("const a = clamp(1, 3, 2);", .fault (.argumentsOf "clamp")),
    ("const a = smoothstep(1.0, 1.0, 2.0);", .fault (.argumentsOf "smoothstep")),
    ("const a = extractBits(1u, 30, 3);", .fault (.argumentsOf "extractBits")),
    ("const a = ldexp(1.0f, 129);", .fault (.argumentsOf "ldexp")),
    ("const a = quantizeToF16(65536f);", .fault (.argumentsOf "quantizeToF16")),
    ("const a = 1h;", .f16NotEnabled),
    ("const a = f16(1);", .f16NotEnabled),
    ("var<private> a: vec2h;", .f16NotEnabled),
    ("@fragment fn f() { _ = subgroupAdd(1); }", .extensionNotEnabled .subgroups),
    ("struct S { @location(0) @blend_src(0) a: vec4f, @location(0) @blend_src(1) b: vec4f }", .extensionNotEnabled .dual_source_blending),
    ("alias A = vec2<vec2f>;", .notAType "vec2"),
    ("alias A = max;", .notAValue "max"),
    (statement "let a = i32;", .notAValue "i32"),
    (statement "let a = vec2<f32>;", .notAValue "vec2"),
    ("const a = 1; const b = a(2);", .notCallable "a"),
    ("fn g() {} fn f() { let a = g(); }", .noValue "g"),
    (statement "let a = max(1);", .arguments "max"),
    ("fn g(a: i32) {} fn f() { g(1.5); }", .arguments "g"),
    ("struct S { a: i32 } const s = S(1, 2);", .arguments "S"),
    ("@compute @workgroup_size(1) fn g() {} fn f() { g(); }", .callsEntryPoint "g"),
    (sampling "let i = 1; _ = textureGather(i, t, s, c);", .argumentNotConst "textureGather"),
    (sampling "_ = textureGather(4, t, s, c);", .fault (.argumentsOf "textureGather")),
    (sampling "_ = textureGather(0, t, s, c, vec2i(8, 0));", .fault (.argumentsOf "textureGather")),
    (sampling "let i = 1; _ = textureSampleLevel(t, s, c, 0, vec2i(i));", .argumentNotConst "textureSampleLevel"),
    (sampling "_ = textureSampleLevel(t, s, c, 0, vec2i(0, -9));", .fault (.argumentsOf "textureSampleLevel")),
    ("enable subgroups; fn f(n: u32) { _ = subgroupBroadcast(1, n); }", .argumentNotConst "subgroupBroadcast"),
    ("enable subgroups; fn f() { _ = subgroupBroadcast(1, 128); }", .fault (.argumentsOf "subgroupBroadcast")),
    ("enable subgroups; fn f() { _ = quadBroadcast(1, 4); }", .fault (.argumentsOf "quadBroadcast")),
    ("enable subgroups; fn f() { _ = subgroupShuffleUp(1, 128); }", .fault (.argumentsOf "subgroupShuffleUp")),
    (viewing "_ = bufferView<vec4f>(&b, 8);", .fault (.argumentsOf "bufferView")),
    (viewing "_ = bufferView<vec4f>(&b, 32);", .fault (.argumentsOf "bufferView")),
    (viewing "_ = bufferView<mat3x3f>(&b, n);", .fault (.argumentsOf "bufferView")),
    (viewing "_ = bufferView<u32>(&b, -4i);", .fault (.argumentsOf "bufferView")),
    (viewing "_ = bufferArrayView<array<vec2f>>(&b, n, 12);", .fault (.argumentsOf "bufferArrayView")),
    (viewing "_ = bufferArrayView<array<vec2f>>(&b, 0, 0);", .fault (.argumentsOf "bufferArrayView")),
    (viewing "_ = bufferArrayView<array<vec2f>>(&b, 8, 32);", .fault (.argumentsOf "bufferArrayView")),
    (viewing "_ = bufferArrayView<array<vec2f>>(&b, n, 40);", .fault (.argumentsOf "bufferArrayView")),
    (statement "max(1, 2);", .unusedResult "max"),
    ("@must_use fn g() -> i32 { return 1; } fn f() { g(); }", .unusedResult "g"),
    (statement "let n = 3; var a: array<i32, n>;", .countNotEarly),
    ("var<private> a: array<i32, 1.5>;", .countNotInteger),
    ("var<private> a: array<i32, 0>;", .countNotPositive),
    ("@group(0) @binding(0) var<storage> a: buffer<6>;", .bufferSize),
    ("var<private> a: array<sampler, 2>;", .elementType),
    ("struct S { a: array<i32>, b: i32 }", .memberType "a"),
    ("struct S { a: ptr<function, i32> }", .memberType "a"),
    ("fn f(p: ptr<uniform, bool>) {}", .pointerType),
    ("fn f(p: ptr<private, i32, read_write>) {}", .accessWritten),
    ("fn f(p: vec2f<i32>) {}", .notAType "vec2f"),
    ("var<private, read_write> a: i32;", .accessWritten),
    ("@group(0) @binding(0) var t: texture_2d<f32>; fn f() { let p = &t; }", .addressOfHandle),
    (statement "var v = vec2f(); let p = &v.x;", .addressOfComponent),
    (statement "var v = vec2f(); let p = &v[1];", .addressOfComponent),
    ("fn f(x: i32) { const a = x; }", .initializerNotConst),
    ("var<private> a = b; var<private> b = 1;", .noRule),
    ("fn g() -> i32 { return 1; } var<private> a = g();", .initializerNotEarly),
    ("const a: i32 = 1.5;", .initializerType),
    ("var<workgroup> a: i32 = 1;", .initializerNotAllowed),
    ("var<private> a;", .typeMissing),
    ("override a: vec2f;", .declaredType),
    (statement "var a: atomic<u32>;", .declaredType),
    ("@group(0) @binding(0) var<uniform> a: array<i32>;", .declaredType),
    ("var a: i32;", .addressSpace),
    ("var<function> a: i32;", .addressSpace),
    (statement "var<private> a: i32;", .addressSpace),
    ("var<storage, write> a: i32;", .variableTemplate),
    ("@group(0) @binding(0) var<storage> a: atomic<u32>;", .atomicPlace),
    ("enable atomic_vec2u_min_max; var<workgroup> a: atomic<vec2u>;", .atomicPlace),
    ("var<workgroup> a: buffer;", .bufferPlace),
    ("override n = 8; fn f(p: ptr<storage, buffer<n>>) {}", .pointerType),
    ("override n = 8; fn f(p: ptr<uniform, buffer<n>>) {}", .pointerType),
    ("fn f(p: ptr<private, buffer<8>>) {}", .pointerType),
    -- A buffer is as large as the variable that it comes from, through all calls (§17.14).
    ("@group(0) @binding(0) var<storage> b: buffer<8>; fn g(p: ptr<storage, buffer>) { _ = bufferView<vec4f>(p, 0); } fn f() { g(&b); }", .fault (.argumentsOf "bufferView")),
    ("var<workgroup> b: buffer<32>; fn h(p: ptr<workgroup, buffer>, n: u32) { _ = bufferArrayView<array<u32>>(p, n, 40); } fn g(p: ptr<workgroup, buffer>) { h(p, 0); } fn f() { g(&b); }",
      .fault (.argumentsOf "bufferArrayView")),
    ("@location(0) var<private> a: i32;", .attributePlace .location),
    ("struct S { @interpolate(flat) a: i32 }", .attributePlace .interpolate),
    (statement "@must_use if true {}", .attributePlace .must_use),
    ("@id(1) @id(2) override a = 1;", .attributeTwice .id),
    ("struct S { @align(3) a: i32 }", .attributeParameter .align),
    ("@group(-1) @binding(0) var s: sampler;", .attributeParameter .group),
    ("@group(0) @binding(1.5) var s: sampler;", .attributeParameter .binding),
    ("struct S { @builtin(foo) a: i32 }", .attributeParameter .builtin),
    ("@compute @workgroup_size(1, 2u, 3i) fn f() {}", .attributeParameter .workgroup_size),
    ("@compute @workgroup_size(0) fn f() {}", .attributeParameter .workgroup_size),
    ("@foo fn f() {}", .unknownAttribute "foo"),
    ("diagnostic(fatal, derivative_uniformity);", .diagnosticFilter),
    (statement "@diagnostic(off, derivative_uniformity) @diagnostic(info, derivative_uniformity) if true {}", .diagnosticFilter),
    ("diagnostic(off, derivative_uniformity); diagnostic(info, derivative_uniformity);", .conflictingFilters),
    ("var s: sampler;", .bindingMissing "s"),
    ("@group(0) var s: sampler;", .bindingMissing "s"),
    ("@group(0) @binding(0) var<private> a: i32;", .bindingNotAllowed "a"),
    ("@id(1) override a = 1; @id(1) override b = 1;", .sameId 1),
    ("@id(65536) override a = 1;", .idTooGreat 65536),
    ("struct S { @size(2) a: i32 }", .memberSize "a"),
    ("struct S { @align(4) a: vec4f }", .memberAlign "a"),
    ("fn f(a: array<i32>) {}", .parameterType "a"),
    ("fn f() -> ptr<function, i32> {}", .returnType),
    ("fn f() -> i32 { return; }", .returnValue),
    (statement "return 1;", .returnValue),
    ("fn f() -> i32 { return 1.5; }", .returnValue),
    (statement "if 1 {}", .conditionNotBool),
    (statement "while 1 {}", .conditionNotBool),
    (statement "switch 1.5 { default {} }", .selectorType),
    (statement "switch 1i { case 2u {} default {} }", .selectorType),
    (statement "let a = 1; switch 1 { case a {} default {} }", .selectorNotConst),
    (statement "switch 1 { case 2 {} }", .defaultClause),
    (statement "switch 1 { default {} case default {} }", .defaultClause),
    (statement "switch 1 { case 1, 2 {} case 2 {} default {} }", .sameSelector 2),
    (statement "break;", .breakPlace),
    (statement "loop { continuing { break; } }", .breakFromContinuing),
    (statement "continue;", .continuePlace),
    (statement "loop { continuing { continue; } }", .continueFromContinuing),
    (statement "loop { if true { continue; } let a = 1; continuing { _ = a; } }", .continuePast "a"),
    (statement "loop { continuing { return; } }", .returnFromContinuing),
    (statement "let a = 1; a = 2;", .assignment),
    (statement "var a = 1; a = 1.5;", .assignment),
    (statement "var a = 1.5; a++;", .assignment),
    ("@group(0) @binding(0) var<uniform> a: i32; fn f() { a = 1; }", .assignment),
    (statement "var v = vec2f(); v.xx = v;", .sameComponent),
    (statement "var v = vec4f(); v.xx.xy = vec2f();", .sameComponent),
    (statement "var v = vec4f(); v.xyx.xz += vec2f();", .sameComponent),
    ("fn f(p: ptr<function, array<u32>>) {}", .pointerType),
    ("fn f(p: ptr<workgroup, texture_2d<f32>>) {}", .pointerType),
    (statement "let a = true; const_assert a;", .assertNotConst),
    ("const_assert 1 > 2;", .assertFailed),
    ("struct S { a: i32, a: f32 }", .memberTwice "a"),
    ("enable foo;", .unknownExtension "foo"),
    ("requires foo;", .unknownExtension "foo"),
    ("@must_use fn f() {}", .functionAttribute .must_use),
    ("@const fn f() -> i32 { return 1; }", .functionAttribute .const),
    ("@vertex @fragment fn f() {}", .functionAttribute .fragment),
    ("@workgroup_size(1) fn f() {}", .functionAttribute .workgroup_size),
    ("@compute fn f() {}", .workgroupSizeMissing),
    ("@fragment fn f(a: f32) {}", .notInInterface "a"),
    ("@fragment fn f() -> f32 { return 1; }", .notInInterface "f"),
    ("@fragment fn f(@builtin(vertex_index) a: u32) {}", .builtinValue .vertex_index),
    ("@vertex fn f(@builtin(vertex_index) a: i32) -> @builtin(position) vec4f { return vec4f(); }", .builtinValue .vertex_index),
    ("@fragment fn f(@builtin(position) a: vec4f, @builtin(position) b: vec4f) {}", .builtinTwice .position),
    ("@fragment fn f(@location(0) a: f32, @location(0) b: f32) {}", .locationTwice 0),
    ("struct S { @location(1) a: f32, @location(1) b: f32 }", .locationTwice 1),
    ("@fragment fn f(@location(0) a: bool) {}", .locationType),
    ("@compute @workgroup_size(1) fn f(@location(0) a: f32) {}", .locationInCompute),
    ("@fragment fn f(@location(0) @interpolate(flat, center) a: f32) {}", .interpolation),
    ("@fragment fn f(@location(0) a: i32) {}", .integerNotFlat),
    ("enable dual_source_blending; struct S { @location(0) @blend_src(0) a: vec4f }", .blendSource),
    ("@vertex fn f() {}", .positionMissing),
    ("var<immediate> a: i32; var<immediate> b: i32; @compute @workgroup_size(1) fn f() { _ = a + b; }", .twoImmediates),
    ("var<workgroup> a: i32; @fragment fn f() { a = 1; }", .variableInStage "a" .fragment),
    ("@group(0) @binding(0) var<storage, read_write> a: i32; @vertex fn f() -> @builtin(position) vec4f { a = 1; return vec4f(); }",
      .variableInStage "a" .vertex),
    ("fn g() { discard; } @compute @workgroup_size(1) fn f() { g(); }", .discardInStage .compute),
    ("@compute @workgroup_size(1) fn f() { _ = dpdx(1.0); }", .builtinInStage "dpdx" .compute),
    ("@fragment fn f() { workgroupBarrier(); }", .builtinInStage "workgroupBarrier" .fragment),
    (statement "loop {}", .behavior "f"),
    -- §9.7.1 asks for a behavior of each statement, also where no control flow gets to it.
    (statement "return; loop {}", .behavior "f"),
    ("fn f() -> i32 { if true { return 1; } }", .behavior "f"),
    ("fn g(p: ptr<function, i32>, q: ptr<function, i32>) { *p = *q; } fn f() { var a = 1; g(&a, &a); }", .aliased "g"),
    ("var<private> a: i32; fn g(p: ptr<private, i32>) { *p = a; } fn f() { g(&a); }", .aliased "g"),
    ("var<private> a: i32; @compute @workgroup_size(1) fn f() { if a > 0 { workgroupBarrier(); } }", .notUniform none),
    ("@fragment fn f(@location(0) a: f32) { if a > 0 { _ = dpdx(a); } }", .notUniform (some .derivative_uniformity))
  ]

/-- spec 067 FR1: each of these is refused, and for this reason. -/
def modules_are_refused : Bool := refusals.all fun (text, why) => refusal text = some (some why)

#guard modules_are_refused

/-- Modules that need a language extension (§4.1.2), and an enable-extension (§4.1.1), which they begin with. -/
def needsLanguage : List (LanguageExtension × String) := [
    (.readonly_and_readwrite_storage_textures, "@group(0) @binding(0) var t: texture_storage_2d<rgba8unorm, read>;"),
    (.readonly_and_readwrite_storage_textures, "@group(0) @binding(0) var t: texture_storage_2d<r32float, read_write>;"),
    (.readonly_and_readwrite_storage_textures, "@compute @workgroup_size(1) fn f() { textureBarrier(); }"),
    (.packed_4x8_integer_dot_product, "const a = dot4U8Packed(1, 2);"),
    (.packed_4x8_integer_dot_product, "const a = pack4xU8(vec4u());"),
    (.packed_4x8_integer_dot_product, "const a = unpack4xI8(3);"),
    (.unrestricted_pointer_parameters, "fn g(p: ptr<workgroup, u32>) {}"),
    (.unrestricted_pointer_parameters, "fn g(p: ptr<function, u32>) {} fn f() { var a: array<u32, 2>; g(&a[0]); }"),
    (.pointer_composite_access, "fn f() { var a: array<u32, 2>; let p = &a; _ = p[0]; }"),
    (.uniform_buffer_standard_layout, "@group(0) @binding(0) var<uniform> a: array<u32, 2>;"),
    (.uniform_buffer_standard_layout, "struct S { a: array<f32, 8> } @group(0) @binding(0) var<uniform> x: S;"),
    (.subgroup_id, "enable subgroups; @compute @workgroup_size(1) fn f(@builtin(subgroup_id) a: u32) {}"),
    (.subgroup_id, "enable subgroups; @compute @workgroup_size(1) fn f(@builtin(num_subgroups) a: u32) {}"),
    (.texture_and_sampler_let, "@group(0) @binding(0) var s: sampler; fn f() { let t = s; }"),
    (.texture_formats_tier1, "@group(0) @binding(0) var t: texture_storage_2d<r8unorm, write>;"),
    (.linear_indexing, "@compute @workgroup_size(1) fn f(@builtin(global_invocation_index) a: u32) {}"),
    (.linear_indexing, "@compute @workgroup_size(1) fn f(@builtin(workgroup_index) a: u32) {}"),
    (.immediate_address_space, "var<immediate> a: u32;"),
    (.fragment_depth, "@fragment fn f() -> @builtin(frag_depth, less) f32 { return 1; }"),
    (.buffer_view, "@group(0) @binding(0) var<storage> b: buffer;"),
    (.buffer_view, "fn g(p: ptr<storage, buffer<8>>) { _ = bufferLength(p); }"),
    (.swizzle_assignment, "fn f() { var v: vec2f; v.xy = vec2f(1); }")
  ]
def needsEnabled : List (EnableExtension × String) := [
    (.f16, "const a = 1h;"),
    (.f16, "var<private> a: f16;"),
    (.f16, "var<private> a: vec2h;"),
    (.clip_distances, "struct S { @builtin(position) p: vec4f, @builtin(clip_distances) c: array<f32, 2> } @vertex fn f() -> S { return S(); }"),
    (.dual_source_blending, "struct S { @location(0) @blend_src(0) a: vec4f, @location(0) @blend_src(1) b: vec4f } @fragment fn f() -> S { return S(); }"),
    (.subgroups, "@compute @workgroup_size(1) fn f() { _ = subgroupAdd(1u); }"),
    (.subgroups, "@compute @workgroup_size(1) fn f() { _ = quadSwapX(1u); }"),
    (.subgroups, "@compute @workgroup_size(1) fn f(@builtin(subgroup_size) a: u32) {}"),
    (.primitive_index, "@fragment fn f(@builtin(primitive_index) a: u32) {}"),
    (.subgroup_size_control, "@compute @workgroup_size(4) @subgroup_size(4) fn f(@builtin(subgroup_size) a: u32) {}"),
    (.atomic_vec2u_min_max, "@group(0) @binding(0) var<storage, read_write> a: atomic<vec2u>; fn f() { atomicStoreMin(&a, vec2u(1)); }")
  ]

/-- spec 067 FR1: what an extension adds is only there where it is supported, or where the module enables it. Of the other two language extensions, one adds no more than
that a module can do without `subgroups` at uniformity scope `subgroup`, and one is in `modules_are_refused`. -/
def extensions_are_asked_for : Bool :=
  needsLanguage.all (fun (extension, text) =>
    let support : Support := { language := LanguageExtension.all.filter (· ≠ extension) }
    (createModule text).isOk && match createModule text support with
      | .error (.rejected _) => true
      | _ => false) &&
  needsEnabled.all fun (extension, text) => isModule s!"enable {extension.name}; {text}" && (refusal text).any (·.isSome)

#guard extensions_are_asked_for

/-! ## Const-expressions -/

/-- Expressions that are true, most of them from the text: the notes of §6.2.1, §8.1.1 and §15.7.6, and the descriptions of §8 and §17. -/
def truths : List String := [
    "1 + 2.5 == 3.5",
    "-1 * i32(-2147483648) == i32(-2147483648)",
    "log2(32) == 5",
    "!(false && (10i < i32(5 * 1000 * 1000 * 1000)))",
    "!(false && array<u32, 1 + 2>(0, 1, 2)[0] == 0)",
    "u32(3.9f) == 3u && u32(-1f) == 0u && u32(1e20f) == 4294967040u",
    "i32(-3.9f) == -3i && i32(1e20f) == 2147483520i && i32(-1e20f) == i32(-2147483648)",
    "u32(4*1000*1000*1000) == 4000000000u",
    "u32(-1i) == 4294967295u && i32(4294967295u) == -1i",
    "f32(true) == 1 && i32(false) == 0 && bool(2) && !bool(-0.0)",
    "4294967295u + 1u == 0 && 0u - 1u == 4294967295u && 2147483647i + 1i == i32(-2147483648)",
    "-7 / 2 == -3 && -7 % 2 == -1 && 7u % 4u == 3 && 7 % -2 == 1",
    "-7.5 % 2 == -1.5",
    "~0u == 4294967295u && ~5i == -6i && (6 & 3) == 2 && (6 | 3) == 7 && (6 ^ 3) == 5",
    "1u << 31 == 2147483648u && -8i >> 1 == -4i && 4294967288u >> 1 == 2147483644u && -8 >> 1 == -4",
    "all(vec3(1, 2, 3).zyx == vec3(3, 2, 1)) && vec4f(1, 2, 3, 4).a == 4 && any(vec2(1, 2) == vec2(3, 2))",
    "all(vec2(1, 2) + 1 == vec2(2, 3)) && all(2 * vec2f(1, 2) == vec2f(2, 4))",
    "all(vec4f(vec2f(1, 2), 3, 4) == vec4f(1, vec3f(2, 3, 4))) && all(vec3(1) == vec3(1, 1, 1)) && all(vec2() == vec2(0, 0))",
    "mat2x3f(1, 2, 3, 4, 5, 6)[1].x == 4 && all(transpose(mat2x3f(1, 2, 3, 4, 5, 6))[0] == vec2f(1, 4))",
    "all(mat2x2(1, 2, 3, 4) * vec2(1, 1) == vec2(4, 6)) && all(vec2(1, 1) * mat2x2(1, 2, 3, 4) == vec2(3, 7))",
    "all((mat2x2(1, 2, 3, 4) * mat2x2(1, 2, 3, 4))[0] == vec2(7, 10)) && determinant(mat2x2(1, 2, 3, 4)) == -2",
    "array(1, 2.5)[0] == 1 && array<i32, 2>()[1] == 0",
    "select(1, 2, true) == 2 && all(select(vec2(1, 2), vec2(3, 4), vec2(true, false)) == vec2(3, 2))",
    "abs(-3) == 3 && abs(i32(-2147483648)) == i32(-2147483648) && sign(-2.5) == -1 && min(1, 2.5) == 1 && max(1u, 2) == 2",
    "clamp(5, 1, 3) == 3 && saturate(1.5) == 1 && floor(-1.5) == -2 && ceil(-1.5) == -1 && trunc(-1.5) == -1",
    "round(2.5) == 2 && round(3.5) == 4 && round(-2.5) == -2 && fract(1.75) == 0.75 && step(1, 2) == 1",
    "dot(vec3(1, 2, 3), vec3(4, 5, 6)) == 32 && all(cross(vec3(1, 0, 0), vec3(0, 1, 0)) == vec3(0, 0, 1))",
    "length(vec2f(3, 4)) == 5 && distance(vec2f(1, 1), vec2f(4, 5)) == 5 && mix(1.0, 3.0, 0.5) == 2",
    "sqrt(4.0f) == 2 && inverseSqrt(4.0f) == 0.5 && pow(2.0f, 10) == 1024 && exp2(3.0f) == 8 && exp(0.0f) == 1 && sin(0.0f) == 0",
    "countLeadingZeros(1u) == 31 && countLeadingZeros(0u) == 32 && countTrailingZeros(8i) == 3 && countOneBits(255u) == 8",
    "firstLeadingBit(-1i) == -1 && firstLeadingBit(-8i) == 2 && firstLeadingBit(0u) == 4294967295u && firstTrailingBit(8u) == 3",
    "extractBits(0xf0i, 4, 4) == -1 && extractBits(0xf0u, 4, 4) == 15 && insertBits(0u, 0xffu, 4, 4) == 0xf0",
    "reverseBits(1u) == 0x80000000u && dot4I8Packed(0xffffffffu, 0x01020304u) == -10 && dot4U8Packed(0x01010101u, 0x01020304u) == 10",
    "frexp(1.5).fract == 0.75 && frexp(1.5).exp == 1 && modf(1.5).fract == 0.5 && modf(1.5).whole == 1 && ldexp(1.5, 3) == 12",
    "bitcast<u32>(1.0f) == 0x3f800000u && bitcast<f32>(0x40490fdbu) > 3.14159 && bitcast<i32>(4294967295u) == -1",
    "pack4x8unorm(vec4f(1, 0, 0, 1)) == 0xff0000ffu && pack4x8snorm(vec4f(1, -1, 0, 0.5)) == 0x4000817fu",
    "all(unpack4x8unorm(0xff0000ffu) == vec4f(1, 0, 0, 1)) && unpack2x16float(0x3c00c000u).x == -2",
    "pack2x16float(vec2f(1, -2)) == 0xc0003c00u && all(unpack4xI8(0xff01u) == vec4i(-1, 0, 0, 0)) == false && pack4xU8(vec4u(1, 2, 3, 4)) == 0x04030201u",
    "0x1p-149f == 1.40129846432481707092e-45f && 0x1.fffffep+127f == 3.40282346638528859812e+38f",
    "0xa.fp+2 == 43.75 && 0X.3 == 0.1875 && 0x1P+4f == 16 && 1e-3 * 1000 == 1 && 0x7fffffffi == 2147483647i",
    -- §8.8, §17.5.1: “If T is an integer scalar type and e evaluates to the largest negative value, then the result is e.”
    "-(-9223372036854775807 - 1) == -9223372036854775807 - 1 && abs(-9223372036854775807 - 1) == -9223372036854775807 - 1 && -(-2147483647i - 1) == -2147483647i - 1"
  ]

/-- spec 067 FR1: const-expressions have the values that the text gives them. -/
def const_expressions_have_their_values : Bool := truths.all fun text => isModule s!"const_assert {text};"

#guard const_expressions_have_their_values

/-- spec 067 FR1, FR15: a literal that is as near beyond the greatest `f32` as JavaScript writes it is that number, as in WebGPU's conformance suite (`docs/spec-issues/wgsl-greatest-literal.md`), and the three rules that the suite contradicts are by the text: a pointer that is written and has
the root of another argument, used or not (`docs/spec-issues/wgsl-unused-aliases.md`), an abstract number that becomes an `f32` beside an `i32` (`docs/spec-issues/wgsl-ldexp-of-abstract-numbers.md`), and 0 to the
power of 0 (`docs/spec-issues/wgsl-power-of-zero.md`). -/
def suites_are_told_from_the_text : Bool :=
  let calling (body : String) : String := s!"fn g(a: ptr<function, i32>, b: ptr<function, i32>) \{ {body} } fn f() \{ var x = 0; g(&x, &x); }"
  isModule "const a = 3.4028234663852886e+38f; const_assert a == 0x1.fffffep+127f;" ∧ refusal "const a = 3.4028235e+38f;" = some (some (.fault .notRepresentable)) ∧
  isModule "const a = 1.7976931348623158e308;" ∧ refusal "const a = 1.7976931348623159e308;" = some (some (.fault .notRepresentable)) ∧
  isModule "enable f16; const a = 65504.000000000001h;" ∧ refusal "enable f16; const a = 65504.00000001h;" = some (some (.fault .notRepresentable)) ∧
  isModule "const a = 3.40282346638528859812e+38f; const b: f32 = 3.4028234663852886e+38; const_assert a == 0x1.fffffep+127f; const_assert b == 0x1.fffffep+127f;" ∧
  refusal (calling "*a = 1;") = some (some (.aliased "g")) ∧ refusal (calling "*b = 1;") = some (some (.aliased "g")) ∧ isModule (calling "_ = *a;") ∧ isModule (calling "") ∧
  refusal "const a = ldexp(1.0, 1023i);" = some (some (.fault (.argumentsOf "ldexp"))) ∧ isModule "const a = ldexp(1.0, 1023); const b = ldexp(1.0, 127i);" ∧
  isModule "const_assert pow(0.0, 0.0) == 1 && pow(0f, 0f) == 1 && pow(0f, 2f) == 0;" ∧ refusal "const a = pow(0f, -1f);" = some (some (.fault .floatOverflow))

#guard suites_are_told_from_the_text

/-- spec 067 FR1, FR15: which declarations in a function can have one name. In the body of a `for` loop a name of its header can be declared again, as WebGPU's conformance suite has it
(`docs/spec-issues/wgsl-names-in-a-for-loop.md`), and two in the body can't have one name. A continuing block and a block have a scope of their own, and the body of a function goes with its parameters. -/
def names_are_declared_once_in_a_scope : Bool :=
  ["for (var i = 0; i < 2; i++) { let k = i; let i = 5; _ = i + k; }", "for (var i = 0; i < 2; i++) { { let i = 5; } }", "loop { var i = 1; continuing { var i = 2; break if i == 2; } }",
    "var i = 1; loop { var i = 1; if i == 1 { break; } }", "{ let a = 1; }"].all (fun s => isModule s!"fn f(a: i32) \{ {s} }") ∧
  ["for (var i = 0; i < 2; i++) { let k = 1; let k = 5; }", "while true { var k = 1; let k = 2; }", "let k = 1; for (;;) { break; } let k = 2;", "var k = a; { let k = 2; } var k = 3;"].all fun s =>
    refusal s!"fn f(a: i32) \{ {s} }" = some (some (.declaredTwice "k"))

#guard names_are_declared_once_in_a_scope

/-- What becomes of a module: the places where another implementation can refuse it, or whether another one can take it. -/
def choiceOf (text : String) : Option (List Nat ⊕ Bool) := match createModule text with
  | .ok m => some (.inl m.program.unsure.eraseDups.reverse)
  | .error (.rejected r) => some (.inr r.isChoice)
  | .error _ => none

/-- spec 067 FR11, FR13: a module can be taken or refused by a number for which the text allows others, and then the checker says where. The remainder of 0.1 by 1e-10 can be 0 by its accuracy, and a determinant can be any number
(§15.7.4.1). Where every number that is allowed decides alike, or no operand has another one, there is no choice. -/
def choices_are_said : Bool :=
  [("const a = 1.5 + 2.25; const b = 7 / 2; const c = clamp(1.5, 1.0, 2.0);", some (.inl [])), ("const a = 1f / 3f; const b = a > 0.3f; const_assert b;", some (.inl [])),
    -- The sine is close to 1, and what is less than 1 becomes 0.
    ("const a = 5i / i32(sin(1.5707963f));", some (.inl [13])), ("const a = 5i / (1i - i32(sin(1.5707963f)));", some (.inr true)), ("const a = 1i << u32(sin(1.5707963f) * 32f);", some (.inr true)),
    -- “Implementations may ignore the sign field of a floating point zero value” (§15.7.2), so its bits are 0 or 2147483648.
    ("const a = 1 << bitcast<u32>(round(-1e-3f));", some (.inl [12])), ("const a = 1 >> bitcast<u32>(round(-1e-3f));", some (.inl [])),
    ("const a = 5i / i32(sin(1f));", some (.inr false)), ("const a = 1f / (0.1f % 1e-10f);", some (.inl [10])), ("const a = determinant(mat2x2f(3e38f, 2f, 3e38f, 2f));", some (.inl [10])),
    ("const a = 5i / 0i;", some (.inr false)), ("const a = -(3e38f * (sin(1f) + 1f));", some (.inr true)), ("const_assert sin(1f) == 0.84147098480789650665f;", some (.inl [21, 0])),
    ("const a = clamp(1f, sin(1f), 0.5f);", some (.inr true)), ("const a = sqrt(-1f);", some (.inr false)),
    -- What is decided by such a number elsewhere: an index, the size of an array, two selectors, and the parameter of an attribute.
    ("const a = array(1, 2)[i32(sin(1.5707963f))];", some (.inl [22])), ("const a = array(1, 2)[1 + i32(sin(1.5707963f))];", some (.inr true)), ("const a = array(1, 2)[2];", some (.inr false)),
    ("var<private> a: array<i32, i32(sin(1.5707963f))>;", some (.inl [27])), ("fn f() { switch 1i { case 1, i32(sin(1.5707963f)): {} default: {} } }", some (.inr true)),
    ("fn f() { switch 1i { case 2, i32(sin(1.5707963f)): {} default: {} } }", some (.inl [9])), ("@compute @workgroup_size(i32(sin(1.5707963f))) fn f() {}", some (.inl [25])),
    ("struct S { @size(4 * i32(sin(1.5707963f))) a: f32 }", some (.inl [17]))].all fun (text, said) => choiceOf text == said

#guard choices_are_said

/-- spec 067 FR1: the numbers of the tables of §6.2.3 and §6.2.4 are the same in decimal and in hexadecimal. -/
def limits_are_the_same : Bool :=
  let same (a b : String) : Bool := isModule s!"enable f16; const_assert {a} == {b};"
  (match Gen.integerLimits with
    | [(_, a, b), (_, a', b'), (_, c, d), (_, c', d')] => same a a' && same b b' && same c c' && same d d'
    | _ => false) &&
  match Gen.floatLimits with
    | [(_, a), (_, a'), (_, b), (_, b')] =>
      same a.1 a'.1 && same a.2.1 a'.2.1 && same a.2.2.1 a'.2.2.1 && same b.1 b'.1 && same b.2.1 b'.2.1 && same b.2.2.1 b'.2.2.1
    | _ => false

#guard limits_are_the_same

/-! ## Modules that are taken -/

/-- What a module can do, and what the text says that it can. -/
def modules : List String := [
    "",
    sampling "_ = textureGather(3, t, s, c, vec2i(-8, 7)); _ = textureSampleLevel(t, s, c, 1, vec2i());",
    viewing "_ = bufferView<vec4f>(&b, 16); _ = bufferView<vec4f>(&b, n); _ = bufferArrayView<array<vec2f>>(&b, 8, 24); _ = bufferArrayView<array<vec2f>>(&b, n, n);",
    "alias A = array<vec4f, 3>; var<private> a: A;",
    "override n: u32 = 4; var<workgroup> a: array<f32, n>; var<workgroup> b: array<f32, 2 * n>;",
    "fn f(p: ptr<function, vec2f>) { p.x = 1; (*p).y = 2; p.xy = p.yx; }",
    -- What only a function returns (§6.5.3, §17.14.1).
    "fn f(p: ptr<workgroup, array<u32>>) -> u32 { return p[0]; } fn g(p: ptr<uniform, array<vec4f>>) -> vec4f { return p[0]; }",
    -- What only an argument is converted to (§6.1.2), and a buffer that is large enough for what a function sees in it.
    "fn f(p: ptr<uniform, buffer>) -> u32 { return bufferLength(p); } fn g(p: ptr<workgroup, buffer>) { _ = bufferView<vec4f>(p, 0); }",
    "@group(0) @binding(0) var<uniform> b: buffer<16>; fn g(p: ptr<uniform, buffer>) { _ = bufferView<vec4f>(p, 0); if false && bufferLength(p) == 0 { } } fn f() { g(&b); }",
    "fn f() { var v = vec4f(); v.zyx.yx = vec2f(1, 2); v.xy.x = 1; }",
    "fn f() -> i32 { switch 1u { case 1, 2: { return 1; } default { return 2; } } }",
    "fn f(a: i32) -> i32 { for (var i = 0; i < a; i++) { if i == 3 { continue; } else if i > 4 { break; } } return a; }",
    "fn f() { var v = vec4f(); v.xz += vec2f(1); v[2] = 1; }",
    "fn f() { var a = array<i32, 4>(); let i = 2; a[i] += 1; a[i]++; let b = a; _ = b[i]; }",
    "fn f() { var i = 1u; i <<= 2; i ^= 3; { let i = 2; _ = i; } }",
    "const a = array(1, 2, 3); fn f(i: u32) -> i32 { return a[i]; }",
    "struct S { a: atomic<i32>, b: array<f32> } @group(0) @binding(0) var<storage, read_write> s: S;
     fn f() -> u32 { atomicAdd(&s.a, 1); return arrayLength(&s.b); }",
    "var<private> x: i32; fn f() { let p = &x; *p = 1; var y = *p + x; y = -y; }",
    "@group(0) @binding(0) var t: texture_2d<f32>; @group(0) @binding(1) var s: sampler;
     @fragment fn f(@location(0) uv: vec2f) -> @location(0) vec4f { return textureSample(t, s, uv); }",
    "@group(0) @binding(0) var t: texture_storage_2d<rgba8unorm, write>;
     @compute @workgroup_size(8, 8) fn f(@builtin(global_invocation_id) id: vec3u) { textureStore(t, id.xy, vec4f(1)); }",
    "@vertex fn f(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f { return vec4f(f32(i), 0, 0, 1); }",
    "enable f16; fn f(a: vec2h) -> f16 { return a.x * 2 + 1h; }",
    "enable subgroups; @compute @workgroup_size(1) fn f() { _ = subgroupAdd(1); }",
    "diagnostic(off, derivative_uniformity); @fragment fn f(@location(0) a: f32) { if a > 0 { _ = dpdx(a); } }",
    "fn f() { loop { let a = 1; continuing { let b = a; break if b == 1; } } }",
    "const i32 = 5; const b = i32 + 1; fn max(a: f32) -> f32 { return a; } fn f() -> f32 { return max(2); }"
  ]

/-- spec 067 FR1: these are modules. -/
def modules_are_taken : Bool := modules.all isModule

#guard modules_are_taken


/-! ## What browsers check otherwise -/

/-- Modules, with whether they are taken: by the text, by Chromium 159.0.8154.112 and by Firefox 162.0.2, which both were asked on Jan 1 2027. -/
def checkedOtherwise : List (String × Bool × Bool × Bool) := [
    -- §17: the functions that Firefox never evaluates before a shader runs, and so refuses nothing for.
    ("const a = bitcast<u32>(1.5f);", true, true, false),
    ("const a = false && (bitcast<u32>(1f) == 1u);", true, true, true),
    ("fn f(x: i32) { let c = bitcast<i32>(x); }", true, true, true),
    ("fn f() { let c = mix(1.0, 2.0, 0.5); }", true, true, false),
    ("fn f() { let c = ldexp(1.0, 2); }", true, true, true),
    ("fn f() { let c = quantizeToF16(1e10f); }", false, false, true),
    ("fn f(u: u32) { let c = u << pack4xU8(vec4(40u, 0u, 0u, 0u)); }", false, false, true),
    ("override r: u32 = bitcast<u32>(1f);", true, true, false),
    ("@compute @workgroup_size(pack4xU8(vec4(1u, 0u, 0u, 0u))) fn m() {}", true, true, false),
    -- §8.1.1: an operator whose left side decides.
    ("fn f(v: bool) { const c = false && v; }", false, true, true),
    ("fn f(v: bool) { const c = true && v; }", false, false, false),
    ("fn f(v: bool) { const c = true && false && v; }", false, true, true),
    ("fn f(v: bool) { let a = false && (1 / 0 == 1); }", true, true, false),
    ("const c = false && (1 / 0 == 1);", true, true, true),
    ("fn f(v: bool) -> i32 { return 1 / i32(false && v); }", true, false, true),
    ("fn f(v: bool) { var a: array<i32, 1 + i32(false && v)>; }", false, true, true),
    ("fn f(v: bool, x: i32) { switch x { case i32(false && v): {} default: {} } }", false, true, false),
    ("const c = true || 1;", false, false, true),
    ("const c = true || nothing;", false, false, true),
    -- §17.5.10
    ("fn f(x: u32) { let c = clamp(x, 2u, 1u); }", false, false, true),
    ("const a = clamp(1u, 2u, 1u);", false, false, false),
    ("fn f(x: u32) { let c = clamp(x, 2u, x); }", true, true, true),
    -- §8.10, of abstract integers.
    ("const a = -16 >> 64u;", true, true, true),
    ("const a = 0 << 64u;", true, true, false),
    ("const a = 0 << 63u;", true, true, true),
    ("const a = 1 << 62u;", true, true, true),
    -- §8.5, §8.8, §8.10: constants that are no const-expression any more.
    ("fn f(x: i32) { let z = 0i; let c = x / z; }", true, true, false),
    ("fn f(x: i32) { let z = 0i; let w = z; let c = x / w; }", true, true, false),
    ("fn f(x: i32) { let z = 0i; { let z = 1i; let c = x / z; } }", true, true, true),
    ("fn f(x: i32) { let z = 0i; let c = x / (z + 0i); }", true, true, true),
    ("fn f(x: i32) { let c = vec2(x) % vec2(0i, x); }", true, true, false),
    ("fn f(x: i32) { let c = vec3(x) / vec3(vec2(1i, 0i), x); }", true, true, false),
    ("fn f(u: u32) { let c = vec3(u) << vec3(vec2(1u, 40u), u); }", true, true, true),
    ("fn f(u: u32) { let c = vec2(u) << vec2(u, 33u); }", true, true, false),
    ("fn f(u: u32) { var r = u; let z = 32u; r <<= z; }", true, true, false),
    ("fn f(x: i32) { let c = vec2(x) / vec2<i32>(vec2(0i, x)); }", true, true, true),
    ("fn f(x: i32) { let i = 2; let c = vec2(x)[i]; }", true, true, false),
    ("fn f(x: i32) { let i = 1; let c = vec2(x)[i]; }", true, true, true),
    ("fn f() { let i = 5u; var v: array<i32, 4>; v[i] = 1; }", true, true, false),
    ("fn f(x: f32) { let z = 0f; let c = x % z; }", true, true, true),
    -- §17.2.1
    ("const a = bitcast<u32>(-1);", false, true, false),
    ("const a = bitcast<u32>(4294967296);", false, false, false),
    ("fn f() { let c = bitcast<vec2u>(vec2(-1, 1)); }", false, true, false),
    -- §3.7: whether a name can be a reserved word where nobody asks what it stands for.
    ("const c = true || continuing;", false, false, true),
    ("const c = true || vec2<continuing>(1).x == 1;", false, false, true),
    ("const c = true || __x;", false, false, true),
    ("const c = false || continuing;", false, false, false),
    ("const c = continuing;", false, false, false),
    ("fn continuing() {}", false, false, false),
    ("struct S { continuing: i32 }", false, false, false),
    ("struct S { x: i32 } const a = S(1); const c = true || a.continuing == 1;", false, false, false),
    ("fn f() { let c = true || continuing; }", false, false, false),
    -- §8.1.1: whether `&&` and `||` are const-expressions in a function.
    ("fn f() { let x = 1 / i32(false || false); }", false, false, true),
    ("fn f() { let x = 1 / i32(!(true || false)); }", false, false, true),
    ("fn f() { const x = 1 / i32(false || false); }", false, false, false),
    ("var<private> x = 1 / i32(false || false);", false, false, false),
    ("fn f() { let x = 1 / i32(false | false); }", false, false, false),
    -- §6.1.2: the types of integers that are no `i32`.
    ("fn f() { var v = 4294967296; let w: f32 = v; }", false, false, true),
    ("fn f() { var v = 2147483648; let w: u32 = v; }", false, false, true),
    ("fn f() { var v = 2147483648; let w: f32 = v; }", false, false, false),
    ("fn f() { var v = vec2(2147483648, -1); let w: vec2<f32> = v; }", false, false, true),
    ("fn f() { var v = array(2147483648, 1); let w: array<u32, 2> = v; }", false, false, true),
    ("fn f(i: i32) { let v = vec2(2147483648, 1)[i]; let w: u32 = v; }", false, false, true),
    ("fn f(x: u32) { let v = 2147483648 << x; let w: u32 = v; }", false, false, true),
    ("fn f(x: bool) { let v = select(2147483648, 1, x); }", false, false, false),
    ("override c = 4294967296; fn f() { let w: f32 = c; }", false, false, true),
    -- §8.1.1: whether a constant stays one behind a `let` that has its value.
    ("fn f() { const c = 0u; let a = c; let x = 5u / c; }", false, false, false),
    ("fn f() { const c = 0u; let a = c; let x = 5u / (c + 0u); }", false, false, true),
    ("fn f() { const c = 0u; let a = c + 0u; let x = 5u / (c + 0u); }", false, false, false),
    ("const c = 0u; fn f() { let a = c; let x = 5u / (c + 0u); }", false, false, false),
    ("fn f() { const c = vec2(0u, 1u); let a = c.x; let x = 5u / (c.x + 0u); }", false, false, true),
    ("fn f() { const c = vec2(1u, 0u); let a = c.x; let x = 5u / (c.y + 0u); }", false, false, false),
    ("fn f() { const c = vec2(0u); let a = c.x; let x = 5u / (c.y + 0u); }", false, false, true),
    ("fn f() { const d = 0u; const c = vec2(d, 7u); let a = d; let x = 5u / (c.x + 0u); }", false, false, true),
    ("fn f() { const c = vec2<u32>(); let a = c.x; let x = 5u / (c.x + 0u); }", false, false, false),
    ("struct S { x: u32, y: u32 } fn f() { const c = S(0u, 0u); let a = c.x; let x = 5u / (c.x + 0u); }", false, false, true),
    ("struct S { x: u32, y: u32 } fn f() { const c = S(0u, 0u); let a = c.x; let x = 5u / (c.y + 0u); }", false, false, false),
    ("fn f() { const c = 7u; let a = c; const d = c; }", true, true, true),
    ("fn f() { const c = 7u; let a = c; const d = c + 1u; }", true, true, false),
    -- §12.15
    ("@workgroup_size(1) fn f() {}", false, false, true),
    ("@workgroup_size(nothing) fn f() {}", false, false, true),
    ("@workgroup_size(1) @workgroup_size(1) fn f() {}", false, false, false),
    -- §9.7
    ("fn f() { loop { let x = 1; } }", false, false, true),
    ("fn f() -> i32 { loop { return 1; } }", true, true, false),
    ("fn f() -> i32 { loop {} }", false, false, false),
    ("fn f() -> i32 { switch 1 { default: { break; } } }", false, false, true),
    ("fn f(y: i32) -> i32 { return y; let x = 1; }", true, true, true),
    ("fn f(y: i32) -> i32 { return y; let x = y + 1; }", true, true, false),
    -- §7.2.3
    ("@group(0) @binding(0) var t: texture_2d<f32>; fn f() { let a = t; }", true, true, true),
    ("@group(0) @binding(0) var t: texture_2d<f32>; fn f() { var a = t; }", false, false, false),
    -- §17.5: whether numbers stay without a type.
    ("fn f() { let x = distance(1, 2); }", true, true, true),
    ("fn f() { let x = modf(4294967296); }", true, true, true),
    ("const a = distance(1e200, 1.0);", true, true, false),
    ("const a = length(1e200);", true, true, true),
    ("const a = reflect(vec2(1.0, 2.0), vec2(1.0, 2.0)) * 1e200;", true, true, false),
    -- §12.15
    ("@compute @workgroup_size(16384) fn main() {}", true, true, true),
    ("@compute @workgroup_size(1, 16385) fn main() {}", true, true, false),
    -- §10.1
    ("const_assert (1 + 1) == 2;", true, true, false),
    ("const_assert ((1 + 1) == 2);", true, true, true),
    ("const_assert (vec2(1, 2)).x == 1;", true, true, false),
    -- §3.5.2
    ("const a = 0x1p-1126f;", false, true, false),
    ("const a = 0x1p-149f;", true, true, true),
    ("const a = 0x1.8p-149f;", false, false, false),
    ("const a = 0x1.000000000000001p0f;", false, true, false),
    ("const a = 0x1.0000000000001p0f;", false, false, false),
    ("const a = 0x1.00000000000001p0;", true, true, false),
    ("const a = 0x3.0000000000000001p0;", true, false, false),
    ("const a = 0x10000000000000000p0;", true, true, true),
    ("const a = 0xf0000000000000000p0;", true, false, true),
    ("const a = 0x1p1024;", false, false, false)]

/-- spec 067 FR11: of each of these modules the text and the two browsers say what their profiles say (`docs/disagreements.md` has the rows). -/
def profiles_check_as_browsers : Bool :=
  checkedOtherwise.all fun (text, byTheText, chromium, firefox) =>
    [(({} : Support), byTheText), (.chromium, chromium), (.firefox, firefox)].all fun (support, isTaken) => (createModule text support).isOk = isTaken

#guard profiles_check_as_browsers

end Shaders.Test.Wgsl.Check
