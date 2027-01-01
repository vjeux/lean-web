import Shaders.Render.Gl

/-!
# Tests of GLSL ES

Small shaders of both versions whose errors, names, layouts and pixels are known from the texts. Khronos's own shaders are the suite `shaders/glsl`.
-/

namespace Shaders.Test.Glsl

open Shaders.Wgsl Shaders.Render Shaders.Glsl Raster.Real

/-- The tokens of a source behind the preprocessor, or the number of what is wrong with it. -/
private def read (source : String) (extensions : List String := []) : List String :=
  match (do
    let (version, all) ← tokensOf source
    let p ← preprocess { version, kind := .fragment, extensions } all
    return p.tokens.map (·.text) : Checked (List String)) with
  | .ok all => all
  | .error p => match p.why with | .error number _ => [number, toString p.line] | .unsupported what => [what]

/-- spec 067 FR4: comments, lines that go on, macros with and without arguments, and conditions, as §3.4 to §3.6 of GLSL ES 3.00 and §3.4 to §3.5 of GLSL ES 1.00 have them. -/
def sources_are_preprocessed : Bool :=
  read "a /* b\n c */ d // e\n f" = ["a", "d", "f"] ∧
  read "#version 300 es\n#define TWICE(x) x + x\n#define ONE 1\nTWICE(ONE) ONES" = ["1", "+", "1", "ONES"] ∧
  read "#define f(x) f(x + 1)\nf(f(2))" = ["f", "(", "f", "(", "2", "+", "1", ")", "+", "1", ")"] ∧
  read "#if defined GL_ES && __VERSION__ == 100\nold\n#elif 1 / 0\nnew\n#else\nother\n#endif\n__LINE__" = ["old", "8"] ∧
  read "#line 20\n__LINE__" = ["20"] ∧ read "#ifdef OES_a\nyes\n#else\nno\n#endif" ["OES_a"] = ["yes"] ∧ read "#ifdef OES_a\nyes\n#else\nno\n#endif" = ["no"]

#guard sources_are_preprocessed

/-- spec 067 FR4: what the preprocessor refuses, with the numbers of §10.1 of GLSL ES 3.00. -/
def wrong_directives_are_refused : Bool :=
  read "#if 1\na" = ["P0001", "1"] ∧ read "\n#error no" = ["P0002", "2"] ∧ read "#extension all : require" = ["P0003", "1"] ∧ read "#if A\n#endif" = ["P0008", "1"] ∧
  read "#define a 1\n#define a 2" = ["P0001", "2"] ∧ read "#define GL_a 1" = ["P0001", "1"] ∧ read "#undef __LINE__" = ["P0001", "1"] ∧ read "#line 1 2 3" = ["P0006", "1"] ∧
  read "#what" = ["P0001", "1"] ∧ read "a /* b" = ["P0001", "1"]

/-- What is wrong with a shader, or nothing. -/
private def errorOf (source : String) (kind : ShaderKind := .fragment) (isNew : Bool := true) (extensions : List String := []) : String := match compile { kind, isNew, extensions } source with
  | .ok _ => ""
  | .error p => match p.why with | .error number _ => number | .unsupported what => what

private def old (body : String) : String := errorOf s!"precision mediump float;\n{body}"
private def new (body : String) : String := errorOf s!"#version 300 es\nprecision mediump float;\nout vec4 c;\n{body}"

/-- spec 067 FR4: the errors of both versions, with the numbers of §10 of GLSL ES 3.00 and §11 of GLSL ES 1.00. -/
def errors_have_their_numbers : Bool :=
  old "void main() { float a = 1; }" = "S0001" ∧ old "void main() { int a = 1 + 1.0; }" = "S0001" ∧ new "void main() { c = mat4(1.0) * vec3(1.0); }" = "S0004" ∧
  old "void main() { if (1) {} }" = "S0003" ∧ old "void main() { a = 1; }" = "G0002" ∧ new "void main() { c = vec4(1.0, 1.0); }" = "S0009" ∧ new "void main() { vec2 a = vec2(c, 1.0); }" = "S0008" ∧
  new "void main() { int a = 1; int a = 2; }" = "S0022" ∧ new "void main() { vec2 a = vec2(1.0).xyz; }" = "S0026" ∧ new "void main() { const int a = 1; a = 2; }" = "S0027" ∧
  new "void main() { int a[2]; a[2] = 1; }" = "S0020" ∧ new "void main() { int a = 1 % 0; }" = "" ∧ errorOf "void main() { float a; }" = "S0032" ∧ errorOf "varying float a; void main() { }" = "S0032" ∧
  new "int f() { return 1.0; } void main() { }" = "S0001" ∧ new "int f() { return; } void main() { }" = "S0038" ∧ new "void f() { return 1; } void main() { }" = "S0039" ∧ new "void main() { f(); }" = "G0002" ∧
  new "int f(int a); void main() { f(1); }" ≠ "" ∧ new "void f() { f(); } void main() { f(); }" = "S0053" ∧ new "void main() { c.xx = vec2(1.0); }" = "S0037" ∧ new "void main() { c.xg = vec2(1.0); }" = "S0025"

/-- spec 067 FR4: what only one of the two versions has, and what WebGL has beside both. -/
def versions_differ : Bool :=
  old "uniform sampler2D t; void main() { gl_FragColor = texture2D(t, vec2(0.0)); }" = "" ∧ new "uniform sampler2D t; void main() { c = texture(t, vec2(0.0)); }" = "" ∧
  new "uniform sampler2D t; void main() { c = texture2D(t, vec2(0.0)); }" ≠ "" ∧ old "void main() { int a = 1 % 2; }" ≠ "" ∧ new "void main() { int a = 1 % 2; }" = "" ∧
  old "void main() { int n = 2; while (n > 1) { n--; } }" ≠ "" ∧ new "void main() { int n = 2; while (n > 1) { n--; } }" = "" ∧
  old "void main() { gl_FragDepthEXT = 1.0; }" = "G0002" ∧ errorOf "#extension GL_EXT_frag_depth : enable\nvoid main() { gl_FragDepthEXT = 1.0; }" .fragment true ["GL_EXT_frag_depth"] = "" ∧
  errorOf s!"void main() \{ highp float {"".pushn 'a' 257}; }" .fragment false = "G0004" ∧ old "void main() { float a__b; }" = "" ∧ errorOf "#version 300 es\nvoid main() { }" .vertex false = "P0007"

private def linkOf (vertex fragment : String) (options : LinkOptions := { isNew := true }) : Except Why Executable :=
  match compile { kind := .vertex, isNew := true } vertex, compile { kind := .fragment, isNew := true } fragment with
  | .ok v, .ok f => link options v f
  | .error p, _ | _, .error p => .error p.why

private def linkError (vertex fragment : String) (options : LinkOptions := { isNew := true }) : String := match linkOf vertex fragment options with
  | .ok _ => ""
  | .error (.error number _) => number
  | .error (.unsupported what) => what

private def frag (body : String) : String := s!"#version 300 es\nprecision highp float;\n{body}"

/-- spec 067 FR4: two shaders are linked if what they share is the same, and as much as there is room for. -/
def programs_are_linked : Bool :=
  let plain := "void main() { gl_Position = vec4(0.0); }"
  linkError s!"varying vec2 a; {plain}" "precision highp float; varying vec2 a; void main() { gl_FragColor = vec4(a, a); }" = "" ∧
  linkError s!"varying vec3 a; {plain}" "precision highp float; varying vec2 a; void main() { gl_FragColor = vec4(a, a); }" = "L0008" ∧
  linkError plain "precision highp float; varying vec2 a; void main() { gl_FragColor = vec4(a, a); }" = "L0007" ∧
  linkError s!"uniform vec2 a; {plain}" "precision mediump float; uniform vec2 a; void main() { gl_FragColor = vec4(a, a); }" = "L0001" ∧
  linkError s!"#version 300 es\n{plain}" "precision mediump float; void main() { }" = "L0000" ∧
  linkError "attribute vec4 a; attribute mat4 b; void main() { gl_Position = b * a; }" "void main() { }" { isNew := true, bindings := [("a", 1), ("b", 0)] } = "L0000" ∧
  linkError "attribute vec4 a; attribute mat4 b; void main() { gl_Position = b * a; }" "void main() { }" { isNew := true, bindings := [("a", 4), ("b", 0)] } = ""

/-- spec 067 FR4: the variables of the example in Appendix A §7 of GLSL ES 1.00 fill eight registers, in whatever order they are declared, and seven aren't enough. -/
def variables_fit_their_registers : Bool :=
  let all : List (GlslType × Nat) := [(.vec 4 .f32, 1), (.mat 3 3, 1), (.vec 2 .f32, 3), (.vec 2 .f32, 2), (.vec 2 .f32, 1), (.scalar .f32, 3), (.scalar .f32, 2), (.scalar .f32, 1)]
  let packed := all.map fun (t, n) => packedOf t n false
  fits 8 packed ∧ fits 8 packed.reverse ∧ fits 7 packed = false

/-- spec 067 FR4: every member of a block is where the rules of std140 (OpenGL ES 3.0, §2.12.6.4) put it, and has the name that §2.12.6 gives it. -/
def blocks_have_their_layout : Bool :=
  let source := "#version 300 es\nstruct S { int f; bvec3 g; }; layout(std140) uniform B { float a; vec2 b; vec3 c; S d; float e[2]; layout(row_major) mat2x3 m; S s[2]; } b; "
  match linkOf (source ++ "void main() { gl_Position = vec4(b.a); }") (frag "out vec4 c; void main() { c = vec4(0.0); }") with
  | .error _ => false
  | .ok e => e.uniforms.toList.map (fun u => (u.name, u.offset)) = [("B.a", 0), ("B.b", 8), ("B.c", 16), ("B.d.f", 32), ("B.d.g", 48), ("B.e[0]", 64), ("B.m", 96), ("B.s[0].f", 144), ("B.s[0].g", 160),
      ("B.s[1].f", 176), ("B.s[1].g", 192)] ∧ e.blocks.toList.map (fun b => (b.name, b.size)) = [("B", 208)] ∧
    e.uniforms.toList.filterMap (fun u => if u.isArray then some (u.size, u.arrayStride) else none) = [(2, 16)] ∧
    e.uniforms.toList.filterMap (fun u => if u.isRowMajor then some (u.name, u.matrixStride) else none) = [("B.m", 16)]

/-- The color that a pair of shaders gives the pixels of an image, in 255ths, if all have the same. -/
private def colorOf (vertex fragment : String) (uniforms : List (String × List Dyadic) := []) : List Nat := match linkOf vertex fragment with
  | .error w => [match w with | .error number _ => number.length | .unsupported _ => 1000]
  | .ok e =>
    let values := uniforms.foldl (init := e.initial) fun values (name, all) => match e.uniform? name with
      | some (i, element) => match e.uniforms[i]? with | some u => values.set u element (valueOf u.type (all.map .ofFloat)) | none => values
      | none => values
    let input (x y : Int) : Input := { builtins := [(.vertex_index, .scalar .u32 (.ofInt 0))], located := [(0, .vec .f32 [.ofFloat (x : Dyadic), .ofFloat (y : Dyadic), .ofFloat 0, .ofFloat 1])] }
    let layout := TexelFormatLayout.ofFormat .rgba8unorm
    let image : Image := { layout, levels := #[{ size := (2, 2, 1), texels := .replicate 4 (layout.write (List.replicate 4 (.ofFloat 0))) }] }
    let state : Gl.DrawState := { viewport := { width := 2, height := 2 }, scissor := ((0, 0), (2, 2)), targets := [some {}] }
    let o := Gl.draw state (vertexStage e values) (fragmentStage e values 1) .triangles [[0, 1, 2]] [input (-1) (-1), input 3 (-1), input (-1) 3] [] { colors := [some { image }] }
    match o.stopped, ((o.attachments.colors.head?.join.bind fun a => a.image.levels[0]?).map (·.texels.toList)).map (·.map fun t => (layout.codes t).map (·.value.toNat)) with
    | none, some (first :: rest) => if rest.all (· = first) then first else []
    | _, _ => [999]

private def pass : String := "attribute vec4 p; void main() { gl_Position = p; }"
private def newPass : String := "#version 300 es\nin vec4 p; void main() { gl_Position = p; }"

/-- spec 067 FR4: what is done inside of an expression happens in the order of §5.9 and §6: the left operand first, arguments before the call, and results behind it. -/
def effects_keep_their_order : Bool :=
  colorOf newPass (frag "out vec4 c; int n = 0; int f() { return ++n; }
    void main() { int a = f() * 10 + f(); int i = 0; int b[3]; b[i++] = i; b[i++] = i; c = vec4(float(a), float(b[0]), float(b[1]), 255.0) / 255.0; }") = [12, 1, 2, 255] ∧
  colorOf newPass (frag "out vec4 c; void f(int a, inout int b, out int d) { b += a; a = 100; d = a; }
    void main() { int x = 1, y = 2, z; f(x, y, z); bool t = false && ++x > 0 || ++x > 0; c = vec4(float(x), float(y), float(z), 255.0) / 255.0; }") = [2, 3, 100, 255]

/-- spec 067 FR4: loops, `switch` with cases that go on, uniforms, and a structure with arrays give the pixels that they have to. -/
def programs_run : Bool :=
  colorOf pass "precision highp float; uniform float u[2];
    void main() { float s = 0.0; for (int i = 0; i < 5; i++) { if (i == 3) break; if (i == 1) continue; s += float(i); } gl_FragColor = vec4(s, u[0], u[1], 255.0) / 255.0; }"
    [("u[0]", [7]), ("u[1]", [9])] = [2, 7, 9, 255] ∧
  colorOf newPass (frag "out vec4 c; struct S { int a[2]; vec2 b; }; int f(int n) { switch (n) { case 0: n += 1; case 1: n += 10; break; default: n = 50; } return n; }
    void main() { S s = S(int[2](f(0), f(1)), vec2(1.5)); S t = s; t.a[0]++; c = vec4(float(t.a[0]), float(s.a[1]), float(f(7)), s == t ? 0.0 : 255.0) / 255.0; }") = [12, 11, 50, 255]

/-- spec 067 FR4: the loops of GLSL ES 1.00 are those of its Appendix A, which WebGL 1.0 asks for (§4.3), and an index that it restricts is refused. -/
def loops_are_restricted : Bool :=
  old "void main() { for (int i = 0; i < 4; i++) { } }" = "" ∧ old "void main() { int n = 4; for (int i = 0; i < n; i++) { } }" ≠ "" ∧ old "void main() { for (int i = 0; i < 4; i++) { i = 2; } }" ≠ "" ∧
  old "uniform sampler2D t[2]; uniform int n; void main() { gl_FragColor = texture2D(t[n], vec2(0.0)); }" ≠ "" ∧
  old "uniform sampler2D t[2]; void main() { for (int i = 0; i < 2; i++) { gl_FragColor += texture2D(t[i], vec2(0.0)); } }" = ""

#guard wrong_directives_are_refused
#guard errors_have_their_numbers
#guard versions_differ
#guard programs_are_linked
#guard variables_fit_their_registers
#guard blocks_have_their_layout
#guard effects_keep_their_order
#guard programs_run
#guard loops_are_restricted

end Shaders.Test.Glsl
