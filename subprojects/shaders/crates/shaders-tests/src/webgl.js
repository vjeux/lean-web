// The page that a browser has for the examples of GLSL (`webgl.rs`). A question is a request of `lean-web-shaders` (`compile`, `link`, `shade`), which is answered in its terms, or with null where a page cannot ask it.

const LONE_VERTEX = "#version 300 es\nvoid main(){gl_Position=vec4(gl_VertexID==1?3.0:-1.0,gl_VertexID==2?3.0:-1.0,0.0,1.0);}";
const LONE_FRAGMENT = "#version 300 es\nvoid main(){}";

let made;
const context = () => {
  made ??= document.createElement("canvas").getContext("webgl2", { antialias: false });
  if (made === null) throw new Error("no WebGL 2");
  made.getExtension("EXT_color_buffer_float");
  return made;
};

let asked = 0;
/** The text of a shader, or null where it's not the same as several strings: lines are counted in each, and a null character ends one. */
function textOf(source) {
  const parts = source.map((part) => (typeof part === "string" ? part : part.hex === undefined ? part.repeat.repeat(part.times) : null));
  if (parts.includes(null) || parts.some((part) => part.includes("\0"))) return null;
  const all = parts.join("");
  if (parts.length > 1 && /__LINE__|__FILE__/.test(all)) return null;
  // A number of so many letters is refused by a rule of WebGL (WebGL 2.0, 5.3.1), and by none of the language.
  if (/(?<![\w.])[0-9.][\w.]{1024}/.test(all)) return null;
  // What has been compiled before comes back without its warnings.
  return /#extension/.test(all) ? `${all}\n//${asked++}` : all;
}

/** A refusal, without the words of the browser: some of them are the text's. One by a rule of WebGL says nothing of the language. */
const refused = (why) => (/webgl/i.test(why) ? null : { error: "refused" });

/** A shader, or why it is none. */
function compiled(gl, stage, text) {
  const own = gl.createShader(stage === "vertex" ? gl.VERTEX_SHADER : gl.FRAGMENT_SHADER);
  gl.shaderSource(own, text);
  gl.compileShader(own);
  const log = gl.getShaderInfoLog(own) ?? "";
  const isOne = gl.getShaderParameter(own, gl.COMPILE_STATUS);
  return isOne ? { shader: own, warnings: (log.match(/WARNING.*extension/g) ?? []).length } : { why: log.replaceAll("\0", "").trim() || "no reason" };
}

/** A program, or why two shaders are none. `names` are the outputs of the vertex shader that are wanted. */
function linked(gl, vertex, fragment, names = []) {
  const program = gl.createProgram();
  gl.attachShader(program, vertex);
  gl.attachShader(program, fragment);
  if (names.length > 0) gl.transformFeedbackVaryings(program, names, gl.INTERLEAVED_ATTRIBS);
  gl.linkProgram(program);
  return gl.getProgramParameter(program, gl.LINK_STATUS) ? { program } : { why: (gl.getProgramInfoLog(program) ?? "").replaceAll("\0", "").trim() || "no reason" };
}

/** The outputs that a shader declares, in the order of their locations, each with its type and its number of elements; null if one is of a type that isn't scalars. */
function outputsOf(text) {
  const all = [];
  for (const [, location, type, name, count] of text.matchAll(/(?:layout\s*\(\s*location\s*=\s*(\d+)\s*\)\s*)?\bout\s+(?:lowp\s+|mediump\s+|highp\s+)?(\w+)\s+(\w+)\s*(?:\[\s*(\d+)\s*\])?\s*;/g)) {
    const [, kind, size] = /^(float|int|uint|vec|ivec|uvec)([234]?)$/.exec(type) ?? [];
    if (kind === undefined) return null;
    all.push({ location: Number(location ?? 0), kind: { float: "f", vec: "f", int: "i", ivec: "i", uint: "u", uvec: "u" }[kind], size: Number(size || 1), name, count: Number(count ?? 1) });
  }
  return all.sort((a, b) => a.location - b.location);
}

/** The numbers of 32 bits, as the program writes them: integers as they are, and any other number by its bits. */
const numbersIn = (bytes, kind) => Array.from(kind === "i" ? new Int32Array(bytes) : new Uint32Array(bytes));
const digitsIn = (bytes) => Array.from(new Uint32Array(bytes), (n) => n.toString(16).padStart(8, "0"));

/** Zeros for every block that a program has. */
function bindBlocks(gl, program) {
  for (let i = 0; i < gl.getProgramParameter(program, gl.ACTIVE_UNIFORM_BLOCKS); i++) {
    gl.uniformBlockBinding(program, i, i);
    gl.bindBufferBase(gl.UNIFORM_BUFFER, i, gl.createBuffer());
    gl.bufferData(gl.UNIFORM_BUFFER, gl.getActiveUniformBlockParameter(program, i, gl.UNIFORM_BLOCK_DATA_SIZE), gl.STATIC_DRAW);
  }
}

/** What a vertex shader writes for one vertex. */
function vertexAlone(gl, text, shader, request) {
  const outputs = outputsOf(text);
  if (outputs === null) return null;
  const special = [["gl_Position", "position", 4], ["gl_PointSize", "size", 1]].filter(([name]) => text.includes(name));
  const names = [...special.map(([name]) => name), ...outputs.map(({ name }) => name)];
  const { program, why } = linked(gl, shader, compiled(gl, "fragment", LONE_FRAGMENT).shader, names);
  if (program === undefined) return refused(why);
  const size = 4 * (special.reduce((sum, [, , size]) => sum + size, 0) + outputs.reduce((sum, { size, count }) => sum + size * count, 0));
  const instance = request.instance ?? 0;
  gl.useProgram(program);
  bindBlocks(gl, program);
  gl.bindBuffer(gl.TRANSFORM_FEEDBACK_BUFFER, gl.createBuffer());
  gl.bufferData(gl.TRANSFORM_FEEDBACK_BUFFER, size * (instance + 1), gl.STREAM_READ);
  gl.bindBufferBase(gl.TRANSFORM_FEEDBACK_BUFFER, 0, gl.getParameter(gl.TRANSFORM_FEEDBACK_BUFFER_BINDING));
  gl.enable(gl.RASTERIZER_DISCARD);
  gl.beginTransformFeedback(gl.POINTS);
  gl.drawArraysInstanced(gl.POINTS, request.vertex_id ?? 0, 1, instance + 1);
  gl.endTransformFeedback();
  gl.disable(gl.RASTERIZER_DISCARD);
  const bytes = new Uint8Array(size);
  gl.getBufferSubData(gl.TRANSFORM_FEEDBACK_BUFFER, size * instance, bytes);
  let at = 0;
  const next = (count) => bytes.buffer.slice(at, (at += 4 * count));
  const answer = {};
  for (const [, key, count] of special) answer[key] = count === 1 ? digitsIn(next(1))[0] : digitsIn(next(count));
  return { ...answer, out: outputs.flatMap(({ kind, size, count }) => numbersIn(next(size * count), kind)) };
}

/** A vertex shader that does the same and puts its vertex onto the one pixel. */
function drawn(text) {
  const at = text.indexOf("\n") + 1;
  return `${text.slice(0, at)}vec4 own_position;${text.slice(at).replace(/\bgl_Position\b/g, "own_position").replace(/\bvoid\s+main\b/g, "void own_main")}\nvoid main(){own_main();gl_Position=vec4(0.0,0.0,0.0,1.0);gl_PointSize=1.0;}`;
}

/** What a fragment shader writes for one fragment. */
async function fragmentOf(gl, { vertex, fragment }, shader, request) {
  const outputs = outputsOf(fragment);
  const [x, y] = request.pixel ?? [0, 0];
  if (outputs === null || (vertex !== undefined && x + y > 0)) return null;
  const own = compiled(gl, "vertex", vertex === undefined ? LONE_VERTEX : drawn(vertex));
  const { program } = own.shader === undefined ? {} : linked(gl, own.shader, shader);
  if (program === undefined) return null;
  const framebuffer = gl.createFramebuffer();
  gl.bindFramebuffer(gl.FRAMEBUFFER, framebuffer);
  const formats = { i: [gl.R32I, gl.RG32I, gl.RGBA32I, gl.RGBA32I], u: [gl.R32UI, gl.RG32UI, gl.RGBA32UI, gl.RGBA32UI], f: [gl.R32F, gl.RG32F, gl.RGBA32F, gl.RGBA32F] };
  const all = outputs.flatMap(({ location, kind, size, count }) => Array.from({ length: count }, (_, i) => ({ location: location + i, kind, size })));
  const attach = (location, format) => {
    gl.bindRenderbuffer(gl.RENDERBUFFER, gl.createRenderbuffer());
    gl.renderbufferStorage(gl.RENDERBUFFER, format, x + 1, y + 1);
    gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + location, gl.RENDERBUFFER, gl.getParameter(gl.RENDERBUFFER_BINDING));
  };
  for (const { location, kind, size } of all) attach(location, formats[kind][size - 1]);
  if (all.length === 0) attach(0, gl.RGBA8);
  const last = Math.max(0, ...all.map(({ location }) => location));
  gl.drawBuffers(Array.from({ length: last + 1 }, (_, i) => (all.length === 0 || all.some(({ location }) => location === i) ? gl.COLOR_ATTACHMENT0 + i : gl.NONE)));
  if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) return null;
  gl.viewport(0, 0, x + 1, y + 1);
  gl.depthRange(...(request.depth_range ?? [0, 1]));
  gl.frontFace(request.front === false ? gl.CW : gl.CCW);
  gl.useProgram(program);
  bindBlocks(gl, program);
  const query = gl.createQuery();
  gl.beginQuery(gl.ANY_SAMPLES_PASSED, query);
  if (vertex === undefined) gl.drawArrays(gl.TRIANGLES, 0, 3);
  else gl.drawArrays(gl.POINTS, request.vertex_id ?? 0, 1);
  gl.endQuery(gl.ANY_SAMPLES_PASSED);
  const out = all.flatMap(({ location, kind, size }) => {
    gl.readBuffer(gl.COLOR_ATTACHMENT0 + location);
    const [format, type, pixels] = { i: [gl.RGBA_INTEGER, gl.INT, new Int32Array(4)], u: [gl.RGBA_INTEGER, gl.UNSIGNED_INT, new Uint32Array(4)], f: [gl.RGBA, gl.FLOAT, new Float32Array(4)] }[kind];
    gl.readPixels(x, y, 1, 1, format, type, pixels);
    return numbersIn(pixels.buffer, kind).slice(0, size);
  });
  while (!gl.getQueryParameter(query, gl.QUERY_RESULT_AVAILABLE)) await new Promise((done) => setTimeout(done));
  gl.bindFramebuffer(gl.FRAMEBUFFER, null);
  return gl.getQueryParameter(query, gl.QUERY_RESULT) ? { out } : { discarded: true };
}

async function answered(gl, request) {
  if (request.ask === "compile") {
    const text = textOf(request.source);
    if (text === null) return null;
    const { why, warnings } = compiled(gl, request.stage, text);
    return why !== undefined ? refused(why) : { compiles: true, ...(warnings > 0 ? { warnings } : {}) };
  }
  // Where a fragment is in its pixel, and where it is in a point, no page can say as the request does; nor what an invariant output has whose name is another one in `drawn`.
  if (request.at !== undefined || request.point !== undefined) return null;
  // In WebGL a block without a layout has the layout std140, and in the language another one.
  if (request.vertex !== undefined && request.fragment !== undefined && /std140/.test(request.vertex) !== /std140/.test(request.fragment)) return null;
  const texts = {};
  const shaders = {};
  for (const stage of ["vertex", "fragment"]) {
    if (request[stage] === undefined) continue;
    texts[stage] = textOf(request[stage]);
    if (texts[stage] === null) return null;
    const { shader, why } = compiled(gl, stage, texts[stage]);
    if (shader === undefined) return refused(why);
    shaders[stage] = shader;
  }
  if (shaders.vertex !== undefined && shaders.fragment !== undefined) {
    const { why } = linked(gl, shaders.vertex, shaders.fragment);
    if (why !== undefined) return refused(why);
    if (request.ask === "link") return { links: true };
  }
  return shaders.fragment === undefined ? vertexAlone(gl, texts.vertex, shaders.vertex, request) : fragmentOf(gl, texts, shaders.fragment, request);
}

const answer = async (request) => {
  const gl = context();
  const answer = await answered(gl, request);
  // What an operation of WebGL refuses says nothing of the shader.
  const error = gl.getError();
  return error === gl.NO_ERROR ? answer : null;
};
