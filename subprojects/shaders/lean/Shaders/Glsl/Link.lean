import Shaders.Glsl.Compile

/-!
# Linking

What a vertex shader and a fragment shader have to have in common (GLSL ES 3.00 §3.1, §4.2.5, §4.3, chapters 10 and 11). The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- A type without the numbers of its structures: names, types and the names of the fields say whether two are the same in two shaders [4.2.5/8, 9; 12.10/4]. [4.2.5/6, 7] -/
inductive Shared where
  | plain (is : Ty)
  | struct (name : String) (fields : List (String × Option Precision × Shared))
  | array (of : Shared) (count : Nat)
deriving Repr, Inhabited, BEq

def Structures.shared (s : Structures) (withPrecision : Bool) : (fuel : Nat) → Ty → Shared
  | fuel + 1, .struct n name => .struct name ((((s[n]?).map (·.2)).getD []).map fun f => (f.name, if withPrecision then f.precision else none, shared s withPrecision fuel f.type))
  | fuel + 1, .array of n => .array (shared s withPrecision fuel of) n
  | _, t => .plain t

def Shader.shared (s : Shader) (withPrecision : Bool) (t : Ty) : Shared := s.structures.shared withPrecision (2 * s.structures.size + 4) t

/-- Whether a statement mentions a variable of the outermost scope [3.10.1/1; 4.3.10/15]. -/
def Shader.uses (s : Shader) (v : GlobalVariable) : Bool := s.used.contains (.global v.name)

/-- What is wrong in a program. -/
abbrev LinkError := String

/-- How many rows a type has, and how many columns each of them takes, when outputs are packed (chapter 11): a matrix takes as many rows and columns as the greater of its two numbers, and `mat2` two whole
rows [GLSL ES 3.00: 11/25, 26; 11/20 to 24, 27; 12.21/34, 37, 39]; an array has the rows of each of its elements [GLSL ES 3.00: 11/28]. -/
def footprint : Ty → Nat × Nat
  | .scalar _ => (1, 1)
  | .vec _ n => (1, n)
  | .mat c r => let n := max c r; (n, if n = 2 then 4 else n)
  | .array of n => let (rows, columns) := footprint of; (rows * n, columns)
  | _ => (0, 0)

/-- The members of structures as if they were variables [GLSL ES 3.00: 11/16, 17]. -/
def Shader.flattened (s : Shader) : (fuel : Nat) → Ty → List Ty
  | fuel + 1, .struct n _ => (((s.structures[n]?).map (·.2)).getD []).flatMap fun f => flattened s fuel f.type
  | _, t => [t]

/-- The registers, each with which of its four components are taken, and whether what is in it is flat [GLSL ES 3.00: 11/14, 15, 59; 11/2]. -/
abbrev Registers := Array (List Bool × Option Bool)

/-- Whether a rectangle is free, in rows that are flat or not as it is [GLSL ES 3.00: 11/18, 59]. -/
private def isFree (r : Registers) (isFlat : Bool) (row column rows columns : Nat) : Bool := (List.range rows).all fun i => match r[row + i]? with
  | some (taken, kind) => kind.all (· = isFlat) && (List.range columns).all fun j => column + j < 4 && !(taken.getD (column + j) true)
  | none => false

private def fill (r : Registers) (isFlat : Bool) (row column rows columns : Nat) : Registers := (List.range rows).foldl (init := r) fun r i =>
  r.modify (row + i) fun (taken, _) => (taken.zipIdx.map fun (is, j) => is || column ≤ j && j < column + columns, some isFlat)

/-- The order in which types are packed [GLSL ES 3.00: 11/29 to 47; 11/67]: `mat4`, `mat2`, `vec4`, `mat3`, `vec3`, `vec2` and scalars, for each the longest arrays first [GLSL ES 3.00: 11/44, 45, 54], and flat
ones before the others [GLSL ES 3.00: 11/58]. -/
private def order (t : Ty) (isFlat : Bool) : Nat × Int × Nat :=
  let (of, count) : Ty × Nat := match t with | .array of n => (of, n) | t => (t, 1)
  let kind : Nat := match of with
    | .mat c r => if max c r = 4 then 0 else if max c r = 2 then 1 else 3
    | .vec _ 4 => 2
    | .vec _ 3 => 4
    | .vec _ 2 => 5
    | _ => 6
  (kind, -(count : Int), if isFlat then 0 else 1)

/-- Whether variables fit into so many registers by the algorithm of chapter 11, one after the other and without going back [GLSL ES 3.00: 11/13, 18, 19, 62, 63; 11/7, 60, 61; 12.21/12; 11/85, 86].
Three and four components and matrices go to the first column, two to the first column or else to the last rows where they fit [GLSL ES 3.00: 11/48 to 52], and one goes into the column that leaves the
least room [GLSL ES 3.00: 11/53 to 57]. -/
def fits (count : Nat) (all : List (Ty × Bool)) : Bool :=
  let sorted := all.mergeSort fun (t, f) (u, g) => let (a, b) := (order t f, order u g); a.1 < b.1 || a.1 = b.1 && (a.2.1 < b.2.1 || a.2.1 = b.2.1 && a.2.2 ≤ b.2.2)
  let start : Registers := Array.replicate count (List.replicate 4 false, none)
  let put (r : Registers) (one : Ty × Bool) : Option Registers := do
    let (t, isFlat) := one
    let (rows, columns) := footprint t
    let free (row column : Nat) : Bool := isFree r isFlat row column rows columns
    let down := List.range count
    let place ← match columns with
      | 1 =>
        -- For each column the lowest row where it fits, and the room that is left in that column.
        let isEmpty (row column : Nat) : Bool := match r[row]? with
          | some (taken, _) => !(taken.getD column true)
          | none => false
        let all : List (Nat × Nat × Nat) := (List.range 4).filterMap fun column => (down.find? (free · column)).map fun row => ((down.filter (isEmpty · column)).length, row, column)
        let least : Option (Nat × Nat × Nat) := all.foldl (init := none) fun best one => match best with
          | some b => if one.1 < b.1 then some one else some b
          | none => some one
        least.map (·.2)
      | 2 => ((down.find? (free · 0)).map (·, 0)).or (down.reverse.findSome? fun row => ((List.range 3).find? (free row ·)).map (row, ·))
      | _ => (down.find? (free · 0)).map (·, 0)
    return fill r isFlat place.1 place.2 rows columns
  (sorted.foldlM put start).isSome

/-- How many vectors of four components uniforms take: each scalar and vector one, a matrix one for each column. -/
def vectorsOf : Ty → Nat
  | .mat c _ => c
  | .array of n => n * vectorsOf of
  | .sampler .. | .void => 0
  | _ => 1

/-- The limits of linking that the built-in constants say [7.3/4]. -/
def limitOf (own : Implementation) (v : Version) (name : String) : Nat := ((own.limits.lookup name).or ((v.builtIns.find? (·.name = name)).bind (·.value))).getD 0 |>.toNat

/-- What each shader has to have by itself. -/
def checkShader (own : Implementation) (s : Shader) : Except LinkError Unit := do
  -- [6.1/39; 10.4/7]
  if !(s.routines.any fun f => f.signature = ("main", []) ∧ f.body.isSome) then throw "there is no main"
  -- Uniforms that are used, all together [4.3.5/7 to 9; 10.4/3; 12.21/16].
  let uniforms := s.variables.filter fun v => v.storage = .uniform ∧ s.uses v
  let used := ((uniforms.flatMap fun v => s.flattened (s.structures.size + 1) v.type).map vectorsOf).sum
  let most := limitOf own s.version (if s.stage = .vertex then "gl_MaxVertexUniformVectors" else "gl_MaxFragmentUniformVectors")
  if used > most then throw s!"{used} vectors of uniforms, and {most} are there"
  -- Uniform blocks that are used [4.3.7/59, 60]: each element of an array is one.
  let blocks := s.blocks.filter fun b => s.used.any fun | .member block _ => block = b.name || (b.name ++ "[").isPrefixOf block | _ => false
  let count := (blocks.map fun b => b.count.getD 1).sum
  if count > ((own.limits.lookup "MAX_UNIFORM_BLOCKS").getD 12).toNat then throw "too many uniform blocks"
  match s.stage with
  | .vertex =>
    -- A location for each column of a matrix and for any other input [4.3.4/20, 23 to 25; 10.4/2; 12.21/14, 15], where a statement mentions it [4.3.4/21, 22].
    let inputs := s.variables.filter fun v => v.storage = .input ∧ !v.isBuiltIn
    let size (v : GlobalVariable) : Nat := match v.type with | .mat c _ => c | _ => 1
    let most := limitOf own s.version "gl_MaxVertexAttribs"
    -- All browsers refuse more attributes than that also where no statement mentions them (`DIFFERENCES.md`).
    if inputs.length > most ∨ ((inputs.filter s.uses).map size).sum > most then throw s!"there are {most} locations for attributes"
    -- No location is there twice, used or not [4.3.8.1/12; 12.46/19, 26].
    let taken := inputs.flatMap fun v => match v.location with | some n => (List.range (size v)).map (n + ·) | none => []
    if taken.eraseDups.length ≠ taken.length then throw "two attributes have one location"
    if taken.any (most ≤ ·) then throw s!"there are {most} locations for attributes"
  | .fragment => return

/-- What two shaders are linked with [3.1/38, 39; 2.3/1; 1.2/3; 1.3/10; 2.3/2]. [3.1/40; 4.2.1/10, 11; 4.3.7/27 to 30, 37; 4.3.10/5 to 14] -/
def link (own : Implementation) (vertex fragment : Shader) : Except LinkError Unit := do
  -- [1.5/7; 3.4/8]
  if vertex.version ≠ fragment.version then throw "the shaders have different versions"
  checkShader own vertex
  checkShader own fragment
  -- The uniforms of both share one name space, and storage [4.2.5/2 to 5; 4.3.5/10 to 12; 4.5.3/30; 10.4/1; 12.5/55]; attributes and uniforms of the other shader do not meet [12.47/16].
  for v in vertex.variables.filter (·.storage = .uniform) do
    if let some u := fragment.variables.find? fun u => u.storage = .uniform ∧ u.name = v.name then
      if vertex.shared true v.type != fragment.shared true u.type ∨ v.precision ≠ u.precision then throw s!"the uniform {v.name} has two types"
  -- The members of a block without a name of its instance have global names [4.3.7/38], which are of the same name space.
  let members (s : Shader) : List (String × String) := (s.blocks.filter (·.instance_.isNone)).flatMap fun b => b.members.map fun (f, _) => (f.name, b.name)
  let uniforms (s : Shader) : List String := (s.variables.filter (·.storage = .uniform)).map (·.name)
  for (name, block) in members vertex do
    if (uniforms fragment).contains name ∨ (members fragment).any fun (other, own) => other = name ∧ own ≠ block then throw s!"{name} is in two places"
  for (name, _) in members fragment do if (uniforms vertex).contains name then throw s!"{name} is in two places"
  -- Blocks of one name have the same members with the same layout [4.3.7/32, 35], as many elements [4.3.7/36], and both an instance name or none [4.3.7/45], which can be different ones [4.3.7/46].
  for b in vertex.blocks do
    if let some c := fragment.blocks.find? (·.name = b.name) then
      let members (s : Shader) (b : Block) := b.members.map fun (f, isRowMajor) => (f.name, f.precision, s.shared true f.type, isRowMajor)
      if members vertex b != members fragment c ∨ b.layout.packing ≠ c.layout.packing then throw s!"the block {b.name} is not the same in both shaders"
      if b.count ≠ c.count then throw s!"the block {b.name} has two sizes"
      if b.instance_.isSome ≠ c.instance_.isSome then throw s!"only one of two blocks {b.name} has an instance"
  let outputs := vertex.variables.filter fun v => v.storage = .output ∧ !v.isBuiltIn
  let inputs := fragment.variables.filter fun v => v.storage = .input ∧ !v.isBuiltIn
  for v in inputs do match outputs.find? (·.name = v.name) with
    -- Of an input that a statement reads there is an output [4.3.4/6; 4.3.6/6; 4.3.10/3, 4, 8; 10.4/5; 12.15/12; 12.15/9, 11].
    | none => if fragment.uses v then throw s!"nothing gives the input {v.name}"
    -- The types are the same [4.3.10/1; 10.4/6], and whether they are flat [4.3.4/40; 4.3.9/14], but not the precisions [4.3.10/2, 16; 12.5/61] and not `invariant` [4.6.1/11]. By the text `centroid`
    -- has to be there in both
    -- or in none; no browser asks for it (`DIFFERENCES.md`).
    | some o =>
      if vertex.shared false o.type != fragment.shared false v.type then throw s!"{v.name} has another type in the vertex shader"
      if o.interpolation.isFlat ≠ v.interpolation.isFlat then throw s!"{v.name} is interpolated otherwise in the vertex shader"
  -- Both have room for their variables, each by itself and as far as statements mention them [GLSL ES 3.00: 11/9 to 13; 1.5/16; 10.4/2; 11/1; 12.21/21, 25].
  let packed (s : Shader) (all : List GlobalVariable) := all.flatMap fun v => (s.flattened (s.structures.size + 1) v.type).map (·, v.interpolation.isFlat)
  let special := fragment.variables.filterMap fun v => if v.isBuiltIn ∧ fragment.uses v then match v.name with
      | "gl_FragCoord" => some (Ty.vec .float 4, false)
      | "gl_PointCoord" => some (.vec .float 2, false)
      | "gl_FrontFacing" => some (.scalar .bool, true)
      | _ => none
    else none
  if !fits (limitOf own vertex.version "gl_MaxVertexOutputVectors") (packed vertex (outputs.filter vertex.uses)) then throw "too many outputs of the vertex shader"
  if !fits (limitOf own vertex.version "gl_MaxFragmentInputVectors") (special ++ packed fragment (inputs.filter fragment.uses)) then throw "too many inputs of the fragment shader"

end Shaders.Glsl
