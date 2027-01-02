import Shaders.Gles.Sample

/-!
# The commands of OpenGL ES

What is kept from one command to the next, and what those do that are about errors, buffer objects, textures and samplers (OpenGL ES 3.0, §2.5, §2.10, §3.7 to §3.8, §6.1). A number in brackets is that of a sentence of
OpenGL ES 3.0. The text writes `INVALID_ENUM` and the like without `GL_` in front, and so it is here.
-/

namespace Shaders.Gles

open Raster.Real
open Shaders.Wgsl (Approx)

/-- An argument of a command, or what one answers. -/
inductive Value where
  | enum (name : Enumerant)
  | int (n : Int)
  | float (x : Dyadic)
  | bool (b : Bool)
  /-- A pointer: none, or what the memory has there. -/
  | pointer (to : Option ByteArray)
  /-- Names that the command gets through a pointer. -/
  | names (all : List Nat)
deriving Inhabited

/-- What an implementation chooses. All numbers that are kept or worked out have at least 32 bits [2.1.1/5]. -/
structure Implementation where
  /-- The numbers of §6.2 that it may have greater ones for. -/
  limits : List (Enumerant × Int) := [
    ("MAX_TEXTURE_SIZE", 2048), ("MAX_3D_TEXTURE_SIZE", 256), ("MAX_ARRAY_TEXTURE_LAYERS", 256), ("MAX_CUBE_MAP_TEXTURE_SIZE", 2048), ("MAX_COMBINED_TEXTURE_IMAGE_UNITS", 32),
    ("MAX_UNIFORM_BUFFER_BINDINGS", 24), ("MAX_TRANSFORM_FEEDBACK_SEPARATE_ATTRIBS", 4), ("UNIFORM_BUFFER_OFFSET_ALIGNMENT", 256),
    ("NUM_COMPRESSED_TEXTURE_FORMATS", 10), ("MIN_PROGRAM_TEXEL_OFFSET", -8), ("MAX_PROGRAM_TEXEL_OFFSET", 7)]
  /-- How many bits the components of a texture have. -/
  allocation : Allocation := .atLeast
deriving Inhabited

def Implementation.limit (own : Implementation) (name : Enumerant) : Int := (own.limits.lookup name).getD 0

/-- A buffer object [2.10.1/8, 18 to 22; 2.10.8/5]. -/
structure Buffer where
  data : Bytes := {}
  usage : Enumerant := "STATIC_DRAW"
deriving Inhabited

/-- What is bound to a texture unit [3.8/20; 3.8.1/3]. -/
structure Unit' where
  textures : List (Enumerant × Nat) := []
  sampler : Nat := 0
deriving Inhabited

/-- The targets of textures [3.8/11; 3.8.1/3, 4, 10, 11]. -/
def textureTargets : List Enumerant := ["TEXTURE_2D", "TEXTURE_3D", "TEXTURE_2D_ARRAY", "TEXTURE_CUBE_MAP"]

/-- The state of a context, which a command changes before the next one begins, with the data as they are at that moment [2.1/6, 7, 13, 15 to 19, 28]. -/
structure State where
  own : Implementation := {}
  /-- The errors that happened and were not asked for, the first one first [2.5/7, 8, 15]. -/
  errors : List Enumerant := []
  /-- Whether one of several has been asked for: how many of them have a flag of their own is the implementation's [2.5/11, 14]. -/
  isLate : Bool := false
  /-- The names that are in use for each kind of object, whether there is an object already or not [2.10/4, 8; 3.8.1/2, 8; 3.8.2/10]. -/
  bufferNames : List Nat := []
  buffers : Std.HashMap Nat Buffer := {}
  /-- What is bound to each target; 0 at first [2.10.1/16; 2.10.8/1, 4]. -/
  bound : List (Enumerant × Nat) := []
  /-- The same for the targets with an index, each with its offset and its size if it is only a part [2.10.1.1/6; 2.10.8/2]. -/
  indexed : List ((Enumerant × Nat) × Nat × Int × Option Int) := []
  pixels : PixelStore := .initial
  active : Nat := 0
  units : Std.HashMap Nat Unit' := {}
  textureNames : List Nat := []
  textures : Std.HashMap Nat Texture := {}
  /-- The texture object that has the name 0 for each target [3.8.1/2, 3, 28]. -/
  defaults : List (Enumerant × Texture) := textureTargets.map fun t => (t, { target := t })
  samplers : Std.HashMap Nat Parameters := {}
deriving Inhabited

/-- A command that runs: it ends with an error, and then nothing has changed [2.5/16 to 23], or with what it answers. -/
abbrev Command (α : Type) := StateT State (Except Enumerant) α

def fail {α : Type} (e : Enumerant) : Command α := throw e
def require (e : Enumerant) (p : Bool) : Command Unit := if p then pure () else throw e

namespace State

def limit (s : State) (name : Enumerant) : Nat := (s.own.limit name).toNat

/-- The name that is bound to a target of buffers. -/
def buffer (s : State) (target : Enumerant) : Nat := (s.bound.lookup target).getD 0

def unit (s : State) : Unit' := (s.units[s.active]?).getD {}

/-- The texture that is bound to a target of a unit, by its name. -/
def textureAt (s : State) (unit : Nat) (target : Enumerant) : Nat × Texture :=
  let name := ((((s.units[unit]?).getD {}).textures).lookup target).getD 0
  (name, if name = 0 then (s.defaults.lookup target).getD default else (s.textures[name]?).getD { target })

/-- Bind a name to a key of a list, where there is at most one. -/
def put {α β : Type} [BEq α] (all : List (α × β)) (key : α) (b : β) : List (α × β) := (key, b) :: all.filter fun (own, _) => !(own == key)

/-- The state with another texture under a name. -/
def withTexture (s : State) (target : Enumerant) (name : Nat) (t : Texture) : State :=
  if name = 0 then { s with defaults := put s.defaults target t } else { s with textures := s.textures.insert name t }

end State

/-- Whether the next answer of `GetError` can be another one: where several happened, one flag can be for the first alone, and several are asked for in any order [2.5/8, 11 to 13]. -/
def State.hasOpenError (s : State) : Bool := s.isLate || s.errors.any (· ≠ s.errors.headD "")

/-- Names that are not in use [2.10/7; 3.8.1/7; 3.8.2/8]. -/
private def unused (used : List Nat) (count : Nat) : List Nat := ((List.range (used.length + count + 1)).filter fun n => n ≠ 0 ∧ n ∉ used).take count

/-! ## Arguments -/

/-- The arguments of a command by the names that the text gives to its parameters. -/
abbrev Arguments := List (String × Value)

namespace Arguments
def int (a : Arguments) (name : String) : Int := match a.lookup name with | some (.int n) => n | some (.float x) => roundEven x | _ => 0
def nat (a : Arguments) (name : String) : Nat := (a.int name).toNat
def enum (a : Arguments) (name : String) : Enumerant := match a.lookup name with | some (.enum e) => e | some (.int 0) => "NONE" | some (.int n) => toString n | _ => ""
def names (a : Arguments) (name : String) : List Nat := match a.lookup name with | some (.names all) => all | _ => []
end Arguments

/-! ## Buffer objects (§2.10) -/

def isBufferTarget (target : Enumerant) : Bool := target ∈ Gen.bufferTargets

/-- The buffer object of a target; there is none for the name 0 [2.10.1/12, 17; 2.10.5/7]. -/
private def boundBuffer (target : Enumerant) : Command (Nat × Buffer) := do
  require "INVALID_ENUM" (isBufferTarget target)
  let s ← get
  let name := s.buffer target
  require "INVALID_OPERATION" (name ≠ 0)
  return (name, (s.buffers[name]?).getD {})

/-- Bind a buffer object, which is made if there is none of that name [2.10.1/1 to 11, 13; 2.10.7/3, 4]. -/
private def bindBuffer (target : Enumerant) (name : Nat) : Command Unit := do
  require "INVALID_ENUM" (isBufferTarget target)
  modify fun s => { s with
    bound := State.put s.bound target name
    bufferNames := if name = 0 ∨ name ∈ s.bufferNames then s.bufferNames else name :: s.bufferNames
    buffers := if name = 0 ∨ s.buffers.contains name then s.buffers else s.buffers.insert name {} }

/-- Bind a buffer object, or a part of it, to the place with an index and to the target itself [2.10.1.1/1 to 15]. Where the part may begin is said for each target [2.12.6.5/2 to 4; 2.15.2/22, 23]. -/
private def bindIndexed (target : Enumerant) (index name : Nat) (part : Option (Int × Int)) : Command Unit := do
  require "INVALID_ENUM" (target = "TRANSFORM_FEEDBACK_BUFFER" ∨ target = "UNIFORM_BUFFER")
  let s ← get
  require "INVALID_VALUE" (index < s.limit (if target = "UNIFORM_BUFFER" then "MAX_UNIFORM_BUFFER_BINDINGS" else "MAX_TRANSFORM_FEEDBACK_SEPARATE_ATTRIBS"))
  if let some (offset, size) := part then
    if name ≠ 0 then
      let step : Int := if target = "UNIFORM_BUFFER" then s.own.limit "UNIFORM_BUFFER_OFFSET_ALIGNMENT" else 4
      require "INVALID_VALUE" (0 < size ∧ 0 ≤ offset ∧ offset % step = 0 ∧ (target = "UNIFORM_BUFFER" ∨ size % 4 = 0))
  bindBuffer target name
  modify fun s => { s with indexed := State.put s.indexed (target, index) (name, (part.map (·.1)).getD 0, part.map (·.2)) }

/-- Delete some: their names are unused again, and what was bound to one is bound to 0. Names that nobody uses do nothing [2.10/9 to 12, 14, 15; 2.10.1/14]. -/
private def deleteBuffers (names : List Nat) : Command Unit := modify fun s =>
  let names := names.filter (· ≠ 0)
  { s with
    bufferNames := s.bufferNames.filter (· ∉ names), buffers := names.foldl (·.erase ·) s.buffers
    bound := s.bound.map fun (t, n) => (t, if n ∈ names then 0 else n)
    indexed := s.indexed.map fun (k, n, rest) => (k, if n ∈ names then 0 else n, rest) }

/-- The usages of table 2.7 [2.10.2/7 to 11, 17 to 24]. -/
def usages : List Enumerant := ((Gen.bufferParameters.find? (·.name = "BUFFER_USAGE")).map (·.legal)).getD []

private def bytesAt : Option Value → Option ByteArray
  | some (.pointer b) => b
  | _ => none

/-- A new data store [2.10.2/1 to 6, 12 to 16, 25]. -/
private def bufferData (a : Arguments) : Command Unit := do
  let (name, _) ← boundBuffer (a.enum "target")
  require "INVALID_ENUM" (a.enum "usage" ∈ usages)
  let size := a.nat "size"
  let data := match bytesAt (a.lookup "data") with
    | some b => (Bytes.unknown size).put 0 (.of b) 0 (min size b.size)
    | none => .unknown size
  modify fun s => { s with buffers := s.buffers.insert name { data, usage := a.enum "usage" } }

/-- A part of it [2.10.2/29 to 33]. -/
private def bufferSubData (a : Arguments) : Command Unit := do
  let (name, b) ← boundBuffer (a.enum "target")
  let (offset, size) := (a.int "offset", a.int "size")
  require "INVALID_VALUE" (0 ≤ offset ∧ 0 ≤ size ∧ offset + size ≤ b.data.size)
  let data := (bytesAt (a.lookup "data")).getD .empty
  modify fun s => { s with buffers := s.buffers.insert name { b with data := b.data.put offset.toNat (.of data) 0 (min size.toNat data.size) } }

/-- A copy from one to another, or inside of one [2.10.5/1 to 7]. -/
private def copyBufferSubData (a : Arguments) : Command Unit := do
  require "INVALID_ENUM" (isBufferTarget (a.enum "readtarget") ∧ isBufferTarget (a.enum "writetarget"))
  let (from_, source) ← boundBuffer (a.enum "readtarget")
  let (to, target) ← boundBuffer (a.enum "writetarget")
  let (read, write, size) := (a.int "readoffset", a.int "writeoffset", a.int "size")
  require "INVALID_VALUE" (0 ≤ read ∧ 0 ≤ write ∧ 0 ≤ size ∧ read + size ≤ source.data.size ∧ write + size ≤ target.data.size)
  require "INVALID_VALUE" (from_ ≠ to ∨ read + size ≤ write ∨ write + size ≤ read)
  modify fun s => { s with buffers := s.buffers.insert to { target with data := target.data.put write.toNat source.data read.toNat size.toNat } }

/-! ## Texture objects and samplers (§3.8, §3.8.1, §3.8.2) -/

/-- The unit that an enumerant `TEXTUREi` is for [3.8/23, 24]. -/
private def unitOf (s : State) (name : Enumerant) : Option Nat := do
  let n ← if name.startsWith "TEXTURE" then (name.drop 7).toNat? else none
  if n < s.limit "MAX_COMBINED_TEXTURE_IMAGE_UNITS" then some n else none

/-- Bind a texture to a target of the active unit, and make it if there is none of that name [3.8.1/4, 9 to 18, 28 to 31]. -/
private def bindTexture (target : Enumerant) (name : Nat) : Command Unit := do
  require "INVALID_ENUM" (target ∈ textureTargets)
  let s ← get
  if let some t := s.textures[name]? then require "INVALID_OPERATION" (t.target = target)
  let own := s.unit
  set { s with
    units := s.units.insert s.active { own with textures := State.put own.textures target name }
    textureNames := if name = 0 ∨ name ∈ s.textureNames then s.textureNames else name :: s.textureNames
    textures := if name = 0 ∨ s.textures.contains name then s.textures else s.textures.insert name { target } }

/-- [3.8.1/19 to 23, 26, 27, 32] -/
private def deleteTextures (names : List Nat) : Command Unit := modify fun s =>
  let names := names.filter (· ≠ 0)
  { s with
    textureNames := s.textureNames.filter (· ∉ names), textures := names.foldl (·.erase ·) s.textures
    units := s.units.map fun _ own => { own with textures := own.textures.map fun (t, n) => (t, if n ∈ names then 0 else n) } }

/-- [3.8.2/38 to 44] -/
private def deleteSamplers (names : List Nat) : Command Unit := modify fun s =>
  { s with samplers := names.foldl (·.erase ·) s.samplers, units := s.units.map fun _ own => if own.sampler ∈ names then { own with sampler := 0 } else own }

/-- A parameter with the value that a command gives to it: of a number the nearest integer, and of an integer the number [2.3.1/1 to 10; 3.8.2/24 to 29, 32; 3.8.7/1 to 4, 6, 7]. Whether it can have it is said by table
3.20, after that [2.3.1/13; 3.8.2/34; 3.8.7/8 to 26; 3.8.10.4/18, 19]. -/
private def settingOf (name : Enumerant) (v : Value) : Except Enumerant Setting := do
  let some legal := Gen.textureParameters.lookup name | throw "INVALID_ENUM"
  match legal, v with
  | .enumerants all, .enum e => if e ∈ all then return .enum e else throw "INVALID_ENUM"
  | .enumerants _, _ => throw "INVALID_ENUM"
  | .natural, v =>
    let n : Int := match v with | .int n => n | .float x => roundEven x | .bool b => if b then 1 else 0 | _ => -1
    if 0 ≤ n then return .int n else throw "INVALID_VALUE"
  | _, .int n => return .float (n : Dyadic)
  | _, .float x => return .float x
  | _, _ => throw "INVALID_VALUE"

/-- The value of the parameter of a command, or the first one of several. -/
private def given (a : Arguments) : Value := ((a.lookup "param").or (a.lookup "params")).getD (.int 0)

private def setting (v : Setting) : Value := match v with | .enum e => .enum e | .int n => .int n | .float x => .float x

/-! ## Images (§3.8.3 to §3.8.6) -/

/-- The texture that a target of an image is of, and the face [3.8.3/3; 3.8.3.2/64, 67 to 71; 3.8.5/53]. -/
private def faceOf (target : Enumerant) : Option (Enumerant × Nat) := match Gen.cubeFaces.findIdx? (·.1 = target) with
  | some i => some ("TEXTURE_CUBE_MAP", i)
  | none => if target = "TEXTURE_2D" ∨ target = "TEXTURE_3D" ∨ target = "TEXTURE_2D_ARRAY" then some (target, 0) else none

/-- Whether a level can have an array of a size: each level half as much as the one before it [3.8.3.2/47 to 51, 53 to 57, 59 to 61; 3.8.13.3/1 to 3]. -/
private def isSizeFor (s : State) (target : Enumerant) (level : Int) (size : Int × Int × Int) : Bool :=
  let most := s.limit (match target with | "TEXTURE_3D" => "MAX_3D_TEXTURE_SIZE" | "TEXTURE_CUBE_MAP" => "MAX_CUBE_MAP_TEXTURE_SIZE" | _ => "MAX_TEXTURE_SIZE")
  let least := max 1 (most >>> level.toNat)
  let deep := if target = "TEXTURE_2D_ARRAY" then s.limit "MAX_ARRAY_TEXTURE_LAYERS" else if target = "TEXTURE_3D" then least else 1
  0 ≤ level ∧ level ≤ Nat.log2 most ∧ 0 ≤ size.1 ∧ 0 ≤ size.2.1 ∧ 0 ≤ size.2.2 ∧ size.1 ≤ least ∧ size.2.1 ≤ least ∧ size.2.2 ≤ deep

/-- The internal format for the three that an image is given with [3.7.2/3, 8 to 11, 13 to 27; 3.8.3/23, 28, 29, 33]. -/
private def internalOf (a : Allocation) (internal format type : Enumerant) : Except Enumerant Internal := do
  if (Gen.pixelFormats.lookup format).isNone ∨ (Gen.dataTypes.lookup type).isNone then throw "INVALID_ENUM"
  let isOf (all : List Combination) : Bool := all.any fun c => c.format = format ∧ c.type = type ∧ internal ∈ c.internal
  -- A packed type is for formats with as many components [3.7.2.2/3, 4, 12, 13], which the tables say as well.
  if isOf Gen.sizedCombinations then return ← (Internal.sized a internal).getDM (throw "INVALID_VALUE")
  if isOf Gen.unsizedCombinations then return ← (Internal.unsized a internal format type).getDM (throw "INVALID_VALUE")
  let isKnown : Bool := (Internal.sized a internal).isSome ∨ Gen.unsizedCombinations.any (internal ∈ ·.internal)
  throw (if isKnown then "INVALID_OPERATION" else "INVALID_VALUE")

/-- Where the pixels of a command are: in the buffer object of `PIXEL_UNPACK_BUFFER` from an offset on, or in the memory of the client. None: there are none to read [3.7.1/7, 9, 10; 3.7.2.1/4; 3.8.3/3; 3.8.3.2/77, 84, 85, 87]. -/
private def source (s : State) (data : Value) (length unit : Nat) : Except Enumerant (Option (Bytes × Nat)) := do
  let name := s.buffer "PIXEL_UNPACK_BUFFER"
  if name = 0 then
    match data with
    | .pointer (some b) => return some (.of b, 0)
    | _ => return none
  else
    let offset := match data with | .int n => n.toNat | _ => 0
    let b := ((s.buffers[name]?).getD {}).data
    -- Nothing behind the end of the buffer is read [2.10.4/1; 3.7.2.1/5; 3.8.3.2/58; 3.8.6/13], and a datum begins at a multiple of its size [3.7.2.1/6].
    if length > 0 ∧ offset + length > b.size ∨ offset % unit ≠ 0 then throw "INVALID_OPERATION"
    return some (b, offset)

/-- The size of a datum for which an offset has to be a multiple. -/
private def unitOfType (type : Enumerant) : Nat := if type = "FLOAT_32_UNSIGNED_INT_24_8_REV" then 4 else bytesOfType type

/-- The texels of an image from the pixels of a command, or unknown ones. -/
private def texelsOf (s : State) (f : Internal) (p : PixelType) (size : Nat × Nat × Nat) (isVolume : Bool) (data : Value) : Except Enumerant (Array Texel) := do
  let (w, h, d) := size
  let l := lying s.pixels p w h isVolume
  match ← source s data (l.length p w h d) (unitOfType p.type) with
  | none => return .replicate (w * h * d) f.unspecified
  | some (b, first) => return (groups s.pixels p w h d isVolume b first).map f.store

/-- The texture of a target in the active unit, for which there is a name or the one that has none. -/
private def current (s : State) (target : Enumerant) : Nat × Texture := s.textureAt s.active target

/-- What `TexImage2D` and `TexImage3D` ask for before they look at the pixels [3.8.3/23 to 25; 3.8.3.2/50 to 52, 55, 56, 72, 76, 86; 3.8.4/50, 52 to 56]. -/
private def checkedImage (s : State) (target : Enumerant) (level border : Int) (size : Int × Int × Int) : Except Enumerant (Enumerant × Nat × Nat × Texture) := do
  let some (own, face) := faceOf target | throw "INVALID_ENUM"
  if !isSizeFor s own level size ∨ border ≠ 0 then throw "INVALID_VALUE"
  if own = "TEXTURE_CUBE_MAP" ∧ size.1 ≠ size.2.1 then throw "INVALID_VALUE"
  let (name, t) := current s own
  if t.immutableLevels.isSome then throw "INVALID_OPERATION"
  return (own, face, name, t)

private def natSize (size : Int × Int × Int) : Nat × Nat × Nat := (size.1.toNat, size.2.1.toNat, size.2.2.toNat)

private def texImage (a : Arguments) (isVolume : Bool) : Command Unit := do
  let s ← get
  let target := a.enum "target"
  let size := (a.int "width", a.int "height", if isVolume then a.int "depth" else 1)
  -- A volume and a rectangle are for different targets [3.8.3/3; 3.8.3.2/62 to 66].
  require "INVALID_ENUM" (((faceOf target).any fun (own, _) => (own = "TEXTURE_3D" ∨ own = "TEXTURE_2D_ARRAY") = isVolume) : Bool)
  let (own, face, name, t) ← checkedImage s target (a.int "level") (a.int "border") size
  let (format, type) := (a.enum "format", a.enum "type")
  let f ← internalOf s.own.allocation (a.enum "internalformat") format type
  require "INVALID_OPERATION" (!(isDepthBase f.base ∧ own = "TEXTURE_3D"))
  let size := natSize size
  let texels ← texelsOf s f ⟨format, type⟩ size isVolume ((a.lookup "data").getD (.pointer none))
  set (s.withTexture own name { t with images := t.images.insert (face, a.nat "level") { format := f, size, texels } })

/-- Respecify a part of an array [3.8.5/51 to 58, 60, 61, 63, 64, 66 to 85]. -/
private def texSubImage (a : Arguments) (isVolume : Bool) : Command Unit := do
  let s ← get
  let some (own, face) := faceOf (a.enum "target") | fail "INVALID_ENUM"
  require "INVALID_ENUM" ((own = "TEXTURE_3D" ∨ own = "TEXTURE_2D_ARRAY") = isVolume)
  let (format, type) := (a.enum "format", a.enum "type")
  require "INVALID_ENUM" ((Gen.pixelFormats.lookup format).isSome ∧ (Gen.dataTypes.lookup type).isSome)
  let (level, x, y, z) := (a.int "level", a.int "xoffset", a.int "yoffset", if isVolume then a.int "zoffset" else 0)
  let (w, h, d) := (a.int "width", a.int "height", if isVolume then a.int "depth" else 1)
  require "INVALID_VALUE" (isSizeFor s own level (0, 0, 0))
  let (name, t) := current s own
  let image := t.image face level.toNat
  let (wt, ht, dt) := image.size
  require "INVALID_OPERATION" (t.images.contains (face, level.toNat))
  require "INVALID_VALUE" (0 ≤ x ∧ x + w ≤ wt ∧ 0 ≤ y ∧ y + h ≤ ht ∧ 0 ≤ z ∧ z + d ≤ dt)
  let isAllowed (c : Combination) : Bool := c.format = format ∧ c.type = type ∧ (if image.format.isUnsized then image.format.base ∈ c.internal else image.format.effective ∈ c.internal)
  require "INVALID_OPERATION" ((if image.format.isUnsized then Gen.unsizedCombinations else Gen.sizedCombinations).any isAllowed)
  let size := natSize (w, h, d)
  let new ← texelsOf s image.format ⟨format, type⟩ size isVolume ((a.lookup "data").getD (.pointer none))
  let texels := new.zipIdx.foldl (init := image.texels) fun all (texel, n) =>
    let (i, j, k) := (x.toNat + n % size.1, y.toNat + n / size.1 % size.2.1, z.toNat + n / (size.1 * size.2.1))
    all.setIfInBounds ((k * ht + j) * wt + i) texel
  set (s.withTexture own name { t with images := t.images.insert (face, level.toNat) { image with texels } })

/-- The texels of some blocks, one image after another [3.8.6/10 to 12, 14, 25 to 27, 42]. -/
private def decoded (f : Internal) (b : Bytes) (first : Nat) (size : Nat × Nat × Nat) : Array Texel := match blocksOf f.effective with
  | none => #[]
  | some own =>
    let (w, h, d) := size
    let (columns, rows) := ((w + 3) / 4, (h + 3) / 4)
    let blocks : Array (Option (Array Wgsl.Texel)) := .ofFn fun (i : Fin (columns * rows * d)) => (b.number? (first + i.val * own.bytes) own.bytes).map own.texels
    -- The components of a block are red, green, blue and alpha, and those that the base format has are kept. sRGB is made linear by the decoder.
    let taken (all : List Approx) : List Approx := f.components.map fun (c, _) => all.getD ((['R', 'G', 'B', 'A'].idxOf c)) (.any .f32)
    .ofFn fun (i : Fin (w * h * d)) =>
      let (x, y, z) := (i.val % w, i.val / w % h, i.val / (w * h))
      match (blocks[(z * rows + y / 4) * columns + x / 4]?).bind id with
      | some texels => match texels[y % 4 * 4 + x % 4]? with
        | some (.numbers all) => .numbers (taken all)
        | _ => f.unspecified
      | none => f.unspecified

/-- How many bytes an image in blocks of 4 by 4 texels has. -/
private def compressedSize (f : Internal) (size : Nat × Nat × Nat) : Nat := (size.1 + 3) / 4 * ((size.2.1 + 3) / 4) * size.2.2 * ((blocksOf f.effective).map (·.bytes)).getD 0

/-- An image that is given in blocks [3.8.6/1, 6 to 10, 13, 15, 17 to 20, 28, 29]. -/
private def compressedTexImage (a : Arguments) (isVolume : Bool) : Command Unit := do
  let s ← get
  let size := (a.int "width", a.int "height", if isVolume then a.int "depth" else 1)
  require "INVALID_ENUM" (((faceOf (a.enum "target")).any fun (own, _) => (own = "TEXTURE_3D" ∨ own = "TEXTURE_2D_ARRAY") = isVolume) : Bool)
  let some f := Internal.compressed (a.enum "internalformat") | fail "INVALID_ENUM"
  let (own, face, name, t) ← checkedImage s (a.enum "target") (a.int "level") (a.int "border") size
  require "INVALID_OPERATION" (own ≠ "TEXTURE_3D")
  let size := natSize size
  require "INVALID_VALUE" (a.int "imageSize" = compressedSize f size)
  let texels := match ← source s ((a.lookup "data").getD (.pointer none)) (compressedSize f size) 1 with
    | some (b, first) => decoded f b first size
    | none => .replicate (size.1 * size.2.1 * size.2.2) f.unspecified
  set (s.withTexture own name { t with images := t.images.insert (face, a.nat "level") { format := f, size, texels } })

/-- A part of one, which begins and ends at the edges of blocks [3.8.6/30 to 41, 43 to 49]. -/
private def compressedTexSubImage (a : Arguments) (isVolume : Bool) : Command Unit := do
  let s ← get
  let some (own, face) := faceOf (a.enum "target") | fail "INVALID_ENUM"
  require "INVALID_ENUM" ((own = "TEXTURE_3D" ∨ own = "TEXTURE_2D_ARRAY") = isVolume)
  let some f := Internal.compressed (a.enum "format") | fail "INVALID_ENUM"
  let (level, x, y, z) := (a.int "level", a.int "xoffset", a.int "yoffset", if isVolume then a.int "zoffset" else 0)
  let (w, h, d) := (a.int "width", a.int "height", if isVolume then a.int "depth" else 1)
  require "INVALID_VALUE" (isSizeFor s own level (0, 0, 0))
  let (name, t) := current s own
  let image := t.image face level.toNat
  let (wt, ht, dt) := image.size
  require "INVALID_OPERATION" (own ≠ "TEXTURE_3D" ∧ image.format.effective = f.effective)
  require "INVALID_VALUE" (0 ≤ x ∧ x + w ≤ wt ∧ 0 ≤ y ∧ y + h ≤ ht ∧ 0 ≤ z ∧ z + d ≤ dt)
  require "INVALID_OPERATION" (x % 4 = 0 ∧ y % 4 = 0 ∧ (w % 4 = 0 ∨ x + w = wt) ∧ (h % 4 = 0 ∨ y + h = ht))
  let size := natSize (w, h, d)
  require "INVALID_VALUE" (a.int "imageSize" = compressedSize f size)
  let new ← match ← source s ((a.lookup "data").getD (.pointer none)) (compressedSize f size) 1 with
    | some (b, first) => pure (decoded f b first size)
    | none => pure (.replicate (size.1 * size.2.1 * size.2.2) f.unspecified)
  let texels := new.zipIdx.foldl (init := image.texels) fun all (texel, n) =>
    let (i, j, k) := (x.toNat + n % size.1, y.toNat + n / size.1 % size.2.1, z.toNat + n / (size.1 * size.2.1))
    all.setIfInBounds ((k * ht + j) * wt + i) texel
  set (s.withTexture own name { t with images := t.images.insert (face, level.toNat) { image with texels } })

/-- All levels at once, after which their sizes and the format stay as they are [3.8.4/1 to 51]. -/
private def texStorage (a : Arguments) (isVolume : Bool) : Command Unit := do
  let s ← get
  let target := a.enum "target"
  require "INVALID_ENUM" (if isVolume then target = "TEXTURE_3D" ∨ target = "TEXTURE_2D_ARRAY" else target = "TEXTURE_2D" ∨ target = "TEXTURE_CUBE_MAP")
  let size := (a.int "width", a.int "height", if isVolume then a.int "depth" else 1)
  require "INVALID_VALUE" (0 < a.int "levels" ∧ 0 < size.1 ∧ 0 < size.2.1 ∧ 0 < size.2.2)
  let name := a.enum "internalformat"
  let some f := (Internal.sized s.own.allocation name).or (Internal.compressed name) | fail "INVALID_ENUM"
  let (own, t) := current s target
  require "INVALID_OPERATION" (own ≠ 0 ∧ t.immutableLevels.isNone)
  require "INVALID_OPERATION" (!(target = "TEXTURE_3D" ∧ (f.isCompressed ∨ isDepthBase f.base)))
  require "INVALID_VALUE" (isSizeFor s target 0 size ∧ (target ≠ "TEXTURE_CUBE_MAP" ∨ size.1 = size.2.1))
  let size := natSize size
  let levels := a.nat "levels"
  require "INVALID_OPERATION" (levels ≤ Nat.log2 (t.most size) + 1)
  let images := (List.range levels).flatMap fun i =>
    let size := t.smaller size i
    (List.range (if t.isCube then 6 else 1)).map fun face => ((face, i), { format := f, size, texels := .replicate (size.1 * size.2.1 * size.2.2) f.unspecified : Image })
  set (s.withTexture target own { t with images := .ofList images, immutableLevels := some levels })

/-- The mean of some numbers, in the bounds of any other mixture of `all`. -/
private def meanOf (near all : List Approx) : Approx := match all with
  | [] => .any .f32
  | first :: rest =>
    if rest.all (· = first) then first
    else
      let value : Approx → Dyadic | .float (.finite x) _ _ => x | _ => 0
      let sum := near.foldl (fun sum x => sum + value x) 0
      let ranges := all.mapM fun | .float _ range _ => range | _ => none
      .float (.finite (quotient 64 sum ((near.length : Nat) : Dyadic)).middle) (ranges.map fun all => all.foldl Interval.hull (all.headD (.point 0))) none

/-- The next smaller array: each of its texels is the mean of two by two or of eight of the one before, as it is recommended, and may be another mixture of that array [3.8.10.5/10 to 12]. -/
private def halved (t : Texture) (image : Image) : Image :=
  let (w, h, d) := image.size
  let size := t.smaller image.size 1
  let read (x y z : Nat) : List (Char × Approx) := image.format.read ((image.texels[(z * h + y) * w + x]?).getD image.format.unspecified) false
  let all (z : Nat) : List (List (Char × Approx)) := (List.range h).flatMap fun y => (List.range w).map fun x => read x y z
  let texels : Array Texel := .ofFn fun (i : Fin (size.1 * size.2.1 * size.2.2)) =>
    let (x, y, z) := (i.val % size.1, i.val / size.1 % size.2.1, i.val / (size.1 * size.2.1))
    let pair (i n m : Nat) : List Nat := if n = m then [i] else [2 * i, 2 * i + 1]
    let near := (pair z d size.2.2).flatMap fun z => (pair y h size.2.1).flatMap fun y => (pair x w size.1).map fun x => read x y z
    let others := (if t.isVolume then List.range d else [z]).flatMap all
    .numbers (image.format.components.map fun (c, _) =>
      let of (one : List (Char × Approx)) : Approx := (one.lookup c).getD (.any .f32)
      meanOf (near.map of) (others.map of))
  { image with size, texels }

/-- [3.8.10.5/1 to 7, 9, 13] -/
private def generateMipmap (target : Enumerant) : Command Unit := do
  require "INVALID_ENUM" (target ∈ textureTargets)
  let s ← get
  let (name, t) := current s target
  let first := t.image 0 t.baseLevel
  require "INVALID_OPERATION" (!t.isCube ∨ t.isCubeComplete)
  let isAllowed : Bool := first.format.isUnsized ∨ first.format.isRenderable ∧ first.format.isFilterable ∧ !first.format.isCompressed
  require "INVALID_OPERATION" (isAllowed ∧ !isDepthBase first.format.base)
  let images := (List.range (if t.isCube then 6 else 1)).foldl (init := t.images) fun images face =>
    ((List.range (t.lastLevel - t.baseLevel)).foldl (init := (images, t.image face t.baseLevel)) fun (images, image) i =>
      let next := halved t image
      (images.insert (face, t.baseLevel + 1 + i) next, next)).1
  set (s.withTexture target name { t with images })

/-! ## Questions (§6.1) -/

/-- A state variable by its name [6.1.1/1 to 5; 6.1.2/10, 11]. -/
private def variable? (s : State) (name : Enumerant) : Option Value :=
  let binding := if name.endsWith "_BINDING" then (name.dropEnd 8).toString else ""
  -- [3.8.2/21]
  if name = "ACTIVE_TEXTURE" then some (.enum s!"TEXTURE{s.active}")
  else if name = "SAMPLER_BINDING" then some (.int s.unit.sampler)
  else if name.startsWith "TEXTURE_BINDING_" then
    let target := "TEXTURE_" ++ name.drop 16
    if target ∈ textureTargets then some (.int (s.textureAt s.active target).1) else none
  else if isBufferTarget binding then some (.int (s.buffer binding))
  else match s.pixels.lookup name with
    | some n => some (.int n)
    | none => (s.own.limits.lookup name).map .int

/-- A parameter of a texture [6.1.3/1 to 6; 3.8.4/5]. -/
private def parameterOf (t : Texture) (name : Enumerant) : Option Value := match name with
  | "TEXTURE_IMMUTABLE_FORMAT" => some (.int (if t.immutableLevels.isSome then 1 else 0))
  | "TEXTURE_IMMUTABLE_LEVELS" => some (.int (t.immutableLevels.getD 0))
  | name => (t.parameters.lookup name).map setting

/-! ## All of them -/

/-- What a command does, by its name, with what it answers: the value that it returns, or those that it writes through a pointer. -/
private def run (name : String) (a : Arguments) : Command (List Value) := do
  let s ← get
  let silent (c : Command Unit) : Command (List Value) := do c; return []
  let optional (v : Option Value) : Command (List Value) := match v with | some v => pure [v] | none => fail "INVALID_ENUM"
  match name with
  -- One flag is given and cleared; here each kind of error has its own [2.5/3 to 6, 9, 10, 12, 13].
  | "GetError" => match s.errors with
    | e :: rest => do set { s with errors := rest.filter (· ≠ e), isLate := s.isLate || !rest.isEmpty }; return [.enum e]
    | [] => do set { s with isLate := false }; return [.enum "NO_ERROR"]
  | "GenBuffers" => do
    let new := unused s.bufferNames (a.nat "n")
    set { s with bufferNames := new ++ s.bufferNames }
    return new.map fun (n : Nat) => .int n
  | "DeleteBuffers" => silent (deleteBuffers (a.names "buffers"))
  | "BindBuffer" => silent (bindBuffer (a.enum "target") (a.nat "buffer"))
  | "BindBufferBase" => silent (bindIndexed (a.enum "target") (a.nat "index") (a.nat "buffer") none)
  | "BindBufferRange" => silent (bindIndexed (a.enum "target") (a.nat "index") (a.nat "buffer") (some (a.int "offset", a.int "size")))
  | "BufferData" => silent (bufferData a)
  | "BufferSubData" => silent (bufferSubData a)
  | "CopyBufferSubData" => silent (copyBufferSubData a)
  -- [6.1.9/3, 4]
  | "IsBuffer" => return [.bool (s.buffers.contains (a.nat "buffer"))]
  | "GetBufferParameteriv" => do
    require "INVALID_ENUM" (isBufferTarget (a.enum "target"))
    let (_, b) ← boundBuffer (a.enum "target")
    -- [6.1.9/5 to 10]; no buffer object is mapped here.
    optional (match a.enum "pname" with
      | "BUFFER_SIZE" => some (.int b.data.size) | "BUFFER_USAGE" => some (.enum b.usage) | "BUFFER_MAPPED" => some (.bool false)
      | "BUFFER_ACCESS_FLAGS" | "BUFFER_MAP_OFFSET" | "BUFFER_MAP_LENGTH" => some (.int 0) | _ => none)
  | "PixelStorei" => do
    let some (_, _, range) := Gen.unpackParameters.find? (·.1 = a.enum "pname") | fail "INVALID_ENUM"
    -- [3.7.1/3 to 6]
    require "INVALID_VALUE" (isInRange range (a.int "param"))
    set { s with pixels := s.pixels.map fun (own, old) => (own, if own = a.enum "pname" then a.int "param" else old) }
    return []
  -- [3.8/17 to 26]
  | "ActiveTexture" => match unitOf s (a.enum "texture") with
    | some n => do set { s with active := n }; return []
    | none => fail "INVALID_ENUM"
  | "GenTextures" => do
    -- They are in use, but there is no texture of that name until it is bound [3.8.1/5 to 8].
    let new := unused s.textureNames (a.nat "n")
    set { s with textureNames := new ++ s.textureNames }
    return new.map fun (n : Nat) => .int n
  | "DeleteTextures" => silent (deleteTextures (a.names "textures"))
  | "BindTexture" => silent (bindTexture (a.enum "target") (a.nat "texture"))
  -- [6.1.4/1 to 4]
  | "IsTexture" => return [.bool (s.textures.contains (a.nat "texture"))]
  | "GenSamplers" => do
    -- [3.8.2/1, 4 to 11]
    let new := unused s.samplers.keys (a.nat "count")
    set { s with samplers := new.foldl (fun all n => all.insert n .ofSampler) s.samplers }
    return new.map fun (n : Nat) => .int n
  | "DeleteSamplers" => silent (deleteSamplers (a.names "samplers"))
  -- [3.8.2/14 to 20]
  | "BindSampler" => do
    require "INVALID_VALUE" (a.nat "unit" < s.limit "MAX_COMBINED_TEXTURE_IMAGE_UNITS")
    let name := a.nat "sampler"
    require "INVALID_OPERATION" (name = 0 ∨ s.samplers.contains name)
    set { s with units := s.units.insert (a.nat "unit") { (s.units[a.nat "unit"]?).getD {} with sampler := name } }
    return []
  -- [6.1.5/1 to 5]
  | "IsSampler" => return [.bool (s.samplers.contains (a.nat "sampler"))]
  | "SamplerParameteri" | "SamplerParameterf" | "SamplerParameteriv" | "SamplerParameterfv" => do
    -- [3.8.2/30, 31, 33, 35 to 37]
    let some p := s.samplers[a.nat "sampler"]? | fail "INVALID_OPERATION"
    require "INVALID_ENUM" (p.lookup (a.enum "pname")).isSome
    let v ← settingOf (a.enum "pname") (given a)
    set { s with samplers := s.samplers.insert (a.nat "sampler") (p.set (a.enum "pname") v) }
    return []
  | "GetSamplerParameteriv" | "GetSamplerParameterfv" => do
    -- [6.1.5/6 to 12]
    let some p := s.samplers[a.nat "sampler"]? | fail "INVALID_OPERATION"
    optional ((p.lookup (a.enum "pname")).map setting)
  | "TexParameteri" | "TexParameterf" | "TexParameteriv" | "TexParameterfv" => do
    -- [3.8.7/5, 33]
    require "INVALID_ENUM" (a.enum "target" ∈ textureTargets)
    let v ← settingOf (a.enum "pname") (given a)
    let (name, t) := current s (a.enum "target")
    set (s.withTexture (a.enum "target") name { t with parameters := t.parameters.set (a.enum "pname") v })
    return []
  | "GetTexParameteriv" | "GetTexParameterfv" => do
    require "INVALID_ENUM" (a.enum "target" ∈ textureTargets)
    optional (parameterOf (current s (a.enum "target")).2 (a.enum "value"))
  | "TexImage2D" => silent (texImage a false)
  | "TexImage3D" => silent (texImage a true)
  | "TexSubImage2D" => silent (texSubImage a false)
  | "TexSubImage3D" => silent (texSubImage a true)
  | "CompressedTexImage2D" => silent (compressedTexImage a false)
  | "CompressedTexImage3D" => silent (compressedTexImage a true)
  | "CompressedTexSubImage2D" => silent (compressedTexSubImage a false)
  | "CompressedTexSubImage3D" => silent (compressedTexSubImage a true)
  | "TexStorage2D" => silent (texStorage a false)
  | "TexStorage3D" => silent (texStorage a true)
  | "GenerateMipmap" => silent (generateMipmap (a.enum "target"))
  -- The formats that are there, one after another [3.8.6/2 to 4].
  | "GetIntegerv" => if a.enum "pname" = "COMPRESSED_TEXTURE_FORMATS" then return Gen.compressedFormats.map fun f => .enum f.name else optional (variable? s (a.enum "pname"))
  -- Zero is FALSE, and everything else TRUE [6.1.2/1, 2].
  | "GetBooleanv" => do optional ((variable? s (a.enum "pname")).map fun | .int n => .bool (n ≠ 0) | .float x => .bool (x ≠ 0) | .enum e => .bool (e ≠ "NONE") | v => v)
  -- [6.1.2/6]
  | "GetFloatv" => do optional ((variable? s (a.enum "pname")).map fun | .int n => .float (n : Dyadic) | .bool b => .float (if b then 1 else 0) | v => v)
  -- [6.1.1/6 to 9]; the name that is bound [6.1.9/17 to 19, 22 to 24], and where the part begins and how long it is, 0 if nobody has said it [6.1.9/20, 21, 25, 26].
  | "GetIntegeri_v" | "GetInteger64i_v" => do
    let (target, part) := if (a.enum "target").endsWith "_BINDING" then (((a.enum "target").dropEnd 8).toString, 0)
      else if (a.enum "target").endsWith "_START" then (((a.enum "target").dropEnd 6).toString, 1)
      else if (a.enum "target").endsWith "_SIZE" then (((a.enum "target").dropEnd 5).toString, 2) else ("", 0)
    require "INVALID_ENUM" (target = "UNIFORM_BUFFER" ∨ target = "TRANSFORM_FEEDBACK_BUFFER")
    require "INVALID_VALUE" (a.nat "index" < s.limit (if target = "UNIFORM_BUFFER" then "MAX_UNIFORM_BUFFER_BINDINGS" else "MAX_TRANSFORM_FEEDBACK_SEPARATE_ATTRIBS"))
    let (bound, offset, size) := (s.indexed.lookup (target, a.nat "index")).getD (0, 0, none)
    return [.int (if part = 0 then (bound : Int) else if bound = 0 then 0 else if part = 1 then offset else size.getD 0)]
  | _ => fail "unsupported"

/-- A command with its arguments in the order in which the text declares them: the state behind it, and what it answers. A negative number for a size is an error of every command [2.5/29]; where a command has an error,
its flag is set if it isn't, and nothing else has happened [2.5/7, 8, 16 to 21, 26 to 28, 31]. -/
def call (s : State) (name : String) (arguments : List Value) : Except String (State × List Value) := do
  let some p := Gen.commands.find? (·.name = name) | throw s!"no command {name}"
  let a : Arguments := (p.parameters.map (·.name)).zip arguments
  let isNegative := (p.parameters.zip arguments).any fun (q, v) => (q.type = .size ∨ q.type = .longSize) && match v with | .int n => decide (n < 0) | _ => false
  let fail (e : Enumerant) : State × List Value := ({ s with errors := s.errors ++ [e] }, [])
  -- Where the size of a part is what the text has an own rule for, that gives the same error.
  if isNegative then return fail "INVALID_VALUE"
  match run name a s with
  | .ok (out, s) => return (s, out)
  | .error e => if e = "unsupported" then throw s!"unsupported: OpenGL ES 3.0, {p.section_}: {name}" else return fail e

end Shaders.Gles
