import Shaders.Wgsl.Profile
import Shaders.Wgsl.Substitution

/-!
# What kinds of types there are

The words that WGSL's rules use for types: constructible, storable, host-shareable, plain, with a fixed footprint (§6). A structure is asked
for by its name, so everything that one says of its members is worked out when it is declared, and kept in the `Structure`.
-/

namespace Shaders.Wgsl

/-- What a type is made of and what it can be used for. Of a structure this is worked out once, from its members. -/
structure Traits where
  /-- §6.2.1: “A type is abstract if it is an abstract numeric type or contains an abstract numeric type. A type is concrete if it is not
  abstract.” -/
  abstract : Bool := false
  constructible : Bool := false
  storable : Bool := false
  hostShareable : Bool := false
  creationFixed : Bool := false
  fixed : Bool := false
  /-- It is an atomic type or has one in it. -/
  hasAtomic : Bool := false
  /-- The same for `atomic<vec2<u32>>`. -/
  hasWideAtomic : Bool := false
  hasBuffer : Bool := false
  /-- It is an array or has one in it. -/
  hasArray : Bool := false
  /-- It is an array whose size a buffer decides, or has one in it. -/
  hasRuntimeArray : Bool := false
  /-- It is `f16` or has one in it. -/
  hasF16 : Bool := false
  /-- §6.2.11, the nesting depth: “1 for a vector type; 2 for a matrix type; 1 + NestDepth(E) for an array type with element type E; 1 +
  max(NestDepth(M1),..., NestDepth(MN)) if T is a structure type with member types M1,...,MN”. Of a type that has none it is 0. -/
  depth : Nat := 0
deriving DecidableEq, Repr, Inhabited

instance : Inhabited Ty := ⟨.scalar .bool⟩

/-- What the attributes of a parameter, of a return type or of a member of a structure say of its part in the interface of a shader (§13.3.1). -/
structure IoAttributes where
  builtin : Option BuiltinValue := none
  /-- How the value of `frag_depth` is compared with that of the fragment. -/
  depth : Option DepthMode := none
  location : Option Nat := none
  blendSource : Option Nat := none
  interpolation : Option (InterpolationType × Option InterpolationSampling) := none
  invariant : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- A member of a structure. -/
structure Member where
  name : String
  type : Ty
  io : IoAttributes := {}
  /-- The parameters of its attributes `align` and `size`. -/
  align : Option Nat := none
  size : Option Nat := none
deriving DecidableEq, Repr, Inhabited

/-- A structure type of the module (§6.2.10): “a named grouping of named member values”. -/
structure Structure where
  name : String
  members : List Member
  traits : Traits
  /-- `AlignOf` and `SizeOf` of it (§14.4.1), which a type has that is host-shareable or has a fixed footprint, and `OffsetOfMember` of each
  member (§14.4.2). -/
  layout : Option (Nat × Nat)
  offsets : List Nat
deriving DecidableEq, Repr, Inhabited

/-- What of the text a module can use: the extensions that it enables, and the language extensions that the implementation supports (§4.1). `profile` says where that does otherwise than the text. -/
structure Features where
  enabled : List EnableExtension := []
  supported : List LanguageExtension := LanguageExtension.all
  profile : Profile := .standard
deriving Repr, Inhabited

/-- What the types of a module are: its features and its structures. -/
structure Types where
  features : Features := {}
  structures : List Structure := []
deriving Repr, Inhabited

namespace Types

def structure? (Γ : Types) (name : String) : Option Structure := Γ.structures.find? (·.name = name)

/-- The traits of a scalar type. -/
def ofScalar (s : Scalar) : Traits :=
  let abstract := s = .abstractInt ∨ s = .abstractFloat
  { abstract, constructible := true, storable := !abstract, hostShareable := !abstract ∧ s ≠ .bool, creationFixed := true, fixed := true,
    hasF16 := s = .f16 }

/-- The traits of an array with these elements. `isConst` says whether its size is known when the module is compiled.

§6.2.12: constructible is “a fixed-size array type, if it has creation-fixed footprint and its element type is constructible”; §6.5.2:
host-shareable is “a fixed-size array type, if it has creation-fixed footprint and its element type is host-shareable; a runtime-sized array
type, if its element type is host-shareable”; §6.2.13: a creation-fixed footprint has “a fixed-size array type, when: its element count is a
const-expression”, and a fixed one “a fixed-size array type (without further constraining its element count)”. -/
def ofArray (element : Traits) (count : Option (Slot Nat)) : Traits :=
  let isFixed : Bool := count.isSome
  let isConst : Bool := match count with
    | some (.is _) => true
    | _ => false
  { element with
    constructible := isConst ∧ element.constructible
    storable := !element.abstract
    hostShareable := (isConst ∨ !isFixed) ∧ element.hostShareable
    creationFixed := isConst
    fixed := isFixed
    hasArray := true
    hasRuntimeArray := !isFixed ∨ element.hasRuntimeArray
    depth := element.depth + 1 }

/-- The traits of a structure with these members.

§6.2.12: constructible is “a structure type, if all its members are constructible”; §6.5.2: host-shareable is “a structure type, if all its
members are host-shareable”; §6.2.13: a creation-fixed footprint has “a structure type, if all its members have creation-fixed footprint.” -/
def ofMembers (members : List Traits) : Traits :=
  { abstract := members.any (·.abstract)
    constructible := members.all (·.constructible)
    storable := !members.any (·.abstract)
    hostShareable := members.all (·.hostShareable)
    creationFixed := members.all (·.creationFixed)
    fixed := members.all (·.creationFixed)
    hasAtomic := members.any (·.hasAtomic)
    hasWideAtomic := members.any (·.hasWideAtomic)
    hasBuffer := members.any (·.hasBuffer)
    hasArray := members.any (·.hasArray)
    hasRuntimeArray := members.any (·.hasRuntimeArray)
    hasF16 := members.any (·.hasF16)
    depth := (members.map (·.depth)).foldl max 0 + 1 }

/-- What a type is. -/
def traits (Γ : Types) : Ty → Traits
  | .scalar s => ofScalar s
  | .vec _ (.is s) => { ofScalar s with depth := 1 }
  | .mat _ _ (.is s) => { ofScalar s with depth := 2 }
  | .atomic (.vec _ _) =>
    { storable := true, hostShareable := true, creationFixed := true, fixed := true, hasAtomic := true, hasWideAtomic := true }
  | .atomic _ => { storable := true, hostShareable := true, creationFixed := true, fixed := true, hasAtomic := true }
  | .array of count => ofArray (Γ.traits of) count
  | .struct name => ((Γ.structure? name).map (·.traits)).getD {}
  -- §6.2.13: “a fixed-size buffer type, when: its size is a const-expression”, and “a fixed-size buffer type (without further constraining its
  -- size)”.
  | .buffer none => { storable := true, hostShareable := true, hasBuffer := true }
  | .buffer (some (.is _)) => { storable := true, hostShareable := true, hasBuffer := true, creationFixed := true, fixed := true }
  | .buffer (some (.param _)) => { storable := true, hostShareable := true, hasBuffer := true, fixed := true }
  | .texture _ | .sampler | .comparisonSampler => { storable := true }
  -- The results of `frexp`, `modf` and `atomicCompareExchangeWeak` are structures with two members that are scalars or vectors.
  | .parts _ size component => { ofScalar component with depth := if size.isSome then 2 else 1 }
  | .exchanged _ => { ofScalar .u32 with depth := 1 }
  | _ => {}

/-- §6.2.6: “A vector is a numeric vector if its component type is a numeric scalar.” -/
def isNumeric (s : Scalar) : Bool := s ≠ .bool

/-- What a class of the rules means. -/
def isIn (Γ : Types) (t : Ty) : Class → Bool
  | .abstract => (Γ.traits t).abstract
  | .concrete => !(Γ.traits t).abstract
  -- §6.2.5: “The scalar types are bool, AbstractInt, AbstractFloat, i32, u32, f32, and f16. The numeric scalar types are AbstractInt,
  -- AbstractFloat, i32, u32, f32, and f16. The integer scalar types are AbstractInt, i32, and u32.”
  | .scalar => match t with
    | .scalar _ => true
    | _ => false
  | .numericScalar => match t with
    | .scalar s => isNumeric s
    | _ => false
  | .integerScalar => match t with
    | .scalar s => s = .abstractInt ∨ s = .i32 ∨ s = .u32
    | _ => false
  | .vector => match t with
    | .vec _ _ => true
    | _ => false
  | .numericVector => match t with
    | .vec _ (.is s) => isNumeric s
    | _ => false
  | .struct => match t with
    | .struct _ | .parts _ _ _ | .exchanged _ => true
    | _ => false
  | .constructible => (Γ.traits t).constructible
  | .storable => (Γ.traits t).storable
  | .hostShareable => (Γ.traits t).hostShareable
  | .pointer => match t with
    | .ptr _ _ _ => true
    | _ => false
  | .texture => match t with
    | .texture _ => true
    | _ => false
  | .sampler => match t with
    | .sampler | .comparisonSampler => true
    | _ => false
  -- §6.2: “A plain type is either a scalar type, an atomic type, or a composite type.”
  | .plain => match t with
    | .scalar _ | .atomic _ | .vec _ _ | .mat _ _ _ | .array _ _ | .struct _ | .parts _ _ _ | .exchanged _ => true
    | _ => false
  | .fixedFootprint => (Γ.traits t).fixed
  | .withoutFixedFootprint => !(Γ.traits t).fixed
  | .fixedSizeBuffer => match t with
    | .buffer (some _) => true
    | _ => false
  | .withoutArray => !(Γ.traits t).hasArray
  | .«if» feature => Γ.features.supported.contains feature

end Types

end Shaders.Wgsl
