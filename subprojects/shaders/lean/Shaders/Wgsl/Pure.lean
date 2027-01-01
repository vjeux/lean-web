import Shaders.Wgsl.Layout
import Shaders.Wgsl.Numeric
import Shaders.Wgsl.Pack
import Shaders.Wgsl.Term

/-!
# Expressions without memory

What the constructors of WGSL §17.1 make, what the parts of a value are (§8.5), and which operands a module may not use where they are known before a
shader runs. With the operators and the numeric functions this is all that a const-expression can have.
-/

namespace Shaders.Wgsl

open Raster.Real

/-- The scalars of a scalar, a vector or a matrix, in their order. -/
def Value.scalars : Value → List (Scalar × Approx)
  | .scalar s x => [(s, x)]
  | .vec s all => all.map (s, ·)
  | .mat s columns => columns.flatten.map (s, ·)
  | _ => []

/-- A value constructor (§17.1.2). “Component-wise construction of a two-component vector with e.x and e.y as components. If T does not match S a
conversion is used and the components are T(e.x) and T(e.y).” “Construction of a two-component vector with e as both components.” “Construct a 2x2
column-major matrix from column vectors.” “Construction of an array from elements.” -/
def construct (isEarly : Bool) (result : Ty) (arguments : List Value) : Evaluated Value :=
  let all (s : Scalar) : Evaluated (List Approx) := (arguments.flatMap Value.scalars).mapM fun (own, x) => convertScalar isEarly own s x
  match result with
  -- “T()” of any other type is a zero value, which is made without a declaration (`Value.zeroWith`).
  | .mat .. | .array .. => if arguments.isEmpty then .error (.unsupported "a constructor without arguments") else composite
  | .scalar s => do match ← all s with
    | [x] => return .scalar s x
    | _ => throw (.unsupported "a constructor")
  | .vec (.is n) (.is s) => do match ← all s with
    | [x] => return .vec s (List.replicate n x)
    -- §17.1.2.17: “Returns the value vec2(0,0).”
    | [] => return .vec s (List.replicate n (.zero s))
    | all => return .vec s all
  | _ => .error (.unsupported "a constructor")
where
  composite : Evaluated Value := match result with
    | .mat _ (.is rows) (.is s) => do return .mat s (columnsOf rows (← (arguments.flatMap Value.scalars).mapM fun (own, x) => convertScalar isEarly own s x))
    | .array of _ => do return .array (← arguments.mapM (Value.convert isEarly of))
    | _ => .error (.unsupported "a constructor")

/-- The value of a call of a function that can be in a const-expression, from the values of its arguments. -/
def callBuiltin (c : Context) (name : String) (result : Ty) (arguments : List Value) : Evaluated Value :=
  match name, arguments with
  | "bool", _ | "i32", _ | "u32", _ | "f32", _ | "f16", _ | "vec2", _ | "vec3", _ | "vec4", _ | "array", _ | "mat2x2", _ | "mat2x3", _
  | "mat2x4", _ | "mat3x2", _ | "mat3x3", _ | "mat3x4", _ | "mat4x2", _ | "mat4x3", _ | "mat4x4", _ => construct c.isEarly result arguments
  | "bitcast", [v] => bitcast c.isEarly result v c.profile.takesNegativeBits
  | _, _ =>
    if name.startsWith "pack" ∨ name.startsWith "unpack" ∨ name.startsWith "dot4" then packing c.isEarly name arguments (c.profile.roundsHalvesDown && !c.isEarly)
    else evaluate c name arguments

/-- The functions that another language has beside those of WGSL, where one is run here: what a name that WGSL does not have gives for some values, for the type of the result. -/
structure Language where
  call : String → Ty → List Value → Option (Evaluated Value) := fun _ _ _ => none

instance : Inhabited Language := ⟨{}⟩

/-! ## Parts of values (§8.5) -/

/-- “Select the i’th component of vector. The first component is at index i=0.” “The result is the i’th column vector of e.” “The result is the value of
the i’th element of the array value e.” -/
def Value.at (v : Value) (i : Nat) : Evaluated Value := match v.elements[i]? with
  | some part => .ok part
  | none => .error .outOfBounds

/-- “Computes the two-component vector with first component e.I, and second component e.J.” -/
def Value.select (v : Value) (indices : List Nat) : Evaluated Value := match v with
  | .vec s all => match indices.mapM (all[·]?) with
    | some parts => .ok (.vec s parts)
    | none => .error .outOfBounds
  | _ => .error (.unsupported "a swizzle of this value")

/-- “The result is the value of the member with name M from the structure value s.” -/
def Value.member (v : Value) (name : String) : Evaluated Value := match v with
  | .struct members => match members.lookup name with
    | some part => .ok part
    | none => .error (.unsupported s!"the member {name}")
  | _ => .error (.unsupported s!"the member {name}")

/-! ## Operands that are refused where they are known -/

/-- The integers of some components, each with that of the other operand at the same place; a scalar is beside all components of a vector. -/
private def beside (a b : List (Scalar × Approx)) : List (Int × Int) :=
  let n := max a.length b.length
  let of (all : List (Scalar × Approx)) (i : Nat) : Int := ((if all.length = 1 then all[0]? else all[i]?).bind (·.2.toInt?)).getD 0
  (List.range n).map fun i => (of a i, of b i)

/-- The functions of textures that can have an offset, which is their last argument (§17.7). -/
def hasOffset (name : String) : Bool :=
  name ∈ ["textureGather", "textureGatherCompare", "textureSample", "textureSampleBias", "textureSampleCompare", "textureSampleCompareLevel", "textureSampleGrad",
    "textureSampleLevel"]

/-- Why an operator or a built-in function cannot have these operands, of which some are known before the shader runs. `s` is the type of the
components of the first operand. -/
def refuse (s : Scalar) (name : String) (known : List (Option Value)) : Option Fault :=
  let operand (i : Nat) : Option (List (Scalar × Approx)) := (known[i]?.join).map Value.scalars
  let isOutside (low high : Int) (v : Value) : Bool := v.scalars.any fun (_, x) => x.toInt?.any fun n => n < low ∨ high < n
  match name with
  | "/" | "%" =>
    if !s.isInteger then none
    else match operand 0, operand 1 with
      | _, none => none
      | a, some b =>
        if b.any fun (_, x) => x.toInt? = some 0 then some .divisionByZero
        else match a with
          | some a => if s ≠ .u32 ∧ (beside a b).any fun (m, n) => m = s.range.1 ∧ n = -1 then some .quotientOverflow else none
          | none => none
  | "<<" | ">>" =>
    if s = .abstractInt then none
    else match operand 0, operand 1 with
      | _, none => none
      | a, some b =>
        if b.any fun (_, x) => (x.toInt?.getD 0) ≥ s.bits then some .shiftTooFar
        else match name, a with
          -- “If T is a signed integer type, and the e2+1 most significant bits of e1 do not have the same bit value”, “If T is an unsigned integer
          -- type, and any of the e2 most significant bits of e1 are 1”: in both cases the exact result is not a value of the type.
          | "<<", some a =>
            if (beside a b).any fun (m, n) => let r := m * 2 ^ n.toNat; r < s.range.1 ∨ s.range.2 < r then some .shiftOverflow else none
          | _, _ => none
  -- “If low is greater than high, then: It is a shader-creation error if low and high are const-expressions. It is a pipeline-creation error if low
  -- and high are override-expressions.”
  | "clamp" => match operand 1, operand 2 with
    | some low, some high =>
      let isGreater : Approx → Approx → Bool
        | .int a _ _, .int b _ _ => b < a
        | .float a _ _, .float b _ _ => a.compare b = some .gt
        | _, _ => false
      if (low.zip high).any fun (a, b) => isGreater a.2 b.2 then some (.argumentsOf name) else none
    | _, _ => none
  -- “If count + offset is greater than w, then: It is a shader-creation error if count and offset are const-expressions. It is a pipeline-creation
  -- error if count and offset are override-expressions.”
  | "extractBits" | "insertBits" =>
    let first := if name = "extractBits" then 1 else 2
    match operand first, operand (first + 1) with
    | some offset, some count => if (beside offset count).any fun (m, n) => m + n > 32 then some (.argumentsOf name) else none
    | _, _ => none
  -- “If e2 > bias + 1: It is a shader-creation error if e2 is a const-expression. It is a pipeline-creation error if e2 is an override-expression.”
  | "ldexp" => match operand 1, s.format? with
    | some e, some f => if e.any fun (_, x) => (x.toInt?.getD 0) > f.bias + 1 then some (.argumentsOf name) else none
    | _, _ => none
  -- “If edge0 = edge1: It is a shader-creation error if edge0 and edge1 are const-expressions. It is a pipeline-creation error if edge0 and edge1 are
  -- override-expressions.”
  | "smoothstep" => match operand 0, operand 1 with
    | some a, some b =>
      let isSame : Approx → Approx → Bool
        | .float a _ _, .float b _ _ => a.compare b = some .eq
        | _, _ => false
      if (a.zip b).any fun (a, b) => isSame a.2 b.2 then some (.argumentsOf name) else none
    | _, _ => none
  -- “id must be a const-expression in the range [0, 4).” “id must be a const-expression in the range [0, 128).”
  | "quadBroadcast" => if known[1]?.join.any (isOutside 0 3) then some (.argumentsOf name) else none
  -- “If id is outside the range [0, 128), then: It is a shader-creation error if id is a const-expression. It is a pipeline-creation error if id is an
  -- override-expression.” “If delta is greater than 127, then: It is a shader-creation error if delta is a const-expression. It is a pipeline-creation error if delta
  -- is an override-expression.” “If mask is greater than 127, then: It is a shader-creation error if mask is a const-expression. It is a pipeline-creation error if
  -- mask is an override-expression.”
  | "subgroupBroadcast" | "subgroupShuffle" | "subgroupShuffleDown" | "subgroupShuffleUp" | "subgroupShuffleXor" =>
    if known[1]?.join.any (isOutside 0 127) then some (.argumentsOf name) else none
  | _ =>
    if !hasOffset name then none
    else
      -- “Each offset component must be at least -8 and at most 7. Values outside of this range will result in a shader-creation error.”
      let offset : Bool := match known.getLast?.join with
        | some (.vec s all) => s.isInteger && isOutside (-8) 7 (.vec s all)
        | _ => false
      -- “Its value must be at least 0 and at most 3. Values outside of this range will result in a shader-creation error.” No other first argument is a number.
      let component := known.head?.join.any (isOutside 0 3)
      if offset ∨ component then some (.argumentsOf name) else none

/-- Whether `refuse` can say something of an operator or a function whose first operand has components of this type, for some operands. -/
def canRefuse (s : Scalar) (name : String) : Bool := match name with
  | "/" | "%" => s.isInteger
  | "<<" | ">>" => s ≠ .abstractInt
  | "clamp" | "extractBits" | "insertBits" | "ldexp" | "smoothstep" | "quadBroadcast" | "subgroupBroadcast" | "subgroupShuffle" | "subgroupShuffleDown" | "subgroupShuffleUp" | "subgroupShuffleXor" => true
  | _ => hasOffset name

/-- spec 067 FR13: `canRefuse` leaves none out. -/
theorem refusals_are_foreseen (s : Scalar) (name : String) (known : List (Option Value)) (f : Fault) (h : refuse s name known = some f) : canRefuse s name = true := by
  unfold refuse at h
  unfold canRefuse
  split at h <;> simp_all

/-- Why `bufferView` or `bufferArrayView` cannot have an offset, a size or a type, of those that are known (§17.14). `bytes` is the size of the buffer. -/
def refuseView (Γ : Types) (space : AddressSpace) (t : Ty) (name : String) (bytes : Option Nat) (offset size : Option Int) : Option Fault :=
  let least : Int := leastSize Γ t
  let align : Int := (Γ.requiredAlign space t).getD 1
  -- “It is a shader-creation error if offset is a const-expression < 0. It is a pipeline-creation error if offset is an override-expression < 0.” “If offset %
  -- RequiredAlignOf(T, AS) != 0, then: It is a shader-creation error if offset is a const-expression. It is a pipeline-creation error if offset is an
  -- override-expression.”
  let isOffsetWrong := offset.any fun n => n < 0 ∨ n % align ≠ 0
  -- “It is a shader-creation error if MinTypeSize(T) > N.” “If MinTypeSize(T) > N, then: It is a shader-creation error if N is a const-expression. It is a
  -- pipeline-creation error if N is an override-expression.”
  let isTooGreat := bytes.any (least > ·)
  let isSizeWrong := size.any fun n =>
    -- “It is a shader-creation error if size is a const-expression < 0. It is a pipeline-creation error if size is an override-expression < 0.” “An invalid memory
    -- reference is returned if MinTypeSize(T) > size. It is a shader-creation error if size is a const-expression (using 0 for offset if it is not). It is a
    -- pipeline-creation error if size is an override-expression (using 0 for offset if it is not).”
    n < 0 ∨ least > n ∨
    -- “If (size - ArrayOffset(T)) % StrideOf(array<E>) != 0, then: It is a shader-creation error if size is a const-expression. It is a pipeline-creation error if
    -- size is an override-expression.”
    ((arrayAtEnd Γ t).any fun (start, of) => (n - start) % ((Γ.strideOf of).getD 1 : Int) ≠ 0)
  -- “An invalid memory reference is returned if MinTypeSize(T) + offset > N.” “An invalid memory reference is returned if offset + size > N. It is a
  -- shader-creation error if either offset or size is a const-expression (using 0 if a parameter is not). It is a pipeline-creation error if either offset or size is
  -- an override-expression (using 0 if a parameter is not).”
  let isPastEnd := bytes.any fun n =>
    if name = "bufferView" then offset.any fun offset => least + offset > n
    else (offset.isSome ∨ size.isSome) ∧ offset.getD 0 + size.getD 0 > n
  if isOffsetWrong ∨ isTooGreat ∨ isSizeWrong ∨ isPastEnd then some (.argumentsOf name) else none

/-- The same for a call: the types of its arguments, its template list, and the values that are known. -/
def refuseCall (Γ : Types) (s : Scalar) (name : String) (template : List TemplateArgument) (types : List (Option Ty)) (known : List (Option Value)) : Option Fault :=
  let number (i : Nat) : Option Int := (known[i]?.join).bind fun v => (v.scalars.head?).bind (·.2.toInt?)
  let profile := Γ.features.profile
  -- docs/disagreements.md, `wgsl/functions-that-only-run` and `wgsl/ends-of-a-clamp`.
  if (profile.runtimeOnly.lookup name).isSome ∨ profile.clampsWhole ∧ name = "clamp" ∧ known.head?.join.isNone then none
  else if name ≠ "bufferView" ∧ name ≠ "bufferArrayView" then refuse s name known
  else match template, types with
    | [.type t], some (.ptr (.is space) (.buffer size) _) :: _ =>
      let bytes := match size with
        | some (.is n) => some n
        | _ => none
      refuseView Γ space t name bytes (number 1) (number 2)
    | _, _ => none

end Shaders.Wgsl
