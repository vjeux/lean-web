import Shaders.Glsl.Scope

/-!
# Checking expressions

§5 of GLSL ES 3.00 and of GLSL ES 1.00 with the errors of their §10.3 and §11.3: the type and the precision of every expression, and the code that it is. What an expression does besides its value (an assignment, a call, `&&`, `?:`) goes in front
of it as statements, for the interpreter's expressions do nothing but give a value.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Approx Evaluated)
open Check

/-! ## Constants and results -/

/-- The value of an operator or a function if all of its arguments are constants (§4.3.3), and the code for it otherwise. -/
def applied (line : Nat) (name : String) (t : GlslType) (precision : Option Precision) (all : List Typed) (canBeConst : Bool := true) : Check Typed := do
  let isIndex := canBeConst ∧ all.all (·.isIndex)
  match canBeConst, all.mapM (·.value) with
  | true, some values =>
    let v ← worked line (call (← rules) name t.lowered values)
    return { Typed.ofValue line t v.settled precision with isIndex }
  | _, _ => return { line, type := t, precision, term := callTerm name (all.map Typed.read) t.lowered, isIndex }

/-- A value kept with its precision, where that matters. -/
def rounded (e : Typed) : Check Typed := do
  let some p := e.precision | return e
  let isNumber := (e.type.component?).any (· ≠ .bool)
  if (← read).options.isFull ∨ !isNumber ∨ e.value.isSome then return e
  let name := match p with | .low => "glsl:lowp" | .medium => "glsl:mediump" | .high => "glsl:highp"
  return { e with term := callTerm name [e.read] e.type.lowered, isReference := false, target := none }

/-- The value of an expression in a name of its own, so that nothing that comes later changes it. -/
def settledIn (e : Typed) : Check Typed := do
  if e.value.isSome then return e
  let n ← number
  emit (.bind n e.read)
  return { e with term := .value n e.type.lowered, isReference := false, target := none }

/-- The value of an expression, kept if something that stands behind it has code of its own. -/
def kept (e : Typed) (later : List Command) : Check Typed := if later.isEmpty then pure e else settledIn e

/-! ## Operators (§5.9) -/

private def shape? : GlslType → Option (Scalar × Option Nat)
  | .scalar s => some (s, none)
  | .vec n s => some (s, some n)
  | _ => none

/-- The type of `a op b` for the operators of arithmetic and of bits. -/
def arithmeticType (version : Version) (operator : String) (a b : GlslType) : Option GlslType :=
  let isShift := operator = "<<" ∨ operator = ">>"
  let onlyIntegers := isShift ∨ operator ∈ ["%", "&", "|", "^"]
  if onlyIntegers ∧ version = .es100 then none else
  match a, b with
  | .mat c r, .mat c' r' =>
    if onlyIntegers then none
    else if operator = "*" then if c = r' then some (if c' = 1 then .vec r .f32 else .mat c' r) else none
    else if a = b then some a else none
  | .mat c r, .vec n .f32 => if operator = "*" ∧ c = n then some (.vec r .f32) else none
  | .vec n .f32, .mat c r => if operator = "*" ∧ r = n then some (.vec c .f32) else none
  | .mat .., .scalar .f32 => if onlyIntegers then none else some a
  | .scalar .f32, .mat .. => if onlyIntegers then none else some b
  | _, _ => do
    let (s, n) ← shape? a
    let (t, m) ← shape? b
    if s = .bool ∨ t = .bool then none
    else if onlyIntegers ∧ (s = .f32 ∨ t = .f32) then none
    else if isShift then if n = m ∨ m = none then some a else none
    else if s ≠ t then none
    else if n = m then some a
    else if n = none then some b else if m = none then some a else none

/-- `a op b` for two expressions that are read already. -/
def binaryOf (line : Nat) (operator : String) (a b : Typed) : Check Typed := do
  let setting ← read
  -- `1 + 1.0` is the example that §10.3 has for the first of these, and `mat4 * vec3` for the other one.
  let number := if a.type.component?.isSome && b.type.component?.isSome && a.type.component? ≠ b.type.component? then "S0001" else "S0004"
  let wrongTypes : Check Typed := do fail line number s!"{operator} has no meaning for {← nameOf a.type} and {← nameOf b.type}"
  let p := higher a.precision b.precision
  let boolean : GlslType := .scalar .bool
  match operator with
  | "==" | "!=" =>
    if a.type ≠ b.type then wrongTypes
    else
      let structs := (← get).structs
      if a.type = .void ∨ a.type.hasSampler structs then wrongTypes
      else if setting.version = .es100 ∧ a.type.hasArray structs then wrongTypes
      else applied line s!"glsl:{operator}" boolean none [a, b]
  | "<" | ">" | "<=" | ">=" => match a.type, b.type with
    | .scalar s, .scalar t => if s = t ∧ s ≠ .bool then applied line operator boolean none [a, b] else wrongTypes
    | _, _ => wrongTypes
  | "^^" => if a.type = boolean ∧ b.type = boolean then applied line "glsl:^^" boolean none [a, b] else wrongTypes
  | _ => match arithmeticType setting.version operator a.type b.type with
    | some t => do rounded (← applied line s!"glsl:{operator}" t (if operator = "<<" ∨ operator = ">>" then a.precision else p) [a, b])
    | none => wrongTypes

/-- `-x`, `!x` and `~x`. -/
def unaryOf (line : Nat) (operator : String) (a : Typed) : Check Typed := do
  let wrongType : Check Typed := do fail line "S0004" s!"{operator} has no meaning for {← nameOf a.type}"
  let isNumber := (a.type.component?).any (· ≠ .bool)
  let isInteger := (a.type.component?).any (·.isInteger)
  match operator with
  | "+" => if isNumber then return { a with target := none, whyNot := "it is an operation" } else wrongType
  | "-" => if isNumber then applied line "glsl:neg" a.type a.precision [a] else wrongType
  | "!" => if a.type = .scalar .bool then applied line "!" a.type none [a] else wrongType
  | _ => if isInteger then applied line "glsl:~" a.type a.precision [a] else wrongType

/-! ## Assignments (§5.8) -/

/-- Refuse an expression that nothing can be written to. -/
def checkTarget (line : Nat) (e : Typed) : Check Unit := do
  if e.hasRepeated then fail line "S0037" "a component stands there twice"
  if e.target.isNone then fail line "S0027" s!"nothing can be written there: {e.whyNot}"

/-- Write a value. -/
def writeTo (line : Nat) (target value : Typed) : Check Unit := do
  checkTarget line target
  emit (.assign target.term value.read)

/-- One for `++` and `--`, in the type of the operand. -/
private def oneOf (line : Nat) (t : GlslType) : Typed :=
  let s := (t.component?).getD .f32
  Typed.ofValue line (.scalar s) (.scalar s (if s.isInteger then .ofInt 1 else .ofFloat 1))

/-- Refuse what is no operand: a function without a value, a block, and a sampler (§4.1.7). -/
def checkOperand (e : Typed) : Check Unit := do
  if e.isBlock then fail e.line "S0004" "a block is no value"
  if e.type = .void then fail e.line "S0004" "a function that gives nothing"
  if e.type.hasSampler (← structsNow) then fail e.line "S0004" "a sampler is no operand"

/-- The type of a reference to something. -/
def refTo (t : GlslType) : Ty := .ref (.is .function) t.lowered (.is .read_write)

/-- The place that an expression is, in a name of its own, so that nothing that comes later moves it: the indices in it are evaluated now (§5.8, §6.1.1). -/
def settledPlace (e : Typed) : Check Typed := do
  match e.term with
  | .variable .. | .value .. => return e
  | _ =>
    if !e.isReference then return e
    let n ← number
    emit (.bind n e.term)
    return { e with term := .value n ((e.term.type?).getD (refTo e.type)) }

/-! ## Constructors (§5.4) -/

/-- Whether the arguments of a scalar, a vector or a matrix are enough, and whether all of them are used. -/
def checkConstructor (line : Nat) (t : GlslType) (all : List Typed) : Check Unit := do
  let some need := t.count? | fail line "S0007" "nothing is a value of this type"
  if all.isEmpty then fail line "S0009" "a constructor without arguments"
  let counts ← all.mapM fun (e : Typed) => match e.type.count? with
    | some n => pure n
    | none => do fail line "S0007" s!"{← nameOf e.type} in a constructor"
  let isMatrix (e : Typed) : Bool := match e.type with | .mat .. => true | _ => false
  match t, all with
  -- A matrix that is made of a matrix has no other argument.
  | .mat .., [e] => if isMatrix e ∨ counts = [1] then return
  | .mat .., _ => if all.any isMatrix then fail line "S0007" "a matrix beside other arguments"
  | .vec .., [_] => if counts = [1] then return
  | _, _ => pure ()
  if counts.foldl (· + ·) 0 < need then fail line "S0009" "too few arguments for a constructor"
  if (counts.dropLast).foldl (· + ·) 0 ≥ need then fail line "S0008" "an argument of a constructor that is not used"

/-- The highest precision of some expressions. -/
def highestOf (all : List Typed) : Option Precision := all.foldl (fun p e => higher p e.precision) none

def constructorOf (line : Nat) (t : GlslType) (all : List Typed) : Check Typed := do
  checkConstructor line t all
  rounded (← applied line "glsl:construct" t (if (t.component?) = some .bool then none else highestOf all) all)

/-- `S(x, y)`: one argument for each member, in their order and of their types (§5.4.3). -/
def structureOf (line id : Nat) (all : List Typed) : Check Typed := do
  let fields := (((← structsNow)[id]?).map (·.fields)).getD []
  let t : GlslType := .struct id
  if all.length ≠ fields.length then fail line (if all.length < fields.length then "S0009" else "S0008") "a structure needs an argument for each member"
  for (e, f) in all.zip fields do
    checkOperand e
    if e.type ≠ f.type then fail line "S0011" s!"{← nameOf e.type} for the member {f.name}"
  let isIndex := all.all (·.isIndex)
  match all.mapM (·.value) with
  | some values => return { Typed.ofValue line t (.struct ((fields.map (·.name)).zip values)) with isIndex }
  | none => return { line, type := t, term := .call site (.struct (GlslType.structName id)) (all.map Typed.read) (some t.lowered), isIndex }

/-- `float[2](x, y)` (§5.4.4). -/
def arrayOf (line : Nat) (element : GlslType) (count : Option Nat) (all : List Typed) : Check Typed := do
  if all.isEmpty then fail line "S0009" "an array without elements"
  if count.any (· ≠ all.length) then fail line (if count.any (all.length < ·) then "S0009" else "S0008") "an array needs an argument for each element"
  for e in all do
    checkOperand e
    if e.type ≠ element then fail line "S0007" s!"{← nameOf e.type} for an element of the type {← nameOf element}"
  applied line "array" (.array element all.length) (highestOf all) all

/-! ## Parts (§5.5 to §5.7) -/

/-- The components that a swizzle names, and whether they are of one set. -/
def swizzle? (name : String) : Option (List Nat) :=
  let sets := ["xyzw".toList, "rgba".toList, "stpq".toList]
  sets.findSome? fun set => name.toList.mapM fun c => set.idxOf? c

/-- A part of an expression: its value if that is known, and the term for it otherwise. -/
private def partOf (line : Nat) (e : Typed) (type : GlslType) (value : Option Value) (term : Term) : Typed :=
  { e with line, type, value, isBlock := false, isReference := e.isReference && value.isNone, term := match value with
      | some v => .constant type.lowered v
      | none => term }

/-- `e.name`. -/
def fieldOf (line : Nat) (e : Typed) (name : String) : Check Typed := do
  let own (t : GlslType) : Ty := if e.isReference then refTo t else t.lowered
  match e.type with
  | .struct id =>
    let fields := (((← structsNow)[id]?).map (·.fields)).getD []
    let some f := fields.find? (·.name = name) | fail line "S0026" s!"there is no member {name}"
    let value ← e.value.mapM fun v => worked line (v.member name)
    return { partOf line e f.type value (.member e.term name (own f.type)) with precision := f.precision }
  | .vec n s =>
    let some indices := swizzle? name
      | fail line (if name.toList.all fun c => "xyzwrgbastpq".toList.contains c then "S0025" else "S0026") s!"{name} names no components"
    if indices.length > 4 ∨ indices.any (n ≤ ·) then fail line "S0026" s!"{name} has more components than the vector"
    let type : GlslType := if indices.length = 1 then .scalar s else .vec indices.length s
    let value ← e.value.mapM fun v => worked line (match indices with | [i] => v.at i | _ => v.select indices)
    -- A swizzle of a swizzle is one of the same vector.
    let whole := match e.term.type? with | some (.swizzle _ _ size _) => size | _ => .is n
    let term : Term := match indices with
      | [i] => .component e.term i (own type)
      | _ => .swizzle e.term indices (if e.isReference then .swizzle (.is .function) (.is s) whole (.is indices.length) else type.lowered)
    return { partOf line e type value term with hasRepeated := e.hasRepeated || indices.eraseDups.length ≠ indices.length }
  | t => fail line "S0026" s!"{← nameOf t} has no fields"

/-- `e[i]`. Appendix A, §5, of GLSL ES 1.00 says which indices a shader can have, and WebGL 1.0 (§4.3) has no others. -/
def indexOf (line : Nat) (e i : Typed) : Check Typed := do
  if i.type ≠ .scalar .i32 ∧ i.type ≠ .scalar .u32 then fail line "S0002" "an index that is no integer"
  let (count, type) : Nat × GlslType ← match e.type with
    | .array of n => pure (n, of)
    | .vec n s => pure (n, .scalar s)
    | .mat c r => pure (c, .vec r .f32)
    | t => fail line "S0004" s!"{← nameOf t} has no elements"
  if let some n := i.integer? then
    if n < 0 then fail line "S0021" "an index below 0"
    if n ≥ count then fail line "S0020" "an index behind the last element"
  let hasSampler := e.type.hasSampler (← structsNow)
  if ← isOld then
    if !i.isIndex ∧ ((← isFragment) ∨ hasSampler ∨ e.role ≠ some .uniform) then fail line "S0012" "an index that is not made of constants and counters of loops"
  else
    let isArray : Bool := match e.type with | .array .. => true | _ => false
    if i.value.isNone ∧ isArray ∧ (hasSampler ∨ e.isBlock ∨ e.role = some .output) then fail line "S0015" "an index that is no constant"
  let value ← match e.value, i.integer? with
    | some v, some n => some <$> worked line (v.at n.toNat)
    | _, _ => pure none
  let isBlock := e.isBlock
  return { partOf line e type value (.index e.term i.read (if e.isReference then refTo type else type.lowered)) with isIndex := e.isIndex && i.isIndex, isBlock }

end Shaders.Glsl
