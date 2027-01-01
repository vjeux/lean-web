import Shaders.Glsl.Call

/-!
# Every kind of expression

§5 of GLSL ES 3.00 and of GLSL ES 1.00, over the whole tree of an expression. What two operands do stands in the order from the left to the right, which the texts leave open for most operators.
-/

namespace Shaders.Glsl

open Shaders.Wgsl (Scalar Ty Value Term Command Approx)
open Check

/-- What a name is where a variable can stand. -/
def variableOf (line : Nat) (v : Variable) : Check Typed := do
  let isIndex := v.value.isSome || v.isLoopIndex
  match v.term with
  | .variable (.global name) _ => note name false
  | .member (.variable (.global name) _) _ _ => note name false
  | _ => pure ()
  let whyNot := match v.role with
    | .const => s!"{v.name} is a constant"
    | .attribute | .varying => s!"{v.name} is an input"
    | .uniform => s!"{v.name} is a uniform"
    | _ => s!"{v.name} can't be written to here"
  return {
    line, type := v.type, precision := v.precision, value := v.value, isIndex, whyNot, role := some v.role
    term := match v.value with
      | some x => .constant v.type.lowered x
      | none => v.term
    isReference := v.isReference && v.value.isNone
    -- A variable of a function has another name here than any of the shader.
    target := if v.isWritable then some (match v.term with | .variable (.global name) _ => name | _ => s!"own {v.name}") else none
    isBlock := v.block = some v.name }

def nameOnly (line : Nat) (name : String) : Check Typed := do
  match ← lookup name with
  | some (.variable v) => variableOf line v
  | some _ => fail line "S0004" s!"{name} is no variable"
  | none => fail line "G0002" s!"{name} is not declared"

/-- Write a value, and note who is written to. -/
def assignOf (line : Nat) (target value : Typed) : Check Unit := do
  writeTo line target value
  if let some name := target.target then note name true

/-- An expression that is no constant expression, whatever its value is. -/
def asRuntime (e : Typed) : Typed := { e with value := none, isIndex := false, target := none, whyNot := "it is an operation" }

/-- A float from its digits and its power of ten, as the nearest number of 32 bits (§4.1.4). -/
def floatOf (digits : Nat) (exponent : Int) : Approx :=
  let count := (toString digits).length
  let all : Raster.Real.Interval :=
    if digits = 0 ∨ exponent + count < -60 then .point 0
    else if exponent + count > 60 then .point (Raster.Real.twoTo 200)
    else if 0 ≤ exponent then .point ((digits * 10 ^ exponent.toNat : Nat) : Dyadic)
    else Raster.Real.quotient 200 (digits : Dyadic) ((10 ^ (-exponent).toNat : Nat) : Dyadic)
  let f := Raster.Real.binary32
  match Shaders.Wgsl.roundNearest f all.middle with
  | .finite x => .float (.finite x) (Shaders.Wgsl.preserved f all) none
  | x => .float x none none

/-- The types that `?:` and the sequence operator don't take (§5.7, §5.9; WebGL 2.0, §6.26). -/
def checkWhole (line : Nat) (what : String) (e : Typed) : Check Unit := do
  let structs ← structsNow
  let isNew := (← read).options.isNew
  if e.type.hasSampler structs then fail line "S0004" s!"a sampler in {what}"
  if (isNew ∨ (← isOld)) ∧ e.type.hasArray structs then fail line "S0004" s!"an array in {what}"
  if isNew ∧ e.type = .void then fail line "S0004" s!"a function that gives nothing in {what}"

/-- `a && b` and `a || b`, where the second one is only evaluated if the first one leaves it open (§5.9). -/
def shortOf (line : Nat) (operator : String) (a : Typed) (b : Part) : Check Typed := do
  let t : GlslType := .scalar .bool
  if a.type ≠ t ∨ b.1.type ≠ t then fail line "S0004" s!"{operator} needs two truth values"
  let isAnd := operator = "&&"
  let (b, code) := b
  match a.value, b.value with
  | some (.scalar _ x), some (.scalar _ y) =>
    let v : Value := match x, y with
      | .bool p isSure, .bool q isSure' => .scalar .bool (.bool (if isAnd then p && q else p || q) (isSure && isSure'))
      | _, _ => .scalar .bool x
    return { Typed.ofValue line t v with isIndex := a.isIndex && b.isIndex }
  | _, _ =>
    if code.isEmpty then return { line, type := t, term := .binary operator a.read b.read t.lowered, isIndex := a.isIndex && b.isIndex }
    let n ← number
    emit (.declare n t.lowered (some a.read))
    let own := localTerm n t
    let now : Term := .load own t.lowered
    emit (.«if» (if isAnd then now else callTerm "!" [now] t.lowered) (code ++ [.assign own b.read]) [])
    return { line, type := t, term := now }

/-- `c ? a : b`, of which only one is evaluated. -/
def chooseOf (line : Nat) (c : Typed) (a b : Part) : Check Typed := do
  if c.type ≠ .scalar .bool then fail line "S0005" "the condition of ?: is no truth value"
  if a.1.type ≠ b.1.type then fail line "S0006" s!"?: with {← nameOf a.1.type} and {← nameOf b.1.type}"
  checkWhole line "?:" a.1
  let t := a.1.type
  let precision := higher a.1.precision b.1.precision
  match c.value, a.1.value, b.1.value with
  | some (.scalar _ (.bool holds true)), some x, some y => return { Typed.ofValue line t (if holds then x else y) precision with isIndex := c.isIndex && a.1.isIndex && b.1.isIndex }
  | _, _, _ =>
    if t = .void then
      emit (.«if» c.read a.2 b.2)
      return { line, type := t, term := .constant .allTypes (.array []) }
    let n ← number
    emit (.declare n t.lowered none)
    let own := localTerm n t
    emit (.«if» c.read (a.2 ++ [.assign own a.1.read]) (b.2 ++ [.assign own b.1.read]))
    return { line, type := t, precision, term := .load own t.lowered, isIndex := c.isIndex && a.1.isIndex && b.1.isIndex }

/-- `a = b` and `a += b` (§5.8). -/
def assignmentOf (line : Nat) (operator : String) (a b : Part) : Check Typed := do
  emitAll a.2
  let place ← if b.2.isEmpty then pure a.1 else settledPlace a.1
  emitAll b.2
  let value := b.1
  checkOperand value
  let structs ← structsNow
  if (← isOld) ∧ place.type.hasArray structs then fail line "S0004" "an array can't be assigned"
  let v ← if operator = "=" then pure value else binaryOf line (operator.dropEnd 1).toString place value
  if v.type ≠ place.type then fail line "S0001" s!"{← nameOf v.type} for {← nameOf place.type}"
  assignOf line place (← rounded { v with precision := place.precision })
  return { place with line, target := none, whyNot := "that assigns", value := none, isIndex := false }

/-- `++e`, `--e`, `e++` and `e--`. -/
def stepOf (line : Nat) (operator : String) (isPostfix : Bool) (e : Typed) : Check Typed := do
  if !(e.type.component?).any (· ≠ .bool) then fail line "S0004" s!"{operator} has no meaning for {← nameOf e.type}"
  checkTarget line e
  let s := (e.type.component?).getD .f32
  let one := Typed.ofValue line (.scalar s) (.scalar s (if s.isInteger then .ofInt 1 else .ofFloat 1))
  let place ← settledPlace e
  let old ← if isPostfix then settledIn place else pure place
  assignOf line place (← binaryOf line (operator.take 1).toString old one)
  return { (if isPostfix then old else place) with line, target := none, whyNot := "it is an operation", isIndex := false }

/-- The size of an array: a constant integral expression above 0 (§4.1.9). -/
def countOf (e : Typed) : Check Nat := do
  let isInteger := e.type = .scalar .i32 ∨ e.type = .scalar .u32
  match e.integer? with
  | some n =>
    if !isInteger then fail e.line "S0015" "the size of an array is no integer"
    if n ≤ 0 then fail e.line "S0017" "the size of an array is not above 0"
    if n > 2 ^ 24 then lack e.line "an array with more than 2^24 elements"
    return n.toNat
  | none => fail e.line "S0015" "the size of an array is no constant"

/-- The type that a name is, if it is one: a word of the language, or a structure. -/
def typeNamed? (name : String) : Check (Option GlslType) := do
  match GlslType.named? (← read).version name with
  | some t => return some t
  | none => match ← lookup name with
    | some (.struct id) => return some (.struct id)
    | _ => return none

/-- A call of a function that is no constructor. The functions of a shader come first, for GLSL ES 1.00 lets them have the name of a built-in one with other types (§4.2.6). -/
def functionCall (line : Nat) (name : String) (all : List Part) : Check Typed := do
  let types := all.map (·.1.type)
  if let some (.variable _) := ← lookup name then fail line "S0004" s!"{name} is a variable here"
  if all.any (·.1.isBlock) then fail line "S0004" "a block is no value"
  match ← find? name types with
  | some f => callOwn line f all
  | none => match builtin? (← where_) name types with
    | some c =>
      let called ← builtinOf line c (← inOrder all)
      if let .modf := c.lowering then if let some place := (all[1]?).bind (·.1.target) then note place true
      return called
    | none =>
      let shown ← types.mapM nameOf
      let isThere := (← get).functions.any (·.name = name) ∨ (builtinNames (← where_)).contains name
      fail line (if isThere then "S0001" else "G0002") s!"there is no function {name}({", ".intercalate shown})"

mutual
/-- The type of an expression, with the code that it is. What it does besides its value is put behind the code that is there. -/
def expression : Expr → Check Typed
  | .int line n => return Typed.ofValue line (.scalar .i32) (.scalar .i32 (.ofInt (if n ≥ 2 ^ 31 then (n : Int) - 2 ^ 32 else n)))
  | .uint line n => return Typed.ofValue line (.scalar .u32) (.scalar .u32 (.ofInt n))
  | .float line digits exponent => return Typed.ofValue line (.scalar .f32) (.scalar .f32 (floatOf digits exponent))
  | .bool line b => return Typed.ofValue line (.scalar .bool) (.scalar .bool (.ofBool b))
  | .name line name => nameOnly line name
  | .paren line e => return { ← expression e with line }
  | .call line name all => do
    let parts ← expressions all
    match ← typeNamed? name with
    | some (.struct id) => structureOf line id (← inOrder parts)
    | some t =>
      if t.count?.isNone then fail line "S0007" s!"nothing is a value of {name}"
      for (e, _) in parts do checkOperand e
      constructorOf line t (← inOrder parts)
    | none => functionCall line name parts
  | .arrayOf line name count all => do
    if ← isOld then fail line "G0001" "GLSL ES 1.00 has no constructors of arrays"
    let some t ← typeNamed? name | fail line "G0002" s!"{name} is no type"
    if t = .void ∨ t.hasSampler (← structsNow) then fail line "S0007" s!"{name} can't be in an array that is made"
    let count ← match count with
      | some e => some <$> (countOf =<< expression e)
      | none => pure none
    arrayOf line t count (← inOrder (← expressions all))
  | .length line e => do
    let e ← expression e
    match e.type with
    | .array _ n => return Typed.ofValue line (.scalar .i32) (.scalar .i32 (.ofInt n))
    | t => fail line "S0026" s!"{← nameOf t} has no length"
  | .index line e i => do
    let parts := [← collect (expression e), ← collect (expression i)]
    match parts with
    | [(e, code), (i, code')] => do
      emitAll code
      let e ← if code'.isEmpty then pure e else if e.isReference then settledPlace e else settledIn e
      emitAll code'
      indexOf line e i
    | _ => lack line "an index"
  | .field line e name => do fieldOf line (← expression e) name
  | .unary line operator e => do
    let e ← expression e
    checkOperand e
    if operator = "++" ∨ operator = "--" then stepOf line operator false e else unaryOf line operator e
  | .postfix line operator e => do
    let e ← expression e
    checkOperand e
    stepOf line operator true e
  | .binary line operator a b => do
    let a ← collect (expression a)
    let b ← collect (expression b)
    checkOperand a.1
    checkOperand b.1
    if operator = "&&" ∨ operator = "||" then
      emitAll a.2
      shortOf line operator (← if b.2.isEmpty then pure a.1 else settledIn a.1) b
    else match ← inOrder [a, b] with
      | [a, b] => binaryOf line operator a b
      | _ => lack line operator
  | .choose line c a b => do
    let c ← expression c
    let a ← collect (expression a)
    let b ← collect (expression b)
    chooseOf line c a b
  | .assign line operator a b => do
    let a ← collect (expression a)
    let b ← collect (expression b)
    assignmentOf line operator a b
  -- §4.3.3 of GLSL ES 3.00 has no constant expressions with this operator, and §5.10 of GLSL ES 1.00 has them.
  | .sequence line a b => do
    let a ← expression a
    checkWhole line "a sequence" a
    let b ← expression b
    checkWhole line "a sequence" b
    let isConst := (← isOld) ∧ a.value.isSome
    return if isConst then { b with line, target := none, whyNot := "it is an operation" } else { asRuntime b with line }

/-- Some expressions, each with its own code. -/
def expressions : List Expr → Check (List Part)
  | [] => return []
  | e :: rest => return (← collect (expression e)) :: (← expressions rest)
end

end Shaders.Glsl
