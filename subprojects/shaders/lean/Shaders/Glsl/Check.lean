import Shaders.Glsl.Abstract
import Shaders.Glsl.Function

/-!
# The rules of the language: names, types and expressions

What GLSL ES 3.00 asks of a shader beyond its grammar [3.1/36, 37], in §4 and §5, with the code that runs as the result. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- What a name stands for [4.2.1/8]. -/
inductive Entity where
  /-- A variable: whether it can be written to, its value if it is a constant expression [4.3.3/3], and whether its elements are only for constant indices [4.3.6/26]. -/
  | variable (is : Variable) (type : Ty) (precision : Option Precision) (isWritable : Bool) (value : Option Value) (isFixed : Bool)
  | type (number : Nat)
  | function
  /-- The name of a uniform block, which is for nothing else [4.3.7/33]. -/
  | block
  /-- The name of a block's instance, with the number of its elements if it is an array [4.3.7/39]. -/
  | instance_ (block : String) (count : Option Nat)
deriving Inhabited

/-- A scope [4.2.1/1 to 9], with its default precisions [4.5.4/9 to 12]: those of `float` and `int`, which go for vectors, matrices and unsigned integers too [4.5.4/6, 7], and those of samplers. -/
structure Scope where
  names : List (String × Entity) := []
  precisions : List (Ty × Precision) := []
deriving Inhabited

/-- A parameter as a declaration has it. -/
structure Parameter where
  passing : Passing
  isConst : Bool
  type : Ty
  precision : Option Precision
deriving DecidableEq, Repr, Inhabited

structure Function where
  signature : Signature
  parameters : List Parameter
  returns : Ty
  precision : Option Precision
  isDefined : Bool
deriving Inhabited

/-- What the rules go through a shader with. -/
structure Env where
  version : Version
  stage : Stage
  words : Array Word
  /-- The number of locations for the outputs of a fragment shader, and the values of the other limits that shaders can ask for [7.3/2]. -/
  limits : List (String × Int) := []
  scopes : List Scope := [{}]
  structures : Structures := #[]
  functions : List Function := []
  variables : List GlobalVariable := []
  blocks : List Block := []
  layout : BlockLayout := {}
  used : List Variable := []
  /-- The function that is gone through, and which one calls which. -/
  current : Option Signature := none
  calls : List (Signature × Signature) := []
  next : Nat := 0
  warnings : List Wrong := []
deriving Inhabited

abbrev Check := StateT Env (Except Wrong)

/-- An error, at a word of the shader. -/
def fail {α : Type} (place : Nat) (what : String) : Check α := do
  let s ← get
  throw { what, place := ((s.words[place]?).map (·.place)).getD default }

/-! ## Names -/

namespace Env

/-- What a name stands for: what the innermost scope that has it says [4.2.1/6; 4.2.3/4, 5]. -/
def find? (s : Env) (name : String) : Option Entity := s.scopes.findSome? (·.names.lookup name)

/-- Whether this is the outermost scope. -/
def isOutermost (s : Env) : Bool := s.scopes.length ≤ 1

/-- The default precision for a type [4.5.4/6, 7, 9 to 13]. -/
def precisionFor (s : Env) : Ty → Option Precision
  | .array of _ => s.precisionFor of
  | t =>
    let key : Ty := match t with
      | .sampler .. => t
      | t => if t.isFloating then .scalar .float else .scalar .int
    s.scopes.findSome? (·.precisions.lookup key)

end Env

/-- Run something in a scope of its own [4.2.1/2, 3]. -/
def inScope {α : Type} (c : Check α) : Check α := do
  modify fun s => { s with scopes := {} :: s.scopes }
  let a ← c
  modify fun s => { s with scopes := s.scopes.drop 1 }
  return a

/-- Give a name a meaning in the scope that is open. All names of a scope are of one space [4.2.3/1, 15], and none is there twice [3.9/9; 4.2.3/3]; the functions of the language are in the outermost
scope [4.2.4/1, 2; 12.13/5]. What begins with `gl_` is not for variables and functions [3.9/8]. -/
def declare (place : Nat) (name : String) (is : Entity) : Check Unit := do
  let s ← get
  let isReserved := match is with
    | .variable .. | .function | .instance_ .. => name.startsWith "gl_"
    | _ => false
  if isReserved then fail place s!"{name} is reserved"
  let inner := s.scopes.headD {}
  if (inner.names.lookup name).isSome ∨ s.isOutermost ∧ s.version = .es300 ∧ s.version.signatures.contains name then fail place s!"{name} is declared already"
  set { s with scopes := { inner with names := (name, is) :: inner.names } :: s.scopes.drop 1 }

/-- Note that a statement reads or writes a variable [3.10.1/1]. -/
def use (v : Variable) : Check Unit := modify fun s => if s.used.contains v then s else { s with used := v :: s.used }

/-! ## Precision -/

def Precision.rank : Precision → Nat
  | .lowp => 0
  | .mediump => 1
  | .highp => 2

/-- The highest precision among some operands, if one has any [4.5.3/15, 18]. -/
def highest (all : List (Option Precision)) : Option Precision := all.foldl (init := none) fun a b => match a, b with
  | some a, some b => if a.rank < b.rank then some b else some a
  | a, b => a.or b

mutual
/-- Give a precision to the operations that have none of their own: that of what uses their result [4.5.3/19 to 21]. -/
def Term.settle (p : Precision) : Term → Term
  | .unary o a t none => .unary o (a.settle p) t (some p)
  | .binary o a b t none => .binary o (a.settle p) (b.settle p) t (some p)
  | .index a i t none => .index (a.settle p) i t (some p)
  | .member a n t none => .member (a.settle p) n t (some p)
  | .swizzle a c t none => .swizzle (a.settle p) c t (some p)
  | .choose c a b t none => .choose (c.settle p) (a.settle p) (b.settle p) t (some p)
  | .comma a b t none => .comma a (b.settle p) t (some p)
  | .construct t all none => .construct t (Term.settleAll p all) (some p)
  | .builtin n all t none => .builtin n (Term.settleAll p all) t (some p)
  | t => t

def Term.settleAll (p : Precision) : List Term → List Term
  | [] => []
  | t :: rest => t.settle p :: Term.settleAll p rest
end

/-- An expression that was checked. `isLoose`: whether it has numbers whose precision nothing in it says [4.5.3/22]. -/
structure Typed where
  term : Term
  isLoose : Bool := false
deriving Inhabited

namespace Typed

def type (e : Typed) : Ty := e.term.type

/-- Its value, if it is a constant expression [4.3.3/1]. -/
def value? (e : Typed) : Option Value := match e.term with
  | .constant _ v _ => some v
  | _ => none

/-- The integer that a constant integral expression is [4.3.3/12]. -/
def integer? (e : Typed) : Option Int := match e.value? with
  | some (.scalar _ (.int n _ _)) => if e.type.isScalarIntegral then some n else none
  | _ => none

end Typed

/-- The result of an operation: its precision is the highest one of its operands [4.5.3/15], and what has none then gets that one [4.5.3/18, 19]. -/
def made (operands : List Typed) (build : List Term → Option Precision → Term) : Typed :=
  let p := highest (operands.map (·.term.precision))
  let isLoose := p.isNone && operands.any fun e => e.isLoose || e.type.isFloating
  let terms := operands.map (·.term)
  { term := build (match p with | some p => Term.settleAll p terms | none => terms) p, isLoose }

/-- An expression whose result goes to something with a precision [4.5.3/21]. -/
def Typed.toward (e : Typed) (p : Option Precision) : Typed := match p with
  | some p => { term := e.term.settle p }
  | none => e

/-- The term of a whole expression. Where nothing says its precision, the default one has to be there [4.5.3/22, 23; 10.3/27]. -/
def whole (place : Nat) (e : Typed) : Check Term := do
  if e.isLoose ∧ ((← get).precisionFor (.scalar .float)).isNone then fail place "nothing says the precision of an expression"
  return e.term

/-! ## Expressions (§5) -/

/-- What a name or a part of a variable can be written to [5.8/7 to 11]: variables, and elements, fields and components of these, with no component twice [5.5/26]. -/
def Term.isPlace (s : Env) : Term → Bool
  | .variable v _ _ => match v with
    | .local n => s.scopes.any fun scope => scope.names.any fun (_, e) => match e with
      | .variable (.local m) _ _ isWritable _ _ => m = n && isWritable
      | _ => false
    | .global name => s.scopes.any fun scope => scope.names.any fun (_, e) => match e with
      | .variable (.global own) _ _ isWritable _ _ => own = name && isWritable
      | _ => false
    | .member .. => false
  | .index a _ _ _ | .member a _ _ _ => a.isPlace s
  | .swizzle a components _ _ => a.isPlace s && components.eraseDups.length = components.length
  | _ => false

/-- The component that a letter names, each from a set of its own [5.5/1 to 10]. -/
def componentsOf (name : String) : Option (List Nat) :=
  ["xyzw", "rgba", "stpq"].findSome? fun letters => name.toList.mapM fun c => letters.toList.findIdx? (· = c)

/-- The type of `a op b`, if there is one. -/
def binaryType (operator : String) (a b : Ty) : Option Ty :=
  let isNumber (t : Ty) : Bool := t.basic?.any (· ≠ .bool)
  -- One of the two can be a scalar that goes with each component of the other one.
  let componentwise (isMatrixToo : Bool) : Option Ty :=
    if a.basic? ≠ b.basic? then none
    else match a, b with
      | .scalar _, .mat .. => if isMatrixToo then some b else none
      | .mat .., .scalar _ => if isMatrixToo then some a else none
      | .scalar _, _ => some b
      | _, .scalar _ => some a
      | .mat .., _ => if a = b ∧ isMatrixToo then some a else none
      | _, _ => if a = b then some a else none
  match operator with
  -- [5.9/14 to 32]
  | "+" | "-" | "/" => if isNumber a ∧ isNumber b then componentwise true else none
  | "*" => if !(isNumber a ∧ isNumber b) then none else match a, b with
    | .mat c r, .mat c' r' => if c = r' then some (.mat c' r) else none
    | .mat c r, .vec .float n => if c = n then some (.vec .float r) else none
    | .vec .float n, .mat c r => if n = r then some (.vec .float c) else none
    | _, _ => componentwise true
  -- [5.9/35 to 43], [5.9/89 to 93]
  | "%" | "&" | "^" | "|" => if a.isIntegral ∧ b.isIntegral then componentwise false else none
  -- [5.9/78 to 83]
  | "<<" | ">>" => if !(a.isIntegral ∧ b.isIntegral) then none else match a, b with
    | .scalar _, .scalar _ | .vec .., .scalar _ => some a
    | .vec _ n, .vec _ m => if n = m then some a else none
    | _, _ => none
  -- [5.9/50 to 52]
  | "<" | ">" | "<=" | ">=" => match a, b with
    | .scalar x, .scalar y => if x = y ∧ x ≠ .bool then some (.scalar .bool) else none
    | _, _ => none
  -- All types but those whose inside nobody sees [4.1.7/4; 5.7/10, 11; 5.9/54 to 56].
  | "==" | "!=" => if a = b ∧ a ≠ .void ∧ !a.isOpaque then some (.scalar .bool) else none
  -- [5.9/59]
  | "&&" | "||" | "^^" => if a = .scalar .bool ∧ b = .scalar .bool then some (.scalar .bool) else none
  | _ => none

/-- Whether a type has an opaque one in it. -/
def Env.hasOpaque (s : Env) (t : Ty) : Bool := (s.structures.all t).any Ty.isOpaque

/-- The precision of what a function of the language returns: the one that its prototype has [8/20 to 22], that of its sampler [8/23, 24], or the highest of its arguments [8/25]. The functions that read the
bits of a number, or make one of bits, give `highp` [8.3/43, 46]. -/
def precisionOfResult (f : Signature') (arguments : List Typed) : Option Precision :=
  if f.precision.isSome then f.precision
  else if f.name ∈ ["floatBitsToInt", "floatBitsToUint", "intBitsToFloat", "uintBitsToFloat"] then some .highp
  else match arguments.find? (·.type.isOpaque) with
    | some s => s.term.precision
    | none => highest (arguments.map (·.term.precision))

/-- The names of functions that only a fragment shader has [8.9/1]. -/
def derivatives : List String := ["dFdx", "dFdy", "fwidth"]

mutual
/-- Check an expression. `fuel` is how deep it can be. -/
def expr : (fuel : Nat) → Expr → Check Typed
  | 0, _ => fail 0 "limit: nesting"
  | fuel + 1, e => match e with
    -- A literal has no precision [4.5.3/11, 12], and its type is that of its suffix [4.1.3/29, 56, 57].
    | .int n isUnsigned _ => return { term := .constant (.scalar (if isUnsigned then .uint else .int)) (literalInteger n isUnsigned) }
    | .float digits e _ => return { term := .constant (.scalar .float) (literalFloat digits e), isLoose := true }
    | .bool b _ => return { term := .constant (.scalar .bool) (.scalar .bool (.ofBool b)) }
    | .name name place => do match (← get).find? name with
      | some (.variable v t p _ value _) =>
        -- A constant is its value [4.3.3/3, 10].
        match value with
        | some value => return { term := .constant t value p }
        | none => use v; return { term := .variable v t p }
      | some _ => fail place s!"{name} is no variable"
      -- [4/1; 10.2/5]
      | none => fail place s!"{name} is not declared"
    | .index of i place => do
      let at_ ← expr fuel i
      if !at_.type.isScalarIntegral then fail place "an index is an integer"
      let isIn (n : Nat) : Check Unit := match at_.integer? with
        -- [4.1.9/4, 5; 5.5/34; 5.6/8]
        | some k => if k < 0 ∨ n ≤ k then fail place s!"the index {k} is out of bounds" else pure ()
        | none => pure ()
      -- An element of a block's array is only there with one of its members.
      let a ← expr fuel of
      let (t, n) ← match a.type with
        | .array of n => pure (of, n)
        | .vec b n => pure (.scalar b, n)
        | .mat c r => pure (.vec .float r, c)
        | _ => fail place "this has no elements"
      isIn n
      -- Samplers and the outputs of a fragment shader only with a constant index [4.1.7.1/3; 4.3.6/26; 12.29/8; 12.30/4].
      let s ← get
      let isFixed : Bool := match of with
        | .name name _ => match s.find? name with
          | some (.variable _ _ _ _ _ isFixed) => isFixed
          | _ => false
        | _ => false
      if at_.integer?.isNone ∧ (isFixed ∨ (← get).hasOpaque a.type) then fail place "this index has to be constant"
      match a.value?, at_.integer? with
      | some v, some k => return { term := .constant t ((v.elements[k.toNat]?).getD ((← get).structures.undefined t)) a.term.precision, isLoose := a.isLoose }
      | _, _ => return { term := .index a.term at_.term t a.term.precision, isLoose := a.isLoose }
    | .field of name place => do
      -- A member of a block by the name of its instance [4.3.7/39, 40], in an array with a constant index [4.3.7/56].
      let ofBlock (block own : String) : Check Typed := do
        let some b := (← get).blocks.find? (·.name = block) | fail place s!"{block} is no block"
        let some (f, _) := b.members.find? (·.1.name = name) | fail place s!"{block} has no {name}"
        use (.member own name)
        return { term := .variable (.member own name) f.type f.precision }
      let instance_ (name : String) : Check (Option (String × Option Nat)) := do match (← get).find? name with
        | some (.instance_ block count) => return some (block, count)
        | _ => return none
      let whole : Check Typed := do
        let a ← expr fuel of
        match a.type with
        | .struct n _ =>
          let fields := (((← get).structures[n]?).map (·.2)).getD []
          let some f := fields.find? (·.name = name) | fail place s!"there is no field {name}"
          match a.value? with
          | some (.struct members) => return { term := .constant f.type ((members.lookup name).getD ((← get).structures.undefined f.type)) f.precision }
          | _ => return { term := .member a.term name f.type f.precision }
        | .vec b n =>
          -- No more than four, from one set of names, and each one that the vector has [5.5/11, 13, 16].
          let some components := componentsOf name | fail place s!"{name} names no components"
          if components.length > 4 then fail place "more than four components"
          if components.any (n ≤ ·) then fail place s!"this vector has no {name}"
          let t := Ty.ofSize b components.length
          match a.value? with
          | some v => return { term := .constant t (t.ofScalars (components.map fun i => (scalarsOf v).getD i (.zero b.scalar))) a.term.precision, isLoose := a.isLoose }
          | none => return { term := .swizzle a.term components t a.term.precision, isLoose := a.isLoose }
        -- Not for scalars [5.5/36].
        | _ => fail place s!"this has no {name}"
      match of with
      | .name own _ => match ← instance_ own with
        | some (block, none) => ofBlock block block
        | some (_, some _) => fail place "an array has no members"
        | none => whole
      | .index (.name own _) i _ => match ← instance_ own with
        | some (block, some n) => do
          let some k := (← expr fuel i).integer? | fail place "the index of a block is constant"
          if k < 0 ∨ n ≤ k then fail place s!"the index {k} is out of bounds"
          ofBlock block s!"{block}[{k}]"
        | some (_, none) => fail place "this is no array"
        | none => whole
      | _ => whole
    | .method of name arguments place => do
      -- The length of an array is a constant, whatever the array is [4.1.9/33 to 35; 4.3.3/5; 5.7/19, 21]. Asking for it reads nothing.
      let before := (← get).used
      let a ← expr fuel of
      modify fun s => { s with used := before }
      match a.type, name, arguments with
      | .array _ n, "length", [] => return { term := .constant (.scalar .int) (.scalar .i32 (.ofInt n)) }
      | _, _, _ => fail place s!"there is no method {name}"
    | .unary operator of place => do
      let a ← expr fuel of
      let t := a.type
      if operator ∈ ["++", "--", "p++", "p--"] then
        -- For numbers, in something that can be written to [5.9/44, 47].
        if !(t.basic?.any (· ≠ .bool)) then fail place s!"{operator} is for numbers"
        if !a.term.isPlace (← get) then fail place "this cannot be written to"
        return { term := .step (operator.startsWith "p") (operator.endsWith "++") a.term t a.term.precision }
      let isRight := match operator with
        | "!" => t = .scalar .bool
        | "~" => t.isIntegral
        | _ => t.basic?.any (· ≠ .bool)
      if !isRight then fail place s!"{operator} is not for this type"
      match a.value? with
      | some v => return { term := .constant t (unaryValue .highp operator t v), isLoose := a.isLoose }
      | none => return made [a] fun all p => .unary operator (all.headD a.term) t p
    | .binary operator left right place => do
      let a ← expr fuel left
      let b ← expr fuel right
      let some t := binaryType operator a.type b.type | fail place s!"{operator} is not for these types"
      if (← get).hasOpaque a.type then fail place "a sampler is no operand"
      match a.value?, b.value? with
      | some x, some y =>
        let isLoose := (made [a, b] fun _ _ => a.term).isLoose
        return { term := .constant t (binaryValue .highp operator a.type b.type t x y), isLoose }
      | _, _ => return made [a, b] fun | [x, y], p => .binary operator x y t (if t.hasPrecision then p else none) | _, _ => a.term
    | .assign operator left right place => do
      let a ← expr fuel left
      let b ← expr fuel right
      -- The same type on both sides [5.8/5], and for `+=` and its like that of the operation [5.8/24 to 27].
      let t := match operator with
        | none => if a.type = b.type then some a.type else none
        | some operator => binaryType operator a.type b.type
      if t ≠ some a.type ∨ a.type = .void then fail place "the types of an assignment differ"
      if !a.term.isPlace (← get) ∨ (← get).hasOpaque a.type then fail place "this cannot be written to"
      let b := b.toward a.term.precision
      return { term := .assign operator a.term b.term a.type a.term.precision, isLoose := b.isLoose }
    | .choose condition yes no place => do
      let c ← expr fuel condition
      let a ← expr fuel yes
      let b ← expr fuel no
      -- [5.9/71, 74, 75]
      if c.type ≠ .scalar .bool then fail place "a condition is a truth value"
      if a.type ≠ b.type then fail place "the two values have different types"
      if (← get).hasOpaque a.type then fail place "a sampler is no operand"
      match c.value?, a.value?, b.value? with
      | some (.scalar _ (.bool is _)), some x, some y => return { term := .constant a.type (if is then x else y) (highest [a.term.precision, b.term.precision]), isLoose := a.isLoose || b.isLoose || c.isLoose }
      | _, _, _ => return made [c, a, b] fun | [c, x, y], p => .choose c x y a.type (if a.type.hasPrecision then p else none) | _, _ => a.term
    | .comma first second place => do
      let a ← expr fuel first
      let b ← expr fuel second
      if (← get).hasOpaque a.type ∨ (← get).hasOpaque b.type then fail place "a sampler is no operand"
      -- No constant expression, whatever its operands are [4.3.3/4; 12.43/7]. The value is that of the last one [5.9/66].
      return { term := .comma a.term b.term b.type b.term.precision, isLoose := a.isLoose || b.isLoose }
    | .construct type arguments place => do
      let (t, _) ← typeOf fuel false type
      let all ← exprs fuel arguments
      let types := all.map (·.type)
      if (← get).hasOpaque t ∨ t = .void then fail place "nothing makes a value of this type"
      let t ← match t with
        -- One argument of the same type for each field [5.4/7; 5.4.3/5, 6], and for each element [5.4.4/6, 8].
        | .struct n _ =>
          let fields := (((← get).structures[n]?).map (·.2)).getD []
          if types ≠ fields.map (·.type) then fail place "the arguments are not those of the fields" else pure t
        | .array of n =>
          if types.isEmpty ∨ types.any (· ≠ of) then fail place "the arguments are not of the type of the elements"
          else if n ≠ 0 ∧ types.length ≠ n then fail place s!"this array has {n} elements"
          else pure (.array of types.length)
        | t =>
          -- Scalars, vectors and matrices, as many as are needed [5.4/8; 5.4.2/9], with none behind the last one that is used [5.4.2/10], and a matrix in a matrix alone [5.4.2/13].
          if types.isEmpty ∨ types.any (·.basic?.isNone) then fail place "these are no arguments of a constructor"
          let isMatrix : Ty → Bool := fun | .mat .. => true | _ => false
          let isSpread := match types, t with
            | [.scalar _], _ => true
            | [only], t => isMatrix t && isMatrix only
            | _, _ => false
          if isMatrix t ∧ types.any isMatrix ∧ types.length > 1 then fail place "a matrix is made of one matrix alone"
          let sizes := types.map Ty.size
          if !isSpread ∧ sizes.sum < t.size then fail place "too few components"
          if !isSpread ∧ sizes.dropLast.sum ≥ t.size then fail place "too many arguments"
          pure t
      match all.mapM (·.value?) with
      | some values => return { term := .constant t (construct (← get).structures t types values), isLoose := (made all fun _ _ => default).isLoose }
      | none => return made all fun terms p => .construct t terms p
    | .call name arguments place => do
      let all ← exprs fuel arguments
      let types := all.map (·.type)
      let s ← get
      match s.find? name with
      | some .function =>
        -- The types match exactly [6.1/31, 35].
        let some f := s.functions.find? (·.signature = (name, types)) | fail place s!"there is no {name} with these parameters"
        for (a, p) in all.zip f.parameters do
          -- What is copied back needs a place [6.1.1/12, 13, 18].
          if p.passing ≠ .in ∧ !a.term.isPlace s then fail place "an argument cannot be written to"
        modify fun s => { s with calls := match s.current with | some own => (own, f.signature) :: s.calls | none => s.calls }
        let terms := (all.zip f.parameters).map fun (a, p) => (a.toward p.precision).term
        return { term := .call f.signature terms f.returns f.precision }
      | some _ => fail place s!"{name} is no function"
      | none =>
        let some own := s.version.signatures[name]? | fail place s!"{name} is not declared"
        let some f := own.find? fun f => f.parameters.map (·.2) = types | fail place s!"there is no {name} with these parameters"
        for (a, isOut, _) in all.zip f.parameters do
          if isOut ∧ !a.term.isPlace s then fail place "an argument cannot be written to"
        if s.stage = .vertex ∧ derivatives.contains name then fail place s!"{name} is for fragment shaders"
        -- A bias is only for fragment shaders [8.8/31, 32]: it is what a function has more than another one with the same name.
        let hasBias := name.startsWith "texture" ∧ own.any fun g => g.parameters.length + 1 = f.parameters.length ∧ g.parameters.map (·.2) = types.dropLast ∧ types.getLast? = some (.scalar .float)
        if s.stage = .vertex ∧ hasBias then fail place "a bias is for fragment shaders"
        -- The offset of texels is constant, and between the limits for it [8.8/60, 61].
        if (name.splitOn "Offset").length > 1 then
          let isBias := hasBias
          let some offset := (if isBias then all.dropLast else all).getLast? | fail place "no offset"
          let some v := offset.value? | fail place "an offset is a constant expression"
          let (least, most) := ((s.limits.lookup "gl_MinProgramTexelOffset").getD (-8), (s.limits.lookup "gl_MaxProgramTexelOffset").getD 7)
          if (scalarsOf v).any fun | .int n _ _ => n < least || most < n | _ => true then fail place "an offset is out of its limits"
        let p := precisionOfResult f all
        match all.mapM (·.value?) with
        | some values =>
          let isLoose := (made all fun _ _ => default).isLoose
          -- Derivatives of constants are 0 [4.3.3/8; 8.9/33]; a texture is never constant [4.3.3/7].
          if derivatives.contains name then return { term := .constant f.returns (s.structures.zero f.returns), isLoose }
          match builtinValue .highp name f.returns types values with
          | some (v, none) => return { term := .constant f.returns v f.precision, isLoose }
          | _ => fail place s!"limit: {name}"
        | none =>
          let e := made all fun terms own => .builtin name terms f.returns (if f.returns.hasPrecision then p.or own else none)
          return { e with isLoose := e.isLoose && p.isNone }

def exprs : (fuel : Nat) → List Expr → Check (List Typed)
  | 0, _ => fail 0 "limit: nesting"
  | _, [] => return []
  | fuel + 1, e :: rest => do return (← expr fuel e) :: (← exprs fuel rest)

/-- The size between brackets: a constant integral expression that is greater than 0 [4.1.9/2, 3; 10.3/13]. -/
def sizeOf : (fuel : Nat) → (place : Nat) → Expr → Check Nat
  | 0, _, _ => fail 0 "limit: nesting"
  | fuel + 1, place, e => do match (← expr fuel e).integer? with
    | some n => if n ≤ 0 then fail place "the size of an array is greater than 0" else return n.toNat
    | none => fail place "the size of an array is a constant integer"

/-- A type with its precision. An array without a size comes back with 0 elements. `isDeclared`: of a declaration, which needs a precision, its own or the default one [4.5.4/8, 21 to 23]; a constructor has none
[4.5.3/13, 27]. -/
def typeOf : (fuel : Nat) → (isDeclared : Bool) → TypeExpr → Check (Ty × Option Precision)
  | 0, _, _ => fail 0 "limit: nesting"
  | fuel + 1, isDeclared, .mk precision base array place => do
    let t ← match base with
      | .keyword token => match Ty.ofToken token with
        | some t => pure t
        | none => fail place "this is no type"
      | .named name => match (← get).find? name with
        | some (.type n) => pure (.struct n name)
        | _ => fail place s!"{name} is no type"
      | .struct name members => structureOf fuel name members place
    -- For numbers and samplers alone [4.5.3/1, 12; 10.3/23].
    if precision.isSome ∧ (!t.hasPrecision ∨ !isDeclared) then fail place "a precision is not for this"
    let p ← if !isDeclared ∨ !t.hasPrecision then pure none
      else match precision.or ((← get).precisionFor t) with
        | some p => pure (some p)
        | none => fail place "nothing says the precision of this type"
    match array with
    | none => return (t, p)
    | some _ => if t = .void then fail place "an array of nothing" else match array with
      | some (some n) => return (.array t (← sizeOf fuel place n), p)
      | _ => return (.array t 0, p)

/-- Declare a structure [4.1.8/1, 9 to 14]; its name can be seen behind it [4.2.2/23]. -/
def structureOf : (fuel : Nat) → (name : Option String) → List Member → (place : Nat) → Check Ty
  | 0, _, _, _ => fail 0 "limit: nesting"
  | fuel + 1, name, members, place => do
    let found : List (Field × List Qualifier) ← membersOf fuel members
    let fields : List Field := found.map (·.1)
    let s ← get
    let n := s.structures.size
    set { s with structures := s.structures.push (name.getD "", fields) }
    if let some name := name then declare place name (.type n)
    return .struct n (name.getD "")

/-- The members of a structure, each with its qualifiers. They have a precision and nothing else in front of them [4.1.8/19], types that are there already [4.1.8/21] and no structure that is declared in them
[4.1.8/26, 27], arrays with a size [4.1.8/24], and names of their own [4.1.8/25]. -/
def membersOf : (fuel : Nat) → List Member → Check (List (Field × List Qualifier))
  | 0, _ => fail 0 "limit: nesting"
  | fuel + 1, members => do
    let mut all : List (Field × List Qualifier) := []
    for member in members do
      let .mk qualifiers type names := member
      match type.base with
      | .struct .. => fail type.place "a structure is declared in another one"
      | _ => pure ()
      let (t, p) ← typeOf fuel true type
      if t = .void then fail type.place "a member is void"
      for (name, array, place) in names do
        let t ← arrayOf fuel place t array
        if t matches .array _ 0 then fail place "an array has no size"
        if (all.map fun (f, _) => f.name).contains name then fail place s!"{name} is there twice"
        all := all ++ [({ name, type := t, precision := p }, qualifiers)]
    return all

/-- The type of a name with brackets behind it, of which there are never two [4.1.9/8, 27]. -/
def arrayOf : (fuel : Nat) → (place : Nat) → Ty → Option (Option Expr) → Check Ty
  | 0, _, _, _ => fail 0 "limit: nesting"
  | fuel + 1, place, t, array => match array with
    | none => return t
    | some size => do
      if t.isArray then fail place "an array of arrays"
      if t = .void then fail place "an array of nothing"
      match size with
      | none => return .array t 0
      | some n => return .array t (← sizeOf fuel place n)
end

end Shaders.Glsl
