import Shaders.Glsl.Abstract
import Shaders.Glsl.Function

/-!
# The rules of the language: names, types and expressions

What GLSL ES 3.00 asks of a shader beyond its grammar, in §4 and §5, with the code that runs as the result. The units are those of GLSL ES 3.00.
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

/-- A scope [4.2.1/1 to 9], with its default precisions [4.5.4/9 to 12]: those of `float` and `int`, which go for vectors, matrices and unsigned integers too [4.5.4/6, 7], and those of samplers. [4.2/1 to
3] -/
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
  /-- Whether a statement in it has returned a value. -/
  hasReturned : Bool := false
  calls : List (Signature × Signature) := []
  next : Nat := 0
  warnings : List Wrong := []
  /-- The constant expressions whose value was asked for, each once with a number: what it does with which others. -/
  origins : Std.HashMap (String × List Nat) Nat := {}
  /-- The constant variables with the numbers of their values. -/
  constants : List (Variable × Nat) := []
deriving Inhabited

abbrev Check := StateT Env (Except Wrong)

/-- An error, at a word of the shader. -/
def fail {α : Type} (place : Nat) (what : String) : Check α := do
  let s ← get
  throw { what, place := ((s.words[place]?).map (·.place)).getD default }

/-! ## Names -/

namespace Env

/-- What a name stands for: what the innermost scope that has it says [4.2.1/6; 4.2.3/4, 5]. [4.2.2/1, 2] -/
def find? (s : Env) (name : String) : Option Entity := s.scopes.findSome? (·.names.lookup name)

/-- Whether a type has an opaque one in it. [4.1.7/2] -/
def hasOpaque (s : Env) (t : Ty) : Bool := (s.structures.all t).any Ty.isOpaque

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

/-- Whether a name is the language's own: what begins with `gl_` is for no variable and no function [3.9/8], and in all browsers for no structure, no field and no block either (`DIFFERENCES.md`). -/
def isReserved (name : String) : Bool := name.startsWith "gl_"

/-- Give a name a meaning in the scope that is open. All names of a scope are of one space [4.2.3/1, 15; 10.3/19; 12.6/4], and none is there twice [3.9/9; 4.2.3/3; 10.3/17]. The functions of the
language are in the outermost scope by the text [4.2.4/1, 2; 12.13/5]; in all browsers they are in one around it, where only a function can't have the name of another one (`DIFFERENCES.md`).
[4.1.8/15; 4.2.3/14, 25, 27, 29, 31; 4.3.6/8]. Six of these names a function can have all the same there [12.12/16; 10.3/44; 12.14/7]. -/
def declare (place : Nat) (name : String) (is : Entity) : Check Unit := do
  let s ← get
  if isReserved name then fail place s!"{name} is reserved"
  let inner := s.scopes.headD {}
  let isFunction : Bool := match is with | .function => true | _ => false
  let isOpen : Bool := name ∈ ["mix", "texelFetch", "texture", "textureGrad", "textureLod", "textureSize"]
  if (inner.names.lookup name).isSome ∨ isFunction ∧ s.version = .es300 ∧ s.version.signatures.contains name ∧ !isOpen then fail place s!"{name} is declared already"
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
/-- Give a precision to the operations that have none of their own: that of what uses their result [4.5.3/19 to 21; 12.5/33, 34, 39]. -/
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

/-- An expression that was checked. `isMixed`: it is no constant expression though its value is known. -/
structure Typed where
  term : Term
  isMixed : Bool := false
deriving Inhabited

namespace Typed

def type (e : Typed) : Ty := e.term.type

/-- Its value, if it is a constant expression [4.3.3/1]. -/
def value? (e : Typed) : Option Value := match e.term, e.isMixed with
  | .constant _ v _, false => some v
  | _, _ => none

/-- The integer that a constant integral expression is [4.3.3/12; 10.3/12]. -/
def integer? (e : Typed) : Option Int := match e.value? with
  | some (.scalar _ (.int n _ _)) => if e.type.isScalarIntegral then some n else none
  | _ => none

end Typed

/-- The result of an operation: its precision is the highest one of its operands [4.5.3/15], and what has none then gets that one [4.5.3/18, 19]. Where no operand has one, it is worked out in `highp`,
which is the default precision or a greater one [4.5.3/22; 12.5/44]; by the text the default has to be there in a fragment shader [4.5.3/23; 10.3/27; 12.5/45], and no browser asks for it (`DIFFERENCES.md`). [4.5.1/32;
4.5.3/25] -/
def made (operands : List Typed) (build : List Term → Option Precision → Term) : Typed :=
  let p := highest (operands.map (·.term.precision))
  let terms := operands.map (·.term)
  { term := build (match p with | some p => Term.settleAll p terms | none => terms) p }

/-- An expression whose result goes to something with a precision [4.5.3/21]. -/
def Typed.toward (e : Typed) (p : Option Precision) : Typed := match p with
  | some p => { e with term := e.term.settle p }
  | none => e

/-- Whether working out an expression changes something. -/
def Term.hasEffects : Term → Bool
  | .step .. | .assign .. | .call .. => true
  | .builtin name all _ _ => name = "modf" || any all
  | .index a b _ _ | .binary _ a b _ _ | .comma a b _ _ => a.hasEffects || b.hasEffects
  | .member a _ _ _ | .swizzle a _ _ _ | .unary _ a _ _ => a.hasEffects
  | .choose a b c _ _ => a.hasEffects || b.hasEffects || c.hasEffects
  | .construct _ all _ => any all
  | .constant .. | .variable .. => false
where
  any : List Term → Bool
    | [] => false
    | t :: rest => t.hasEffects || any rest

/-! ## Expressions (§5) -/

/-- What a name or a part of a variable can be written to [5.8/7 to 11; 10.3/22]: variables, and elements, fields and components of these, with no component twice [5.5/26; 10.3/29]. -/
def Term.isPlace (s : Env) : Term → Bool
  -- Nothing in a structure that has a sampler in it, as in none of these themselves [4.1.7/5; 4.1.8/31, 32].
  | .variable v t _ => !s.hasOpaque t && match v with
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

/-- The component that a letter names, each from a set of its own [5.5/1 to 10]. [5.5/15, 17 to 20] -/
def componentsOf (name : String) : Option (List Nat) :=
  ["xyzw", "rgba", "stpq"].findSome? fun letters => name.toList.mapM fun c => letters.toList.findIdx? (· = c)

/-- The type of `a op b`, if there is one. [5.7/3 to 9; 10.3/1, 3] -/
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
  -- [5.9/59; 12.41/6]
  | "&&" | "||" | "^^" => if a = .scalar .bool ∧ b = .scalar .bool then some (.scalar .bool) else none
  | _ => none

/-- The precision of what a function of the language returns: the one that its prototype has [GLSL ES 3.00: 8/20 to 22], that of its sampler [GLSL ES 3.00: 8/23, 24; 12.5/82], or the highest of its arguments
[GLSL ES 3.00: 8/25]. The functions that read the bits of a number, or make one of bits, give `highp` [8.3/43, 46]. [GLSL ES 3.00: 8/18, 19] -/
def precisionOfResult (f : Signature') (arguments : List Typed) : Option Precision :=
  if f.precision.isSome then f.precision
  else if f.name ∈ ["floatBitsToInt", "floatBitsToUint", "intBitsToFloat", "uintBitsToFloat"] then some .highp
  else match arguments.find? (·.type.isOpaque) with
    | some s => s.term.precision
    | none => highest (arguments.map (·.term.precision))

/-- How deep expressions and statements can be. -/
def mostNested : Nat := 400

/-- The number of a constant expression. One that is written the same way, with the same constants in it, has the same number, and so one value, also where nobody knows which [4.6.3/2, 4; 12.24/16]. None for one with
something else in it. -/
def originOf : (fuel : Nat) → Expr → Check (Option Nat)
  | 0, _ => return none
  | fuel + 1, e => do
    let number (what : String) (of : List (Option Nat)) : Check (Option Nat) := match of.mapM id with
      | none => return none
      | some of => do
        let s ← get
        match s.origins[(what, of)]? with
        | some n => return some n
        | none => do let n := s.origins.size; set { s with origins := s.origins.insert (what, of) n }; return some n
    match e with
    | .int n isUnsigned _ => number (if isUnsigned then "uint" else "int") [some n]
    | .float digits exponent _ => number s!"float {exponent}" [some digits]
    | .bool b _ => number s!"{b}" []
    | .name name _ => do match (← get).find? name with
      | some (.variable v ..) => return (← get).constants.lookup v
      | _ => return none
    | .unary operator a _ => do number s!"{operator} a" [← originOf fuel a]
    | .binary operator a b _ => do number s!"a {operator} b" [← originOf fuel a, ← originOf fuel b]
    | .choose a b c _ => do number "a ? b : c" [← originOf fuel a, ← originOf fuel b, ← originOf fuel c]
    | .index a b _ => do number "a[b]" [← originOf fuel a, ← originOf fuel b]
    | .field a name _ => do number s!"a.{name}" [← originOf fuel a]
    | .call name all _ => do if (← get).version.signatures.contains name then number s!"{name}()" (← all.mapM (originOf fuel)) else return none
    | .construct (.mk _ (.keyword token) none _) all _ => do number s!"{repr token}()" (← all.mapM (originOf fuel))
    | _ => return none

/-- Note the value of a constant variable, which has a precision of its own. -/
def noteConstant (v : Variable) (p : Option Precision) (e : Expr) : Check Unit := do
  if let some n ← originOf mostNested e then
    let s ← get
    let key := (s!"stored {repr p}", [n])
    let n := (s.origins[key]?).getD s.origins.size
    set { s with origins := s.origins.insert key n, constants := (v, n) :: s.constants }

/-- The names of functions that only a fragment shader has [8.9/1]. -/
def derivatives : List String := ["dFdx", "dFdy", "fwidth"]

mutual
/-- Check an expression. `fuel` is how deep it can be. What is constant is worked out here, by the same functions as what runs, so that it has one value wherever it is [4.3.3/13; 4.5.3/17; 4.6.3/1 to
4; 12.5/35, 36; 10.3/10]. -/
def expr : (fuel : Nat) → Expr → Check Typed
  | 0, _ => fail 0 "limit: nesting"
  | fuel + 1, e => match e with
    -- A literal is constant [4.3.3/2] and has no precision [4.5.3/11, 12], and its type is that of its suffix [4.1.3/29, 56, 57].
    | .int n isUnsigned _ => return { term := .constant (.scalar (if isUnsigned then .uint else .int)) (literalInteger n isUnsigned) }
    | .float digits e _ => return { term := .constant (.scalar .float) (literalFloat digits e) }
    | .bool b _ => return { term := .constant (.scalar .bool) (.scalar .bool (.ofBool b)) }
    | .name name place => do match (← get).find? name with
      | some (.variable v t p _ value _) =>
        -- A constant is its value [4.3.3/3, 10].
        match value with
        | some value => return { term := .constant t value p }
        | none => use v; return { term := .variable v t p }
      | some _ => fail place s!"{name} is not a variable"
      -- [GLSL ES 3.00: 4/1; 10.2/5]
      | none => fail place s!"{name} is not declared"
    | .index of i place => do
      let at_ ← expr fuel i
      -- [5.5/32; 5.7/17]
      if !at_.type.isScalarIntegral then fail place "an index is an integer"
      let isIn (n : Nat) : Check Unit := match at_.integer? with
        -- [4.1.9/4, 5; 5.5/34; 5.6/8; 10.3/2, 15, 16]
        | some k => if k < 0 ∨ n ≤ k then fail place s!"the index {k} is out of bounds" else pure ()
        | none => pure ()
      -- Elements of an array [5.7/13; 12.30/5, 6], components of a vector [5.5/27, 31], and columns of a matrix, each with its components then [5.6/1, 2, 4, 5]. An element of a block's array is only
      -- there with one of its
      -- members.
      let a ← expr fuel of
      let (t, n) ← match a.type with
        | .array of n => pure (of, n)
        | .vec b n => pure (.scalar b, n)
        | .mat c r => pure (.vec .float r, c)
        | _ => fail place "this has no elements"
      isIn n
      -- Samplers and the outputs of a fragment shader only with a constant index [4.1.7.1/3; 4.3.6/26; 12.29/8; 12.30/4; 12.29/7; 12.30/10].
      let s ← get
      let isFixed : Bool := match of with
        | .name name _ => match s.find? name with
          | some (.variable _ _ _ _ _ isFixed) => isFixed
          | _ => false
        | _ => false
      if at_.integer?.isNone ∧ (isFixed ∨ (← get).hasOpaque a.type) then fail place "this index has to be constant"
      match a.value?, at_.integer? with
      | some v, some k => return { term := .constant t ((v.elements[k.toNat]?).getD ((← get).structures.undefined t)) a.term.precision }
      | _, _ => return { term := .index a.term at_.term t a.term.precision }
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
        -- [5.7/1, 2]
        | .struct n _ =>
          let fields := (((← get).structures[n]?).map (·.2)).getD []
          let some f := fields.find? (·.name = name) | fail place s!"there is no field {name}"
          match a.value? with
          | some (.struct members) => return { term := .constant f.type ((members.lookup name).getD ((← get).structures.undefined f.type)) f.precision }
          | _ => return { term := .member a.term name f.type f.precision }
        | .vec b n =>
          -- Of any vector [5.5/23]: no more than four, from one set of names, and each one that the vector has [5.5/11, 13, 16; 10.3/20, 21].
          let some components := componentsOf name | fail place s!"{name} names no components"
          if components.length > 4 then fail place "more than four components"
          if components.any (n ≤ ·) then fail place s!"this vector has no {name}"
          let t := Ty.ofSize b components.length
          match a.value? with
          | some v => return { term := .constant t (t.ofScalars (components.map fun i => (scalarsOf v).getD i (.zero b.scalar))) a.term.precision }
          | none => return { term := .swizzle a.term components t a.term.precision }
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
      -- The length of an array is a constant, whatever the array is [4.1.9/33 to 36; 4.3.3/5; 5.7/19 to 21; 12.45/9]. Asking for it reads nothing.
      let s ← get
      let count : Option Nat := match of with
        | .name own _ => match s.find? own with
          | some (.instance_ _ count) => count
          | _ => none
        | _ => none
      let count ← match count with
        | some n => pure (some n)
        | none => do
          let a ← expr fuel of
          modify fun after => { after with used := s.used }
          pure (match a.type with | .array _ n => some n | _ => none)
      match count, name, arguments with
      | some n, "length", [] => return { term := .constant (.scalar .int) (.scalar .i32 (.ofInt n)) }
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
      | some v => return { term := .constant t (unaryValue .highp operator t v) }
      | none => return made [a] fun all p => .unary operator (all.headD a.term) t p
    | .binary operator left right place => do
      let a ← expr fuel left
      let b ← expr fuel right
      let some t := binaryType operator a.type b.type | fail place s!"{operator} is not for these types"
      if (← get).hasOpaque a.type then fail place "a sampler is no operand"
      match a.value?, b.value? with
      | some x, some y =>
        let isSame ← if operator = "==" ∨ operator = "!=" then do
          let (m, n) := (← originOf fuel left, ← originOf fuel right)
          pure (m.isSome && m = n && !(scalarsOf x).any fun c => c matches .float (.nan _) ..)
          else pure false
        return { term := .constant t (if isSame then .scalar .bool (.ofBool (operator = "==")) else binaryValue .highp operator a.type b.type t x y) }
      | _, _ => return made [a, b] fun | [x, y], p => .binary operator x y t (if t.hasPrecision then p else none) | _, _ => a.term
    | .assign operator left right place => do
      let a ← expr fuel left
      let b ← expr fuel right
      -- The same type on both sides [5.8/5, 6], and for `+=` and its like that of the operation [5.8/24 to 27].
      let t := match operator with
        | none => if a.type = b.type then some a.type else none
        | some operator => binaryType operator a.type b.type
      if t ≠ some a.type ∨ a.type = .void then fail place "the types of an assignment differ"
      if !a.term.isPlace (← get) ∨ (← get).hasOpaque a.type then fail place "this cannot be written to"
      return { term := .assign operator a.term (b.toward a.term.precision).term a.type a.term.precision }
    | .choose condition yes no place => do
      let c ← expr fuel condition
      let a ← expr fuel yes
      let b ← expr fuel no
      -- [5.9/69 to 71, 74, 75; 10.3/4, 5]
      if c.type ≠ .scalar .bool then fail place "a condition is a truth value"
      if a.type ≠ b.type then fail place "the two values have different types"
      if (← get).hasOpaque a.type then fail place "a sampler is no operand"
      match c.value? with
      -- Any two operands of one type can stand there, arrays and what is void too, which the text leaves to each implementation [5.7/18; 5.9/98]. With a constant condition it is the operand itself. So one
      -- can write to `(true ? a : b)`, by the text to none [5.8/11]: in all browsers one can (`DIFFERENCES.md`).
      | some (.scalar _ (.bool is true)) => return { if is then a else b with isMixed := a.value?.isNone || b.value?.isNone }
      | c? =>
        let e := made [c, a, b] fun | [c, x, y], p => .choose c x y a.type (if a.type.hasPrecision then p else none) | _, _ => a.term
        -- A constant condition that rests on a number which can be another one: both values are right.
        match c?, a.value?, b.value? with
        | some (.scalar _ (.bool is _)), some x, some y => return { term := .constant a.type (if is then x.join y else y.join x) e.term.precision }
        | _, _, _ => return e
    | .comma first second _ => do
      let a ← expr fuel first
      let b ← expr fuel second
      let isKnown (e : Typed) : Bool := match e.term with | .constant .. => true | _ => false
      -- No constant expression, whatever its operands are [4.3.3/4; 12.43/7]. The value is that of the last one [5.9/66]. They can be void and arrays [5.9/68], which the text leaves to each implementation
      -- [5.7/18; 5.9/98]. In all browsers it is the last one itself, if the first one does nothing: so one can write
      -- to `(a, b)`, a sampler can be in it, which is no operand by the text [4.1.7/4], and it can be the initializer of a global variable (`DIFFERENCES.md`).
      if !a.term.hasEffects ∧ (isKnown a ∨ !isKnown b) then return { b with isMixed := true }
      else return { term := .comma a.term b.term b.type b.term.precision }
    | .construct type arguments place => do
      -- The grammar has it, and all browsers refuse it (`DIFFERENCES.md`).
      if let .struct .. := type.base then fail place "a structure is declared in a constructor"
      let (t, _) ← typeOf fuel false type
      let all ← exprs fuel arguments
      let types := all.map (·.type)
      if (← get).hasOpaque t ∨ t = .void then fail place "nothing makes a value of this type"
      let t ← match t with
        -- The name of a structure [5.4.3/1, 7] with one argument of the same type for each field [5.4/7; 5.4.3/5, 6; 10.3/6, 9], and the type of an array [5.4.4/1] with one for each element [5.4.4/6, 8].
        | .struct n _ =>
          let fields := (((← get).structures[n]?).map (·.2)).getD []
          if types ≠ fields.map (·.type) then fail place "the arguments are not those of the fields" else pure t
        | .array of n =>
          if types.isEmpty ∨ types.any (· ≠ of) then fail place "the arguments are not of the type of the elements"
          else if n ≠ 0 ∧ types.length ≠ n then fail place s!"this array has {n} elements"
          else pure (.array of types.length)
        | t =>
          -- Scalars, vectors and matrices, as many as are needed [5.4/8; 5.4.2/9; 10.3/8], with none behind the last one that is used [5.4.2/10; 10.3/7], and a matrix in a matrix alone [5.4.2/13].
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
      -- It is constant if all arguments are [4.3.3/6].
      match all.mapM (·.value?) with
      | some values => return { term := .constant t (construct (← get).structures t types values) }
      | none => return made all fun terms p => .construct t terms p
    -- A call of a function that somebody has written is no constant expression [4.3.3/9; 12.14/8], and has the type that the function is declared with [5.3/1; 6.1/10].
    | .call name arguments place => do
      let all ← exprs fuel arguments
      let types := all.map (·.type)
      let s ← get
      let own : Option Function := match s.find? name with
        | some .function => s.functions.find? (·.signature = (name, types))
        | _ => none
      -- Beside a function with one of the language's names there is the language's own, for other parameters.
      let isOther : Bool := own.isNone ∧ s.version.signatures.contains name
      match s.find? name, isOther with
      | some .function, false =>
        -- The types match exactly [6.1/31, 35], those of arrays with their sizes [6.1/13] and those of samplers [4.1.7.1/5].
        let some f := own | fail place s!"there is no {name} with these parameters"
        for (a, p) in all.zip f.parameters do
          -- What is copied back needs a place [6.1.1/12, 13, 18].
          if p.passing ≠ .in ∧ !a.term.isPlace s then fail place "an argument cannot be written to"
        modify fun s => { s with calls := match s.current with | some own => (own, f.signature) :: s.calls | none => s.calls }
        let terms := (all.zip f.parameters).map fun (a, p) => (a.toward p.precision).term
        return { term := .call f.signature terms f.returns f.precision }
      | some (.variable ..), _ | some (.type _), _ | some (.instance_ ..), _ => fail place s!"{name} is no function"
      | _, _ =>
        -- Those with textures are for both kinds of shaders [8.8/1].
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
        -- It is constant if all arguments are, which no sampler is [4.3.3/7, 11; 12.14/6].
        match all.mapM (·.value?) with
        | some values => match builtinValue .highp name f.returns types values with
          | some (v, none) => return { term := .constant f.returns v f.precision }
          -- The derivative of a constant is 0 [8.9/33], and constant by the text [4.3.3/8]; in no browser is it constant (`DIFFERENCES.md`).
          | _ => return { term := .comma (.constant f.returns (s.structures.zero f.returns)) (.constant f.returns (s.structures.zero f.returns)) f.returns none }
        | none => return made all fun terms own => .builtin name terms f.returns (if f.returns.hasPrecision then p.or own else none)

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

/-- A type with its precision. An array without a size comes back with 0 elements. `isDeclared`: of a declaration, which needs a precision, its own or the default one [4.5.4/8, 21 to 23; 10.3/26]; a
constructor has none [4.5.3/13, 27]. [4.1.9/13 to 22; 4.5.3/26, 31] -/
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
    -- For numbers and samplers alone [4.5.3/1, 12; 10.3/23; 12.5/9, 18, 81].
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

/-- Declare a structure [4.1.8/1, 9 to 14]; its name can be seen behind it [4.2.2/23]. [GLSL ES 3.00: 4/8] -/
def structureOf : (fuel : Nat) → (name : Option String) → List Member → (place : Nat) → Check Ty
  | 0, _, _, _ => fail 0 "limit: nesting"
  | fuel + 1, name, members, place => do
    let found : List (Field × List Qualifier) ← membersOf fuel members
    -- A precision is all that stands in front of a member [4.1.8/19; 4.3/19; 4.3.2/8].
    if found.any fun (_, qualifiers) => !qualifiers.isEmpty then fail place "a member has a qualifier"
    let fields : List Field := found.map (·.1)
    let s ← get
    let n := s.structures.size
    set { s with structures := s.structures.push (name.getD "", fields) }
    if let some name := name then declare place name (.type n)
    return .struct n (name.getD "")

/-- The members of a structure or a block, each with its qualifiers. They have types that are there already [4.1.8/21] and no structure that is declared in them [4.1.8/26, 27; 12.11/9], arrays with a size
[4.1.8/24], and names of their own [4.1.8/25]. [4.1.8/23] -/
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
        if isReserved name then fail place s!"{name} is reserved"
        let t ← arrayOf fuel place t array
        if t matches .array _ 0 then fail place "an array has no size"
        if (all.map fun (f, _) => f.name).contains name then fail place s!"{name} is there twice"
        all := all ++ [({ name, type := t, precision := p }, qualifiers)]
    return all

/-- The type of a name with brackets behind it, of which there are never two [4.1.9/8, 27]. [4.1.9/1, 9, 28] -/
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
