import Shaders.Wgsl.Accuracy
import Shaders.Wgsl.Convert
import Shaders.Wgsl.Reorder

/-!
# What operators and numeric functions do

The operators of WGSL §8.7 to §8.10 and the functions of §17.3, §17.5, §17.9 and §17.10, on values. Operators are called by their signs, and `-x`,
`~x` and `!x` are `neg`, `~` and `!`. What a function makes of floating point numbers is the value nearest to the exact one, or what the
expression gives that §15.7.4.1 has for it; its bounds are those of all results that the text allows.
-/

namespace Shaders.Wgsl

open Raster.Real

/-- Where something is evaluated. -/
structure Context where
  /-- Before a shader runs: in a const-expression or in an override-expression. -/
  isEarly : Bool
  /-- Whether bounds of all allowed results are worked out. -/
  hasBounds : Bool := true
  /-- Where something else is done than what the text says. -/
  profile : Profile := .standard
deriving Repr

/-! ## Functions of integers (§17.5) -/

/-- “w is the bit width of T; o = min(offset, w); c = min(count, w - o)” -/
private def field (offset count : Int) : Nat × Nat :=
  let o := min offset.toNat 32
  (o, min count.toNat (32 - o))

/-- A function of integers, for integers that are known. -/
def integerFunction (s : Scalar) (name : String) (all : List Int) : Evaluated Int :=
  let bits (n : Int) : Nat := toBits s n
  match name, all with
  -- §8.8: “If T is an integer scalar type and e evaluates to the largest negative value, then the result is e.”
  | "neg", [a] => .ok (wrap s (-a))
  -- §8.10: “Each bit in the result is the opposite of the corresponding bit in e.”
  | "~", [a] => .ok (wrap s (-a - 1))
  -- “If e is an unsigned integer scalar type, then the result is e. If e is a signed integer scalar type and evaluates to the largest negative
  -- value, then the result is e.”
  | "abs", [a] => .ok (wrap s a.natAbs)
  | "sign", [a] => .ok a.sign
  | "max", [a, b] => .ok (max a b)
  | "min", [a, b] => .ok (min a b)
  -- “If T is an integer type, then the result is min(max(e, low), high).”
  | "clamp", [e, low, high] => .ok (min (max e low) high)
  -- “The number of consecutive 0 bits starting from the most significant bit of e, when T is a scalar type.”
  | "countLeadingZeros", [a] => .ok (if bits a = 0 then 32 else 31 - (bits a).log2)
  -- “The number of 1 bits in the representation of e.”
  | "countOneBits", [a] => .ok ((List.range 32).filter fun i => (bits a).testBit i).length
  -- “The number of consecutive 0 bits starting from the least significant bit of e, when T is a scalar type.”
  | "countTrailingZeros", [a] => .ok (((List.range 32).find? fun i => (bits a).testBit i).getD 32)
  -- “The result is 0 if c is 0. Otherwise, bits 0..c - 1 of the result are copied from bits o..o + c - 1 of e. Other bits of the result are the same
  -- as bit c - 1 of the result.” Of an unsigned one: “Other bits of the result are 0.”
  | "extractBits", [e, offset, count] =>
    let (o, c) := field offset count
    let n := bits e >>> o % 2 ^ c
    .ok (if c = 0 then 0 else if s = .i32 ∧ n.testBit (c - 1) then (n : Int) - 2 ^ c else n)
  -- “-1 if e is 0 or -1. Otherwise the position of the most significant bit in e that is different from e’s sign bit.” “T(-1) if e is zero. Otherwise
  -- the position of the most significant 1 bit in e.”
  | "firstLeadingBit", [a] =>
    let n := if a < 0 then bits (-a - 1) else bits a
    .ok (if n = 0 then wrap s (-1) else n.log2)
  -- “T(-1) if e is zero. Otherwise the position of the least significant 1 bit in e.”
  | "firstTrailingBit", [a] => .ok (((List.range 32).find? fun i => (bits a).testBit i).elim (wrap s (-1)) (·))
  -- “The result is e if c is 0. Otherwise, bits o..o + c - 1 of the result are copied from bits 0..c - 1 of newbits. Other bits of the result are
  -- copied from e.”
  | "insertBits", [e, newbits, offset, count] =>
    let (o, c) := field offset count
    let mask := (2 ^ c - 1) <<< o
    .ok (ofBits s ((bits e &&& (2 ^ 32 - 1 - mask)) ||| ((bits newbits <<< o) &&& mask)))
  -- “The bit at position k of the result equals the bit at position 31 -k of e.”
  | "reverseBits", [a] => .ok (ofBits s ((List.range 32).foldl (fun n i => 2 * n + if (bits a).testBit i then 1 else 0) 0))
  | _, [a, b] => integerOperator s name a b
  | _, _ => .error (.unsupported s!"the function {name}")

/-- The functions of integers that never fall in any argument, so that their bounds are the results for the bounds. -/
private def neverFalls (name : String) : Bool := name ∈ ["max", "min", "clamp", "sign"]

/-- The same for integers of which bounds are known. -/
def integers (s : Scalar) (name : String) (all : List (Int × Int × Int)) : Evaluated Approx := do
  let n ← integerFunction s name (all.map (·.1))
  if all.all fun (_, low, high) => low = high then return .ofInt n
  else if neverFalls name then
    return .int n (← integerFunction s name (all.map (·.2.1))) (← integerFunction s name (all.map (·.2.2)))
  else match all with
    | [(_, a, b), (_, c, d)] => let (low, high) := integerRange s name a b c d; return .int n low high
    | _ => return .int n s.range.1 s.range.2

/-! ## Scalars -/

private def isComparison (name : String) : Bool := name ∈ ["==", "!=", "<", "<=", ">", ">="]

/-- The values and the bounds of floating point numbers. -/
private def parts (all : List Approx) : List Extended × List (Option Interval) :=
  (all.map fun | .float x _ _ => x | _ => .nan none, all.map fun | .float _ i _ => i | _ => none)

/-- The functions that IEEE 754 has (its clauses 5.4.1 and 9.2). §15.7.2: “The intermediate result for an operation produces overflow, infinity, or a NaN if and only if IEEE-754 would
require the operation to signal an overflow, invalid operation, or division by zero exception.” So for these the exact result says whether there is an error, and the formula of the table only says how
far a result can be from it: `asinh(-10000.0f)` is a number, though `x + sqrt(x * x + 1.0)` is 0 there. Of the others §15.7.4 says: “When evaluating the inherited-from expression, subexpression
evaluations are subject to other rules for floating-point evaluation, including those regarding rounding, overflow, reassociation, fusion, and flush-to-zero.” So `normalize(vec2(1e20f, 1e20f))` is an
error where it has to be known, because its `dot` is too great. “A WebGPU implementation may implement the operation differently, with better accuracy or with greater tolerance for extreme inputs”, and
where browsers do is in `docs/open-points.md`.

IEEE 754 has `fma` too (its clause 5.4.1), and it is none of these. §15.7.2: “Some built-in functions in WGSL have different semantics from the corresponding IEEE-754 operation.” “For example the WGSL
§ 17.5.32 fma function may expand to an ordinary multiply (including a rounding step) and an add (and another rounding step), while the IEEE-754 fusedMultiplyAdd operation requires that only final rounding
step occurs.” So its product can overflow by itself. -/
def isOfIeee (name : String) : Bool :=
  name ∈ ["sqrt", "inverseSqrt", "exp", "exp2", "log", "log2", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "pow"]

/-- A function of floating point numbers. `formula` evaluates an expression of §15.7.4.1 for its arguments. -/
def floats (c : Context) (s : Scalar) (f : Format) (name : String) (all : List Approx)
    (formula : List String → String → Evaluated Value) : Evaluated Approx :=
  let (values, ranges) := parts all
  let ranges := ranges.map (·.map (flushed f))
  if isComparison name then match values, ranges with
    | [a, b], [some i, some j] => .ok (.bool (compareBy name (a.compare b)) (isDecided name i.low i.high j.low j.high))
    | [a, b], _ => .ok (.bool (compareBy name (a.compare b)) false)
    | _, _ => .error (.unsupported s!"the operator {name}")
  else match accuracyTable.get.rows[name]? with
    | none => .error (.unsupported s!"the function {name}")
    | some row =>
      let own := operation f name
      let inherited (expression : String) : Allowed := match formula row.parameters expression with
        | .ok (.scalar _ (.float _ range _)) => .ofRange range
        | _ => .any
      let range := if !c.hasBounds then none else
        row.range name s f ranges (own.bind fun o => (ranges.mapM id).bind o.bounds) inherited
      -- The expressions that a function is as accurate as; there is one of them for each kind of argument.
      let expression := (row.f32.findSome? fun
        | .inherited e | .inheritedByShape _ e => some e
        | .worse all => all.findSome? fun | .inherited e => some e | _ => none
        | _ => none)
      match own, expression with
      | some o, some e =>
        -- `x % y` is exact here, and its quotient can be too great where the remainder is not.
        if c.isEarly ∧ !isOfIeee name then match formula row.parameters e with
          | .ok _ => finish c.isEarly ((o.exact values).nearest f) range
          | .error fault => match finish c.isEarly ((o.exact values).nearest f) range with
            | .ok _ => .error fault.inside
            | .error own => .error own
        else finish c.isEarly ((o.exact values).nearest f) range
      | some o, none => finish c.isEarly ((o.exact values).nearest f) range
      | none, none => .error (.unsupported s!"the function {name}")
      | none, some e => match formula row.parameters e with
        | .ok (.scalar _ (.float x _ _)) => finish c.isEarly x range
        | .ok _ => .error (.unsupported s!"the function {name}")
        | .error fault => .error fault.inside

/-- A function of scalars of one type. -/
def scalars (c : Context) (s : Scalar) (name : String) (all : List Approx) (formula : List String → String → Evaluated Value) :
    Evaluated (Scalar × Approx) :=
  match s.format? with
  | some f => (floats c s f name all formula).map fun x =>
    (if isComparison name then .bool else s, if c.hasBounds then x.madeBy f name all else x)
  | none =>
    if s = .bool then match name, all with
      | "!", [.bool a isSure] => .ok (.bool, .bool (!a) isSure)
      | _, [.bool a isSure, .bool b isSure'] => .ok (.bool, boolOperator name a isSure b isSure')
      | _, _ => .error (.unsupported s!"the function {name}")
    else
      let triples := all.map fun | .int n low high => (n, low, high) | _ => (0, 0, 0)
      if isComparison name then match triples with
        | [(a, low, high), (b, low', high')] =>
          .ok (.bool, .bool (compareBy name (some (compare a b))) (isDecided name low high low' high'))
        | _ => .error (.unsupported s!"the operator {name}")
      -- docs/disagreements.md, `wgsl/far-shifts`.
      else if c.profile.losesFarShifts ∧ s = .abstractInt ∧ (name = "<<" ∨ name = ">>") ∧ triples[1]?.any (64 ≤ ·.1) then
        if name = ">>" then .ok (s, .ofInt 0) else .error .abstractOverflow
      else (integers s name triples).map (s, ·)

/-! ## Vectors and matrices -/

/-- The type of the components of a value. -/
def Value.scalarType? : Value → Option Scalar
  | .scalar s _ | .vec s _ | .mat s _ => some s
  | _ => none

/-- The component with a number, or the scalar itself, which stands for all components of a vector. -/
private def component (i : Nat) : Value → Option Approx
  | .scalar _ x => some x
  | .vec _ all => all[i]?
  | _ => none

/-- How many components the first vector among some values has. -/
private def width (all : List Value) : Option Nat := all.findSome? fun
  | .vec _ all => some all.length
  | _ => none

/-- A function of scalars for each component. -/
def componentwise (name : String) (f : List Approx → Evaluated (Scalar × Approx)) (all : List Value) : Evaluated Value :=
  let of (i : Nat) : Evaluated (Scalar × Approx) := match all.mapM (component i) with
    | some all => f all
    | none => .error (.unsupported s!"the function {name}")
  match width all with
  | none => (of 0).map fun (s, x) => .scalar s x
  | some n => ((List.range n).mapM of).map fun results => .vec ((results.head?.map (·.1)).getD .bool) (results.map (·.2))

private def transposed (rows : Nat) (columns : List (List Approx)) : List (List Approx) :=
  (List.range rows).map fun i => columns.filterMap (·[i]?)

/-- The scalar of a value, or none. -/
private def scalar? : Evaluated Value → Evaluated Approx
  | .ok (.scalar _ x) => .ok x
  | .ok _ => .error (.unsupported "a scalar")
  | .error fault => .error fault

mutual
/-- What an expression of §15.7.4.1 stands for. Its literals are of the type of its arguments. -/
def evalFormula (s : Scalar) (call : String → List Value → Evaluated Value) (names : List (String × Value)) : Expr → Evaluated Value
  | .literal _ token text => do
    let (own, x) ← literalValue token text
    if own = .bool then return .scalar .bool x
    -- An index stays what it is.
    else if own = .abstractInt then return .scalar own x
    else return .scalar s (← convertScalar true own s x)
  | .name n none => match names.lookup n.text with
    | some v => .ok v
    | none => .error (.unsupported s!"the name {n.text}")
  | .paren _ e => evalFormula s call names e
  | .unary _ op e => do call (if op = "-" then "neg" else op) [← evalFormula s call names e]
  | .binary _ op a b => do call op [← evalFormula s call names a, ← evalFormula s call names b]
  | .index _ base i => do
    let base ← evalFormula s call names base
    match ← evalFormula s call names i with
    | .scalar _ (.int n _ _) => match base.elements[n.toNat]? with
      | some v => return v
      | none => throw .outOfBounds
    | _ => throw .outOfBounds
  | .call f none arguments => do call f.text (← evalFormulas s call names arguments)
  | _ => .error (.unsupported "an expression of §15.7.4.1")

def evalFormulas (s : Scalar) (call : String → List Value → Evaluated Value) (names : List (String × Value)) :
    List Expr → Evaluated (List Value)
  | [] => .ok []
  | e :: rest => do return (← evalFormula s call names e) :: (← evalFormulas s call names rest)
end

/-- The value of an expression of the table for some arguments; of a definition, that of what the name stands for. -/
def evalText (s : Scalar) (call : String → List Value → Evaluated Value) (names : List String) (arguments : List Value) (text : String) :
    Evaluated Value :=
  match accuracyTable.get.expressions[text]? with
  | some (_, e) => evalFormula s call (names.zip arguments) e
  | none => .error (.unsupported s!"the expression {text}")

/-- “Same as mat2x2(vec2(e1,e2), vec2(e3,e4)).” -/
def columnsOf (rows : Nat) (all : List Approx) : List (List Approx) :=
  (List.range (all.length / max rows 1)).map fun i => (all.drop (i * rows)).take rows

/-- The functions whose expressions in the table are about whole vectors, and not about their components. -/
private def isAboutVectors (name : String) : Bool := name ∈ ["distance", "normalize", "reflect", "faceForward"]

/-- Whether something is an operator that §15.7.5 lets stand in another order. -/
private def isArithmetic (name : String) : Bool := name ∈ ["+", "-", "*", "/", "neg"]

/-- A component of a product of matrices, with the bounds that other orders of the products around it have. -/
private def ofProduct (c : Context) (s : Scalar) (a b : List Approx) (x : Approx) : Approx := match c.hasBounds, s.format? with
  | true, some f =>
    let isNested := (a ++ b).any fun x => (Operations.of false x).any (·.roundings > 0)
    x.reordered f isNested (Operations.dot a b)
  | _, _ => x

/-- The value of an operator or a numeric function. An expression that a function is as accurate as is made of other functions, and `fuel` is
more than there are such steps. -/
def apply : (fuel : Nat) → Context → (name : String) → List Value → Evaluated Value
  | 0, _, name, _ => .error (.unsupported s!"the function {name}")
  | fuel + 1, c, name, all =>
    -- What a function is given and what it gives is outside of the expressions that it is computed with.
    let all := if isArithmetic name then all else all.map Value.settled
    let of (c : Context) (name : String) (all : List Value) : Evaluated Value :=
      if isArithmetic name then apply fuel c name all else (apply fuel c name all).map Value.settled
    -- What is not finite inside of an expression of the table is an error where IEEE 754 does not have the function itself.
    let inner := of { c with isEarly := c.isEarly && !isOfIeee name }
    let own := of c
    let s := (all.findSome? Value.scalarType?).getD .bool
    -- A result that is made with the functions of the module's own expressions has to be finite too.
    let whole (v : Evaluated Value) : Evaluated Value := do
      let v ← v
      if c.isEarly then
        let isFinite : Approx → Bool := fun | .float (.finite _) _ _ => true | .float _ _ _ => false | _ => true
        match v with
        | .scalar _ x => if isFinite x then return v else throw .floatOverflow
        | .vec _ all => if all.all isFinite then return v else throw .floatOverflow
        | .mat _ columns => if columns.all (·.all isFinite) then return v else throw .floatOverflow
        | v => return v
      else return v
    let named (names : List (String × Value)) (expression : String) : Evaluated Value :=
      evalText s inner (names.map (·.1)) (names.map (·.2)) expression
    -- What the table says that this function is as accurate as.
    let row := accuracyTable.get.rows[name]?
    let sources := (row.map (·.f32)).getD []
    let parameters := ((row.map (·.parameters)).getD []).zip all
    match name, all with
    -- “Component-wise scaling: (m * s)[i][j] is m[i][j] * s”
    | "*", [.mat s columns, .scalar t x] => (columns.mapM fun column => own "*" [.vec s column, .scalar t x]).map (matrix s)
    | "*", [.scalar t x, .mat s columns] => (columns.mapM fun column => own "*" [.scalar t x, .vec s column]).map (matrix s)
    -- “Linear algebra matrix-column-vector product: Component i of the result is dot(transpose(m)[i],v)”
    | "*", [.mat s columns, .vec t v] =>
      let rows := (columns.head?.map (·.length)).getD 0
      ((transposed rows columns).mapM fun row => (scalar? (own "dot" [.vec s row, .vec t v])).map (ofProduct c s row v)).map (.vec s)
    -- “Linear algebra row-vector-matrix product: transpose(transpose(m) * transpose(v))”
    | "*", [.vec t v, .mat s columns] =>
      (columns.mapM fun column => (scalar? (own "dot" [.vec t v, .vec s column])).map (ofProduct c s v column)).map (.vec s)
    -- “Linear algebra matrix product.”: each column of the product is the first matrix times a column of the second.
    | "*", [.mat s a, .mat t b] =>
      let rows := (a.head?.map (·.length)).getD 0
      (b.mapM fun (column : List Approx) => (transposed rows a).mapM fun row =>
        (scalar? (own "dot" [.vec s row, .vec t column])).map (ofProduct c s row column)).map (.mat s)
    -- “results are computed component-wise, column i of the result is e1[i] + e2[i]”
    | _, [.mat s a, .mat t b] => ((a.zip b).mapM fun (x, y) => own name [.vec s x, .vec t y]).map (matrix s)
    -- “Returns the transpose of e.”
    -- It is in the table, so a subnormal number may be flushed to zero in it.
    | "transpose", [.mat s columns] =>
      let f := s.format?.getD binary32
      .ok (.mat s ((transposed ((columns.head?.map (·.length)).getD 0) columns).map (·.map fun | .float x range _ => .float x (range.map (flushed f)) none | x => x)))
    -- “Returns the determinant of e.”, by the minors of the first column. Any result is allowed.
    | "determinant", [.mat s columns] => determinant c.isEarly s columns
    -- “Returns true if each component of e is true.” “Returns true if any component of e is true.”
    | "all", [.vec _ all] => .ok (.scalar .bool (reduce "&" all))
    | "any", [.vec _ all] => .ok (.scalar .bool (reduce "|" all))
    | "all", [v] | "any", [v] => .ok v
    -- “Returns t when cond is true, and f otherwise.” “Result component i is evaluated as select(f[i], t[i], cond[i]).”
    | "select", [f, t, .scalar _ cond] => match f, t with
      | .scalar s x, .scalar _ y => .ok (.scalar s (choose s cond x y))
      | .vec s x, .vec _ y => .ok (.vec s ((x.zip y).map fun (x, y) => choose s cond x y))
      | _, _ => .error (.unsupported "select")
    | "select", [.vec s x, .vec _ y, .vec _ cond] => .ok (.vec s ((x.zip (y.zip cond)).map fun (x, y, cond) => choose s cond x y))
    -- “Returns the dot product of e1 and e2.”
    | "dot", [.vec s a, .vec _ b] => do
      let terms ← (a.zip b).mapM fun (x, y) => (if s.isInteger then own else inner) "*" [.scalar s x, .scalar s y]
      -- “Inherited from sum of x[i] * y[i]”: the bounds of a sum are those of every order.
      let first :: rest := terms | throw (.unsupported "dot")
      match ← rest.foldlM (fun sum term => (if s.isInteger then own else inner) "+" [sum, term]) first with
      | .scalar _ (.float x range _) => return .scalar s (← finish c.isEarly x (if s = .abstractFloat then none else range))
      | v => whole (.ok v)
    -- “Returns the cross product of e1 and e2.”: a[1] × b[2] − a[2] × b[1], and so on.
    | "cross", [a, b] => match sources with
      | [.inheritedByIndex e first second] => do
        let of (i j : Nat) : Evaluated Approx := scalar? (named
          -- Reading (`docs/spec-issues/wgsl-slips.md`): the row is about `cross(x, x)`, and its expression about `x` and `y`.
          [("x", a), ("y", b), (first, .scalar .abstractInt (.ofInt i)), (second, .scalar .abstractInt (.ofInt j))] e)
        whole (.ok (.vec s [← of 1 2, ← of 2 0, ← of 0 1]))
      | _ => .error (.unsupported name)
    -- “Evaluates to the absolute value of e if T is scalar. Evaluates to sqrt(e[0]^2 + e[1]^2 + ...) if T is a vector type.”
    | "length", [v] => match sources, v with
      | [.inheritedByShape e _], .vec _ _ => whole ((named parameters e).mapError Fault.inside)
      | [.inheritedByShape _ e], .scalar s x => do
        let .scalar _ (.float v _ _) ← own "abs" [.scalar s x] | throw (.unsupported name)
        let range := match named parameters e with
          | .ok (.scalar _ (.float _ range _)) => range
          | _ => none
        return .scalar s (← finish c.isEarly v range)
      | _, _ => .error (.unsupported name)
    -- “let k = 1.0 - e3 * e3 * (1.0 - dot(e2, e1) * dot(e2, e1)). If k < 0.0, returns the refraction vector 0.0, otherwise return the refraction
    -- vector e3 * e1 - (e3 * dot(e2, e1) + sqrt(k)) * e2.”
    | "refract", [_, _, _] => match sources with
      | [.inheritedUnless e definition condition] => do
        let k ← (named parameters definition).mapError Fault.inside
        let withK := ((accuracyTable.get.expressions[definition]?.map (·.1)).getD "", k) :: parameters
        let .scalar _ (.bool isInside isSure) ← named withK condition | throw (.unsupported name)
        let count := (width all).getD 0
        if isInside then
          return .vec s (List.replicate count (if isSure then .zero s else .float (.finite 0) none none))
        else match ← whole ((named withK e).mapError Fault.inside) with
          | .vec s all => return .vec s (if isSure then all else all.map fun | .float x _ _ => .float x none none | x => x)
          | v => return v
      | _ => .error (.unsupported name)
    -- “where t = clamp((x - edge0) / (edge1 - edge0), 0.0, 1.0)”
    | "smoothstep", [_, _, _] => match width all, sources with
      | none, [.inheritedWhere e definitions] => do
        let names ← definitions.foldlM (init := parameters) fun names definition => do
          return ((accuracyTable.get.expressions[definition]?.map (·.1)).getD "", ← named names definition) :: names
        whole (named names e)
      | some n, _ => do
        let of (i : Nat) : Evaluated Approx := match all.mapM (component i) with
          | some all => scalar? (own name (all.map (.scalar s)))
          | none => .error (.unsupported name)
        return .vec s (← (List.range n).mapM of)
      | _, _ => .error (.unsupported name)
    -- “The whole part is trunc(e), and the fractional part is e - trunc(e).”
    | "modf", [v] => do
      let part ← own "trunc" [v]
      return .struct [("fract", ← own "-" [v, part]), ("whole", part)]
    | "frexp", [v] => split c v
    | "ldexp", [v, e] => scaleBy c v e
    | "quantizeToF16", [v] => componentwise name (fun
      | [.float x range _] => (quantized c x range).map (.f32, ·)
      | _ => .error (.unsupported name)) [v]
    | _, _ => match sources, isAboutVectors name with
      | [.inherited e], true => whole ((named parameters e).mapError Fault.inside)
      | _, _ => componentwise name (fun all => scalars c s name all fun names text => evalText s inner names (all.map (.scalar s)) text) all
where
  matrix (s : Scalar) (columns : List Value) : Value := .mat s (columns.map fun | .vec _ all => all | _ => [])
  reduce (operator : String) : List Approx → Approx
    | .bool a isSure :: .bool b isSure' :: rest => match boolOperator operator a isSure b isSure' with
      | .bool x isSure => rest.foldl (fun sum x => match sum, x with
        | .bool a isSure, .bool b isSure' => boolOperator operator a isSure b isSure'
        | sum, _ => sum) (.bool x isSure)
      | x => x
    | x :: _ => x
    | [] => .ofBool false
  /-- One of two, by a truth value; if that is not sure, both are allowed. -/
  choose (s : Scalar) (cond x y : Approx) : Approx := match cond with
    | .bool b isSure =>
      let one := if b then y else x
      if isSure ∨ x = y then one
      else match x, y with
        | .int _ a b, .int _ c d => match one with
          | .int n _ _ => .int n (min a c) (max b d)
          | _ => one
        | .float _ (some i) _, .float _ (some j) _ => match one with
          | .float v _ _ => .float v (some (i.hull j)) none
          | _ => one
        | .bool _ _, .bool _ _ => match one with
          | .bool v _ => .bool v false
          | _ => one
        | _, _ => match one with
          | .float v _ _ => .float v none none
          | _ => .any s
    | _ => x
  determinant (isEarly : Bool) (s : Scalar) (columns : List (List Approx)) : Evaluated Value := do
    -- Of numbers that are known the exact determinant is a number that is known too.
    let some all := columns.mapM fun column => column.mapM fun | .float (.finite x) _ _ => some x | _ => none
      | return .scalar s (.any s)
    let rec minors : Nat → List (List Dyadic) → Dyadic
      | 0, _ => 1
      | n + 1, columns => match columns with
        | [] => 1
        | first :: rest => (first.zipIdx.foldl (init := (0 : Dyadic)) fun sum (x, i) =>
          let term := x * minors n (rest.map (·.eraseIdx i))
          if i % 2 = 0 then sum + term else sum - term)
    let f := s.format?.getD binary32
    return .scalar s (← finish isEarly (roundNearest f (minors columns.length all)) none)
  /-- “When e is zero, the fraction is zero. When e is non-zero and normal, e = fraction * 2^exponent, where the fraction is in the range [0.5, 1.0) or
  (-1.0, -0.5]. Otherwise, e is subnormal, NaN, or infinite. The result fraction and exponent are indeterminate values.” The exponent of zero
  is said nowhere, and is 0 here. -/
  split (c : Context) (v : Value) : Evaluated Value := do
    let of (s : Scalar) (x : Approx) : Evaluated (Approx × Approx) :=
      let to := if s = .abstractFloat then Scalar.abstractInt else .i32
      let f := s.format?.getD binary32
      match x with
      | .float (.finite x) range _ => match exponent x with
        | none => .ok (if range = some (.point 0) then (.ofFloat 0, .ofInt 0) else (.float (.finite 0) none none, .int 0 to.range.1 to.range.2))
        | some e =>
          let part := x * twoTo (-e - 1)
          if range = some (.point x) ∧ !f.isSubnormal x then .ok (.ofFloat part, .ofInt (e + 1))
          else .ok (.float (.finite part) none none, .int (e + 1) to.range.1 to.range.2)
      | _ => if c.isEarly then .error .floatOverflow else .ok (.any s, .any to)
    match v with
    | .scalar s x =>
      let (fraction, e) ← of s x
      return .struct [("fract", .scalar s fraction), ("exp", .scalar (if s = .abstractFloat then .abstractInt else .i32) e)]
    | .vec s all =>
      let both ← all.mapM (of s)
      return .struct [("fract", .vec s (both.map (·.1))), ("exp", .vec (if s = .abstractFloat then .abstractInt else .i32) (both.map (·.2)))]
    | _ => throw (.unsupported "frexp")
  /-- “Returns e1 * 2^e2, except: The result may be zero if e2 + bias ≤ 0. If e2 > bias + 1 […] the result is an indeterminate value for T.” -/
  scaleBy (c : Context) (v e : Value) : Evaluated Value :=
    let of (s : Scalar) (x e : Approx) : Evaluated Approx :=
      let f := s.format?.getD binary32
      match x, e with
      | .float x range _, .int n low high =>
        if n > f.bias + 1 then .ok (.float x none none)
        else
          -- A power that is far below the least number of the type makes everything 0.
          let power (n : Int) : Dyadic := twoTo (max n (-4000))
          let value := match x with
            | .finite x => roundNearest f (x * power n)
            | x => x
          let range := if high > f.bias + 1 then none else range.bind fun i =>
            let all := (flushed f i).mul ⟨power low, power high⟩
            (roundedRange f all).map fun r => if low + f.bias ≤ 0 then r.hull (.point 0) else r
          finish c.isEarly value range
      | _, _ => .error (.unsupported "ldexp")
    match v, e with
    | .scalar s x, .scalar _ n => (of s x n).map (.scalar s)
    | .vec s all, .vec _ n => ((all.zip n).mapM fun (x, n) => of s x n).map (.vec s)
    | _, _ => .error (.unsupported "ldexp")
  /-- “Quantizes a 32-bit floating point value e as if e were converted to a IEEE-754 binary16 value, and then converted back to a IEEE-754 binary32
  value.” “Otherwise the result is an indeterminate value for T.” “The intermediate binary16 value may be flushed to zero”. -/
  quantized (c : Context) (x : Extended) (range : Option Interval) : Evaluated Approx :=
    let isInside : Bool := match x with
      | .finite x => abs x ≤ binary16.greatest
      | _ => false
    if !isInside then if c.isEarly then .error (.argumentsOf "quantizeToF16") else .ok (.float x none none)
    else finish c.isEarly (x.exact.nearest binary16) (range.bind (roundedRange binary16))

/-- How deep the expressions of §15.7.4.1 are in each other, and more. -/
def steps : Nat := 12

/-- The value of an operator or a numeric function for some values. That of an operator still says what it was made of, and `Value.settled` ends that where the
expression ends. -/
def evaluate (c : Context) (name : String) (all : List Value) : Evaluated Value :=
  if isArithmetic name then apply steps c name all else (apply steps c name all).map Value.settled

end Shaders.Wgsl
