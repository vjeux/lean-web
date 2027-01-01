import Shaders.Glsl.Type
import Shaders.Wgsl.Pure

/-!
# What GLSL ES does with values

The operators of §5.9 and the functions of §8 that WGSL does not have, or has in another way. Everything else is `Shaders.Wgsl.callBuiltin`. Nothing is an error here: where the texts say that a result is undefined, it can be any value of
its type, and the one that is taken is what most processors give. The names begin with `glsl:`, so that none is one of WGSL.
-/

namespace Shaders.Glsl

open Raster.Real Shaders.Wgsl

/-- While a shader runs, and where a constant is worked out, for that has no errors of its own here. -/
private def running : Context := { isEarly := false }

/-- Which texts an operation goes by. -/
structure Rules where
  version : Version := .es300
  /-- Whether a number of a lower precision has the whole range and precision of `highp` (§4.5.1 lets it be so, and the browsers' compilers do that on a desktop). Without it each has the bounds of its precision. -/
  isFull : Bool := true
deriving Repr, Inhabited

/-! ## Precision (§4.5.1) -/

/-- A number with all that it can be if it is only kept with a precision: a part of itself, or a fixed distance for `lowp`. -/
def atPrecision (r : Rules) (p : Precision) : Approx → Approx
  | .float v (some i) _ =>
    let wide (part least : Dyadic) : Approx :=
      let all := i.widen (greatest (i.abs.high * part) least)
      .float v (some all) none
    match p with
    | .high => if r.version = .es300 then .float v (some i) none else wide (twoTo (-16)) 0
    | .medium => if i.abs.high > twoTo 14 then .float v none none else wide (twoTo (-10)) (twoTo (-14))
    | .low => if i.abs.high > 2 then .float v none none else wide 0 (twoTo (-8))
  | .int n low high =>
    let bits := match r.version, p with
      | _, .high => if r.version = .es300 then 31 else 16
      | .es300, .medium => 15
      | .es300, .low => 8
      | .es100, .medium => 10
      | .es100, .low => 8
    if -(2 : Int) ^ bits ≤ low ∧ high < (2 : Int) ^ bits + (if low ≥ 0 then (2 : Int) ^ bits else 0) then .int n low high else .int n (-(2 : Int) ^ 31) ((2 : Int) ^ 32 - 1)
  | x => x

def mapScalars (f : Approx → Approx) : Value → Value
  | .scalar s x => .scalar s (f x)
  | .vec s all => .vec s (all.map f)
  | .mat s columns => .mat s (columns.map (·.map f))
  | v => v

/-! ## Constructors (§5.4) -/

/-- A scalar in another type (§5.4.1). A number that is none of an integer type gives any. -/
def convertTo (from_ to : Scalar) (x : Approx) : Evaluated Approx := do
  let y ← convertScalar false from_ to x
  match x, to.isInteger with
  | .float _ range _, true =>
    let (low, high) := to.range
    let isInside := range.any fun i => (low : Dyadic) - 1 < i.low ∧ i.high < (high : Dyadic) + 1
    return if isInside then y else match y with
      | .int n _ _ => .int n low high
      | y => y
  | _, _ => return y

/-- The components of some values in the type of their target, in order. -/
def flattened (to : Scalar) (all : List Value) : Evaluated (List Approx) := (all.flatMap Value.scalars).mapM fun (from_, x) => convertTo from_ to x

def identity (c r : Nat) : List (List Approx) := (List.range c).map fun i => (List.range r).map fun j => .ofFloat (if i = j then 1 else 0)

/-- A scalar, a vector or a matrix from its arguments (§5.4.1, §5.4.2). -/
def constructor (to : Ty) (all : List Value) : Evaluated Value := match to with
  | .scalar s => do match ← flattened s all with
    | x :: _ => return .scalar s x
    | [] => throw (.unsupported "a constructor")
  | .vec (.is n) (.is s) => do match all, ← flattened s all with
    | [.scalar ..], [x] => return .vec s (List.replicate n x)
    | _, all => return .vec s (all.take n)
  | .mat (.is c) (.is r) _ => match all with
    | [.scalar s x] => do
      let x ← convertTo s .f32 x
      return .mat .f32 ((List.range c).map fun i => (List.range r).map fun j => if i = j then x else .ofFloat 0)
    | [.mat _ columns] => .ok (.mat .f32 ((identity c r).zipIdx.map fun (column, i) => column.zipIdx.map fun (x, j) => ((columns[i]?).bind (·[j]?)).getD x))
    | all => do return .mat .f32 (columnsOf r ((← flattened .f32 all).take (c * r)))
  | _ => .error (.unsupported "a constructor")

/-! ## Operators (§5.9) -/

/-- An operator for each pair of components, where a scalar stands beside all of them. -/
def pairwise (f : Value → Value → Evaluated Value) (a b : Value) : Evaluated Value :=
  let column (s : Scalar) (v : Evaluated Value) : Evaluated (List Approx) := do match ← v with
    | .vec _ all => return all
    | .scalar _ x => return [x]
    | _ => let _ := s; throw (.unsupported "an operator")
  match a, b with
  | .mat s x, .mat _ y => do return .mat s (← (x.zip y).mapM fun (x, y) => column s (f (.vec s x) (.vec s y)))
  | .mat s x, .scalar .. => do return .mat s (← x.mapM fun x => column s (f (.vec s x) b))
  | .scalar .., .mat s y => do return .mat s (← y.mapM fun y => column s (f a (.vec s y)))
  | a, b => f a b

/-- Two integers of which something is not defined: a division by 0, `%` of negative numbers, and a shift by more bits than there are or by less than none. In GLSL ES 1.00 a result that doesn't fit is not defined either (§4.5.2). -/
def integerPair (r : Rules) (s : Scalar) (operator : String) (x y : Int × Int × Int) : Evaluated Approx := do
  let (a, low, high) := x
  let (b, low', high') := y
  let n ← integerOperator s operator a b
  let isKnown := low = high ∧ low' = high'
  let any : Approx := .int n s.range.1 s.range.2
  match operator with
  | "/" =>
    if low' ≤ 0 ∧ 0 ≤ high' then return any
    else if s = .i32 ∧ a = s.range.1 ∧ b = -1 then return any
    else if isKnown then return .ofInt n else return any
  | "%" => if (low' ≤ 0 ∧ 0 ≤ high') ∨ low < 0 ∨ low' < 0 then return any else if isKnown then return .ofInt n else return any
  | "<<" | ">>" => if low' < 0 ∨ high' ≥ 32 ∨ !isKnown then return any else return .ofInt n
  | _ =>
    let (l, h) := if isKnown then (n, n) else integerRange s operator low high low' high'
    let exact : Int := match operator with | "+" => a + b | "-" => a - b | "*" => a * b | _ => n
    return if r.version = .es100 ∧ exact ≠ n then any else .int n l h

/-- An operator of two values. -/
def binaryOperator (r : Rules) (operator : String) (a b : Value) : Evaluated Value :=
  let isInteger : Bool := (a.scalarType?).any (·.isInteger)
  let shape (v : Value) : List Approx := (Value.scalars v).map (·.2)
  let triple : Approx → Int × Int × Int
    | .int n low high => (n, low, high)
    | _ => (0, 0, 0)
  if isInteger ∧ ["+", "-", "*", "/", "%", "<<", ">>"].contains operator then
    let s := (a.scalarType?).getD .i32
    let (x, y) := (shape a, shape b)
    let n := max x.length y.length
    let at_ (all : List Approx) (i : Nat) : Int × Int × Int := triple ((if all.length = 1 then all[0]? else all[i]?).getD (.ofInt 0))
    match a, b with
    | .scalar .., .scalar .. => (integerPair r s operator (at_ x 0) (at_ y 0)).map (.scalar s)
    | _, _ => ((List.range n).mapM fun i => integerPair r s operator (at_ x i) (at_ y i)).map (.vec s)
  -- The product of a matrix is one of linear algebra, unless the other operand is a scalar.
  else match operator, a, b with
    | "*", .mat .., .mat .. | "*", .mat .., .vec .. | "*", .vec .., .mat .. => evaluate running "*" [a, b]
    | _, _, _ => pairwise (fun x y => evaluate running operator [x, y]) a b

/-- `==` of whole values: true if all parts are equal. -/
def isEqual : (fuel : Nat) → Value → Value → Evaluated Approx
  | 0, _, _ => .error (.unsupported "a comparison that is too deep")
  | fuel + 1, a, b =>
    let all (pairs : List (Value × Value)) : Evaluated Approx := do
      let each ← pairs.mapM fun (x, y) => isEqual fuel x y
      return each.foldl (init := .ofBool true) fun sum x => match sum, x with
        | .bool p isSure, .bool q isSure' => boolOperator "&&" p isSure q isSure'
        | sum, _ => sum
    match a, b with
    | .scalar s x, .scalar _ y => do match ← evaluate running "==" [.scalar s x, .scalar s y] with
      | .scalar _ x => return x
      | _ => throw (.unsupported "a comparison")
    | .struct x, .struct y => all ((x.zip y).map fun (p, q) => (p.2, q.2))
    | x, y => all (x.elements.zip y.elements)

/-! ## Functions (§8) -/

/-- The bits of a number that is one of two whole numbers beside a product: `round` can go to either where both are as near (§8.3). -/
private def roundedEither (x : Interval) : Int × Int := (ceil (x.low - twoTo (-1)), floor (x.high + twoTo (-1)))

/-- `packSnorm2x16` and `packUnorm2x16` (§8.4): each half is the nearest whole number to a component, held in its range and times the greatest. -/
private def packHalves (isSigned : Bool) (all : List Approx) : Approx :=
  let most : Dyadic := if isSigned then 32767 else 65535
  let least : Dyadic := if isSigned then -1 else 0
  let held (x : Dyadic) : Dyadic := greatest least (least' x)
  let halves : List (Option (Int × Int × Int)) := all.map fun
    | .float (.finite v) (some i) _ =>
      let (low, high) := roundedEither ⟨held i.low * most, held i.high * most⟩
      let n := roundEven (held v * most)
      -- A product is rounded before that, which moves it by less than a unit of its last place.
      some (n, low, high)
    | _ => none
  let bits (n : Int) : Int := n % 65536
  match halves with
  | [some (a, low, high), some (b, low', high')] =>
    let n := bits a + 65536 * bits b
    if low = high ∧ low' = high' then .ofInt n
    else if 0 ≤ low ∧ 0 ≤ low' ∨ (high < 0 ∧ high' < 0) then .int n (bits low + 65536 * bits low') (bits high + 65536 * bits high')
    else .int n 0 (2 ^ 32 - 1)
  | _ => .int 0 0 (2 ^ 32 - 1)
where
  least' (x : Dyadic) : Dyadic := least 1 x

/-- The inverse of a matrix, whose precision is not defined (§8.6): the adjugate, over the determinant. -/
private def inverse (columns : List (List Dyadic)) : Option (List (List Dyadic)) :=
  let n := columns.length
  let rec determinant : Nat → List (List Dyadic) → Dyadic
    | 0, _ => 1
    | k + 1, columns => match columns with
      | [] => 1
      | first :: rest => first.zipIdx.foldl (init := (0 : Dyadic)) fun sum (x, i) =>
        let term := x * determinant k (rest.map (·.eraseIdx i))
        if i % 2 = 0 then sum + term else sum - term
  let whole := determinant n columns
  if whole = 0 then none
  else some ((List.range n).map fun i => (List.range n).map fun j =>
    -- The element in column i and row j: the cofactor of column j and row i.
    let minor := determinant (n - 1) ((columns.eraseIdx j).map (·.eraseIdx i))
    (quotient 60 (if (i + j) % 2 = 0 then minor else -minor) whole).middle)

private def numbersOf (columns : List (List Approx)) : Option (List (List Dyadic)) := columns.mapM (·.mapM fun | .float (.finite x) _ _ => some x | _ => none)

/-- A function of vectors for scalars, which are vectors with one component then (§8.5). Of `refract` the last argument is a scalar in any case. -/
private def withOne (name : String) (all : List Value) : Evaluated Value := do
  let wrapped := all.zipIdx.map fun (v, i) => match v with
    | .scalar s x => if name = "refract" ∧ i = 2 then v else .vec s [x]
    | v => v
  match ← evaluate running name wrapped with
  | .vec s (x :: _) => return .scalar s x
  | v => return v

/-- A function by its name without `glsl:`. -/
def operation (r : Rules) (name : String) (result : Ty) (all : List Value) : Evaluated Value := match name, all with
  | "construct", _ => constructor result all
  | "lowp", [v] => .ok (if r.isFull then v else mapScalars (atPrecision r .low) v)
  | "mediump", [v] => .ok (if r.isFull then v else mapScalars (atPrecision r .medium) v)
  | "highp", [v] => .ok (if r.isFull then v else mapScalars (atPrecision r .high) v)
  | "==", [a, b] => (isEqual 64 a b).map (.scalar .bool)
  | "!=", [a, b] => do match ← isEqual 64 a b with
    | .bool x isSure => return .scalar .bool (.bool (!x) isSure)
    | _ => throw (.unsupported "a comparison")
  | "^^", [a, b] => evaluate running "!=" [a, b]
  -- Which layer the last part of a coordinate selects: the nearest whole number, where a half goes up (OpenGL ES 3.0, §3.8.10).
  | "layer", [.scalar _ x] =>
    let of (x : Dyadic) : Int := max (-1) (min 65536 (floor (x + twoTo (-1))))
    .ok (.scalar .i32 (match x with
      | .float (.finite v) (some i) _ => .int (of v) (of i.low) (of i.high)
      | .float (.finite v) none _ => .int (of v) (-1) 65536
      | _ => .int 0 (-1) 65536))
  | "neg", [.mat s columns] => .ok (.mat s (columns.map (·.map fun | .float (.finite x) range _ => .float (.finite (-x)) (range.map fun i => ⟨-i.high, -i.low⟩) none | x => x)))
  | "neg", [v] => evaluate running "neg" [v]
  | "~", [v] => evaluate running "~" [v]
  | "one:distance", _ => withOne "distance" all
  | "one:normalize", _ => withOne "normalize" all
  | "one:faceForward", _ => withOne "faceForward" all
  | "one:reflect", _ => withOne "reflect" all
  | "one:refract", _ => withOne "refract" all
  -- x - y * floor(x / y)
  | "mod", [x, y] => do
    let q ← evaluate running "floor" [(← pairwise (fun a b => evaluate running "/" [a, b]) x y).settled]
    evaluate running "-" [x, ← evaluate running "*" [q, y]]
  | "roundEven", [v] => evaluate running "round" [v]
  | "round", [v] => .ok (mapScalars (fun
    | .float (.finite x) range _ => .float (.finite (roundEven x : Dyadic)) (range.map fun i => let (low, high) := roundedEither i; ⟨(low : Dyadic), (high : Dyadic)⟩) none
    | x => x) v)
  | "isnan", [v] => .ok (truthOf v fun x => match x with | .nan _ => true | _ => false)
  | "isinf", [v] => .ok (truthOf v fun x => match x with | .infinity _ => true | _ => false)
  -- The component of the second where the third is true.
  | "mix", [x, y, a] => evaluate running "select" [x, y, a]
  | "matrixCompMult", [.mat s a, .mat t b] => do
    return .mat s (← (a.zip b).mapM fun (x, y) => do match ← evaluate running "*" [.vec s x, .vec t y] with
      | .vec _ all => return all
      | _ => throw (.unsupported name))
  | "outerProduct", [.vec s c, .vec t r] => do
    return .mat .f32 (← r.mapM fun x => do match ← evaluate running "*" [.vec s c, .scalar t x] with
      | .vec _ all => return all
      | _ => throw (.unsupported name))
  | "inverse", [.mat s columns] => .ok (match (numbersOf columns).bind inverse with
    | some all => .mat s (all.map (·.map fun x => .float (roundNearest binary32 x) none none))
    | none => .mat s (columns.map (·.map fun _ => .any .f32)))
  | "packSnorm2x16", [.vec _ all] => .ok (.scalar .u32 (packHalves true all))
  | "packUnorm2x16", [.vec _ all] => .ok (.scalar .u32 (packHalves false all))
  | operator, [a, b] => binaryOperator r operator a b
  | _, _ => .error (.unsupported s!"the function {name}")
where
  truthOf (v : Value) (p : Extended → Bool) : Value :=
    let of : Approx → Approx
      | .float x range _ => .bool (p x) range.isSome
      | _ => .ofBool false
    match v with
    | .scalar _ x => .scalar .bool (of x)
    | .vec _ all => .vec .bool (all.map of)
    | v => v

/-- The value of an operator or a function for values that are known. -/
def call (r : Rules) (name : String) (result : Ty) (all : List Value) : Evaluated Value :=
  if name.startsWith "glsl:" then operation r ((name.drop 5).toString) result all else callBuiltin running name result all

end Shaders.Glsl
