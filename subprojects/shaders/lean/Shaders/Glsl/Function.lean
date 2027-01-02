import Shaders.Glsl.Evaluate
import Shaders.Glsl.Gen.Es100.BuiltIn
import Shaders.Glsl.Gen.Es300.BuiltIn

/-!
# Built-in functions

The functions of GLSL ES 3.00, chapter 8, but for those that need a texture or other fragments. What the text gives as an equation is worked out with its operators and has their bounds; what it gives none
for has none. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

open Raster.Real

/-! ## Their types -/

/-- The prototypes of a version. -/
def Version.prototypes : Version → List Prototype
  | .es100 => Es100.prototypes
  | .es300 => Es300.prototypes

/-- What a type of a prototype can stand for: a scalar, or a vector of 2, 3 or 4, and the same one everywhere in it [GLSL ES 3.00: 8/12 to 16]; in §8.7 a vector [8.7/3, 4]; `mat` any matrix
[GLSL ES 3.00: 8/17]; and `g` in front of a sampler and of `vec4` nothing, `i` or `u` [8.8/23, 24]. None if it's a type of the language. -/
private def generics (section_ name : String) : Option (List Ty) :=
  let sizes (b : Basic) := [Ty.scalar b, .vec b 2, .vec b 3, .vec b 4]
  let vectors (b : Basic) := [Ty.vec b 2, .vec b 3, .vec b 4]
  match name with
  | "genType" => some (sizes .float)
  | "genIType" => some (sizes .int)
  | "genUType" => some (sizes .uint)
  | "genBType" => some (sizes .bool)
  | "mat" => some ([2, 3, 4].flatMap fun c => [2, 3, 4].map fun r => .mat c r)
  | "vec" => if section_ = "8.7" ∨ section_ = "8.6" then some (vectors .float) else none
  | "ivec" => some (vectors .int)
  | "uvec" => some (vectors .uint)
  | "bvec" => some (vectors .bool)
  | "gvec4" => some [.vec .float 4, .vec .int 4, .vec .uint 4]
  | name => if name.startsWith "gsampler" then
      let plain := (name.drop 1).toString
      some (([plain, "i" ++ plain, "u" ++ plain].filterMap Ty.ofName))
    else none

/-- The types that a prototype has in all of its meanings: its parameters and what it returns. [8.8/9, 20 to 22] -/
def Prototype.meanings (p : Prototype) (isWhole : Bool) : List (List Ty × Ty) :=
  let parameters := p.parameters.filter fun q => isWhole || !q.isOptional
  let all := p.returns :: parameters.map (·.type)
  let count := ((all.filterMap (generics p.section_)).head?.map (·.length)).getD 1
  (List.range count).filterMap fun i => do
    let of (name : String) : Option Ty := match generics p.section_ name with
      | some them => them[i]?
      | none => Ty.ofName name
    return (← parameters.mapM fun q => of q.type, ← of p.returns)

/-- A built-in function with its parameters: whether each is written to, and its type. -/
structure Signature' where
  name : String
  section_ : String
  parameters : List (Bool × Ty)
  returns : Ty
  /-- The precision that the prototype gives to the result, and those to its parameters [GLSL ES 3.00: 8/20 to 22]. -/
  precision : Option Precision
  precisions : List (Option Precision)
deriving Inhabited

def precisionNamed : String → Option Precision
  | "lowp" => some .lowp
  | "mediump" => some .mediump
  | "highp" => some .highp
  | _ => none

/-- All functions of a version by their names. -/
def signaturesOf (v : Version) : Std.HashMap String (List Signature') :=
  v.prototypes.foldl (init := {}) fun all p =>
    let hasOptional := p.parameters.any (·.isOptional)
    let meanings := (p.meanings true).map (·, true) ++ if hasOptional then (p.meanings false).map (·, false) else []
    let own : List Signature' := meanings.map fun ((types, returns), isWhole) =>
      let parameters := p.parameters.filter fun q => isWhole || !q.isOptional
      { name := p.name, section_ := p.section_, parameters := (parameters.map (·.isOut)).zip types, returns, precision := p.precision.bind precisionNamed
        precisions := parameters.map (·.precision.bind precisionNamed) }
    all.insert p.name ((all[p.name]?).getD [] ++ own)

def signatures100 : Thunk (Std.HashMap String (List Signature')) := Thunk.mk fun _ => signaturesOf .es100
def signatures300 : Thunk (Std.HashMap String (List Signature')) := Thunk.mk fun _ => signaturesOf .es300

def Version.signatures : Version → Std.HashMap String (List Signature')
  | .es100 => signatures100.get
  | .es300 => signatures300.get

/-! ## Their values -/

/-- A number that is known. -/
private def num (x : Dyadic) : Approx := .ofFloat x

/-- A result that the text calls undefined: the number that is taken is that of the equation, and any other is right as well. -/
private def undefined (x : Approx) : Approx := open_ (numberOf x).1

/-- The same of one whose precision is open, for values that the function has one for. -/
private def vaguely (isDefined : Bool) (x : Approx) : Approx := if isDefined then vague (numberOf x).1 else undefined x

/-- Whether a comparison of two numbers can be true. -/
private def canBe (name : String) (a b : Approx) : Bool := match compareNumbers name a b with
  | .bool is isSure => is || !isSure
  | _ => true

/-- One of two numbers, by a comparison; where it is open which one, either. -/
private def pick (condition : Approx) (yes no : Approx) : Approx := match condition with
  | .bool is true => if is then yes else no
  | .bool is false =>
    let (taken, other) := if is then (yes, no) else (no, yes)
    if [taken, other].any fun x => (infinityOf x).isSome then open_ (numberOf taken).1 else taken.join .f32 other
  | _ => yes

private def π (of : Interval → Interval) : Approx := constantOf (of ((pi 64).interval 64))

/-- A function of floating point numbers, component by component [8.1/4, 5; 8.2/1, 2; 8.3/1, 2]. [GLSL ES 3.00: 4.5.1/27, 28; 8/27, 28; 8.1/1 to 3, 16; 8.2/7, 10, 16 to 18; 8.3/4 to 7, 9, 12, 13, 16, 18, 21, 22, 32] -/
def numberFunction (p : Precision) (name : String) (all : List Approx) : Approx :=
  let op (name : String) (all : List Approx) : Approx := operation p name all
  let floor_ (x : Approx) : Approx := op "floor" [x]
  match name, all with
  -- π/180 · degrees and 180/π · radians [8.1/8, 10]
  | "radians", [x] => op "*" [π fun i => i.div 64 (.point 180), x]
  | "degrees", [x] => op "*" [π fun i => (Interval.point 180).div 64 i, x]
  -- [8.1/11 to 15, 18, 19, 21 to 28], whose precision is open; outside of [-1, 1], and at the origin, they are undefined [8.1/17, 20, 25].
  | "sin", _ | "cos", _ => vaguely true (op name all)
  | "asin", [x] | "acos", [x] => vaguely (!canBe ">" (op "abs" [x]) (num 1)) (op name all)
  | "tan", _ => vaguely true (op "/" [op "sin" all, op "cos" all])
  | "atan", [_] => vaguely true (op "atan" all)
  | "atan", [y, x] => vaguely (!(canBe "==" x (num 0) && canBe "==" y (num 0))) (op "atan2" all)
  -- (e^x - e^-x)/2, (e^x + e^-x)/2 and sinh/cosh [8.1/30 to 34]
  | "sinh", [x] => op "/" [op "-" [op "exp" [x], op "exp" [op "neg" [x]]], num 2]
  | "cosh", [x] => op "/" [op "+" [op "exp" [x], op "exp" [op "neg" [x]]], num 2]
  | "tanh", [x] => op "/" [op "/" [op "-" [op "exp" [x], op "exp" [op "neg" [x]]], num 2], op "/" [op "+" [op "exp" [x], op "exp" [op "neg" [x]]], num 2]]
  -- [8.1/35 to 39]
  | "asinh", _ => vaguely true (op name all)
  | "acosh", [x] => vaguely (!canBe "<" x (num 1)) (op name all)
  | "atanh", [x] => vaguely (!canBe ">=" (op "abs" [x]) (num 1)) (op name all)
  -- exp2 (y * log2 (x)) [4.5.1/19; 8.2/4], where §4.5.1 has the two of them the other way round (docs/spec-issues/glsl-es-300-slips.md); undefined for x < 0, and for x = 0 and y ≤ 0 [8.2/5, 6]. What is taken
  -- of a negative number is its power where y is whole, as in all browsers.
  | "pow", [x, y] =>
    let exact := match numberOf x, numberOf y with
      | (.finite a, _), (.finite b, _) =>
        let n := Raster.Real.floor b
        if a < 0 ∧ (n : Dyadic) = b then
          let r := highpOperation "pow" [.ofFloat (-a), y]
          if n % 2 = 0 then r else highpOperation "neg" [r]
        else highpOperation "pow" [x, y]
      | _, _ => highpOperation "pow" [x, y]
    if canBe "<" x (num 0) ∨ canBe "==" x (num 0) ∧ canBe "<=" y (num 0) then undefined exact
    else if (numberOf x).2 = some (.point 0) then num 0
    else match exact, op "exp2" [op "*" [y, op "log2" [x]]] with
      | .float v _ _, .float _ i _ => if canBe "==" x (num 0) then .float v (i.map fun i => i.hull (.point 0)) none else .float v i none
      | v, _ => v
  | "exp", _ | "exp2", _ => op name all
  -- [8.2/8, 9, 11, 12]
  | "log", [x] | "log2", [x] => if canBe "<=" x (num 0) then undefined (op name all) else op name all
  -- 1.0 / inversesqrt() [4.5.1/23; 8.2/14, 15], and of 0 it is 0.
  | "sqrt", [x] =>
    let exact := highpOperation "sqrt" [x]
    if canBe "<" x (num 0) then undefined exact
    else match exact, op "/" [num 1, op "inverseSqrt" [x]] with
      | .float v _ _, .float _ i _ => .float v (if canBe "==" x (num 0) then some (((numberOf x).2.bind fun j => j.sqrt 40).getD (.point 0) |>.hull (.point 0)) else i) none
      | v, _ => v
  | "inversesqrt", [x] => if canBe "<=" x (num 0) then undefined (op "inverseSqrt" all) else op "inverseSqrt" all
  | "abs", _ | "sign", _ | "floor", _ | "trunc", _ | "ceil", _ | "step", _ => op name all
  -- The nearest integer [8.3/8, 10, 11]; a half goes up or down.
  | "roundEven", [x] => wholeOf roundEven roundEven x
  | "round", [x] => wholeOf (fun x => -Raster.Real.floor (twoTo (-1) - x)) (fun x => Raster.Real.floor (x + twoTo (-1))) x
  -- x - floor (x) [8.3/14]
  | "fract", [x] => op "-" [x, floor_ x]
  -- x - y * floor (x/y) [8.3/17]
  | "mod", [x, y] => op "-" [x, op "*" [y, floor_ (op "/" [x, y])]]
  | "min", _ | "max", _ => op name all
  -- min (max (x, minVal), maxVal), undefined for minVal > maxVal [8.3/23]
  | "clamp", [x, low, high] => let y := op "min" [op "max" [x, low], high]; if canBe ">" low high then undefined y else y
  -- x⋅(1−a) + y⋅a [8.3/25]
  | "mix", [x, y, a] => op "+" [op "*" [x, op "-" [num 1, a]], op "*" [y, a]]
  -- t * t * (3 - 2 * t) for t = clamp ((x - edge0) / (edge1 - edge0), 0, 1) [8.3/33, 35, 36]; undefined for edge0 ≥ edge1 [8.3/37].
  | "smoothstep", [a, b, x] =>
    let t := op "min" [op "max" [op "/" [op "-" [x, a], op "-" [b, a]], num 0], num 1]
    let y := op "*" [op "*" [t, t], op "-" [num 3, op "*" [num 2, t]]]
    if canBe ">=" a b then undefined y else y
  | _, _ => open_ (.nan none)
where
  wholeOf (low high : Dyadic → Int) : Approx → Approx
    | .float (.finite x) i _ => .float (.finite (roundEven x : Dyadic)) (i.map fun i => ⟨(low i.low : Dyadic), (high i.high : Dyadic)⟩) none
    | x => x

/-- The functions of integers, component by component. [8.3/4, 5, 21, 22] -/
def integerFunction (b : Basic) (name : String) (all : List Approx) : Approx :=
  let ends (f : Int → Int) : Approx → Approx
    | .int n low high => let all := [f low, f high]; .int (f n) (if low ≤ 0 ∧ 0 ≤ high then min 0 (all.foldl min (f n)) else all.foldl min (f n)) (all.foldl max (f n))
    | x => x
  let two (f : Int → Int → Int) : Approx → Approx → Approx
    | .int n low high, .int m low' high' => .int (f n m) (f low low') (f high high')
    | x, _ => x
  match name, all with
  -- The least number has no other one that is as far from 0.
  | "abs", [x] => match x with
    | .int n low high => if low = b.scalar.range.1 then openInteger b n.natAbs else ends (fun n => n.natAbs) (.int n low high)
    | x => x
  | "sign", [x] => ends Int.sign x
  | "min", [x, y] => two min x y
  | "max", [x, y] => two max x y
  | "clamp", [x, low, high] =>
    let y := two min (two max x low) high
    match binaryScalar b .highp ">" low high, y with
    | .bool false true, y => y
    | _, .int n _ _ => openInteger b n
    | _, y => y
  | _, _ => openInteger b 0

/-- The scalars of a bool vector. -/
private def truths (v : Value) : List Approx := scalarsOf v

/-- The determinant of a matrix by its columns, along the first one. Its precision is open [4.5.1/30]. -/
def determinantOf (p : Precision) : (fuel : Nat) → List (List Approx) → Approx
  | 0, _ | _, [] => num 1
  | fuel + 1, first :: rest =>
    let terms := first.zipIdx.map fun (x, i) => operation p "*" [x, determinantOf p fuel (rest.map fun column => column.eraseIdx i)]
    match terms with
    | [] => num 1
    | t :: more => (more.zipIdx.foldl (fun sum (x, i) => operation p (if i % 2 = 0 then "-" else "+") [sum, x]) t)

/-- The inverse of a matrix: each cofactor divided by the determinant, with rows and columns exchanged. -/
def inverseOf (p : Precision) (columns : List (List Approx)) : List (List Approx) :=
  let n := columns.length
  let d := determinantOf p n columns
  (List.range n).map fun i => (List.range n).map fun j =>
    let minor := determinantOf p (n - 1) ((columns.eraseIdx j).map (·.eraseIdx i))
    vaguely (!canBe "==" d (num 0)) (operation p "/" [if (i + j) % 2 = 0 then minor else operation p "neg" [minor], d])

/-- The square root of the sum of the squares [8.5/4]. -/
private def lengthOf (p : Precision) (v : Value) : Approx := numberFunction p "sqrt" [dot p (scalarsOf v) (scalarsOf v)]

/-- What a function gives for values that are known, and what it writes to a parameter; none for one that has to ask for something. `t` is the type of the result, and `types` are those of the arguments.
[GLSL ES 3.00: 8/32; 8.3/19; 8.4/1; 8.5/1] -/
def builtinValue (p : Precision) (name : String) (t : Ty) (types : List Ty) (all : List Value) : Option (Value × Option Value) :=
  let op (name : String) (all : List Approx) : Approx := operation p name all
  let just (v : Value) : Option (Value × Option Value) := some (v, none)
  let width := t.size
  let spread (v : Value) : List Approx := match scalarsOf v with
    | [one] => List.replicate width one
    | them => them
  let componentwise (f : List Approx → Approx) (all : List Value) : Value := t.ofScalars ((List.range width).map fun i => f ((all.map spread).map fun them => them.getD i (.ofFloat 0)))
  let basic := ((types.head?.bind Ty.basic?)).getD .float
  let compare (operator : String) (a b : Value) : Option (Value × Option Value) :=
    just (t.ofScalars ((scalarsOf a).zipWith (binaryScalar basic p operator) (scalarsOf b)))
  let scaled (x : Approx) (v : Value) : Value := each (types.headD t) (fun a b => op "*" [a, b]) (.scalar .f32 x) v
  match name, all with
  -- [8.3/20]
  | "modf", [x] =>
    let whole := (scalarsOf x).map fun x => op "trunc" [x]
    let rest := ((scalarsOf x).zip whole).map fun (x, i) => match i with
      | .float (.infinity _) _ _ => open_ (.nan none)
      | i => op "-" [x, i]
    some (t.ofScalars rest, some (t.ofScalars whole))
  -- The components of the second one where the truth value is true [8.3/26, 27]; those of the other one have no effect [8.3/28].
  | "mix", [x, y, a] =>
    if types[2]?.any Ty.isBoolean then just (componentwise (fun | [x, y, a] => pick a y x | _ => num 0) [x, y, a])
    else just (componentwise (numberFunction p name) all)
  -- [8.3/38 to 41]; a number need not be made of what is none [4.5.1/7, 9, 10; 12.4/14].
  | "isnan", [x] => just (t.ofScalars ((scalarsOf x).map fun x => match x with
    | .float (.nan _) _ _ => .bool true false
    | x => .bool false ((infinityOf x).isSome || (numberOf x).2.isSome)))
  | "isinf", [x] => just (t.ofScalars ((scalarsOf x).map fun x => match x with
    | .float (.infinity _) _ _ => .bool true (infinityOf x).isSome
    | x => .bool false (numberOf x).2.isSome))
  -- The bits of a number, and the number of some bits [8.3/43 to 49].
  | "floatBitsToInt", [x] | "floatBitsToUint", [x] => just (t.ofScalars ((scalarsOf x).map fun x => Wgsl.scalarOf (t.basic?.getD .int).scalar (bitsOfNumber x)))
  | "intBitsToFloat", [x] | "uintBitsToFloat", [x] => just (t.ofScalars ((scalarsOf x).map fun x => numberOfBits (Wgsl.bitsOf basic.scalar x)))
  -- round(clamp(c, -1, +1) * 32767.0) and its like, the first component in the lowest bits [8.4/3 to 7, 14 to 18; 12.40/4]
  | "packSnorm2x16", [v] | "packUnorm2x16", [v] =>
    let isSigned : Bool := name = "packSnorm2x16"
    let fixed (c : Approx) : Wgsl.Bits :=
      let y := numberFunction .highp "round" [op "*" [op "min" [op "max" [c, num (if isSigned then -1 else 0)], num 1], num (if isSigned then 32767 else 65535)]]
      match convertScalar .float .int y with
      | .int n low high => .ofInt 16 n (max low (if isSigned then -32767 else 0)) (min high (if isSigned then 32767 else 65535))
      | _ => .ofInt 16 0 0 65535
    just (.scalar .u32 (Wgsl.scalarOf .u32 (.join ((scalarsOf v).map fixed))))
  -- clamp(f / 32767.0, -1, +1) and f / 65535.0 [8.4/8 to 13, 20 to 25; 12.40/16]
  | "unpackSnorm2x16", [x] | "unpackUnorm2x16", [x] =>
    let isSigned : Bool := name = "unpackSnorm2x16"
    just (t.ofScalars (((Wgsl.bitsOf .u32 ((scalarsOf x).headD (.ofInt 0))).split 16).map fun f =>
      let (n, low, high) := f.toInt isSigned
      let y := operation .highp "/" [.float (.finite (n : Dyadic)) (some ⟨(low : Dyadic), (high : Dyadic)⟩) none, num (if isSigned then 32767 else 65535)]
      if isSigned then operation .highp "min" [operation .highp "max" [y, num (-1)], num 1] else y))
  -- 16-bit numbers, the first one in the lowest bits [8.4/26 to 30]
  | "packHalf2x16", [v] =>
    just (.scalar .u32 (Wgsl.scalarOf .u32 (.join ((scalarsOf v).map fun
      | .float x i made =>
        let bits := Wgsl.Bits.ofFloat binary16 (x.exact.nearest binary16) (i.bind (Wgsl.roundedRange binary16))
        if isPositiveZero (.float x i made) then { bits with within := [(0, 0)] } else bits
      | _ => .ofFloat binary16 (.nan none) none))))
  | "unpackHalf2x16", [x] => just (t.ofScalars (((Wgsl.bitsOf .u32 ((scalarsOf x).headD (.ofInt 0))).split 16).map fun f => f.toFloat binary16))
  -- [8.5/3 to 9]
  | "length", [x] => just (.scalar .f32 (lengthOf p x))
  | "distance", [a, b] => just (.scalar .f32 (lengthOf p (each (types.headD t) (fun x y => op "-" [x, y]) a b)))
  | "dot", [a, b] => just (.scalar .f32 (dot p (scalarsOf a) (scalarsOf b)))
  -- [8.5/10, 11]
  | "cross", [a, b] =>
    let (x, y) := (scalarsOf a, scalarsOf b)
    let at_ (i j : Nat) : Approx := op "*" [x.getD i (num 0), y.getD j (num 0)]
    just (t.ofScalars ([(1, 2), (2, 0), (0, 1)].map fun (i, j) => op "-" [at_ i j, at_ j i]))
  -- x / length(x) [8.5/12 to 14]
  | "normalize", [x] => let n := lengthOf p x; just (t.ofScalars ((scalarsOf x).map fun c => op "/" [c, n]))
  -- N where dot(Nref, I) < 0, and -N otherwise [8.5/15]
  | "faceforward", [n, i, r] =>
    let isBehind := compareNumbers "<" (dot p (scalarsOf r) (scalarsOf i)) (num 0)
    just (t.ofScalars ((scalarsOf n).map fun c => pick isBehind c (op "neg" [c])))
  -- I - 2 * dot(N, I) * N [8.5/16, 17]
  | "reflect", [i, n] => just (each t (fun a b => op "-" [a, b]) i (scaled (op "*" [num 2, dot p (scalarsOf n) (scalarsOf i)]) n))
  -- [8.5/19 to 23]
  | "refract", [i, n, eta] =>
    let eta := (scalarsOf eta).headD (num 0)
    let d := dot p (scalarsOf n) (scalarsOf i)
    let k := op "-" [num 1, op "*" [op "*" [eta, eta], op "-" [num 1, op "*" [d, d]]]]
    let root := numberFunction p "sqrt" [op "max" [k, num 0]]
    let bent := each t (fun a b => op "-" [a, b]) (scaled eta i) (scaled (op "+" [op "*" [eta, d], root]) n)
    just (t.ofScalars ((scalarsOf bent).map fun c => pick (compareNumbers "<" k (num 0)) (num 0) c))
  -- [8.6/2 to 13]
  | "matrixCompMult", [a, b] => just (each t (fun x y => op "*" [x, y]) a b)
  | "outerProduct", [c, r] => just (t.ofScalars ((scalarsOf r).flatMap fun y => (scalarsOf c).map fun x => op "*" [x, y]))
  | "transpose", [m] => just (t.ofScalars (rowsOf m).flatten)
  | "determinant", [m] => just (.scalar .f32 (vaguely true (determinantOf p (columnsOf m).length (columnsOf m))))
  | "inverse", [m] => just (t.ofScalars (inverseOf p (columnsOf m)).flatten)
  -- [8.7/1 to 14]
  | "lessThan", [a, b] => compare "<" a b
  | "lessThanEqual", [a, b] => compare "<=" a b
  | "greaterThan", [a, b] => compare ">" a b
  | "greaterThanEqual", [a, b] => compare ">=" a b
  | "equal", [a, b] => compare "==" a b
  | "notEqual", [a, b] => compare "!=" a b
  | "any", [x] => just (.scalar .bool ((truths x).foldl (binaryScalar .bool p "||") (.ofBool false)))
  | "all", [x] => just (.scalar .bool ((truths x).foldl (binaryScalar .bool p "&&") (.ofBool true)))
  | "not", [x] => just (t.ofScalars ((truths x).map (unaryScalar .bool p "!")))
  | name, all =>
    if name.startsWith "texture" ∨ name.startsWith "texel" ∨ name.startsWith "dFd" ∨ name = "fwidth" then none
    else if basic = .float then just (componentwise (numberFunction p name) all)
    else just (componentwise (integerFunction basic name) all)

end Shaders.Glsl
