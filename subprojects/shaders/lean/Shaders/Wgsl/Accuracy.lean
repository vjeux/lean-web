import Shaders.Wgsl.Abstract
import Shaders.Wgsl.Float
import Shaders.Wgsl.Gen.Functions
import Std.Data.HashMap

/-!
# How far a result can be from the exact one

The table of §15.7.4.1 says for each operator and each built-in function which results are allowed: those within a bound, or those of an expression
that is as accurate. Here its rows are found by the name of the function, with the expressions as they are parsed, and the bounds are worked
out.
-/

namespace Shaders.Wgsl

open Raster.Real

/-- An expression of the table, by WGSL's own grammar, or a definition of a name: `k = 1.0 - z * z`. -/
def parseFormula (text : String) (isDefinition : Bool := false) : Option (String × Expr) :=
  match parse (if isDefinition then s!"const {text};" else s!"const it = {text};") with
  | .ok tree => match abstract tree with
    | some ⟨[], [.binding { name, initializer := some e, .. }]⟩ => some (name.text, e)
    | _ => none
  | .error _ => none

/-- What the table says of a function or an operator. -/
structure AccuracyRow where
  /-- How the table calls the arguments. -/
  parameters : List String
  f32 : List Accuracy
  f16 : List Accuracy
deriving Repr

/-- The name of what a row is about, and its parameters: `x + y` is `+` of `x` and `y`, and `-x` is `neg` of `x`. -/
def accuracyKey (call : String) : Option (String × List String) :=
  -- `determinant(m:mat2x2<T>)` has a type in it, and says the same of all of them.
  if call.toList.contains ':' then some (String.ofList (call.toList.takeWhile (· ≠ '(')), ["m"])
  else match (parseFormula call).map Prod.snd with
    | some (.binary _ op (.name a none) (.name b none)) => some (op, [a.text, b.text])
    | some (.unary _ "-" (.name a none)) => some ("neg", [a.text])
    | some (.call f none arguments) => some (f.text, arguments.filterMap fun
      | .name a none => some a.text
      | _ => none)
    | _ => none

/-- The texts of the expressions in an accuracy, and of its definitions. -/
def Accuracy.texts : Accuracy → List (String × Bool)
  | .when _ a => a.texts
  | .worse all => textsOf all
  | .inherited e => [(e, false)]
  | .inheritedWhere e all => (e, false) :: all.map (·, true)
  | .inheritedUnless e definition condition => [(e, false), (definition, true), (condition, false)]
  | .inheritedByShape a b => [(a, false), (b, false)]
  | .inheritedByIndex e _ _ => [(e, false)]
  | .inheritedSum e => [(e, false)]
  | _ => []
where
  textsOf : List Accuracy → List (String × Bool)
    | [] => []
    | a :: rest => a.texts ++ textsOf rest

/-- Expressions that a function can be as accurate as instead of the table's, in the names of its parameters. The conformance suite of WebGPU takes their results too, and
browsers compute `mix` by the one here (`docs/spec-issues/wgsl-other-formulas.md`). -/
def otherFormulas : List (String × String) := [("mix", "x + (y - x) * z"), ("acosh", "log(x + sqrt((x + 1.0) * (x - 1.0)))")]

/-- The rows of the table by the name of the function, and its expressions by their texts. They are worked out when the first one is asked for. -/
structure AccuracyTable where
  rows : Std.HashMap String AccuracyRow
  expressions : Std.HashMap String (String × Expr)

def accuracyTable : Thunk AccuracyTable := Thunk.mk fun _ =>
  { rows := .ofList (Gen.accuracies.flatMap fun (calls, f32, f16) => calls.filterMap fun call =>
      (accuracyKey call).map fun (name, parameters) => (name, ⟨parameters, f32, f16⟩))
    expressions :=
      let texts := Gen.accuracies.flatMap fun (_, f32, f16) => (f32 ++ f16).flatMap Accuracy.texts
      .ofList ((texts ++ otherFormulas.map (·.2, false)).filterMap fun (text, isDefinition) => (parseFormula text isDefinition).map (text, ·)) }

/-- Whether an argument can be, and has to be, in the range that a bound is for. -/
def ArgumentRange.covers (f : Format) (arguments : String → Option Interval) : ArgumentRange → Bool × Bool
  | .magnitude name low high => inside (arguments name |>.map (·.abs)) low high
  | .magnitudeOfNormal name low high normal =>
    let (can, must) := inside (arguments name |>.map (·.abs)) low high
    match arguments normal with
    | some i => let least := i.abs.low; (can, must && f.leastNormal ≤ least)
    | none => (can, false)
  | .inside name low high => inside (arguments name) low high
  | .outside name low high => let (can, must) := inside (arguments name) low high; (!must, !can)
  | .withinPi =>
    let bound := ((pi 288).interval 288).low
    match arguments "x" with
    | some i => (true, -bound ≤ i.low && i.high ≤ bound)
    | none => (true, false)
where
  inside (i : Option Interval) (low high : Rat) : Bool × Bool := match i with
    | some i => (!(i.high.toRat < low) && !(high < i.low.toRat), low ≤ i.low.toRat && i.high.toRat ≤ high)
    | none => (true, false)

/-- What a bound allows. -/
inductive Allowed where
  /-- It is not for these arguments. -/
  | silent
  /-- Any value of the type. -/
  | any
  | between (is : Interval)
deriving Repr

def Allowed.or : Allowed → Allowed → Allowed
  | silent, a | a, silent => a
  | between a, between b => between (a.hull b)
  | _, _ => any

def Allowed.range : Allowed → Option Interval
  | between i => some i
  | _ => none

def Allowed.ofRange : Option Interval → Allowed
  | some i => between i
  | none => any

/-- The unit in the last place of a number (§15.7.4): “If x is in the finite range of the floating point type, then ULP(x) is the minimum distance
between two non-equal, finite floating point numbers a and b such that a ≤ x ≤ b (i.e. ulp(x) = min a,b |b - a|). Otherwise, ULP(x) is |b - a| where b
and a are the largest and second-largest representable finite floating point values.” For a power of two, the numbers below it are closer to each other
than those above. -/
def unitInLastPlace (f : Format) (x : Dyadic) : Dyadic :=
  if abs x > f.greatest then twoTo (f.bias - f.fractionBits)
  else match exponent x with
    | some e => if abs x = twoTo e ∧ e > f.least then twoTo (e - 1 - f.fractionBits) else twoTo (f.spacing x)
    | none => twoTo (f.spacing x)

/-- The greatest unit in the last place of the numbers between two. -/
def ulpIn (f : Format) (i : Interval) : Dyadic := greatest (unitInLastPlace f i.low) (unitInLastPlace f i.high)

/-- What an accuracy allows for a function whose exact results are between `exact`. `inherited` gives the values of an expression. -/
def Accuracy.allows (f : Format) (arguments : String → Option Interval) (exact : Option Interval) (inherited : String → Allowed) :
    Accuracy → Allowed
  -- “Correct result (for non-floating point result values).”, “Correctly rounded.”
  | .exact | .rounded | .roundedWhen _ => .ofRange (exact.bind (roundedRange f))
  -- “A relative error bound expressed as ULP.”
  | .ulp n => .ofRange (exact.bind fun i => withinError f ((ofRat 64 n).high * ulpIn f i) i)
  | .ulpOf a b => .ofRange do
    let i ← exact
    let x ← arguments "x"
    withinError f (((a : Dyadic) + (b : Dyadic) * x.abs.high) * ulpIn f i) i
  -- “An absolute error bound.”
  | .absolute error => .ofRange (exact.bind (withinError f (ofRat 200 error).high))
  -- “When the accuracy for an operation is specified over an input range, the accuracy is undefined for input values outside that range.”
  | .when range accuracy =>
    if (range.covers f arguments).1 then accuracy.allows f arguments exact inherited else .silent
  | .any => .any
  | .worse all => allowsAll f arguments exact inherited all
  -- “That is, the accuracy of the operation is defined as the accuracy of evaluating the given WGSL expression.”
  | .inherited expression => inherited expression
  -- “then the result may be either value”
  | .eitherOfSubnormal => match arguments "x", arguments "y" with
    | some a, some b => if a.abs.low < f.leastNormal ∧ b.abs.low < f.leastNormal then .between (a.hull b) else .silent
    | _, _ => .any
  | .anySubnormal => match arguments "x", arguments "low", arguments "high" with
    | some a, some b, some c =>
      -- “If x and either low or high are subnormal, the result may be any of the subnormal values.”
      let isSmall (i : Interval) : Bool := i.abs.low < f.leastNormal
      if isSmall a then
        if isSmall b ∧ isSmall c then .between ((a.hull b).hull c) else if isSmall b then .between (a.hull b) else if isSmall c then .between (a.hull c) else .silent
      else .silent
    | _, _, _ => .any
  -- The number in the middle of three, where the greatest of the first two and the last one do not cross.
  | .median _ => match arguments "x", arguments "low", arguments "high" with
    | some a, some b, some c => if b.high ≤ c.low then .silent else .between ((a.hull b).hull c)
    | _, _, _ => .any
  | _ => .any
where
  allowsAll (f : Format) (arguments : String → Option Interval) (exact : Option Interval) (inherited : String → Allowed) :
      List Accuracy → Allowed
    | [] => .silent
    | a :: rest => (a.allows f arguments exact inherited).or (allowsAll f arguments exact inherited rest)

/-- Whether the bounds of a list say something about each of these arguments. The two for the numbers inside and outside of a range do so
together. -/
def coverAll (f : Format) (arguments : String → Option Interval) (all : List Accuracy) : Bool :=
  let halves := all.filter fun | .when (.inside ..) _ | .when (.outside ..) _ => true | _ => false
  halves.length = 2 || all.any fun
    | .when range _ => (range.covers f arguments).2
    | _ => true

/-- The accuracies of a row for a type. §15.7.4.2, of AbstractFloat: “A correct result is required when the corresponding f32 operation requires a
correct result. A correctly rounded result is required when the corresponding f32 operation requires a correctly rounded result.” “Otherwise,
the error of the corresponding f32 operation is an absolute error, a relative error, an error inherited from a potential implementation, or a
combination of these. In this case the error of the AbstractFloat is unbounded.” -/
def AccuracyRow.of (row : AccuracyRow) (name : String) : Scalar → List Accuracy
  | .f16 => row.f16
  | .f32 => row.f32
  | _ =>
    let isStrict : Accuracy → Bool
      | .exact | .rounded | .roundedWhen _ | .eitherOfSubnormal | .median _ | .anySubnormal => true
      | _ => false
    -- “fract(x)’s error is inherited from x - floor(x), where the intermediate calculations are performed as AbstractFloat operations.”
    if name = "fract" ∨ row.f32.all isStrict then row.f32 else [.any]

/-- Bounds of all results that are allowed, or none if any value is. -/
def AccuracyRow.range (row : AccuracyRow) (name : String) (s : Scalar) (f : Format) (arguments : List (Option Interval))
    (exact : Option Interval) (inherited : String → Allowed) : Option Interval :=
  let named (parameter : String) : Option Interval := ((row.parameters.zip arguments).lookup parameter).join
  let all := row.of name s
  let own := if coverAll f named all then Accuracy.allows.allowsAll f named exact inherited all else .any
  -- Where any result is allowed, no other formula allows more.
  let others := if own.range.isNone then [] else (otherFormulas.filter (·.1 = name)).map fun (_, text) => inherited text
  (others.foldl Allowed.or own).range

end Shaders.Wgsl
