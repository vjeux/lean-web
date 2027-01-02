import Shaders.Glsl.Interpret

/-!
# Derivatives

What the functions of GLSL ES 3.00 §8.9 give for one fragment, by what those around it have at the same point of the shader. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- How much something changes from one fragment to the next one: what the one behind has more than this one, or this one more than the one before it [8.9/5 to 12, 14; 8.9/13]. An implementation can take either, and
the other one for the next fragment [8.9/3, 15, 17, 20, 23, 24]. The one that is taken is that of two fragments of which the first has an even number (`isEven`), as in all browsers. Both are differences
with their errors [4.5.1/27]. -/
private def difference (p : Precision) (isEven : Bool) (before own behind : Approx) : Approx :=
  let onward := operation p "-" [behind, own]
  let backward := operation p "-" [own, before]
  if isEven then onward.join .f32 backward else backward.join .f32 onward

/-- A derivative for one fragment, from what the fragment has that is so many to the right of it and so many above it [8.9/36, 37, 39, 40]. The ones beside it in its own row, or column, are those that
should be taken, and nothing says that the others must not be: so these are right too [8.9/29, 30]. `fwidth` is the sum of both without their signs [8.9/41]. Of what is the same for all of them it is 0
[8.9/33]. -/
def derivativeOf (name : String) (t : Ty) (p : Precision) (isEven : Bool × Bool) (at_ : Int → Int → Value) : Value :=
  let along (isEven : Bool) (before own behind : Value) : List Approx :=
    ((scalarsOf before).zip ((scalarsOf own).zip (scalarsOf behind))).map fun (a, b, c) => difference p isEven a b c
  let any (lines : List (List Approx)) : List Approx := match lines with
    | own :: others => others.foldl (fun all line => (all.zip line).map fun (a, b) => a.join .f32 b) own
    | [] => []
  let x := any ([0, 1, -1].map fun row => along isEven.1 (at_ (-1) row) (at_ 0 row) (at_ 1 row))
  let y := any ([0, 1, -1].map fun column => along isEven.2 (at_ column (-1)) (at_ column 0) (at_ column 1))
  t.ofScalars (match name with
    | "dFdx" => x
    | "dFdy" => y
    | _ => (x.zip y).map fun (a, b) => operation p "+" [operation p "abs" [a], operation p "abs" [b]])

private def Task.point? {α : Type} : Task α → Option Point
  | .ask _ point _ => some point
  | _ => none

/-- How many requests some fragments can have together. -/
def mostRequests : Nat := 1000000

/-- The places around a fragment: how far to the right of it, and how far above. -/
def around : List (Int × Int) := [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, 1), (1, -1), (-1, -1)]

/-- A fragment, which is the first one, with the eight around it. All of them run, and the ones that are behind go on first. Where all are at the same point, control flow is uniform, and a derivative is what
their values say; anywhere else it is undefined [3.10.2/1 to 3, 6, 7; 8.9/4, 21]. The text means all fragments, and no derivative looks at those that are farther away. What the others get as a derivative is
open, so that one of something with a derivative in it is undefined [8.9/18, 31]. -/
private def beside (isEven : Bool × Bool) : (fuel : Nat) → List (Task Memory) → Task Memory
  | 0, _ => .left (some "limit: requests of a fragment") false
  | fuel + 1, all =>
    -- Where the text leaves the way of one of them open, it does so for all.
    match all.findIdx? fun task => task matches .either _ with
    | some i => .either fun isFirst => beside isEven fuel (all.modify i fun | .either next => next isFirst | task => task)
    | none =>
      let stopped := all.findSome? fun | .left (some why) _ => some why | _ => none
      match all.head?, stopped with
      | some (.done m), _ => .done m
      | some (.left why isUnsure), _ => .left why isUnsure
      | _, some why => .left (some why) false
      | _, _ =>
        let points := all.filterMap Task.point?
        let first := points.foldl (fun a b => if b.before a then b else a) (points.headD [])
        match all.findIdx? (·.point? = some first) with
        | none => .left (some "limit: no request") false
        | some i => match all[i]? with
          | some (.ask (.derivative name t p _) _ _) =>
            let values := all.map fun
              | .ask (.derivative _ _ _ v) point _ => if point = first then some v else none
              | _ => none
            let (derivative, isUniform) : Value × Bool := match values.mapM id with
              | some values => (derivativeOf name t p isEven fun x y => ((((0, 0) :: around).zip values).lookup (x, y)).getD (.array []), true)
              | none => (t.ofScalars (List.replicate t.size (.ofFloat 0)), false)
            beside isEven fuel (all.zipIdx.map fun (task, i) => match task with
              | .ask (.derivative ..) point next => if point ≠ first then task else next (if i = 0 ∧ isUniform then derivative else derivative.unsure)
              | _ => task)
          | some (.ask r point next) => .ask r point fun v => beside isEven fuel (all.set i (next v))
          | _ => .left (some "limit: no request") false

/-- Run a fragment shader for one fragment: `outside` has the values that come from outside for the fragment so many to the right and so many above it. The ones around it run as soon as it asks for a
derivative. -/
def Shader.shade (s : Shader) (isEven : Bool × Bool) (outside : Int → Int → List (Variable × Value)) : Task Memory := go (s.run (outside 0 0))
where
  go : Task Memory → Task Memory
    | .ask (.derivative name t p v) point next =>
      beside isEven mostRequests (.ask (.derivative name t p v) point next :: around.map fun (x, y) => s.run (outside x y))
    | .ask r point next => .ask r point fun v => go (next v)
    | .either next => .either fun isFirst => go (next isFirst)
    | task => task

end Shaders.Glsl
