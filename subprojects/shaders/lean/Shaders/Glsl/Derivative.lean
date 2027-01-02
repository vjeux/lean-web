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

/-- What a request needs of the fragments around: a derivative, or the coordinates of a lookup whose level of detail rests on how they change [8.8/34, 35, 37, 38]. -/
private def Request.shared (needs : String → Bool) : Request → Option (List Value)
  | .derivative _ _ _ v => some [v]
  | .texture name _ _ all _ _ => if needs name then some all else none

/-- What one gets of it, if the values of all nine are there. -/
abbrev Answer := Request → Option (Int → Int → List Value) → Option Value

/-- What an answer of `beside` is made with: the derivative, and what a texture function gives. Of something that isn't there for all fragments, both are undefined. -/
private def answerOf (isEven : Bool × Bool) (texture : Answer) (r : Request) (values : Option (Int → Int → List Value)) : Option Value := match r, values with
  | .derivative name t p _, some at_ => some (derivativeOf name t p isEven fun x y => (at_ x y).headD (.array []))
  | .derivative _ t _ _, none => some (Wgsl.Value.unsure (t.ofScalars (List.replicate t.size (.ofFloat 0))))
  | r, values => texture r values

/-- A fragment, which is the first one, with the eight around it. All of them run, and the ones that are behind go on first. Where all are at the same point, control flow is uniform, and a derivative is what
their values say; anywhere else it is undefined [3.10.2/1 to 3, 6, 7; 8.9/4, 21]. The text means all fragments, and no derivative looks at those that are farther away. What the others get as a derivative is
open, so that one of something with a derivative in it is undefined [8.9/18, 31]. -/
private def beside (needs : String → Bool) (answer : Answer) : (fuel : Nat) → List (Task Memory) → Task Memory
  | 0, _ => .left (some "limit: requests of a fragment") false
  | fuel + 1, all =>
    -- Where the text leaves the way of one of them open, it does so for all.
    match all.findIdx? fun task => task matches .either _ with
    | some i => .either fun isFirst => beside needs answer fuel (all.modify i fun | .either next => next isFirst | task => task)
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
          | some (.ask r point next) =>
            if (r.shared needs).isNone then
              -- Nobody else has to do with it.
              match answer r none with
              | some v => beside needs answer fuel (all.set i (next v))
              | none => .ask r point fun v => beside needs answer fuel (all.set i (next v))
            else
              let values := all.map fun
                | .ask r point _ => if point = first then r.shared needs else none
                | _ => none
              let known : Option (Int → Int → List Value) := (values.mapM id).map fun values => fun x y => ((((0, 0) :: around).zip values).lookup (x, y)).getD []
              -- The first fragment gets what it asked for. What the others get from derivatives is open, for not all around them are here.
              let own (i : Nat) (r : Request) : Option Value := if i = 0 then answer r known else (answer r none).map Wgsl.Value.unsure
              let next : List (Option (Task Memory)) := all.zipIdx.map fun (task, i) => match task with
                | .ask r point next => if point ≠ first ∨ (r.shared needs).isNone then some task else (own i r).map next
                | _ => some task
              match next.mapM id with
              | some next => beside needs answer fuel next
              | none => .left (some "limit: a request without an answer") false
          | _ => .left (some "limit: no request") false

/-- Run a fragment shader for one fragment: `outside` has the values that come from outside for the fragment so many to the right and so many above it. `texture` answers for the texture functions, and `needs`
says which of them need the coordinates of all. The ones around it run as soon as it asks for something that rests on them. -/
def Shader.shade (s : Shader) (isEven : Bool × Bool) (needs : String → Bool) (texture : Answer) (outside : Int → Int → List (Variable × Value)) : Task Memory := go (s.run (outside 0 0))
where
  go : Task Memory → Task Memory
    | .ask r point next =>
      if (r.shared needs).isSome then beside needs (answerOf isEven texture) mostRequests (.ask r point next :: around.map fun (x, y) => s.run (outside x y))
      else match texture r none with
        | some v => go (next v)
        | none => .ask r point fun v => go (next v)
    | .either next => .either fun isFirst => go (next isFirst)
    | task => task

end Shaders.Glsl
