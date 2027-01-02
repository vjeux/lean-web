import Shaders.Glsl.Term

/-!
# What expressions give

The operators on vectors, matrices, structures and arrays, and the constructors (GLSL ES 3.00 §5.4 to §5.10), for values that are known. Constant expressions are worked out with this, and so are those of a shader
that runs. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-- The scalars of a value in the order of its memory: those of a matrix column by column [5.4.2/5, 8]. -/
def scalarsOf : Value → List Approx
  | .scalar _ x => [x]
  | .vec _ all => all
  | .mat _ columns => columns.flatten
  | _ => []

/-- A value of a type from its scalars. -/
def Ty.ofScalars (t : Ty) (all : List Approx) : Value := match t with
  | .scalar b => .scalar b.scalar (all.headD (.zero b.scalar))
  | .vec b _ => .vec b.scalar all
  | .mat c r => .mat .f32 ((List.range c).map fun i => (all.drop (i * r)).take r)
  | _ => .array []

/-- A function for each component of two operands, one of which can be a scalar that goes with all of the other one [5.9/20 to 23, 38, 39, 92; 5.10/1, 2, 5 to 11]. [5.10/12] -/
def each (result : Ty) (f : Approx → Approx → Approx) (a b : Value) : Value :=
  let (x, y) := (scalarsOf a, scalarsOf b)
  let n := max x.length y.length
  let spread (all : List Approx) : List Approx := match all with
    | [one] => List.replicate n one
    | all => all
  result.ofScalars ((spread x).zipWith f (spread y))

/-- The sum of products that a component of a product of matrices is [5.9/30; 5.10/14]. -/
def dot (p : Precision) (a b : List Approx) : Approx :=
  match a.zipWith (fun x y => operation p "*" [x, y]) b with
  | [] => .ofFloat 0
  | first :: rest => rest.foldl (fun sum x => operation p "+" [sum, x]) first

/-- The columns of a matrix; a vector on the right is one column [5.9/28]. -/
def columnsOf : Value → List (List Approx)
  | .mat _ columns => columns
  | v => [scalarsOf v]

/-- The rows of a matrix; a vector on the left is one row [5.9/28]. -/
def rowsOf : Value → List (List Approx)
  | .mat _ columns => (List.range (columns.headD []).length).map fun i => columns.map fun column => column.getD i (.ofFloat 0)
  | v => [scalarsOf v]

/-- The linear algebraic product [5.9/27, 30; 5.10/13 to 30]. -/
def product (p : Precision) (result : Ty) (a b : Value) : Value :=
  let rows := rowsOf a
  result.ofScalars ((columnsOf b).flatMap fun column => rows.map fun row => dot p row column)

mutual
/-- Whether two values of one type are the same: all of their components, fields and elements [5.7/12; 5.9/57]. -/
def same : Value → Value → Approx
  | .array a, .array b => sameAll a b
  | .struct a, .struct b => sameMembers a b
  | a, b => both ((scalarsOf a).zipWith (fun x y => match x with | .float .. => compareNumbers "==" x y | .bool .. => binaryScalar .bool .highp "==" x y | _ => binaryScalar .int .highp "==" x y) (scalarsOf b))

def sameAll : List Value → List Value → Approx
  | a :: rest, b :: others => both [same a b, sameAll rest others]
  | _, _ => .ofBool true

def sameMembers : List (String × Value) → List (String × Value) → Approx
  | (_, a) :: rest, (_, b) :: others => both [same a b, sameMembers rest others]
  | _, _ => .ofBool true

/-- Whether all of some truth values are true. -/
def both (all : List Approx) : Approx := all.foldl (binaryScalar .bool .highp "&&") (.ofBool true)
end

/-- An operator with two operands that are known, but for those that evaluate the second one only sometimes. -/
def binaryValue (p : Precision) (operator : String) (left right result : Ty) (a b : Value) : Value :=
  match operator with
  | "==" => .scalar .bool (same a b)
  | "!=" => .scalar .bool (unaryScalar .bool p "!" (same a b))
  | operator =>
    let isLinear : Bool := operator = "*" && match left, right with
      | .mat .., .mat .. | .mat .., .vec .. | .vec .., .mat .. => true
      | _, _ => false
    if isLinear then product p result a b
    else each result (binaryScalar ((left.basic?.or right.basic?).getD .float) p operator) a b

/-- An operator with one operand, for each component [5.9/45]. -/
def unaryValue (p : Precision) (operator : String) (t : Ty) (a : Value) : Value := t.ofScalars ((scalarsOf a).map (unaryScalar (t.basic?.getD .float) p operator))

/-- What a constructor makes [5.4.1 to 5.4.4]. `types` are those of the arguments. [4.1.6/5; 5.4.1/11; 5.4.2/1, 2, 16 to 19, 23, 25 to 30, 33] -/
def construct (s : Structures) (t : Ty) (types : List Ty) (all : List Value) : Value := match t with
  -- An argument for each field, in their order [5.4.3/5], and for each element [5.4.4/7].
  | .struct n _ => .struct ((((s[n]?).map (·.2)).getD []).map (·.name) |>.zip all)
  | .array _ _ => .array all
  | t =>
    let to := t.basic?.getD .float
    -- The components of all arguments, each in the type of the result [5.4.2/14].
    let scalars := (types.zip all).flatMap fun (from_, v) => (scalarsOf v).map (convertScalar (from_.basic?.getD .float) to)
    match t, types, all with
    -- One scalar goes to all components of a vector [5.4.2/3], and to the diagonal of a matrix, with 0 elsewhere [5.4.2/4, 24].
    | .vec _ n, [.scalar _], _ => t.ofScalars (List.replicate n (scalars.headD (.ofInt 0)))
    | .mat c r, [.scalar _], _ => t.ofScalars ((List.range c).flatMap fun i => (List.range r).map fun j => if i = j then scalars.headD (.ofFloat 0) else .ofFloat 0)
    -- A matrix of a matrix has its components where both have some [5.4.2/11], and those of the identity matrix elsewhere [5.4.2/12].
    | .mat c r, [.mat _ _], [.mat _ columns] =>
      t.ofScalars ((List.range c).flatMap fun i => (List.range r).map fun j => ((columns[i]?).bind (·[j]?)).getD (.ofFloat (if i = j then 1 else 0)))
    -- All others take as many components as they need, one argument after the other [5.4.1/10; 5.4.2/5 to 8].
    | t, _, _ => t.ofScalars (scalars.take t.size)

mutual
/-- A function for each scalar of a value. -/
def overScalars (f : Approx → Approx) : Value → Value
  | .scalar s x => .scalar s (f x)
  | .vec s all => .vec s (all.map f)
  | .mat s columns => .mat s (columns.map (·.map f))
  | .array all => .array (overAll f all)
  | .struct members => .struct (overMembers f members)

def overAll (f : Approx → Approx) : List Value → List Value
  | [] => []
  | v :: rest => overScalars f v :: overAll f rest

def overMembers (f : Approx → Approx) : List (String × Value) → List (String × Value)
  | [] => []
  | (name, v) :: rest => (name, overScalars f v) :: overMembers f rest
end

/-- A value as it is kept in a variable of a precision (§4.5.2). -/
def storedValue (p : Option Precision) (t : Ty) (v : Value) : Value := match p, t.basic? with
  | some p, some b => t.ofScalars ((scalarsOf v).map (stored b p))
  | _, _ => overScalars settle v

end Shaders.Glsl
