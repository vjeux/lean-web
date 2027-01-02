import Rust.Types.Typ

/-!
# Expressions with their types, and types as they were written

What inference gives of a body: each expression with its type, where variables stand for what is found later. What isn't written yet is `isOpen`, and nothing is computed from it.
-/

namespace Rust.Types

open Names Written Syntax

mutual
inductive TExpr where
  | mk (place : Nat) (type : Typ) (is : TIs)

inductive TIs where
  | bool (value : Bool)
  | char (value : Char)
  | int (value : Nat)
  /-- Its value isn't written yet, and nothing is computed from it. -/
  | float
  | local (id : LocalId)
  | const (item : ItemId)
  /-- "They read the initial value of that static" (items.static.init). -/
  | static (item : ItemId)
  | not (of : TExpr)
  /-- `isLiteral`: "unless the operand is a literal expression" (expr.operator.int-overflow.unary-neg). -/
  | negate (isLiteral : Bool) (of : TExpr)
  /-- A value that was coerced to the type of this expression. -/
  | coerced (of : TExpr)
  /-- "`[a; b]` creates an array containing `b` copies of the value of `a`." (expr.array.repeat-behavior) -/
  | repeated (item : TExpr) (length : Nat)
  | binary (op : BinaryOp) (left right : TExpr)
  | lazy (isAnd : Bool) (left right : TExpr)
  | tuple (parts : List TExpr)
  | array (items : List TExpr)
  | index (of by' : TExpr)
  | call (item : ItemId) (args : List Typ) (arguments : List TExpr)
  /-- A struct or a union, by the values of its fields. -/
  | data (item : ItemId) (fields : List (Nat × TExpr))
  | field (of : TExpr) (index : Nat)
  | if (condition consequent : TExpr) (alternative : Option TExpr)
  | block (statements : List TStmt) (result : Option TExpr)
  | isOpen

inductive TStmt where
  | let (id : Option LocalId) (value : Option TExpr)
  | expr (own : TExpr)
end

instance : Inhabited TExpr := ⟨.mk 0 .unknown .isOpen⟩
instance : Inhabited TStmt := ⟨.expr default⟩

def TExpr.type : TExpr → Typ
  | .mk _ type _ => type

/-- An expression that isn't written yet, by the rule that says what it is. -/
def opened (rule : String) (place : Nat) : I TExpr := do
  modify fun own => { own with mayDiverge := true }
  return .mk place (← unwritten rule) .isOpen

/-- What an item says, read now if nobody has asked for it yet, as that of a library. -/
def declaredOf (id : ItemId) : I (Option Declared) := do
  let own ← get
  if let some (found, _) := own.known[id]? then return some found
  let (found, world) := readDeclared id own.world
  match found with
  | .ok found =>
    set { own with world, known := own.known.insert id (found, none) }
    return some found
  | _ => return none

def kindOfItem (id : ItemId) : I Names.Kind := return ((← get).world.items[id]!).kind

/-- The arguments for the parameters of an item: those that a path has, and variables for the types that it leaves out. Lifetimes and constants aren't written yet. -/
def argumentsFor (generics : Written.Generics) (those : List Typ) : I (List Typ) := do
  let mut left := those
  let mut all : List Typ := (List.range generics.before).map fun _ => .unknown
  for param in generics.params do
    match param.is, param.isAnonymous, left with
    | .type, false, one :: rest =>
      left := rest
      all := all ++ [one]
    | .type, _, _ => all := all ++ [← fresh]
    | _, _, _ => all := all ++ [.unknown]
  return all

/-- The obligations of a generic item: "Bounds on an item must be satisfied when using the item." (bound.satisfaction/1) "Generic functions and types with a `T: Trait` bounds can be used with `Ty` being used for `T`." (bound.satisfaction/7) -/
def oblige (place : Nat) (generics : Written.Generics) (args : List Typ) : I Unit := do
  let traits (bounds : List Bound) : List ItemId := bounds.filterMap fun own => match own with
    | .trait _ false _ id _ => some id
    | _ => none
  let ofParams := generics.params.toList.zipIdx.flatMap fun (param, i) => (traits param.bounds).map fun trait => (generics.before + i, trait)
  let ofClauses := generics.wheres.flatMap fun own => match own with
    | .type _ (.path (.resolved (.typeParam index _) _ [])) bounds => (traits bounds).map (index, ·)
    | _ => []
  for (index, trait) in ofParams ++ ofClauses do
    if let some type := args[index]? then modify fun own => { own with obligations := { type, trait, place } :: own.obligations }

mutual
/-- "A type expression as defined in the Type grammar rule above is the syntax for referring to a type." (type.name.intro) -/
def typeOf : (most : Nat) → Ty → I Typ
  | 0, _ => unwritten "type.name.intro"
  | most + 1, own => do
    match own with
    | .never => return .never
    /- "The inferred type asks the compiler to infer the type if possible based on the surrounding information available." (type.inferred.intro) -/
    | .inferred => fresh
    | .tuple parts => return .tuple (← typesOf most parts)
    | .reference _ isMut to => return .reference isMut (← typeOf most to)
    | .pointer isMut to => return .pointer isMut (← typeOf most to)
    | .slice of => return .slice (← typeOf most of)
    | .array of (.literal (.int length) _ false) => return .array (← typeOf most of) length
    | .path (.resolved (.primitive name) _ []) => match primitive? name with
      | some type => return type
      | none => unwritten "names.preludes.lang.entities"
    | .path (.resolved (.typeParam index _) _ []) => return .param index
    | .path (.resolved (.item id) own []) =>
      match ← kindOfItem id with
      | .struct | .union | .enum _ =>
        let some (.data generics _) ← declaredOf id | unwritten "items.struct.intro"
        let args ← argumentsFor generics (← givenTypes most own)
        /- "Bounds on an item must be satisfied when using the item" (bound.satisfaction), also in a type. -/
        oblige (← get).here generics args
        return .data id args
      | _ => unwritten "type.name.path"
    /- "In an implementation, it refers to the type being implemented" and "In the definition of a struct, enumeration, or union, it refers to the type being defined" (paths.qualifiers.type-self.impl/1,
    paths.qualifiers.type-self.type/1). "Within an implementation, the type `Self` acts as a type alias for the implementing type." (implementations.fls_eIHc8Y9fBtr0/1) -/
    | .path (.resolved (.selfOf id) _ []) =>
      match ← declaredOf id with
      | some (.impl _ _ _ _ _ of) => typeOf most of
      | some (.data generics _) => return .data id ((List.range (generics.before + generics.params.size)).map .param)
      | _ => unwritten "names.scopes.self.def-scope"
    | _ => unwritten "type.name.intro"

def typesOf : (most : Nat) → List Ty → I (List Typ)
  | most + 1, one :: rest => return (← typeOf most one) :: (← typesOf most rest)
  | _, _ => return []

/-- The types among the arguments of a path's last segment. -/
def givenTypes : (most : Nat) → List Segment → I (List Typ)
  | 0, _ => return []
  | most + 1, segments =>
    match (segments.getLast?).bind Segment.args with
    | some (.mk these _ _) => typesOf most (these.filterMap fun one => match one with
      | .type own => some own
      | _ => none)
    | none => return []
end

/-- The fields of a struct or a union, with their types for these arguments. -/
def fieldsOf (id : ItemId) (args : List Typ) : I (Option (List (String × Typ))) := do
  if let some known := (← get).shapes[id]? then return some (known.map fun (name, type) => (name, type.with args))
  let some (.data _ variants) ← declaredOf id | return none
  let kind ← kindOfItem id
  match kind, variants.toList with
  | .struct, [one] | .union, [one] =>
    let fields ← one.fields.toList.mapM fun field => return (field.name.name, ← typeOf deep field.type)
    modify fun own => { own with shapes := own.shapes.insert id fields }
    return some (fields.map fun (name, type) => (name, type.with args))
  | _, _ => return none

end Rust.Types
