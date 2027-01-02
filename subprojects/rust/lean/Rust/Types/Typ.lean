import Rust.Written.Crate

/-!
# Types, and when two of them fit together (type, types-and-traits)

"Type unification is the process by which type inference propagates known types across the type inference root and assigns concrete types to type variables" (types-and-traits.fls_ryvdhkgm7vzj). The
Reference has no rules for that, so these are the FLS's. What isn't written yet has the type `unknown`, of which nothing is asked, and is named in `opens`.
-/

namespace Rust.Types

open Names Written Syntax

/-- A type, with the variables that inference has for what isn't known yet. -/
inductive Typ where
  /-- "The boolean type or bool is a primitive data type that can take on one of two values, called true and false." (type.bool.intro) -/
  | bool
  | char
  | str
  | never
  | int (kind : IntKind)
  | float (width : Nat)
  | tuple (parts : List Typ)
  | array (of : Typ) (length : Nat)
  | slice (of : Typ)
  /-- A struct, an enum or a union, with an argument for each of its parameters. -/
  | data (item : ItemId) (args : List Typ)
  | reference (isMut : Bool) (to : Typ)
  | pointer (isMut : Bool) (to : Typ)
  /-- A function item type: a function, or the constructor of a struct or a variant. -/
  | function (item : ItemId) (args : List Typ)
  | param (index : Nat)
  | var (id : Nat)
  /-- What isn't written yet. -/
  | unknown
  deriving Inhabited, Repr

def Typ.unit : Typ := .tuple []

mutual
/-- A type with these arguments in the place of parameters. -/
def Typ.with (args : List Typ) : Typ → Typ
  | .param index => (args[index]?).getD .unknown
  | .tuple parts => .tuple (withAll args parts)
  | .array of length => .array (of.with args) length
  | .slice of => .slice (of.with args)
  | .data item own => .data item (withAll args own)
  | .reference isMut to => .reference isMut (to.with args)
  | .pointer isMut to => .pointer isMut (to.with args)
  | .function item own => .function item (withAll args own)
  | own => own

def withAll (args : List Typ) : List Typ → List Typ
  | [] => []
  | one :: rest => one.with args :: withAll args rest
end

/-- "Scalar types": "`Bool` type", "`Char` type", "Numeric types" (types-and-traits.fls_69zyas59o8ff). -/
def Typ.isScalar : Typ → Bool
  | .bool | .char | .int _ | .float _ => true
  | _ => false

/-- "This type is a part of the language prelude with the name `bool`." (type.bool.namespace) The others stand there, too (names.preludes.lang.entities). -/
def primitive? (name : String) : Option Typ :=
  match name with
  | "bool" => some .bool
  | "char" => some .char
  | "str" => some .str
  | _ => match integerKinds.lookup name, floatKinds.lookup name with
    | some kind, _ => some (.int kind)
    | _, some width => some (.float width)
    | _, _ => none

/-- What a type variable can stand for. -/
inductive VarKind where
  /-- "A global type variable is a type variable that can refer to any type." (types-and-traits.fls_gDalJm1XS0mi) -/
  | any
  /-- "An integer type variable is a type variable that can refer only to integer types." (types-and-traits.fls_7ov36fpd9mwe) -/
  | integer
  /-- "A floating-point type variable is a type variable that can refer only to floating-point types." (types-and-traits.fls_3hv3wxkhjjp1) -/
  | float
  /-- "A diverging type variable is a type variable that can refer to any type and originates from a diverging expression." (types-and-traits.fls_bXQ63GYYDuMp) -/
  | diverging
  deriving DecidableEq, Repr, Inhabited

/-- "An obligation requiring that `Type` implements `Trait`" (types-and-traits.fls_v5dWGuBKvQSJ). -/
structure Obligation where
  type : Typ
  trait : ItemId
  place : Nat
  deriving Inhabited

/-- A `match` whose patterns are looked at once the type of its scrutinee is known: each with whether it has a guard. -/
structure Matching where
  place : Nat
  type : Typ
  arms : List (Pat × Bool)
  deriving Inhabited

/-- What is known of an item that was read. -/
abbrev Known := Std.HashMap ItemId (Declared × Option Body)

structure Infer where
  world : World
  known : Known
  vars : Array (VarKind × Option Typ) := #[]
  /-- The types of the variables of the body. -/
  locals : Array Typ := #[]
  /-- What the `break`s of each loop and labeled block give. -/
  breaks : List (LabelId × Typ) := []
  /-- What the body gives. -/
  result : Typ := .unknown
  /-- The loops and labeled blocks that a `break` leaves. -/
  broken : List LabelId := []
  /-- Whether what comes next is never reached: "all reachable control flow paths contain a diverging expression" (expr.block.diverging). -/
  isDiverging : Bool := false
  /-- Whether something in front isn't written yet, so that nobody knows whether it diverges. -/
  mayDiverge : Bool := false
  obligations : List Obligation := []
  matchings : List Matching := []
  /-- The rules that would have been asked here and aren't written yet. -/
  opens : List String := []
  deriving Inhabited

/-- The inference of a body, or the rule that it breaks and where. -/
abbrev I := StateT Infer (Except (String × Nat))

def refuse {α : Type} (rule : String) (place : Nat) : I α := throw (rule, place)

/-- Say that a rule isn't written yet, for a type that nothing is asked of. -/
def unwritten (rule : String) : I Typ := do
  modify fun own => { own with opens := rule :: own.opens }
  return .unknown

def fresh (kind : VarKind := .any) : I Typ :=
  modifyGet fun own => (.var own.vars.size, { own with vars := own.vars.push (kind, none) })

/-- What a type is by now, as far as its head. -/
def walk : (most : Nat) → Array (VarKind × Option Typ) → Typ → Typ
  | most + 1, vars, .var id => match vars[id]? with
    | some (_, some own) => walk most vars own
    | _ => .var id
  | _, _, own => own

def head (own : Typ) : I Typ := do
  let vars := (← get).vars
  return walk (vars.size + 1) vars own

def kindOf (id : Nat) : I VarKind := return (((← get).vars[id]?).map (·.1)).getD .any
def assign (id : Nat) (type : Typ) : I Unit := modify fun own => { own with vars := own.vars.modify id fun (kind, _) => (kind, some type) }

/-- "If one of the two types is a type variable, type unification proceeds as follows" (types-and-traits.fls_tIiw5WkTRNf7). -/
def unifyVar (place id : Nat) (other : Typ) : I Unit := do
  let kind ← kindOf id
  let others ← match other with
    | .var id => some <$> kindOf id
    | _ => pure none
  match kind, others, other with
  /- "If either type is a global type variable, the global type variable is assigned the type of the other unification operand", and the same of a diverging one behind these (fls_EoEbldkKBQW0,
  fls_16ZDp8PaKi5P). -/
  | .any, _, _ => assign id other
  | _, some .any, .var other => assign other (.var id)
  | .diverging, _, _ => assign id other
  | _, some .diverging, .var other => assign other (.var id)
  /- "If `U` is an integer type or an integer type variable, the integer type variable `T` is assigned type `U`." (fls_fTy3FVt0fK9g) "Otherwise, type unification fails." (fls_7IsrfUoPXSZU) -/
  | .integer, some .integer, _ | .integer, _, .int _ => assign id other
  | .integer, _, _ => refuse "types-and-traits.fls_7IsrfUoPXSZU" place
  /- "If `U` is a floating-point type or an floating-point type variable, the floating-point type variable `T` is assigned type `U`." (fls_jEZVWlfVPevb) -/
  | .float, some .float, _ | .float, _, .float _ => assign id other
  | .float, _, _ => refuse "types-and-traits.fls_nKcqFo7yIDBe" place

/-- The rule by which a type fits no other one. -/
def ruleOf (one other : Typ) : String :=
  "types-and-traits." ++ (if one.isScalar || other.isScalar then "fls_dhksyjrvx9a" else match one with
    | .str => "fls_i1m41c4wkfc0"
    | .tuple _ => "fls_mpq64eal9jo3"
    | .array .. => "fls_k9dag68qpe93"
    | .slice _ => "fls_ni296ev8x9v9"
    | .data .. => "fls_so2cgqmawlm7"
    | .reference .. => "fls_paoh0wttde2z"
    | .pointer .. => "fls_ismr7wwvek4q"
    | .function .. => "fls_i221hm7rssik"
    | _ => "fls_67VZrx6dw68H")

mutual
/-- "In the rules detailed below, a static error occurs when type unification fails." (types-and-traits.fls_rvj3XspFZ1u3) -/
def unify : (most : Nat) → (place : Nat) → Typ → Typ → I Unit
  | 0, _, _, _ => discard (unwritten "types-and-traits.fls_ryvdhkgm7vzj")
  | most + 1, place, one, other => do
    match ← head one, ← head other with
    | .unknown, _ | _, .unknown => return
    | .var id, .var other => if id == other then return else unifyVar place id (.var other)
    /- "The never type is unifiable with any other type" (fls_hf0cfkrmt655), also with what can only be a number. -/
    | .var id, .never | .never, .var id => if [VarKind.integer, .float].contains (← kindOf id) then return else unifyVar place id .never
    | .never, _ | _, .never => return
    | .var id, other | other, .var id => unifyVar place id other
    /- "A scalar type is unifiable only with itself." (fls_dhksyjrvx9a) -/
    | .bool, .bool | .char, .char | .str, .str => return
    | .int a, .int b => if a == b then return else refuse (ruleOf (.int a) (.int b)) place
    | .float a, .float b => if a == b then return else refuse (ruleOf (.float a) (.float b)) place
    /- "The arity of both tuple types is the same, and" "The types of the corresponding tuple fields are unifiable." (fls_kcr8npsmy0e5, fls_kq3lv1zbangz) -/
    | .tuple a, .tuple b => if a.length == b.length then unifyAll most place a b else refuse (ruleOf (.tuple a) (.tuple b)) place
    /- "The element types of both array types are unifiable, and" "The sizes of both array types are the same." (fls_m6d9qj9q9u1i, fls_gg3x25qvymmq) -/
    | .array a n, .array b m => if n == m then unify most place a b else refuse (ruleOf (.array a n) (.array b m)) place
    | .slice a, .slice b => unify most place a b
    /- "The two abstract data types are the same type, and" "The corresponding generic substitutions are unifiable." (fls_vsax8w6y794m, fls_1j1wc3uxs7h6) -/
    | .data a own, .data b its => if a == b then unifyAll most place own its else refuse (ruleOf (.data a own) (.data b its)) place
    | .function a own, .function b its => if a == b then unifyAll most place own its else refuse (ruleOf (.function a own) (.function b its)) place
    /- "The mutability is the same, and" "The target types are unifiable." (fls_akko4dmp4nkw, fls_8gldjjxbyyb4) -/
    | .reference a own, .reference b its => if a == b then unify most place own its else refuse (ruleOf (.reference a own) (.reference b its)) place
    | .pointer a own, .pointer b its => if a == b then unify most place own its else refuse (ruleOf (.pointer a own) (.pointer b its)) place
    | .param a, .param b => if a == b then return else refuse (ruleOf (.param a) (.param b)) place
    | a, b => refuse (ruleOf a b) place

def unifyAll : (most : Nat) → (place : Nat) → List Typ → List Typ → I Unit
  | most + 1, place, one :: ones, other :: others => do
    unify most place one other
    unifyAll most place ones others
  | _, _, _, _ => return
end

/-- How deep a type may go. -/
def deep : Nat := 1000

/-- "Type coercion is an implicit operation that changes the type of a value" (types-and-traits.fls_w5pjcj9qmgbv): "`!` to any `T`" (coerce.types.never). Between pointers and functions there are others, which aren't
written yet. "If no type coercion to the expected type is possible, … the inferred expression type is unified with the expected type." (fls_J6ydUCCJp1Sn) -/
def coerce (place : Nat) (own wanted : Typ) : I Unit := do
  match ← head own, ← head wanted with
  | .never, _ => return
  | .reference .., .reference .. | .reference .., .pointer .. | .pointer .., .pointer .. | .function .., _ | .data .., .data .. =>
    fun state => match unify deep place own wanted state with
      | .ok out => .ok out
      | .error _ => .ok ((), { state with opens := "coerce.types.intro" :: state.opens })
  | _, _ => unify deep place own wanted

end Rust.Types
