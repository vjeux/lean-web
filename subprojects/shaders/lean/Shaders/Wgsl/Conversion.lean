import Shaders.Wgsl.Class
import Shaders.Wgsl.Gen.Rules

/-!
# Automatic conversions

`ConversionRank` (WGSL §6.1.2) by the lines of its table: “The ConversionRank function expresses the preference and feasibility of automatically
converting a value of one type (Src) to another type (Dest). Lower ranks are more desirable.”
-/

namespace Shaders.Wgsl

/-- Where the source and the target of a conversion are from. Two lines of the table ask for that. -/
inductive ConversionPlace where
  /-- An argument of a function call, and the formal parameter for it. -/
  | argument
  | other
deriving DecidableEq, Repr

/-- Whether what a line says of its names holds. The last line is for what no other line has, and is not asked. -/
def ConversionPremise.holds (place : ConversionPlace) (σ : Substitution) : ConversionPremise → Bool
  | anySpace name => (σ.space? (.param name)).isSome
  | accessIs name modes => match σ.access? (.param name) with
    | some (.is mode) => modes.contains mode
    | _ => false
  | argument | parameter => place = .argument
  | bothConstant name other => match σ.count? (.param name), σ.count? (.param other) with
    | some (.is _), some (.is _) => true
    | _, _ => false
  | otherwise => false

/-- How deep a type is in arrays, which is how often a line of the table can ask for the rank of the elements. -/
def Ty.arrays : Ty → Nat
  | .array of _ => of.arrays + 1
  | _ => 0

/-- `ConversionRank(source, target)`: none where the table says that it is infinite. -/
def rankWith (place : ConversionPlace) : (fuel : Nat) → (source target : Ty) → Option Nat
  | 0, _, _ => none
  | fuel + 1, source, target => (Gen.conversions.findSome? fun line => do
      let σ ← Substitution.matchType [] line.source.1 source
      let σ ← σ.matchType line.target.1 target
      if (line.source.2 ++ line.target.2).all (·.holds place σ) then
        some (match line.rank with
          | .is n => some n
          | .ofComponents a b => match σ.type? a, σ.type? b with
            | some a, some b => rankWith place fuel a b
            | _, _ => none
          | .ifLess n a b => match σ.count? (.param a), σ.count? (.param b) with
            | some (.is a), some (.is b) => if a < b then some n else none
            | _, _ => none
          | .infinite => none)
      else none).join

def conversionRank (place : ConversionPlace) (source target : Ty) : Option Nat := rankWith place (source.arrays + 2) source target

/-- A type that an expression can have where a rule asks for one: the type itself, or one that it is converted to. -/
structure Fit where
  type : Ty
  rank : Nat
  /-- Whether a value is read from memory for it: the Load Rule, and the one for swizzle views (§6.5.8). -/
  loads : Bool
deriving DecidableEq, Repr

/-- All types that a type converts to, itself first. The table has a line for each kind of them; where a name of the target stands for what the
components convert to, those are asked for. -/
def targetsWith : (fuel : Nat) → Ty → List Fit
  | 0, _ => []
  | fuel + 1, source => (Gen.conversions.flatMap fun line =>
      match Substitution.matchType [] line.source.1 source with
      | none => []
      | some σ =>
        if !(line.source.2.all (·.holds .other σ)) then []
        else
          let loads := match line.source.1 with
            | .ref _ _ _ | .swizzle _ _ _ _ => true
            | _ => false
          match σ.apply line.target.1, line.rank with
          | some target, .is n => [{ type := target, rank := n, loads }]
          | none, .ofComponents a b => match σ.type? a with
            | some a => (targetsWith fuel a).filterMap fun t =>
              -- The identity has a line of its own.
              if t.rank = 0 then none else do
                let σ ← σ.bind b (.type t.type)
                return { t with type := ← σ.apply line.target.1 }
            | none => []
          | _, _ => []).foldr (fun t rest => t :: rest.filter (·.type ≠ t.type)) []

def targets (source : Ty) : List Fit := targetsWith (source.arrays + 2) source

/-- The concrete types that a type converts to and that are neither references nor swizzle views. -/
def concreteTargets (Γ : Types) (source : Ty) : List Fit := (targets source).filter fun t => !(Γ.traits t.type).abstract && match t.type with
  | .ref _ _ _ | .swizzle _ _ _ _ | .allTypes | .enumeration _ => false
  | _ => true

/-- §6.1.2, the concretization of a type: the concrete one with the least rank that is neither a reference nor a swizzle view. -/
def concretization (Γ : Types) (source : Ty) : Option Ty :=
  ((concreteTargets Γ source).foldl (fun best t => match best with
    | some b => if t.rank < b.rank then some t else some b
    | none => some t) none).map (·.type)

end Shaders.Wgsl
