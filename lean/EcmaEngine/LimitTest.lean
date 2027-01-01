import EcmaEngine.StringCorrect
import EcmaEngine.Test

/-!
# Limits that a program sees

Engines report many of their limits as an error that a program can catch (spec 011 FR8). `Throws` says which activation the error comes
from, in the words of the standard: the innermost one of an algorithm that is declared to return a Completion Record, when nothing
between it and the step would leave something half done. The programs below reach the limits of a profile with small ones.
-/

namespace EcmaEngine.LimitTest

open Ecma Ecma.Machine Notation EcmaEngine.Test

variable {M : Model}

/-- The algorithm of an activation, as the program has it, does `o` at a limit. -/
def Does (P : Machine.Program) (o : OnLimit) (f : Frame M.toSorts) : Prop :=
  ∃ a pc L d q, f = .alg a pc L d ∧ P.def? a = some (.proc q) ∧ q.onLimit = o

/-- The error at a limit comes from an activation right above the frames `fs`, whose result goes to the local `d` there: every activation
above that one passes it on. -/
def Throws (P : Machine.Program) (frames fs : List (Frame M.toSorts)) (d : Nat) : Prop :=
  ∃ above a pc L q, frames = above ++ .alg a pc L d :: fs ∧ (∀ f ∈ above, Does P .passes f) ∧
    P.def? a = some (.proc q) ∧ q.onLimit = .throws

/-- What finds that activation: it answers exactly when there is one, and with that one. -/
def Finds (f : Machine.Program → List (Frame M.toSorts) → Option (List (Frame M.toSorts) × Nat)) : Prop :=
  ∀ P frames fs d, f P frames = some (fs, d) ↔ Throws P frames fs d

/-- spec 011 FR8: an error at a limit comes from the innermost activation that returns Completion Records, and there is none where an
activation in between would leave the execution context stack or a critical section as it is. -/
theorem thrower_spec : Finds (thrower (M := M)) := by
  intro P frames
  induction frames with
  | nil =>
    intro fs d
    refine ⟨fun h => (nomatch h), fun ⟨above, _, _, _, _, h, _⟩ => ?_⟩
    cases above <;> cases h
  | cons f rest ih =>
    intro fs d
    cases f with
    | resumed c n =>
      refine ⟨fun h => (nomatch h), fun ⟨above, _, _, _, _, h, hp, _⟩ => ?_⟩
      cases above with
      | nil => cases h
      | cons g above =>
        cases h
        obtain ⟨_, _, _, _, _, h, _⟩ := hp _ (.head _)
        cases h
    | alg a pc L n =>
      have none_of : ∀ {o}, (∀ q, P.def? a = some (.proc q) → q.onLimit = .stops) → (o = none) → (o = some (fs, d) ↔
          Throws P (.alg a pc L n :: rest) fs d) := by
        intro o ha ho
        refine ⟨fun h => ?_, fun ⟨above, b, _, _, q, h, hp, hq, ht⟩ => ?_⟩
        · rw [ho] at h; cases h
        cases above with
        | nil => cases h; rw [ha q hq] at ht; cases ht
        | cons g above =>
          cases h
          obtain ⟨_, _, _, _, q', h, hq', ht'⟩ := hp _ (.head _)
          cases h
          rw [ha q' hq'] at ht'; cases ht'
      unfold thrower
      cases hd : P.def? a with
      | none => exact none_of (by rw [hd]; intro q h; cases h) rfl
      | some x =>
        cases x with
        | host => exact none_of (by rw [hd]; intro q h; cases h) rfl
        | proc q =>
          cases ho : q.onLimit with
          | stops => exact none_of (by rw [hd]; intro q' h; cases h; exact ho) (by simp only [ho])
          | throws =>
            simp only [ho]
            constructor
            · intro h; cases h
              exact ⟨[], a, pc, L, q, rfl, (fun _ h => nomatch h), hd, ho⟩
            · rintro ⟨above, b, _, _, q', h, hp, hq, ht⟩
              cases above with
              | nil => cases h; rfl
              | cons g above =>
                cases h
                obtain ⟨_, _, _, _, q'', h, hq'', ht''⟩ := hp _ (.head _)
                cases h
                rw [hd] at hq''; cases hq''; rw [ho] at ht''; cases ht''
          | passes =>
            simp only [ho]
            rw [ih fs d]
            constructor
            · rintro ⟨above, b, pc', L', q', h, hp, hq, ht⟩
              refine ⟨.alg a pc L n :: above, b, pc', L', q', by rw [h]; rfl, fun f hf => ?_, hq, ht⟩
              cases hf with
              | head => exact ⟨a, pc, L, n, q, rfl, hd, ho⟩
              | tail _ hf => exact hp f hf
            · rintro ⟨above, b, pc', L', q', h, hp, hq, ht⟩
              cases above with
              | nil => cases h; rw [hd] at hq; cases hq; rw [ho] at ht; cases ht
              | cons g above =>
                cases h
                exact ⟨above, b, pc', L', q', rfl, fun f hf => hp f (.tail _ hf), hq, ht⟩

/-! ## Programs -/

/-- `n` a's, `x` of them at a time; the operation is declared to return a Completion Record when `completion` is true. -/
def growing (id : Name) (completion : Bool) (body : List Notation.Step) : Alg := { alg id [n%"x"] body with completion }

/-- Four algorithms that make a String of six code units: in one that returns Completion Records, in one that does not and is called by
such a one, in one that pushes an execution context first, and in one below that. -/
def grows : List Alg :=
  let six : Expr := .prim .stringConcat [.lit (.string u%"abc"), .lit (.string u%"def")]
  let result (e : Expr) : List Notation.Step := [.let_ 1 n%"s" e, .return_ 2 (var n%"s")]
  [ growing n%"Direct" true (result six),
    growing n%"Plain" false (result six),
    growing n%"Through" true (result (.call n%"Plain" [num 0])),
    growing n%"Twice" true (result (.returnIfAbrupt (.call n%"Direct" [num 0]))),
    growing n%"Bang" true (result (.mustBeNormal (.call n%"Direct" [num 0]))),
    growing n%"Throws" true [.throw_ 1 n%"RangeError"],
    growing n%"BangThrows" true (result (.mustBeNormal (.call n%"Throws" [num 0]))),
    growing n%"Pushes" true [.let_ 1 n%"context" (.prim .newContext []), .act 2 .pushContext [var n%"context"], .let_ 3 n%"s" six,
      .act 4 .removeContext [var n%"context"], .return_ 5 (var n%"s")],
    growing n%"AbovePushes" true (result (.call n%"Pushes" [num 0])),
    growing n%"StringPad" true (result six),
    growing n%"Alone" false (result six),
    growing n%"BigInt" true (result (.prim .mul [.lit (.bigint 200), .lit (.bigint 200)])) ]

def limits : Machine.Program :=
  let realm : List Notation.Step := [
    .let_ 1 n%"realm" (.prim .newRecord [.lit (.enum n%"Realm Record")]),
    .set 2 (.field (var n%"realm") n%"Intrinsics") (.prim .newRecord [.lit (.enum n%"Record")]),
    .set 3 (.field (.field (var n%"realm") n%"Intrinsics") n%"RangeError.prototype") (.lit .null),
    .let_ 4 n%"context" (.prim .newContext []),
    .set 5 (.prim .component [var n%"context", .lit (.enum n%"Realm")]) (var n%"realm"),
    .act 6 .pushContext [var n%"context"]]
  -- each algorithm called from one that has set up a realm
  let main (a : Alg) : Alg := alg (n%"Main" * 2 ^ 128 + a.id) [] (realm ++ [.return_ 7 (.call a.id [num 0])])
  lower { algs := .ofEntries ((grows ++ grows.map main).map fun a => (a.id, a)) } { parse := fun _ _ _ _ => .error .limit }

/-- A profile whose Strings have five code units at most, and its BigInts eight bits. -/
def small (p : Profile) : Profile := { p with limits := { p.limits with stringLength := 5, bigIntBits := 8 } }

/-- What calling an algorithm gives. -/
def called (a : Name) (p : Profile := .v8) : Outcome := outcomeOf limits 100 (n%"Main" * 2 ^ 128 + a) [] (p := small p)

/-- Whether the outcome is a throw. -/
def isThrow : Outcome → Bool
  | .throws _ => true
  | _ => false

/-- spec 011 FR8, spec 012 FR8: a String that is too long throws in the algorithm that makes it, or, when that one is not declared to
return a Completion Record, in the one that called it; `?` passes the error on. -/
theorem limits_are_thrown : isThrow (called n%"Direct") = true ∧ isThrow (called n%"Through") = true ∧ isThrow (called n%"Twice") = true ∧
    isThrow (called n%"BigInt") = true ∧ isThrow (called n%"Direct" .javascriptcore) = true := by decide +kernel

/-- spec 011 FR8, FR9 (§5.2.4.3): an error at a limit goes on through a `!`, for the text means that nothing in the steps throws. An error that
the steps throw is still a failed assertion there. -/
theorem limits_pass_what_never_throws : isThrow (called n%"Bang") = true ∧ isThrow (called n%"Throws") = true ∧
    called n%"BangThrows" = .stops (.assertionFailed n%"BangThrows" 1) := by decide +kernel

/-- spec 011 FR8 (§25.4.3.6): an algorithm that enters a critical section is one that would leave something half done. -/
theorem critical_sections_are_half_done :
    onLimitOf [⟨0, .call 1 (.alg n%"EnterCriticalSection") [.var 0]⟩] true = .stops ∧ onLimitOf [⟨0, .call 1 (.alg n%"Other") [.var 0]⟩] true = .throws := by
  decide

/-- spec 011 FR8: an algorithm that has pushed an execution context and not taken it away yet stops the run, for itself and for those that
called it, and so does one that nothing around it can throw for. -/
theorem half_done_changes_stop : called n%"Pushes" = .stops (.limit n%"String length") ∧
    called n%"AbovePushes" = .stops (.limit n%"String length") ∧ called n%"Alone" = .stops (.limit n%"String length") := by
  decide +kernel

/-- spec 011 FR8, spec 012 FR8: SpiderMonkey throws a *RangeError* only from where it repeats and pads Strings, and for BigInts. Elsewhere it is an *InternalError*, which the standard does not have.
This realm has none, so there the run stops. -/
theorem errors_depend_on_the_algorithm : isThrow (called n%"StringPad" .spidermonkey) = true ∧
    isThrow (called n%"BigInt" .spidermonkey) = true ∧ called n%"Direct" .spidermonkey = .stops (.limit n%"String length") := by
  decide +kernel

/-! ## What the statement refuses -/

/-- The first activation of an algorithm that returns Completion Records, whatever is in between. -/
def skipsStops (P : Machine.Program) : List (Frame M.toSorts) → Option (List (Frame M.toSorts) × Nat)
  | .alg a _ _ d :: fs => match P.def? a with
    | some (.proc q) => match q.onLimit with
      | .throws => some (fs, d)
      | _ => skipsStops P fs
    | _ => none
  | _ => none

/-- The activation of the step itself, whatever it returns. -/
def takesTheFirst (_ : Machine.Program) : List (Frame M.toSorts) → Option (List (Frame M.toSorts) × Nat)
  | .alg _ _ _ d :: fs => some (fs, d)
  | _ => none

/-- An activation of an algorithm of `limits`. -/
def at_ (a : Name) (d : Nat) : Frame (model .v8).toSorts := .alg a 0 (initialLocals [] 0) d

/-- spec 005 FR13, spec 011 FR8: `Finds` refuses one that ignores what is half done, one that throws from any algorithm, and one that never
answers. -/
theorem not_finds : ¬ Finds (skipsStops (M := model .v8)) ∧ ¬ Finds (takesTheFirst (M := model .v8)) ∧ ¬ Finds (M := model .v8) (fun _ _ => none) := by
  have no : ∀ {fr : List (Frame (model .v8).toSorts)} {fs d}, thrower limits fr = none → ¬ Throws limits fr fs d :=
    fun h ht => by have := (thrower_spec limits _ _ _).mpr ht; rw [h] at this; cases this
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact no (fr := [at_ n%"Pushes" 1, at_ n%"Direct" 2]) (by rfl) ((h limits _ [] 2).mp (by rfl))
  · exact no (fr := [at_ n%"Alone" 1]) (by rfl) ((h limits _ [] 1).mp rfl)
  · have := (h limits [at_ n%"Direct" 1] [] 1).mpr ((thrower_spec limits _ _ _).mp (by rfl))
    cases this

end EcmaEngine.LimitTest
