import Host.Effect

/-!
# Choices

Everything a run takes from outside (spec 014 FR3). A run is its starting configuration and its
choices (spec 001 FR2), and `Host.choose` is the only way an environment draws one.
-/

namespace Host

/-- The number of an object in the store. -/
abbrev ObjId := Nat

/-- The number of an open point: a place where the profile leaves the answer to a choice
(spec 012 FR8). -/
abbrev OpenPointId := Nat

/-- A response as the harness's server model gives it (spec 020 FR9). Its status message, and the names and values of its headers,
are byte sequences, as in the Fetch standard (§2.2.2, §2.2.6). -/
structure Response where
  status     : Nat
  statusText : ByteArray := .empty
  headers    : List (ByteArray × ByteArray) := []
  body       : ByteArray := .empty
deriving DecidableEq, Repr, Hashable, Inhabited

/-- What comes back for a request. -/
inductive ResponseSpec where
  | response (r : Response)
  | networkError
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Something a user does, from the harness's set (spec 041 FR6). Targets are selectors, resolved
in the document when the event happens. -/
inductive UserEvent where
  | click (target : String)
  /-- type `value` into a form control -/
  | input (target : String) (value : String)
  /-- press a key on the focused element, and release it -/
  | press (key : String)
  /-- a key goes down, by what it types, its name or its place (`a`, `Enter`, `ShiftRight`) -/
  | keyDown (key : String)
  /-- a key that is down repeats -/
  | keyHeld (key : String)
  | keyUp (key : String)
  /-- an input method shows this text, which is not final yet -/
  | compose (text : String)
  /-- the user accepts this text of an input method -/
  | commit (text : String)
  | focus (target : String)
  | blur
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The result of a file or socket operation in Node (spec 021 FR6, FR7). -/
inductive IoResult where
  | ok (bytes : ByteArray)
  /-- an error code such as `ENOENT` -/
  | error (code : String)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Everything a run takes from outside (spec 014 FR3). One type for every environment
(spec 014 DEC-2). -/
inductive Choice where
  /-- which runnable task goes next, within the environment's rules -/
  | nextTask (queueIndex : Nat)
  | timerFires (timerId : Nat)
  /-- steps that run in parallel go on, and queue their task: a wait of the event loop is over, the user releases the button -/
  | goesOn (id : Nat)
  | response (requestId : Nat) (r : ResponseSpec)
  | userEvent (ev : UserEvent)
  /-- the clock, in whole nanoseconds -/
  | now (ns : Nat)
  /-- `Math.random`, `crypto.getRandomValues` -/
  | random (bits : UInt64)
  /-- objects the garbage collector takes, for `WeakRef` and `FinalizationRegistry` -/
  | collect (objs : List ObjId)
  | openPoint (point : OpenPointId) (answer : Nat)
  /-- which agent runs next -/
  | interleave (agent : Nat)
  | io (op : Nat) (result : IoResult)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- Draw a choice: the one function every environment uses (spec 014 FR3). `allowed` is the test
the current configuration gives, `use` is what happens with a choice that passes it. A choice that
does not pass gives `none`, and the run ends with an invalid choice. -/
def choose {α : Type _} (allowed : Choice → Bool) (use : Choice → α) (ch : Choice) : Option α :=
  match allowed ch with
  | true => some (use ch)
  | false => none

/-- spec 014 FR3: a choice is used exactly when the current configuration allows it. -/
theorem choose_valid {α : Type _} {allowed : Choice → Bool} {use : Choice → α} {ch : Choice} {a : α} :
    choose allowed use ch = some a ↔ allowed ch = true ∧ use ch = a := by
  unfold choose
  cases allowed ch <;> simp

/-- spec 014 FR3: a choice the current configuration does not allow is never used. -/
theorem choose_invalid {α : Type _} {allowed : Choice → Bool} {use : Choice → α} {ch : Choice} :
    choose allowed use ch = none ↔ allowed ch = false := by
  unfold choose
  cases allowed ch <;> simp

end Host
