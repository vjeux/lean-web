/-!
# Which change a program makes while it runs (spec 004 FR13)

In the copy of the Lean that `cargo xtask mutate` makes, each place where one change can be made asks `Mutate.at n` whether it is that one. `LEAN_WEB_MUTATION` has the number of the one that is chosen, and it is read once. `LEAN_WEB_REACHED` names
a file to which the number of each place is added that somebody asks, once, so that a run with nothing chosen says which places it comes to. None of this is in the project's own Lean: this file is put into the copy, as `Mutate.Choose`.
-/

namespace Mutate

private unsafe def chosenUnsafe : Unit → Nat := fun _ => match unsafeBaseIO (IO.getEnv "LEAN_WEB_MUTATION") with
  | some n => n.toNat!
  | none => 0

/-- The number of the change that is chosen, 0 for none. -/
@[implemented_by chosenUnsafe] opaque chosen : Unit → Nat

/-- Where the numbers of the places go that are asked, and which of them are there. -/
private unsafe def fileUnsafe : Unit → Option String := fun _ => unsafeBaseIO (IO.getEnv "LEAN_WEB_REACHED")
@[implemented_by fileUnsafe] opaque file : Unit → Option String
private unsafe def askedUnsafe : IO.Ref (Array Bool) := unsafeBaseIO (IO.mkRef #[])

private unsafe def noteUnsafe (n : Nat) : Bool := unsafeBaseIO do
  let some path := file () | return false
  let asked ← askedUnsafe.get
  if asked.getD n false then return false
  askedUnsafe.set ((if asked.size ≤ n then asked ++ Array.replicate (n + 1 - asked.size) false else asked).set! n true)
  -- One that can't be written down is one that nobody comes to, and the run goes on.
  let _ ← (do let file ← IO.FS.Handle.mk path .append; file.putStrLn (toString n) : IO Unit).toBaseIO
  return false

@[implemented_by noteUnsafe] opaque note (n : Nat) : Bool

/-- Whether somebody wants to know the places: a loop asks a million times, and then this is all that it costs. -/
private unsafe def notesUnsafe : Unit → Bool := fun _ => (file ()).isSome
@[implemented_by notesUnsafe] opaque notes : Unit → Bool

private unsafe def atUnsafe (n : Nat) : Bool := if notes () then note n || chosen () == n else chosen () == n

/-- Whether this change is the one that is chosen; and somebody has come to its place.

Only a program says that. The elaborator never looks inside, so that a type which depends on it is no type of either side, and what types here types with each change. The kernel does, and what it computes, and what a command evaluates while the
module is built, is the original. -/
@[irreducible, implemented_by atUnsafe, noinline] def «at» (_ : Nat) : Bool := false

/-- What is said of the original where it can be otherwise in the copy: a proof there is put aside. It fits only where something is to be proved, so that a value which a tactic makes is made. -/
theorem proof (p : Prop) : p := sorry

end Mutate
