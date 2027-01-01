import Fonts.Interpreter.Engine.Run

/-!
# The instructions of an engine beside those of the pages

An engine does every instruction of the fonts that there are, and its numbers are known (`compare hinting`). Here each one is done twice from the same machine, as the engine does it and as the pages say, and what is
not the same behind it is noted with the instruction. So these fonts and engines measure the instructions of the pages (`Interpreter.Run`) too, and no other way of an engine stays unseen (`docs/disagreements.md`).
-/

namespace Fonts.TrueType.Engine

/-- Whether two values are the same, which needs no look at them when they are one in memory: most instructions leave most of a machine as it was. -/
local macro "same" a:term:max b:term:max : term => `(withPtrEq $a $b (fun _ => $a == $b) fun h => by simp [h])

/-- How far two arrays that are not the same are from each other, each number of one from that in the other, if they are as long. -/
private def apart {α : Type} (isSame : Bool) (far : α → α → Nat) (a b : Array α) : Option Nat :=
  if isSame then some 0 else if a.size = b.size then some ((a.zipWith far b).foldl max 0) else none

/-- What a machine has otherwise than another one behind the same instruction: a part of it, and how far both are from each other, in 1/64 of a pixel for points. Where one of them has more of something there is no such
number, and none for what is not one. -/
def differences (own pages : Except Fault Machine) : List (String × Option Nat) := match own, pages with
  | .error _, .error _ => []
  | .error _, .ok _ => [("stops", none)]
  | .ok _, .error _ => [("goes on", none)]
  | .ok a, .ok b =>
    let far (x y : Int) : Nat := (x - y).natAbs
    let between (p q : Int × Int) : Nat := max (far p.1 q.1) (far p.2 q.2)
    let if_ (isSo : Bool) : Option Nat := if isSo then some 0 else none
    let (g, h) := (a.graphics, b.graphics)
    let line (g : Graphics) : Array Vector := #[g.projection, g.freedom, g.dual?.getD g.projection]
    let parts : List (String × Option Nat) := [
      ("points", apart (same a.glyph.current b.glyph.current) between a.glyph.current b.glyph.current),
      ("touched points", if_ (same a.glyph.touched b.glyph.touched)),
      ("points on the curve", if_ (same a.glyph.isOn b.glyph.isOn)),
      ("zone 0", apart (same a.twilight.current b.twilight.current) between a.twilight.current b.twilight.current),
      ("origins in zone 0", apart (same a.twilight.original b.twilight.original) between a.twilight.original b.twilight.original),
      ("stack", if same a.stack b.stack then some 0 else apart false far a.stack.toArray b.stack.toArray),
      ("storage", apart (same a.storage b.storage) (fun x y => far (x.getD 0) (y.getD 0)) a.storage b.storage),
      ("control values", apart (same a.controlValues b.controlValues) far a.controlValues b.controlValues),
      ("vectors", apart false between (line g) (line h)),
      ("other variables", if_ ({ g with projection := h.projection, freedom := h.freedom, dual? := h.dual? } = h)),
      ("next instruction", if_ (a.cursor.offset = b.cursor.offset ∧ a.calls.length = b.calls.length))]
    parts.filter (·.2 ≠ some 0)

/-- The name of the next instruction with its flags, or its code if it has none. -/
def nameOfNext (m : Machine) : String := match (m.cursor.code.u8 m.cursor.offset).toOption with
  | none => "the end"
  | some code => match Instruction.of? code with
    | none => s!"{code}"
    | some (i, flags) => s!"{((repr i).pretty.splitOn ".").getLast!}{if flags = 0 then "" else s!" {flags}"}"

/-- A step of an engine, with a note of what the pages have otherwise. -/
def stepBeside : Run Unit := fun env m =>
  let own := (step.run env).run m
  let pages := (TrueType.step.run { env with numbers := .exact }).run { m with work := 1000000 }
  let of (r : EStateM.Result Fault Machine Unit) : Except Fault Machine := match r with | .ok _ m => .ok m | .error fault _ => .error fault
  let found := differences (of own) (of pages)
  let name := if found.isEmpty then "" else nameOfNext m
  let notes := found.foldl (init := m.kept.notes) fun notes (part, distance?) =>
    let distance := distance?.getD 0
    match notes.findIdx? fun n => n.instruction = name ∧ n.part = part with
    | some k => notes.modify k fun n => { n with most := max n.most distance, count := n.count + 1 }
    | none => notes.push { instruction := name, part, most := distance, count := 1 }
  let noted (m : Machine) : Machine := { m with kept.notes := notes, kept.steps := m.kept.steps + 1 }
  match own with
  | .ok a m => .ok a (noted m)
  | .error fault m => .error fault (noted m)

end Fonts.TrueType.Engine
