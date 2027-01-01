import Ecma.Machine.Run
import Ecma.Mutation
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Which steps a run comes to

For each single change of a program its runs are asked that come to the place (spec 004 FR13, spec 010 FR8). Here is a run of the machine that notes on its way which steps of which algorithms it takes.
It is the same run (`noting_is_the_run`): the notes are beside it.

The program is one whose steps have numbers (`Ecma.Mutation.numbered`). A step can be several instructions, and the walk of a loop and the question that it asks can be one, with the number of the question; so a step
counts as come to when the run has taken an instruction of it or of one below it.
-/

namespace Run.Reached

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M}

/-- Which instructions a run has come to: a byte for each of a program, 1 when it has, and 3 when an abrupt completion came to a `?` there. -/
structure Notes where
  /-- Where the bytes of an algorithm begin. -/
  first : Std.HashMap AlgId Nat
  seen : ByteArray
  /-- The algorithm that was asked for last, for the next step is in the same most of the time: its first byte and its code. -/
  last : AlgId := 0
  base : Nat := 0
  code : Array Line := #[]
  /-- How many configurations had no byte: none, for a run comes to nothing but what its program defines. Whoever reads the notes has to look at it (`Steps.lost`). -/
  lost : Nat := 0

namespace Notes

/-- Nothing yet, for a program. -/
def of (P : Program) : Notes :=
  let (first, count) := (idsOf P.defs).foldl (fun (first, n) id => match P.def? id with
    | some (.proc p) => (first.insert id n, n + p.code.size)
    | _ => (first, n)) (({} : Std.HashMap AlgId Nat), 0)
  { first, seen := ⟨Array.replicate count 0⟩ }

/-- Notes in which a run has come to everything. A place that `steps` doesn't say of these it can never say, whatever runs there are. -/
def everything (P : Program) : Notes := let s := of P; { s with seen := ⟨Array.replicate s.seen.size 3⟩ }

/-- Whether an instruction is a `?` that an abrupt completion has come to. -/
def meetsAbrupt (L : Locals M) : Option Line → Bool
  | some ⟨_, .returnIfAbrupt _ (.var i)⟩ => match local? L i with
    | .completion t _ _ => !Nat.beq t n%"normal"
    | _ => false
  | some ⟨_, .returnIfAbrupt ..⟩ => true
  | _ => false

/-- The instruction that a configuration is at. -/
def add (P : Program) (s : Notes) (c : Config M H) : Notes := match c.frames with
  | .alg a pc L _ :: _ => match s with
    | { first, seen, last, base, code, lost } =>
      -- An algorithm without bytes of its own begins behind all that there are.
      let (base, code) := if Nat.beq a last then (base, code) else (first.getD a seen.size, match P.def? a with | some (.proc p) => p.code | _ => #[])
      if h : base + pc < seen.size then
        { first, seen := if seen[base + pc] == 3 then seen else seen.set (base + pc) (if meetsAbrupt L code[pc]? then 3 else 1) h, last := a, base, code, lost }
      else { first, seen, last := a, base, code, lost := lost + 1 }
  | _ => s

/-- What the text has that an algorithm of the machine is in: `Foo` for a closure `Foo#01`. The rules for early errors have ids like closures, `EarlyErrors@IfStatement.1#01`, and each of them (`early`) is something of its own. -/
def partOf (early : Std.HashSet AlgId) : (fuel : Nat) → AlgId → AlgId
  | 0, id => id
  | fuel + 1, id => if early.contains id then id else match Nat.beq (Nat.land id 0xFF0000) 0x230000 with
    | true => partOf early fuel (Nat.shiftRight id 24)
    | false => id

/-- The rules for early errors of a program. -/
def earlyOf (P : Program) : Std.HashSet AlgId := P.earlyErrors.toList.foldl (fun found (_, rules) => rules.foldl (fun found r => found.insert r.proc) found) {}

/-- What a run has come to. -/
structure Steps where
  /-- The steps, each with the algorithm that has it in the text, and the steps that these are in. -/
  all : Std.HashSet (AlgId × Notation.StepPath) := {}
  /-- Those with a `?` that an abrupt completion came to. -/
  abrupt : Std.HashSet (AlgId × Notation.StepPath) := {}
  /-- How much the run came to that has no byte. Unless it is 0 the notes don't say all, and count for nothing. -/
  lost : Nat := 0

def steps (P : Program) (s : Notes) : Steps :=
  let early := earlyOf P
  s.first.fold (fun found id n => match P.def? id with
    | some (.proc p) =>
      let owner := partOf early 8 id
      p.code.size.fold (fun i h found => match s.seen[n + i]? with
        | none => { found with lost := found.lost + 1 }
        | some 0 => found
        | some 3 => { found with all := above owner 16 p.code[i].at found.all, abrupt := found.abrupt.insert (owner, p.code[i].at) }
        | some _ => { found with all := above owner 16 p.code[i].at found.all }) found
    | _ => found) { lost := s.lost }
where
  above (owner : AlgId) : Nat → Notation.StepPath → Std.HashSet (AlgId × Notation.StepPath) → Std.HashSet (AlgId × Notation.StepPath)
    | 0, _, found => found
    | n + 1, p, found => if p == 0 then found else above owner n (Mutation.stepAbove p) (found.insert (owner, p))

end Notes

/-! ## The places of a text's changes -/

/-- Whether a run with these steps has come to a place of a part. `filled` are the operations that the host has steps for (`Notation.Program.fills`): a run takes those, and never the ones of the text. Of what the parser does
the steps say nothing: a run comes to that by its texts (`Run.Texts`). -/
def comesTo (filled : List AlgId) (steps : Notes.Steps) (part : Mutation.Part) (x : Mutation.Place) : Bool :=
  !x.isOfParser && part.ids.any fun id => !filled.contains id && if x.asksForAbrupt then steps.abrupt.contains (id, x.at) else steps.all.contains (id, x.reached)

/-- The numbers of the places that a run has come to, by the steps that it took, where the first place has the number `first`. -/
def numbersOf (parts : List Mutation.Part) (filled : List AlgId) (first : Nat) (steps : Notes.Steps) : Array Nat := Id.run do
  let mut number := first
  let mut found := #[]
  for part in parts do
    for x in part.places.1 do
      if comesTo filled steps part x then found := found.push number
      number := number + 1
  return found

/-- Places that the notes don't say of any run, whatever it does: by the names of their parts, how many there are in each. -/
structure Unsaid where
  /-- The host answers in place of the steps, or has steps of its own, so nothing runs those of the text. No run notices a change there. -/
  ofHost : List (String × Nat) := []
  /-- The notes look for something else than the places say. A mistake: these places would look as if no run came to them. -/
  mistakes : List (String × Nat) := []

/-- Asks notes in which a run has come to everything. -/
def unsaid (parts : List Mutation.Part) (filled : List AlgId) (P : Program) : Unsaid :=
  let steps := (Notes.everything P).steps P
  let isOfHost (id : AlgId) : Bool := filled.contains id || match P.def? id with | some .host => true | _ => false
  parts.foldl (fun found part =>
    match (part.places.1.filter fun x => !x.isOfParser && !comesTo filled steps part x).length with
    | 0 => found
    | n => if part.ids.all isOfHost then { found with ofHost := (part.name, n) :: found.ofHost } else { found with mistakes := (part.name, n) :: found.mistakes }) {}

/-- The notes of this process, when it takes any: `lean-web-run` takes none. An observer (`docs/compiled-overrides.md`): `noting_is_the_run` says that no result depends on them. -/
initialize notes : IO.Ref (Option Notes) ← IO.mkRef none

/-- `Machine.run`, with a note about each configuration that it goes through. -/
def noting {S : Type} (note : S → Config M H → S) : (budget : Nat) → (P : Program) → Config M H → List H.Choice → S → RunResult M H × S
  | 0, _, c, cs, s => (.outOfSteps c cs, s)
  | n + 1, P, c, cs, s =>
    let s := note s c
    match step P H c with
    | .next c' => noting note n P c' cs s
    | .needs c k => match cs with
      | [] => (.needsChoice c, s)
      | x :: cs => match k x with
        | some c' => noting note n P c' cs s
        | none => (.stop .invalidChoice c cs, s)
    | .done v c' => (.done v c' cs, s)
    | .stop why c' => (.stop why c' cs, s)

/-- spec 010 FR8, spec 002 FR3: noting which steps a run takes changes nothing about it. -/
theorem noting_is_the_run {S : Type} (note : S → Config M H → S) (P : Program) : ∀ (n : Nat) (c : Config M H) (cs : List H.Choice) (s : S),
    (noting note n P c cs s).1 = Machine.run n P H c cs
  | 0, _, _, _ => rfl
  | n + 1, c, cs, s => by
    unfold noting Machine.run
    cases step P H c with
    | next c' => exact noting_is_the_run note P n c' cs _
    | needs c k => cases cs with
      | nil => rfl
      | cons x cs => cases h : k x with
        | none => simp only [h]
        | some c' => simp only [h]; exact noting_is_the_run note P n c' cs _
    | done => rfl
    | stop => rfl

end Run.Reached
