import Wasm.Binary.Modules
import Wasm.Machine.Instance
import Wasm.Names.Hints
import Wasm.Validation.Modules

/-!
# Scripts

The commands of the core suite (`interpreter/README.md` of the specification's repository): modules, their instances under names, calls, and assertions on what comes of them. A script is read with the text format's own tokens, and
its commands build on each other, so one state goes through all of them (spec 016 FR8). `Wasm.Run.Threads` runs them.

An answer has the name of the condition that failed, as the library has it. Which conditions the suite's words mean is not said here, but where answers are judged.
-/

namespace Wasm.Script

open Machine hiding Store Config
open Text

/-- The name of a condition and what it is about, as Lean writes it, without the name of its type. -/
def nameOf {α : Type} [Repr α] (why : α) : String :=
  match ((repr why).pretty (width := 100000)).splitOn " " with
  | [] => ""
  | first :: rest => " ".intercalate ((first.splitOn ".").getLastD "" :: rest)

/-- What came of a command. -/
inductive Said where
  | done
  | values (vs : List Val)
  | trap (why : Trap)
  /-- There was more of a dimension than the profile allows, which is `most`. -/
  | exhausted (d : Limit.Execution) (most : Nat)
  | exception
  /-- The condition, and how the source goes on from there, if it is a text. -/
  | malformed (why : String) (source : List Char)
  | invalid (why : Validation.Invalid)
  | unlinkable (why : LinkError)
  /-- An annotation is none: its id and the condition, and the word of the declaration that it is in. For the contents of a name section, whose id is `contents`, that is the number of the subsection. -/
  | malformedCustom (why : String) (within : String)
  /-- An annotation does not fit its module: its id and the condition. -/
  | invalidCustom (why : String)
  /-- It took more steps than a command may take. -/
  | tooLong
  /-- The machine has no rule for something, or the script names something that is not there. -/
  | broken (what : String)

/-- How a run ended. -/
def Said.ofOutcome : Outcome → Said
  | .values vs => .values vs
  | .trap why => .trap why
  | .exception _ => .exception
  | .exhausted d most => .exhausted d most

/-- The state of a script, or of a thread in one. Names are its own, and the newest one counts. -/
structure State where
  /-- The proposals that are on. -/
  features : Features := {}
  /-- Whether the annotations of modules have to be right, too. -/
  notes : Bool := false
  store : Machine.Store := {}
  modules : List (Option Name × Module) := []
  instances : List (Option Name × Nat) := []
  registered : List (Name × Nat) := []
  /-- The threads that it started, by their numbers. -/
  threads : List (Option Name × Nat) := []

/-! ## Values -/

/-- A value that a script writes. -/
def value : Node → Except Fault Val
  | .list source inside => match inside with
    | [.atom ⟨"ref.extern", _, _⟩, n] => (P.answer (natural 32 [n])).map fun (n, _) => .REF_EXTERN (.REF_HOST_ADDR n.toNat)
    | [.atom ⟨"ref.host", _, _⟩, n] => (P.answer (natural 32 [n])).map fun (n, _) => .REF_HOST_ADDR n.toNat
    | .atom ⟨"ref.null", _, _⟩ :: _ => .ok .REF_NULL_ADDR
    | _ => match P.answer (oneFolded ⟨{}, [], []⟩ [.list source inside]) with
      | .ok ([.CONST nt c], _) => .ok (.CONST nt c)
      | .ok ([.VCONST vt c], _) => .ok (.VCONST vt c)
      | .ok _ => .error ⟨.unexpectedToken "(", source⟩
      | .error e => .error e
  | .atom t => .error ⟨.unexpectedToken t.text, t.source⟩

/-! ## Modules -/

/-- The bytes of the strings that are left. -/
def bytesOf (nodes : List Node) : List Byte := nodes.flatMap fun
  | .atom ⟨_, .string bytes, _⟩ => bytes
  | _ => []

/-- What a module's command has: a module in one of its three forms, whether it is only defined, and its name. -/
structure Definition where
  only : Bool
  name : Option Name
  module_ : Except Said Module
  /-- What is wrong with its annotations, or with its name section, if somebody asks for these. -/
  notes : Except Said Unit

/-- What is wrong with a text, and where. -/
def refused (e : Fault) : Said := .malformed (nameOf e.why) e.source

/-- What is wrong with bytes, where the first of what a proposal has is no place that the decoder knows. -/
def refusedBytes : Binary.Error → Said
  | .malformed why _ => .malformed (nameOf why) []
  | .tooManyLocals => .malformed (nameOf Wasm.Malformed.tooManyLocals) []
  | .needs p => .malformed (nameOf (Text.Malformed.needs p)) []
  | .legacyBeside => .malformed (nameOf Text.Malformed.legacyBeside) []

/-- The word of the declaration that has this place of a text. -/
def declarationAt (nodes : List Node) (source : List Char) : String :=
  match ((Annotations.fieldsOf nodes).1.filter fun n => source.length ≤ n.source.length).getLast? with
  | some (.list _ (.atom t :: _)) => t.text
  | _ => ""

/-- The number of the subsection that has this place, or ends there, among those of a name section from `i` on. -/
def subsectionAt (contents : ByteArray) (place : Nat) : (fuel : Nat) → (i : Nat) → Option Nat
  | 0, _ => none
  | n + 1, i => match contents[i]?, Binary.u32 contents (i + 1) with
    | some id, .ok size j => if place ≤ j + size.toNat then some id.toNat else subsectionAt contents place n (j + size.toNat)
    | _, _ => none

/-- What is wrong with the annotations among these nodes. -/
def refusedNotes (nodes : List Node) : Annotations.Refused → Said
  | .annotation id e => .malformedCustom s!"{id} {nameOf e.why}" (declarationAt nodes e.source)
  | .names (.malformed why place) contents => .malformedCustom s!"contents {nameOf why}" (((subsectionAt contents place contents.size 5).map toString).getD "")
  | .names (.invalid why) _ => .invalidCustom s!"contents {nameOf why}"
  | .target _ => .invalidCustom s!"{Annotations.hintId} target"

/-- What is wrong with the name sections in the bytes of a module. -/
def namesOfBytes (m : Module) (bytes : ByteArray) : Except Said Unit := (Extended.ofBytes m bytes).forM fun
  | .ok _ => pure ()
  | .error why => throw (refusedNotes [] (.names why ByteArray.empty))

/-- The module of a command, from what is behind its first word. With `notes` its annotations are read, too: those that are none are found also where the rest is no module. -/
def definition (f : Features) (notes : Bool) (nodes : List Node) : Definition :=
  let (only, rest) := match nodes with
    | .atom ⟨"definition", _, _⟩ :: rest => (true, rest)
    | nodes => (false, nodes)
  let (name, body) := id? rest
  let valid (m : Module) : Except Said Module := match validate m f with
    | .ok _ => .ok m
    | .error why => .error (.invalid why)
  let ofNodes (nodes : List Node) : Except Said Module × Except Said Unit :=
    let read : Except Said Module := do valid (← ((moduleOfNodes (if notes then Extended.unnotedAll nodes else nodes) f).map (·.2)).mapError refused)
    (read, if notes then do
        let w ← (Annotations.written nodes).mapError (refusedNotes nodes)
        let _ ← (w.fit (← read)).mapError (refusedNotes nodes)
        pure ()
      else .ok ())
  let (module_, noted) : Except Said Module × Except Said Unit := match body with
    | .atom ⟨"binary", _, _⟩ :: strings =>
      let bytes : ByteArray := ⟨(bytesOf strings).toArray⟩
      let read : Except Said Module := do valid (← (Binary.decode bytes {} f).mapError refusedBytes)
      (read, if notes then do namesOfBytes (← read) bytes else .ok ())
    | .atom ⟨"quote", _, _⟩ :: strings => match String.fromUTF8? ⟨(bytesOf strings).toArray⟩ with
      | none => (.error (.malformed (nameOf Text.Malformed.utf8) []), .ok ())
      | some text => match nodesOf text.toList notes with
        | .ok nodes => ofNodes nodes
        | .error e => (.error (refused e), .error (refused e))
    | _ => ofNodes [.list [] (.atom ⟨"module", .word, []⟩ :: rest)]
  ⟨only, name, module_, noted⟩

/-! ## Commands -/

/-- Steps in one command. -/
def mostSteps : Nat := 200000000

/-- Room for so many frames, pages and entries of tables. -/
def profile : Machine.Profile := { Machine.Profile.deterministic with frames := some 10000, pages := some 65536, entries := some 10000000 }

/-- What a command does: it is over at once, or there is a run first, and `behind` says what its end means. -/
inductive Begun where
  | over (st : State) (said : Said)
  | run (c : Machine.Config) (behind : Machine.Store → Said → State × Said)

def Begun.map (f : State → State) : Begun → Begun
  | .over st said => .over (f st) said
  | .run c behind => .run c fun s said => let (st, said) := behind s said; (f st, said)

def State.instance? (st : State) (name : Option Name) : Option Nat := match name with
  | none => st.instances.head?.map (·.2)
  | some _ => (st.instances.find? (·.1 == name)).map (·.2)

def State.exported (st : State) (i : Nat) (name : Name) : Option ExternAddr := do ((← st.store.instances[i]?).exports.find? (·.NAME == name)).map (·.ADDR)

/-- An instance of a module, with what is registered under the names of its imports. -/
def State.instantiate (st : State) (name : Option Name) (m : Module) : Begun :=
  match m.imports.mapM fun i => do st.exported (← st.registered.lookup i.name) i.name_2 with
  | none => .over st (.unlinkable .missing)
  | some imports => match Machine.instantiate profile st.store m imports with
    | .error (.stuck what) => .over st (.broken what)
    | .error why => .over st (.unlinkable why)
    | .ok (i, c) => .run c fun s said => match said with
      | .values _ => ({ st with store := s, instances := (name, i) :: st.instances }, .done)
      | said => ({ st with store := s }, said)

/-- `invoke` and `get`. -/
def State.act (st : State) : Node → Begun
  | .list _ (.atom ⟨word, _, _⟩ :: rest) =>
    let (id, rest) := id? rest
    match P.answer (Text.name rest), st.instance? id with
    | .ok (name, arguments), some i => match st.exported i name, word with
      | some (.FUNC a), "invoke" => match arguments.mapM value with
        | .error e => .over st (.broken e.why.text)
        | .ok vs => match Machine.invoke st.store a vs with
          | none => .over st (.broken "the function takes other arguments")
          | some c => .run c fun s said => ({ st with store := s }, said)
      | some (.GLOBAL a), "get" => .over st (match st.store.globals[a]? with
        | some g => .values [g.VALUE]
        | none => .broken "the global is not in the store")
      | _, _ => .over st (.broken s!"nothing is exported as {String.ofList name}")
    | _, _ => .over st (.broken "no module has an instance of this name")
  | node => .over st (.broken s!"this is no action: {String.ofList (node.source.take 20)}")

/-- What a command does. An assertion says what came of what it is about. -/
def State.begin (st : State) : Node → Begun
  | .list source (.atom ⟨word, _, _⟩ :: rest) =>
    let plain := if st.notes then Extended.unnotedAll rest else rest
    let refusal (say : Definition → Said) : Begun := match rest with
      | .list _ (.atom ⟨"module", _, _⟩ :: inside) :: _ => .over st (say (definition st.features st.notes inside))
      | _ => .over st (.broken "an assertion about nothing")
    match word with
    | "module" => match rest with
      | .atom ⟨"instance", _, _⟩ :: rest =>
        let (first, rest) := id? rest
        let (second, _) := id? rest
        let (name, of_) := match second with
          | none => (none, first)
          | some _ => (first, second)
        match (match of_ with | none => st.modules.head? | some _ => st.modules.find? (·.1 == of_)) with
        | some (_, m) => st.instantiate name m
        | none => .over st (.broken "there is no module of this name")
      | rest => let d := definition st.features st.notes rest
        match d.module_, d.notes with
        | .error said, _ | .ok _, .error said => .over st said
        | .ok m, .ok _ =>
          let st := { st with modules := (d.name, m) :: st.modules }
          if d.only then .over st .done else st.instantiate d.name m
    | "register" => match P.answer (Text.name plain) with
      | .ok (name, rest) => match st.instance? (id? rest).1 with
        | some i => .over { st with registered := (name, i) :: st.registered } .done
        | none => .over st (.broken "no module has an instance of this name")
      | .error e => .over st (.broken e.why.text)
    | "invoke" | "get" => st.act (.list source (.atom ⟨word, .word, source⟩ :: plain))
    | "assert_return" | "assert_exhaustion" | "assert_exception" | "assert_trap" | "assert_unlinkable" => match rest with
      | .list _ (.atom ⟨"module", _, _⟩ :: inside) :: _ => match (definition st.features st.notes inside).module_ with
        | .error said => .over st said
        -- The instance has no name, and is not the newest one afterwards.
        | .ok m => (st.instantiate none m).map fun st' => { st with store := st'.store }
      | _ => match plain with
        | action :: _ => st.act action
        | [] => .over st (.broken "an assertion about nothing")
    | "assert_malformed" | "assert_invalid" => refusal fun d => match d.module_ with
      | .error said => said
      | .ok _ => .done
    | "assert_malformed_custom" | "assert_invalid_custom" => refusal fun d => match d.notes with
      | .error said => said
      | .ok _ => .done
    | _ => .over st (.broken s!"nobody knows {word}")
  | node => .over st (.broken s!"this is no command: {String.ofList (node.source.take 20)}")

/-- The words that begin a declaration of a module. -/
def isDeclaration : Node → Bool
  | .list _ (.atom ⟨word, _, _⟩ :: _) => ["type", "rec", "import", "func", "table", "memory", "tag", "global", "export", "start", "elem", "data"].contains word
  | _ => false

/-- The declarations of a module can stand in a script by themselves. Then those that follow each other are one module. -/
def gather : (acc : List Node) → List Node → List Node
  | acc, [] => acc.reverse
  | acc, n :: ns => if isDeclaration n then match acc with
      | .list s (.atom ⟨"module", .opening, s'⟩ :: inside) :: acc => gather (.list s (.atom ⟨"module", .opening, s'⟩ :: (inside ++ [n])) :: acc) ns
      | acc => gather (.list n.source [.atom ⟨"module", .opening, n.source⟩, n] :: acc) ns
    else gather (n :: acc) ns

/-- The commands of a script, with the annotations in them if somebody asks for these. One that stands between commands is about no module. -/
def commandsOf (source : List Char) (notes : Bool := false) : Except Fault (List Node) := (nodesOf source notes).map fun nodes => gather [] (nodes.filter (!Extended.isNote ·))

end Wasm.Script
