import Std.Data.HashMap
import Std.Data.HashSet
import Node.Cpp.Library

/-!
# Calls of a library, one after the other

For the comparison with the library that a compiler makes: a script says which objects there are and which functions are called with them. After each call
the program says what the function gave, which functions of others it called, and every byte that has changed in what can be reached.
-/

namespace Node.Cpp.Calls

/-- A library stands by itself here. -/
local instance : Surroundings := alone

/-- An argument, or what a function gives. -/
inductive Arg where
  | none
  | number (n : Int)
  /-- A `double` or a `float`, by its bits. -/
  | bits (n : Nat)
  | pointer (p : Ptr)
deriving Inhabited

/-- What an argument of a function can be. -/
class Given (α : Type) where
  of : Arg → α
  put : α → Arg

instance {α : Type} [Whole α] : Given α := ⟨fun | .number n => ofInt n | _ => ofInt 0, fun a => .number (toInt a)⟩
instance : Given Ptr := ⟨fun | .pointer p => p | .number n => .address (n % (2 ^ 64 : Nat)).toNat | _ => .null, .pointer⟩
instance : Given Double := ⟨fun | .bits n => (show Double from EcmaEngine.Binary64.ofBits n) | _ => default, fun x => .bits (EcmaEngine.Binary64.toBits x)⟩
instance : Given Single := ⟨fun | .bits n => Single.ofBits n | _ => default, fun x => .bits x.toBits⟩
instance : Given Unit := ⟨fun _ => (), fun _ => .none⟩

def get {α : Type} [Given α] (a : Array Arg) (i : Nat) : α := Given.of (a.getD i .none)
def put {α : Type} [Given α] (a : α) : Arg := Given.put a
def answer {α : Type} [Given α] (a : Arg) : M α := pure (Given.of a)

/-- A copy of an object, for a function that gets the object itself. -/
def copied (size : Nat) (p : Ptr) : M Ptr := do
  let q ← alloc size
  copy size q p
  return q

/-- Eight bytes, as a call has them. -/
def Arg.bytes : Arg → List Byte
  | .none => digits 0 8
  | .number n => digits (n % (2 ^ 64 : Nat)).toNat 8
  | .bits n => digits n 8
  | .pointer p => bytesOf p

/-- What the answer `n` writes: at the place that is one of the arguments, at most so many bytes, or as many as another argument says. The list has six numbers and
the bytes for each: of which answer, which argument, whether an argument says how many, how many at most, and how many there are. -/
def writes (all : Array Byte) (n : Nat) (args : Array Arg) : Cpp.State → Cpp.State := go 0 all.size
where
  go (k : Nat) : Nat → Cpp.State → Cpp.State
    | 0, σ => σ
    | left + 1, σ => match numberAt all k 8, numberAt all (k + 8) 8, numberAt all (k + 16) 8, numberAt all (k + 24) 8, numberAt all (k + 32) 8 with
      | .ok of, .ok i, .ok by_, .ok most, .ok size =>
        let most := if by_ = 0 then most else match args.getD (most + 1) .none with
          | .number m => (m % (2 ^ 64 : Nat)).toNat
          | .pointer (.address m) => m
          | _ => 0
        let bytes := (all.extract (k + 40) (k + 40 + min size most)).toList
        go (k + 40 + size) left <| if of ≠ n ∨ bytes.isEmpty then σ else match args.getD (i + 1) .none with
          | .pointer p => match writeBytes p bytes σ with
            | .ok _ σ | .error _ σ => σ
          | _ => σ
      | _, _, _, _, _ => σ

/-- A function that others have given is called: it writes down with what, does what the script says, and gives the next answer. The object `log` has the calls,
the next one the answers, the third one as many bytes as there were calls, and the fourth one what the answers write. -/
def asked (log : Nat) (fills : List (Nat × Nat)) (args : Array Arg) : M Arg := fun σ => match σ.store[log]?, σ.store[log + 1]?, σ.store[log + 2]?, σ.store[log + 3]? with
  | some (.bytes said), some (.bytes answers), some (.bytes count), some (.bytes more) =>
    let n := count.size
    let noted := σ.store.setIfInBounds log (.bytes (said ++ (digits args.size 8 ++ args.toList.flatMap Arg.bytes)))
    let σ := { σ with store := noted.setIfInBounds (log + 2) (.bytes (count.push .blank)) }
    -- One that gets a place for bytes writes zeros there, when the script says nothing.
    let zeros : List Byte := match args.getD 0 .none with
      | .pointer (.code f) => match fills.find? (·.1 = f) with
        | some (_, k) => match args.getD (k + 2) .none with
          | .number m => List.replicate (min (m % (2 ^ 64 : Nat)).toNat 512) (.number 0)
          | _ => []
        | none => []
      | _ => []
    let place (k : Nat) : Ptr := match args.getD (k + 1) .none with | .pointer p => p | _ => .null
    let own := match args.getD 0 .none with | .pointer (.code f) => ((fills.find? (·.1 = f)).map (·.2)).getD 0 | _ => 0
    let σ := if zeros.isEmpty then σ else match writeBytes (place own) zeros σ with
      | .ok _ σ | .error _ σ => σ
    let σ := writes more n args σ
    if 8 * n + 8 ≤ answers.size then match pointerAt answers (8 * n) with
      | .ok (.address a) => .ok (.number a) σ
      | .ok p => .ok (.pointer p) σ
      | .error why => .error why σ
    else .ok (.number 0) σ
  | _, _, _, _ => .error (.missing "the log") σ

/-- The place of a variable of others, that has a pointer to something that nobody knows. -/
def ofOthers (n : Nat) : M Ptr := allocWith (bytesOf (.code (1000000 + n))).toArray

/-- What the script and the library have. -/
structure Program where
  variables : Store
  begin : M Unit
  calls : Array (Array Arg → M Arg)
  /-- How many bytes each structure has. -/
  structures : Array Nat

/-! ## What has changed -/

/-- What the program that prints knows of a run. -/
structure Known where
  /-- The name that each object has for both sides, and how many got one here. -/
  labels : Std.HashMap Nat String := {}
  count : Nat := 0
  /-- What each object had when it was shown the last time. -/
  shown : Std.HashMap Nat (Array Byte) := {}

/-- How both sides name a function that is pointed to: a function of the library by its call, one that others gave by its number. -/
def nameOfCode (codes : Array Nat) (n : Nat) : String := if n ≥ 1000000 then s!"g{n - 1000000}" else match codes[n]? with
  | some i => s!"c{i}"
  | none => "c?"

def label (known : Known) (o : Nat) : String × Known := match known.labels[o]? with
  | some l => (l, known)
  | none => (s!"m{known.count}", { known with labels := known.labels.insert o s!"m{known.count}", count := known.count + 1 })

/-- What a pointer is for both sides: a number, or an object with the place in it. -/
def nameOf (codes : Array Nat) (known : Known) (p : Ptr) : String × Known × Option Nat := match p with
  | .address n => (toString n, known, none)
  | .code n => (nameOfCode codes n, known, none)
  | .unwritten => ("blank", known, none)
  | .to o k => let (l, known) := label known o; (s!"{l}+{k}", known, some o)
  | .ahead o k => let (l, known) := label known o; (s!"{l}-{k}", known, some o)

def hex (n : UInt8) : String := let d (n : Nat) : Char := Nat.digitChar n; String.ofList [d (n.toNat / 16), d (n.toNat % 16)]

/-- The changes in one object, and the objects that it leads to: `=` with bytes, `-` with how many nobody has written, `*` with a pointer, and `%` with one byte
of a pointer. -/
def changesOf (codes : Array Nat) (known₀ : Known) (name : String) (before : Option (Array Byte)) (b : Array Byte) (out₀ : Array String) : Known × List Nat × Array String := Id.run do
  let mut known := known₀
  let mut out := out₀
  let mut next : List Nat := []
  let mut k := 0
  let mut start := 0
  let mut run : String := ""
  let mut blanks := 0
  if before.map (·.size) ≠ some b.size then out := out.push s!"  {name} size {b.size}"
  while k ≤ b.size do
    let x := b[k]?
    let isNew := k < b.size && (match before with | some a => a[k]? != x | none => true)
    -- What was a run ends when this byte doesn't go on with it.
    let isNumber := isNew && (x matches some (.number _))
    let isBlank := isNew && (x matches some .blank)
    if !isNumber && !run.isEmpty then
      out := out.push s!"  {name} {start} ={run}"
      run := ""
    if !isBlank && blanks > 0 then
      out := out.push s!"  {name} {start} -{blanks}"
      blanks := 0
    match x with
    | some (.number n) =>
      if isNumber then
        if run.isEmpty then start := k
        run := run ++ hex n
      k := k + 1
    | some .blank =>
      if isBlank then
        if blanks = 0 then start := k
        blanks := blanks + 1
      k := k + 1
    | some (.pointer p i) =>
      let isWhole := i = 0 && goesOn b p (k + 1) 1 7
      let (text, more, to_) := nameOf codes known p
      known := more
      if let some o := to_ then next := o :: next
      let isNew := if isWhole then (match before with | some a => !((a[k]? == some (.pointer p 0)) && goesOn a p (k + 1) 1 7) | none => true) else isNew
      if isNew then out := out.push (if isWhole then s!"  {name} {k} *{text}" else s!"  {name} {k} %{i} {text}")
      k := k + (if isWhole then 8 else 1)
    | none => k := k + 1
  return (known, next.reverse, out)

/-- Every change in the objects that can be reached from some, the first ones first. -/
partial def changes (codes : Array Nat) (σ : Store) (known : Known) (left : List Nat) (seen : Std.HashSet Nat) (out : Array String) : Known × Array String := match left with
  | [] => (known, out)
  | o :: left =>
    if seen.contains o then changes codes σ known left seen out else
    let seen := seen.insert o
    match σ[o]? with
    | some (.bytes b) =>
      let (name, known) := label known o
      let (known, next, out) := changesOf codes known name known.shown[o]? b out
      changes codes σ { known with shown := known.shown.insert o b } (left ++ next) seen out
    | some .ended =>
      if known.shown.contains o then
        let (name, known) := label known o
        changes codes σ { known with shown := known.shown.erase o } left seen (out.push s!"  {name} gone")
      else changes codes σ known left seen out
    | _ => changes codes σ known left seen out

/-! ## The script -/

structure State where
  store : Store
  known : Known := {}
  /-- The objects of the script and those that calls gave, by their numbers in it, and what the calls gave. -/
  objects : Array (Option Nat) := #[]
  given : Std.HashMap Nat Ptr := {}
  codes : Array Nat := #[]
  /-- The variables of the library that C can say, too. -/
  variables : List Nat := []
  steps : Nat := 0
  /-- A function has stopped, and the rest of the script is not done. -/
  isOver : Bool := false

/-- The state with these objects. -/
def among (σ : Store) : Cpp.State := ⟨σ, ()⟩

/-- The pointer at a place; null when there is none. -/
def pointer (σ : Store) (p : Ptr) : Ptr := match load Ptr p (among σ) with
  | .ok q _ => q
  | .error _ _ => .null

def behind (p : Ptr) (n : Nat) : Ptr := match p with
  | .null => .null
  | p => p +ₚ n

/-- What a word of the script means: `n5`, `b…` for bits, `c7` and `g2` for functions, `0`; `o3+16/8` for a place in an object, `r3+16/8` for one behind what the
third call gave, `o3+16>` for the pointer that is there, and `o3+16>24/8` for a place behind that. -/
def argument (s : State) (word : String) : Arg :=
  let rest := (word.drop 1).toString
  if word == "0" then .pointer .null
  else if word.startsWith "n" then .number (rest.toInt?.getD 0)
  else if word.startsWith "b" then .bits (rest.toNat?.getD 0)
  else if word.startsWith "c" then .pointer (match s.codes.findIdx? (· == rest.toNat?.getD 0) with | some i => .code i | none => .code 999999)
  else if word.startsWith "g" then .pointer (.code (1000000 + rest.toNat?.getD 0))
  else match rest.splitOn "+" with
    | [i, place] =>
      let place := (place.splitOn "/").headD ""
      let base : Ptr := if word.startsWith "r" then s.given.getD (i.toNat?.getD 0) .null else match s.objects.getD (i.toNat?.getD 0) none with | some o => .to o 0 | none => .null
      let more := place.splitOn ">"
      .pointer (more.tail.foldl (fun p k => if k.isEmpty then pointer s.store p else behind (pointer s.store p) (k.toNat?.getD 0)) (behind base ((more.headD "").toNat?.getD 0)))
    | _ => .none

/-- The bytes of a text of hexadecimal digits. -/
def bytesOfHex (s : String) : Array Byte :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Array Byte → Array Byte
    | a :: b :: rest, out => go rest (out.push (.number (16 * digit a + digit b).toUInt8))
    | _, out => out
  go s.toList #[]

/-- A new object of the script. -/
def State.with (s : State) (b : Array Byte) : State :=
  { s with store := s.store.push (.bytes b), objects := s.objects.push (some s.store.size), known := { s.known with labels := s.known.labels.insert s.store.size s!"o{s.objects.size}" } }

/-- The calls of others that were written down: each with its arguments. -/
def said (b : Array Byte) : List (List Ptr) := go 0 b.size
where
  go (k : Nat) : Nat → List (List Ptr)
    | 0 => []
    | n + 1 => match numberAt b k 8 with
      | .ok count => (List.range count).map (fun i => match pointerAt b (k + 8 + 8 * i) with | .ok p => p | .error _ => .null) :: go (k + 8 + 8 * count) n
      | .error _ => []

/-- Does one line of the script. -/
def step (p : Program) (s : State) (line : String) : IO State := do
  let zero (n : Nat) : Array Byte := Array.replicate n (.number 0)
  let number (w : String) : Nat := w.toNat?.getD 0
  match line.splitOn " " with
  | "codes" :: rest => return { s with codes := (rest.map fun w => w.toNat?.getD 999999999).toArray }
  | "bytes" :: all => return s.with (bytesOfHex (all.headD ""))
  | ["array", size, count] => return s.with (zero (number size * number count))
  | ["structure", kind, count] => return s.with (zero (p.structures.getD (number kind) 0 * number count))
  | ["pointers", count] => return s.with (zero (8 * number count))
  | ["set", place, value] =>
    let size := number ((place.splitOn "/").getLastD "0")
    match argument s place with
    | .pointer q =>
      -- The script changes only what it made itself, or what a call made.
      if let .to o _ := q then if o < p.variables.size + 4 then return s
      match writeBytes q ((argument s value).bytes.take size) (among s.store) with
      | .ok _ σ => return { s with store := σ.store }
      | .error _ _ => return s
    | _ => return s
  | "call" :: f :: rest =>
    let (given, answers) := (rest.takeWhile (· ≠ ":"), (rest.dropWhile (· ≠ ":")).drop 1)
    let args := (given.map (argument s)).toArray
    let log := p.variables.size
    let answers := (answers.filter (!·.isEmpty)).map (·.splitOn ",")
    let more := (answers.zipIdx.flatMap fun (a, i) => a.tail.flatMap fun w => match w.splitOn ":" with
      | [at_, rest] => match rest.splitOn "=" with
        | [most, all] =>
          let isArgument := most.startsWith "#"
          let all := bytesOfHex all
          digits i 8 ++ digits (number at_) 8 ++ digits (if isArgument then 1 else 0) 8 ++ digits (number (if isArgument then (most.drop 1).toString else most)) 8 ++ digits all.size 8 ++ all.toList
        | _ => []
      | _ => []).toArray
    let σ := ((s.store.setIfInBounds log (.bytes #[])).setIfInBounds (log + 1) (.bytes (answers.flatMap fun w => (argument s (w.headD "0")).bytes).toArray)).setIfInBounds (log + 2) (.bytes #[])
    let σ := σ.setIfInBounds (log + 3) (.bytes more)
    IO.println s!"call {s.steps}"
    match p.calls.getD (number f) (fun _ => missing "a function") args (among σ) with
    | .error why _ =>
      IO.println s!"stop {(reprStr why).replace "\n" " "}"
      return { s with isOver := true }
    | .ok r { store := σ, .. } =>
      let mut known := s.known
      let mut next : List Nat := []
      for call in said (match σ[log]? with | some (.bytes b) => b | _ => #[]) do
        let mut text := "  asked"
        for a in call do
          let (t, more, o) := nameOf s.codes known a
          known := more
          text := text ++ " " ++ t
          if let some o := o then next := o :: next
        IO.println text
      let (text, more, given) := match r with
        | .none => ("-", known, none)
        | .number n => (toString (n % (2 ^ 64 : Nat)), known, none)
        | .bits n => (s!"b{n}", known, none)
        | .pointer q => nameOf s.codes known q
      IO.println s!"  gives {text}"
      -- Also what nothing leads to any more: a call may have changed it before.
      let old := (more.shown.toList.map (·.1)).mergeSort
      let (more, out) := changes s.codes σ more (s.variables ++ s.objects.toList.filterMap id ++ given.toList ++ next.reverse ++ old) {} #[]
      for l in out do IO.println l
      -- What a call gives is an object of the script from here on.
      let own := match r with | .pointer q => s.given.insert s.objects.size q | _ => s.given
      return { s with store := σ, known := more, steps := s.steps + 1, objects := s.objects.push given, given := own }
  | which :: rest =>
    if which ≠ "variables" ∧ which ≠ "tables" then return s else
    let own := rest.filterMap String.toNat?
    let known := own.foldl (fun (k : Known) i => { k with labels := k.labels.insert i s!"v{i}" }) s.known
    -- What the variables have at the beginning is said once, for all scripts.
    let (shown, out) := changes s.codes s.store known own {} #[]
    if which = "tables" then for l in out do IO.println l
    return { s with variables := own, known := if which = "tables" then shown else { known with shown := shown.shown } }
  | [] => return s

/-- Reads scripts, each up to an empty line, and does them, each in a state of its own. -/
partial def run (p : Program) : IO Unit := do
  let input ← IO.getStdin
  let first := (((p.variables.push (.bytes #[])).push (.bytes #[])).push (.bytes #[])).push (.bytes #[])
  let first : Store := match p.begin (among first) with
    | .ok _ σ => σ.store
    | .error _ _ => first
  let rec go (s : State) : IO Unit := do
    let line ← input.getLine
    if line.isEmpty then return
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then
      IO.println "end"
      (← IO.getStdout).flush
      go { store := first }
    else if s.isOver then go s
    else go (← step p s line)
  go { store := first }

end Node.Cpp.Calls
