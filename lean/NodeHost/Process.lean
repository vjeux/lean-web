import NodeHost.Gen.Traced
import NodeHost.Into
import NodeHost.Program

/-!
# A process that runs Node

The program of the machine is ES2026 with Annex B and the algorithms of V8 for C++ (`NodeHost.Program`); C++'s own functions are Lean (`NodeProgram`), which call others by `outside` and each other by
pointers through `through`. A process begins with the variables of C++ as the linker leaves them.
-/

namespace NodeHost

open Ecma Ecma.Machine Host
open Node.Cpp (M Ptr Byte State load store alloc missing)
open NodeProgram.Gen (Outside Through)

/-- What C++ calls of others, in the program `P`. Others call the program too: a function of C's library one by its pointer, and V8 those of the objects that it was given. Such a call can come to others again.
-/
def outsideOf (P : Machine.Program) : Outside :=
  letI := runner P
  outside (deep mostCallsBack).get
where
  /-- Calls back, one in the other: `uv_once` calls a function of Node's, which calls OpenSSL, which calls Node again. One that is too deep never ends, as with the calls that the program makes itself (`NodeProgram.Gen.deep`). -/
  deep [Runner] : Nat → Thunk Asked
    | 0 => Thunk.pure (.all (Node.Cpp.stop .forever))
    | n + 1 => Thunk.mk fun _ => .later (Thunk.mk fun _ =>
      let through := NodeProgram.Gen.through (outside (deep n).get)
      { run := through.byPointer__Unit, finish := through.byPointer_Ptr_Unit, choose := through.byPointer_Ptr_Int32, compare := through.byPointer_Ptr_Ptr_Int32, each := through.byPointer_Ptr_Ptr_Unit
        eachByName := through.byPointer_Ptr_Ptr_Ptr_Ptr_Unit, line := through.byPointer_Ptr_UInt64_Ptr_Int32, bytes := through.byPointer_Ptr_Ptr_Int32_Int32
        control := through.byPointer_Ptr_Int32_Int64_Ptr_Int64, password := through.byPointer_Ptr_Int32_Int32_Ptr_Int32, progress := through.byPointer_Int32_Int32_Ptr_Int32
        taskRunner := fun result platform isolate =>
          through.virtual_ZN2v88Platform23GetForegroundTaskRunnerEPNS_7IsolateENS_12TaskPriorityE result platform isolate (2 : UInt8) })
  mostCallsBack : Nat := 1099511627776

/-- `main`, with the arguments that the process has, and before it what begins then. The texts of the arguments stand one behind the other in one piece of memory, as Linux puts them (proc_pid_cmdline(5)). -/
def mainOf (o : Outside) (t : Through) : M Int32 := do
  NodeProgram.Gen.begin_ o
  let args := (← kernel).arguments
  let texts ← Node.Cpp.allocWith (args.flatMap fun a => C.bytesOfText a ++ [.number 0]).toArray
  let argv ← alloc (8 * (args.length + 1))
  let mut at_ := 0
  for (a, i) in args.zipIdx do
    store (argv +ₚ 8 * i) (texts +ₚ at_)
    at_ := at_ + a.length + 1
  store (argv +ₚ 8 * args.length) Ptr.null
  NodeProgram.Gen.main o t (Int32.ofNat args.length) argv

/-- The last part of a thread once more, from its beginning with the same answers, and what it calls of others, the last call first. -/
def notesOf (P : Machine.Program) (s : Kept) (k : Nat) (σ : Js.Store) (agent : Ref) (contexts : List Ref) : List String :=
  let o := Gen.traced (outsideOf P)
  let t := NodeProgram.Gen.through o
  match partOf s k with
  | some part =>
    let (part, start) := part.prepared (s.stateOf k σ agent contexts)
    match callInto t (mainOf o t) part.kind part.args start with
    | .ok _ σ | .error _ σ =>
      let written := σ.world.inner.kernel.effects.filterMap fun
        | .write _ bytes => some s!"has written {(String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)).quote}"
        | _ => none
      written ++ σ.world.notes
  | none => []

/-- How C++ is called, and what the system tries. -/
def sides (P : Machine.Program) : Sides :=
  let o := outsideOf P
  let t := NodeProgram.Gen.through o
  ⟨callInto t (mainOf o t), tries⟩

/-- What a process is started with. -/
structure Start where
  arguments : List String
  environment : List String := []
  directory : String := "/"
  sources : List String
  /-- The time at which it starts, and when the system was started. -/
  now : Nat := 1700000000000000000
  booted : Nat := 1699999000000000000

/-- C's variables of a process: `stdout`, `stderr`, `environ`, and an address of zeros. -/
def variablesOfC (s : Start) : M Unit := do
  let (one, two) := (← C.fileOf 1, ← C.fileOf 2)
  let (out, err, environ, zeros) := (← alloc 8, ← alloc 8, ← alloc 8, ← alloc 16)
  store out one
  store err two
  Node.Cpp.zero 16 zeros
  modifyKernel fun k => { k with stdout := out, stderr := err, environ := environ, anyAddress := zeros }
  C.setEnviron (← s.environment.mapM C.newText)

/-- The state in which a process begins. -/
def begin (P : Machine.Program) (s : Start) : Except Ecma.Stop (Cluster (environment (sides P)).toOps) := do
  let files : Disk.Files :=
    { open_ := #[{ what := .input .empty true }, { what := .output .stdout, flags := 1 }, { what := .output .stderr, flags := 1 }]
      descriptors := [(0, 0, false), (1, 1, false), (2, 2, false)] }
  let (agent, σ) := createAgent P Js 0 none Js.empty
  let (frame, σ) ← activate P n%"cpp::main" [] σ
  let kernel : Kernel := { files := files.startIn s.directory, arguments := s.arguments, sources := s.sources, now := s.now, booted := s.booted }
  let inner : Inner := { store := Js.empty, agent, contexts := [], handles := #[.enum n%"empty"], blocks := [], weak := [], kernel }
  match variablesOfC s ⟨NodeProgram.Gen.variables, { inner }⟩ with
  | .ok _ state => .ok (.ofConfig ⟨[frame], [], agent, σ, ⟨0, { objects := state.store, inner := state.world.inner }⟩, 0⟩)
  | .error why _ => .error (stopOf why)

end NodeHost
