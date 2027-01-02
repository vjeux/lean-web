import Protocol.Batch
import Rust.Names.Load
import Rust.Values.Procedural

/-!
# Reading Rust (spec 073 FR22)

* `lean-web-rust read [--edition <2015|2018|2021|2024>] <file> …` reads each file by the Reference's lexer and grammar and says of each that it can't read where and by which rule that is. With
  `--library` it takes what only the source of `core`, `alloc` and `std` has, too.
* `lean-web-rust names <library> [<crate> …]` loads `core`, `alloc`, `std` and the crates that these need from the directory of the library's source, and says what each has and which imports lead
  nowhere.
* `lean-web-rust bodies <library> [<crate> …]` reads every signature and every body of it, too, and `lean-web-rust check <library> <file> <edition> [<crate> …]` says all that is wrong with a
  program beside it.
* Without arguments it answers the suites of `subprojects/rust/crates/rust-tests`, a line of JSON for a line of JSON: `{"library": "<directory>", "edition": "2024", "check": "<program>"}` gives
  `{"verdict": "ok"}` or the rule that the program breaks first, and without a program it says what the library is made of. `"files": {"a.rs": "…"}` has what lies beside the program.
  `"with": {"m": "…"}` are crates of procedural macros that the program is given, and `"crate type": "proc-macro"` makes one of it.
-/

open Rust Rust.Lexer Rust.Grammar Rust.Grammar.Reference Rust.Syntax Rust.Names

def editionOf : String → Option Edition
  | "2015" => some .e2015
  | "2018" => some .e2018
  | "2021" => some .e2021
  | "2024" => some .e2024
  | _ => none

/-- The words around a place of a text, on one line. -/
def around (text : String) (offset : Nat) : String :=
  let signs := ((text.toList.drop (offset - 50)).take 130).map fun c => if c == '\n' then ' ' else c
  String.ofList signs

def readFiles (edition : Edition) (isLibrary : Bool) (paths : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let grammar := ready edition isLibrary
  let mut size := 0
  let mut count := 0
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    size := size + bytes.size
    match readFile grammar bytes with
    | .ok _ => count := count + 1
    | .refused why => IO.println s!"{path} breaks {why.rule} at {why.place.offset}: {around ((String.fromUTF8? bytes).getD "") why.place.offset}"
    | .undecided _ place => IO.println s!"{path}: undecided at {place.offset}"
    | .unsupported rule place => IO.println s!"{path}: {rule} is not written yet, at {place.offset}"
  IO.println s!"{count} of {paths.length} files read, {size} bytes in {(← IO.monoMsNow) - start} ms"
  return if count == paths.length then 0 else 1

/-- All files with Rust in them below a directory, by their paths from there. -/
partial def filesBelow (directory : System.FilePath) (before : String) (all : Std.HashMap String ByteArray) : IO (Std.HashMap String ByteArray) := do
  let mut all := all
  for entry in ← directory.readDir do
    let path := if before.isEmpty then entry.fileName else before ++ "/" ++ entry.fileName
    if ← entry.path.isDir then all ← filesBelow entry.path path all
    else if entry.fileName.endsWith ".rs" then all := all.insert path (← IO.FS.readBinFile entry.path)
  return all

def show' (world : World) (rule : String) (offset : Nat) : String :=
  let (path, offset) := world.placeOf offset
  s!"{rule} at {path}:{offset}: {around (((world.files[path]?).bind String.fromUTF8?).getD "") offset}"

def shownWord : Word → String
  | .token own _ _ => own.text
  | .fragment _ tree => "⟨" ++ " ".intercalate (tree.leaves.map fun word => match word with | .token own _ _ => own.text | _ => "…") ++ "⟩"

/-- The crates that `std` is made of, in the order in which they need each other: each with its first file, its edition, the options that its manifest and its build script turn on, and the crates that it
names. `arch` of `compiler_builtins` is off, by which it would take assembly in place of its Rust. -/
def libraryCrates (library : String) : List Source :=
  let with' (features : List String) (options : List String := []) : List Option' :=
    linux.options ++ (features.map fun name => ("feature", some name)) ++ options.map fun name => (name, none)
  let vendor (folder : String) := library ++ "/vendor/" ++ folder ++ "/src/lib.rs"
  [{ name := "core", file := library ++ "/core/src/lib.rs", isLibrary := true },
   { name := "compiler_builtins", file := library ++ "/compiler-builtins/compiler-builtins/src/lib.rs", isLibrary := true,
     options := with' ["compiler-builtins", "unmangled-names"] ["mem_unaligned", "intrinsics_enabled", "optimizations_enabled", "f16_enabled", "f128_enabled"] },
   { name := "rustc_std_workspace_core", file := library ++ "/rustc-std-workspace-core/lib.rs", isLibrary := true, externs := ["core", "compiler_builtins"] },
   { name := "alloc", file := library ++ "/alloc/src/lib.rs", isLibrary := true, externs := ["compiler_builtins"] },
   { name := "rustc_std_workspace_alloc", file := library ++ "/rustc-std-workspace-alloc/lib.rs", isLibrary := true, externs := ["alloc"] },
   { name := "cfg_if", file := vendor "cfg-if-1.0.4", edition := .e2018, isLibrary := true, options := with' ["rustc-dep-of-std"] },
   { name := "libc", file := vendor "libc-0.2.191", edition := .e2021, isLibrary := true, options := with' ["align", "rustc-dep-of-std"] ["linux_time_bits64"] },
   { name := "std_detect", file := library ++ "/std_detect/src/lib.rs", isLibrary := true, externs := ["alloc", "cfg_if", "libc"] },
   { name := "hashbrown", file := vendor "hashbrown-0.17.1", isLibrary := true, options := with' ["nightly", "core", "alloc", "rustc-internal-api", "rustc-dep-of-std"], externs := ["alloc"] },
   { name := "rustc_demangle", file := vendor "rustc-demangle-0.1.28", edition := .e2018, isLibrary := true, options := with' ["core", "rustc-dep-of-std"] },
   { name := "unwind", file := library ++ "/unwind/src/lib.rs", isLibrary := true, externs := ["libc", "cfg_if"] },
   { name := "panic_unwind", file := library ++ "/panic_unwind/src/lib.rs", isLibrary := true, externs := ["alloc", "libc", "unwind", "cfg_if"] },
   { name := "panic_abort", file := library ++ "/panic_abort/src/lib.rs", isLibrary := true, externs := ["alloc", "cfg_if", "libc"] },
   { name := "std", file := library ++ "/std/src/lib.rs", isLibrary := true, options := with' ["panic-unwind"] ["backtrace_in_libstd"],
     externs := ["alloc", "cfg_if", "libc", "std_detect", "hashbrown", "rustc_demangle", "unwind", "panic_unwind", "panic_abort"] },
   { name := "rustc_literal_escaper", file := vendor "rustc-literal-escaper-0.0.8", edition := .e2021, isLibrary := true, options := with' ["rustc-dep-of-std"] },
   /- "Procedural macro crates almost always will link to the compiler-provided `proc_macro` crate." (macro.proc.proc_macro-crate.intro/1) -/
   { name := "proc_macro", file := library ++ "/proc_macro/src/lib.rs", isLibrary := true, options := with' ["rustc-dep-of-std"], externs := ["rustc_literal_escaper"] }]

/-- Load the library from its directory, or the crates of it that are wanted, and say of each what it has. -/
def loadLibrary (library : String) (wanted : List String) (say : String → IO Unit) : IO (Except String World) := do
  let start ← IO.monoMsNow
  let mut files : Std.HashMap String ByteArray := {}
  for folder in ["core", "alloc", "std", "stdarch/crates/core_arch/src", "portable-simd/crates", "std_detect", "unwind", "panic_unwind", "panic_abort", "compiler-builtins", "backtrace",
      "rustc-std-workspace-core", "rustc-std-workspace-alloc", "proc_macro", "vendor"] do
    let folder := library ++ "/" ++ folder
    if ← System.FilePath.pathExists folder then files ← filesBelow folder folder files
  let mut world : World := { files }
  say s!"{files.size} files, {(← IO.monoMsNow) - start} ms"
  for source in libraryCrates library do
    if (!wanted.isEmpty && !wanted.contains source.name) || !files.contains source.file then continue
    let (result, next) := loadCrate source world
    world := next
    match result with
    | .ok _ =>
      say s!"{source.name}: {world.sources.size} files, {world.modules.size} modules, {world.items.size} items, {world.macros.size} macros, {world.implementations.size} implementations, {world.imports.size} imports, {world.expansions.size} expansions, {(← IO.monoMsNow) - start} ms"
      if let some (rule, offset) := world.problems[0]? then return .error (source.name ++ " breaks " ++ show' world rule offset)
    | .refused why =>
      let (words, i) := world.broken
      let written := if words.isEmpty then "" else s!": {" ".intercalate (((words.drop (i - 40)).take 40).map shownWord)} ⟨here⟩ {" ".intercalate (((words.drop i).take 40).map shownWord)}"
      return .error (source.name ++ " breaks " ++ show' world why.rule why.place.offset ++ written)
    | .undecided _ place => return .error s!"{source.name}: undecided at {place.offset}"
    | .unsupported rule place => return .error (source.name ++ ", not written yet: " ++ show' world rule place.offset)
  /- The grammars are made once for all programs. -/
  return .ok ([Edition.e2015, .e2018, .e2021, .e2024].foldl (fun world edition => (grammarOf edition false world).2) world)

/-- What is wrong with a program, in the order in which it's found, and the world with it. `macros` are crates of procedural macros that it's given, each with its name and its text, and `crateType` is what
`--crate-type` says. -/
def troublesOf (world : World) (edition : Edition) (program : String) (beside : List (String × String) := []) (macros : List (String × String) := []) (crateType : Option String := none) :
    World × List Written.Trouble :=
  let (world, wrong) := macros.foldl (fun (world, wrong) (name, text) =>
    if !wrong.isEmpty then (world, wrong) else
      let file := "macros/" ++ name ++ ".rs"
      let first := world.items.size
      let before := { world with files := world.files.insert file text.toUTF8 }
      let (result, after) := loadCrate { name, file, edition := .e2024, crateType := some "proc-macro" } before
      match Written.troubleOf result with
      | some own => (after, [own])
      | none =>
        let (after, _, known) := Written.readFrom after first #[] (2 ^ 40)
        let run := Values.runnerOf after known first
        let before := world.run
        ({ after with run := fun function => if function < first then before function else run function }, [])) (world, [])
  if !wrong.isEmpty then (world, wrong) else
  let world := { world with files := (("x.rs", program) :: beside).foldl (fun files (name, text) => files.insert name text.toUTF8) world.files }
  let (result, after) := loadCrate { name := "x", file := "x.rs", edition, externs := macros.map (·.1), crateType } world
  match Written.troubleOf result with
  | some own => (after, [own])
  | none =>
    let ofProblems (world : World) : List Written.Trouble := world.problems.toList.map fun (rule, offset) => .refused rule offset
    if !after.problems.isEmpty then (after, ofProblems after) else
      let firsts := (after.imports.size, after.invocations.size, after.implementations.size)
      let first := world.items.size
      let (after, troubles, known) := Written.readFrom after first #[] (2 ^ 40)
      let (after, ofValues) := Written.readValues after world.attributed.size
      /- What blocks import and invoke is looked at again once all of them are read, and so are all attributes. -/
      let after := after.complain (after.validated (after.crates.size - 1) firsts.1 firsts.2.1 firsts.2.2 ++ after.wrongInAttributed world.attributed.size)
      let all := ofProblems after ++ ofValues ++ troubles.toList.map (·.2)
      /- Types are asked only of a program whose names and forms are right. -/
      (after, if all.isEmpty then Values.wrongInMacros after known first ++ Values.wrongTypes after known first else all)

/-- What becomes of a program: `ok`, or the first rule that it breaks. -/
def verdictOf (world : World) (edition : Edition) (program : String) (beside macros : List (String × String)) (crateType : Option String) : String :=
  match (troublesOf world edition program beside macros crateType).2 with
  | [] => "ok"
  | .refused rule _ :: _ => rule
  | .unsupported rule _ :: _ => "unsupported " ++ rule

open Protocol in
/-- The answer to a request of the suites: whether a program is taken, beside the library in a directory, or what that library is made of. It is kept for the next request. -/
def answer (kept : Option (String × World)) (request : Json) : Except String (IO (Json × Option (String × World))) := do
  let library ← request.get "library" Json.str?
  let checked ← match request.field? "check" with
    | some (.str program) => do
      let year ← request.get "edition" Json.str?
      let some edition := editionOf year | throw s!"`{year}` names none of the four editions"
      let texts (field : String) : Except String (List (String × String)) := match request.field? field with
        | some (.obj files) => files.mapM fun (name, text) => match text with
          | .str text => pure (name, text)
          | _ => throw s!"`{name}` is no text"
        | some _ => throw s!"`{field}` has a text for each name"
        | none => pure []
      /- `rustc` is asked with `--crate-type lib` where nothing else is said. -/
      let crateType := match request.field? "crate type" with
        | some (.str type) => type
        | _ => "lib"
      pure (some (program, edition, ← texts "files", ← texts "with", some crateType))
    | _ => pure none
  return do
    let found ← match kept with
      | some (own, world) => if own == library then pure (.ok world) else loadLibrary library [] fun _ => pure ()
      | none => loadLibrary library [] fun _ => pure ()
    match found, checked with
    | .error why, _ => return (.obj [("wrong", .str why)], none)
    | .ok world, some (program, edition, beside, macros, crateType) => return (.obj [("verdict", .str (verdictOf world edition program beside macros crateType))], some (library, world))
    | .ok world, none =>
      /- Its signatures and bodies, too. -/
      let (after, troubles, _) := Written.readFrom world 0 #[] (2 ^ 40)
      let wrong := (troubles.toList.map fun (_, trouble) => match trouble with
        | .refused rule offset => show' after rule offset
        | .unsupported rule offset => "not written yet: " ++ show' after rule offset) ++ after.problems.toList.map fun (rule, offset) => show' after rule offset
      if let first :: _ := wrong then return (.obj [("wrong", .str s!"{wrong.length} things, first {first}")], some (library, world))
      let crates := world.crates.toList.map fun crate => Json.str crate.name
      return (.obj [("crates", .arr crates), ("files", .num world.sources.size), ("items", .num after.items.size), ("imports", .num after.imports.size)], some (library, world))

/-- Read every signature and every body of the library, and say how often each thing went wrong, with the first places. -/
def readBodies (library : String) (wanted : List String) : IO UInt32 := do
  match ← loadLibrary library wanted IO.println with
  | .error why => IO.println why; return 1
  | .ok world =>
    let start ← IO.monoMsNow
    let mut world := world
    let mut found : Std.HashMap String (Nat × List Nat) := {}
    let mut count := 0
    let mut id := 0
    while id < world.items.size do
      let crate := (world.crateAt (world.items[id]!).parent).name
      if wanted.isEmpty || wanted.contains crate then
        let (next, troubles, _) := Written.readItem world id
        world := next
        count := count + 1
        for trouble in troubles do
          let (rule, offset) := match trouble with
            | .refused rule offset => (rule, offset)
            | .unsupported rule offset => ("unsupported " ++ rule, offset)
          if offset == 0 then IO.println s!"{rule} in {" ".intercalate ((((world.items[id]!).tree.leaves.take 60).map shownWord))}"
          found := found.alter rule fun old => let (n, places) := old.getD (0, []); some (n + 1, if places.length < 6 then offset :: places else places)
      id := id + 1
    for (rule, offset) in world.problems do
      found := found.alter rule fun old => let (n, places) := old.getD (0, []); some (n + 1, if places.length < 6 then offset :: places else places)
    for (rule, n, places) in found.toList do
      IO.println s!"{n} × {rule}"
      for offset in places do IO.println s!"    {show' world "" offset}"
    IO.println s!"{count} items read, {(← IO.monoMsNow) - start} ms"
    return if found.isEmpty then 0 else 1

/-- Say what is wrong with one file, beside the library or those of its crates that are wanted. -/
def checkFile (library path : String) (edition : Edition) (wanted : List String) : IO UInt32 := do
  match ← loadLibrary library wanted fun _ => pure () with
  | .error why => IO.println why; return 1
  | .ok world =>
    let (world, troubles) := troublesOf world edition (← IO.FS.readFile path)
    for trouble in troubles do
      match trouble with
      | .refused rule offset => IO.println (show' world rule offset)
      | .unsupported rule offset => IO.println ("not written yet: " ++ show' world rule offset)
    return if troubles.isEmpty then 0 else 1

def main : List String → IO UInt32
  | "read" :: "--edition" :: year :: paths => match editionOf year with
    | some edition => readFiles edition false paths
    | none => do IO.eprintln s!"`{year}` names none of the four editions"; return 2
  | "read" :: "--library" :: paths => readFiles .e2024 true paths
  | "read" :: paths => readFiles .e2024 false paths
  | "names" :: library :: wanted => do match ← loadLibrary library wanted IO.println with
    | .ok _ => return 0
    | .error why => IO.println why; return 1
  | "bodies" :: library :: wanted => readBodies library wanted
  | "check" :: library :: path :: year :: wanted => checkFile library path ((editionOf year).getD .e2024) wanted
  | [] => Protocol.serveFrom none answer
  | _ => do IO.eprintln "lean-web-rust read [--edition <2015|2018|2021|2024>] <file> …, names, bodies or check"; return 2
