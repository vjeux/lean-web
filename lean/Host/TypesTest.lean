import Ecma.Gen.Es2026.AnnexB.Next.Program
import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Gen.Es2026.Program
import Ecma.Lower.Program
import Host.Interface
import Host.Serialize

/-!
# Cases for the host's data types

Each case is a named `Bool` that a `#guard` runs, or a theorem, and cites the requirement it
protects.
-/

namespace Host.TypesTest

open Protocol

/-- Text that needs every kind of escape a JSON string has, and characters beyond 16 bits. -/
private def hardText : String := "a\"b\\c\n\t\r\u0001\u001f/ é 漢 😀 </script>"

private def notUtf8 : ByteArray := ⟨#[0, 255, 254, 10, 34]⟩

/-- One choice per constructor, and per case of what it holds. -/
def everyChoice : List Choice :=
  let ok : Response :=
    { status := 200
      statusText := "OK".toUTF8
      headers := [("content-type".toUTF8, "text/plain".toUTF8), ("x".toUTF8, hardText.toUTF8), ("latin1".toUTF8, notUtf8)]
      body := hardText.toUTF8 }
  [.nextTask 0, .timerFires 3, .goesOn 2, .response 0 (.response ok),
   .response 1 (.response { status := 500, body := notUtf8 }),
   .response 2 .networkError,
   .userEvent (.click "#go"), .userEvent (.input "input[name=\"q\"]" hardText),
   .userEvent (.press "Enter"), .userEvent (.keyDown "a"), .userEvent (.keyHeld "a"), .userEvent (.keyUp "a"), .userEvent (.compose "k"), .userEvent (.commit hardText), .userEvent (.focus "#go"), .userEvent .blur,
   .now 0, .now 1798420872000000001, .random 0, .random 0xffffffffffffffff,
   .collect [], .collect [4, 0, 17], .openPoint 12 1, .interleave 1,
   .io 3 (.ok notUtf8), .io 4 (.ok "text".toUTF8), .io 5 (.error "ENOENT")]

/-- Whether reading gives this value. -/
private def readsAs {α : Type} [DecidableEq α] (r : Except String α) (a : α) : Bool :=
  match r with
  | .ok b => b = a
  | .error _ => false

private def isError {α : Type} : Except String α → Bool
  | .ok _ => false
  | .error _ => true

/-- spec 014 FR7: a choices file reads back as what was written, for every kind of choice. -/
def choices_file_roundtrip : Bool :=
  let f : ChoiceFile := { input := "sha256:00", versions := "latest", choices := everyChoice }
  readsAs (ChoiceFile.read f.print) f
#guard choices_file_roundtrip

/-- spec 014 FR7: the text is one line per choice, after a header, so a trace can be read, edited
and compared by hand. -/
def choices_file_text : Bool :=
  let f : ChoiceFile :=
    { input := "sha256:00", versions := "latest",
      choices := [.userEvent (.click "#go"), .response 0 .networkError, .nextTask 1] }
  f.print = "{\"format\":\"lean-web choices\",\"version\":2,\"input\":\"sha256:00\",\"versions\":\"latest\"}\n[\"userEvent\",\"click\",\"#go\"]\n[\"response\",0,\"networkError\"]\n[\"nextTask\",1]\n"
#guard choices_file_text

/-- spec 014 FR7, spec 002 FR13: a line that is not a choice is an error, never skipped. -/
def choices_file_refuses : Bool :=
  let header := "{\"format\":\"lean-web choices\",\"version\":2,\"input\":\"\",\"versions\":\"\"}\n"
  ["", "[\"nextTask\",0]\n", "{\"format\":\"lean-web choices\",\"version\":1,\"input\":\"\",\"versions\":\"\"}\n",
    header ++ "[\"nextTask\"]", header ++ "[\"nextTask\",-1]", header ++ "[\"nextTask\",1.5]",
    header ++ "[\"nextTask\",01]", header ++ "[\"nextTask\",0] x", header ++ "[\"nexttask\",0]",
    header ++ "[\"random\",18446744073709551616]", header ++ "[\"nextTask\",0"].all
      fun text => isError (ChoiceFile.read text)
#guard choices_file_refuses

/-- One effect per constructor, and per case of what it holds. -/
def everyEffect : List Effect :=
  [RequestKind.fetch "" "fetch", .fetch "image" "img", .fetch hardText "", .webSocket, .socket].map
    (.request · "GET" "https://example.com/?q=é") ++ [.connection "https://example.com"] ++
  StorageArea.all.map (.storageWrite · hardText) ++ Level.all.map (.console · hardText) ++
  [.navigation "https://example.com/", .write .stdout "hello\n".toUTF8, .write .stderr notUtf8,
   .write (.file "/tmp/a") .empty, .fsChange .create "/a", .fsChange .remove "/a",
   .fsChange (.rename "/b") "/a", .fsChange .mkdir "/d", .fsChange (.link "/b") "/a",
   .fsChange .setAttributes "/a", .processExit (-1), .processExit 0, .other "beep" hardText]

/-- One origin per constructor, and per case of what it holds. -/
def everyOrigin : List Origin :=
  [.moduleEvaluation, .userEvent (.click "#go"), .userEvent (.input "#q" hardText),
   .userEvent (.press "Enter"), .userEvent (.focus "#q"), .userEvent .blur, .timer 1, .response 2,
   .message 3, .promiseJob, .microtask, .task, .listener, .animationFrame, .io 4]

/-- A ledger where every kind of effect, error and origin happened, each cause following from all
the ones before it. -/
def everyLedger : Ledger :=
  let causes := everyOrigin.foldl (init := Ledger.start) fun l o =>
    l.begin o (List.range l.causes.next)
  let effects := everyEffect.zipIdx.foldl (init := causes) fun l (e, i) => l.log i e
  (effects.report 100 .exception "TypeError" hardText).report 101 .rejection "" "undefined"

/-- spec 014 FR8: an observation reads back as what was written, for every kind of effect, error,
cause and exit. -/
def observation_serializer_roundtrip : Bool :=
  [Exit.completed, .exited (-1), .outOfSteps, .invalidChoice, .unsupported "Proxy",
   .stopped hardText].all fun exit =>
    let o := Observation.ofLedger everyLedger "<p>é</p>" exit
    readsAs (Json.read (toString o.toJson) >>= Observation.ofJson) o
#guard observation_serializer_roundtrip

/-- spec 014 FR6: an observation holds the causes its entries mention and their ancestors, and
nothing else. -/
def observation_causes_are_the_mentioned_ones : Bool :=
  -- load (0), click (1), a promise job of the click (2), an unrelated timer (3)
  let l := (((Ledger.start.begin (.userEvent (.click "#go")) []).begin .promiseJob [1, 0]).spawn
    (.timer 0) [0]).log 7 (.request (.fetch "" "fetch") "GET" "/x")
  (Observation.ofLedger l "" .completed).causes.map (·.id) = [0, 1, 2]
#guard observation_causes_are_the_mentioned_ones

/-- spec 014 FR6: a join has every contributor as an ancestor, and nothing else. -/
theorem join_has_every_contributor :
    let l := ((Ledger.start.begin (.userEvent (.click "#a")) []).begin (.userEvent (.click "#b")) []).begin
      .promiseJob [1, 2]
    l.causes.isCausedBy 3 1 = true ∧ l.causes.isCausedBy 3 2 = true ∧
      l.causes.isCausedBy 3 0 = false ∧ l.causes.isCausedBy 1 2 = false ∧
      l.causes.isCausedBy 1 3 = false := by
  decide +kernel

/-- The number of parameters the edition gives each hook. -/
def hookArity : List (Ecma.Name × Nat) :=
  [(n%"HostEnsureCanAddPrivateElement", 1), (n%"HostMakeJobCallback", 1), (n%"HostCallJobCallback", 3),
   (n%"HostEnqueueGenericJob", 2), (n%"HostEnqueuePromiseJob", 2), (n%"HostEnqueueTimeoutJob", 3),
   (n%"HostEnqueueFinalizationRegistryCleanupJob", 1), (n%"HostGetImportMetaProperties", 1),
   (n%"HostFinalizeImportMeta", 2), (n%"HostLoadImportedModule", 4),
   (n%"HostGetSupportedImportAttributes", 0), (n%"HostEnsureCanCompileStrings", 4), (n%"HostGetCodeForEval", 1),
   (n%"HostHasSourceTextAvailable", 1), (n%"HostResizeArrayBuffer", 2),
   (n%"HostGrowSharedArrayBuffer", 2), (n%"HostPromiseRejectionTracker", 2)]

/-- spec 014 FR1: every name in `Hooks.names` runs its field when it gets the edition's number of
arguments, and no field otherwise. -/
theorem hooks_run_every_name {M : Ecma.Model} {State : Type} (h : Hooks M State) :
    Hooks.names = hookArity.map (·.1) ∧
    ∀ p ∈ hookArity, ∀ n ≤ 5,
      (h.run p.1 (List.replicate n .undefined)).isSome = (n == p.2) := by
  refine ⟨rfl, ?_⟩
  intro p hp n hn
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  simp only [hookArity, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- spec 014 FR1: with the seven arguments of the draft after ES2026, HostEnsureCanCompileStrings runs a field of its own, and no other operation takes as many. -/
theorem hooks_run_with_seven {M : Ecma.Model} {State : Type} (h : Hooks M State) (a b c d e f g : Ecma.Value M) :
    (h.run n%"HostEnsureCanCompileStrings" [a, b, c, d, e, f, g]) = some (h.ensureCanCompile a b c d e f g) ∧
    Hooks.names.all (fun id => (h.run id [a, b, c, d, e, f, g]).isSome == Nat.beq id n%"HostEnsureCanCompileStrings") = true := ⟨rfl, rfl⟩

/-- What a program leaves to its host or to the implementation, each with its number of parameters. -/
def leftOpen (p : Ecma.Notation.Program) : List (Ecma.Name × Nat) :=
  p.algs.toList.filterMap fun (id, alg) => match alg.body with
    | .hostDefined | .hostDefault _ => some (id, alg.params.length)
    | _ => none

/-- The operations of ES2026 that are no hook: what a host does for a new realm (§9.3.1), which an environment gives as steps
in its program; and HostReportCleanupError (§9.9.4.1), which is the
host's, but only the default steps of HostEnqueueFinalizationRegistryCleanupJob call it, and a hook takes the place of those.
A run that calls one that nothing defines stops with its name (spec 004 FR17). -/
def notHooks : List Ecma.Name :=
  [n%"HostRequiresGlobalObject", n%"HostCreateGlobalObject", n%"HostRequiresGlobalThis",
   n%"HostCreateGlobalThis", n%"HostDefineGlobalProperties", n%"HostReportCleanupError"]

/-- The hooks that came after ES2026, from the draft of the next edition. -/
def laterHooks : List Ecma.Name := [n%"HostGetCodeForEval"]

/-- spec 014 FR1: every operation that ES2026 leaves open is a hook with the standard's number of parameters, or is in
the list above, and nothing is in both. Every hook is an operation of ES2026, or of the draft after it. -/
theorem hooks_cover_spec :
    let open_ := leftOpen Ecma.Gen.Es2026.program
    (open_.all fun (id, n) => match hookArity.find? (·.1.beq id) with
      | some (_, k) => k.beq n && !notHooks.any (·.beq id)
      | none => notHooks.any (·.beq id)) = true ∧
    (hookArity.map (·.1) ++ notHooks).all (fun id => open_.any (·.1.beq id) != laterHooks.any (·.beq id)) = true := by
  decide +kernel

/-- Whether an operation of a program with steps for its default is one of `answered` exactly when it has a hook. -/
def hooksWin (answered : List Ecma.Name) (p : Ecma.Notation.Program) : Bool :=
  p.algs.toList.all fun (id, alg) => match alg.body with
    | .hostDefault _ => answered.any (id.beq ·) == Hooks.names.any (id.beq ·)
    | _ => true

/-- spec 014 FR1, spec 011 FR4: the default steps of an operation run where the environment has no hook for it, and the hook does where
it has one: `answered`, by which lowering decides, has no hook too few and none too many. Without any one of its names that does not hold, for HostEnsureCanCompileStrings
in the draft after ES2026, where it has steps for its default. -/
theorem defaults_leave_the_hooks_to_the_host :
    hooksWin Ecma.Lower.answered Ecma.Gen.Es2026.program = true ∧
    hooksWin Ecma.Lower.answered Ecma.Gen.Es2026.AnnexB.program = true ∧
    hooksWin Ecma.Lower.answered Ecma.Gen.Es2026.AnnexB.Next.program = true ∧
    (Ecma.Lower.answered.all fun id => !hooksWin (Ecma.Lower.answered.erase id) Ecma.Gen.Es2026.AnnexB.Next.program) = true := by
  decide +kernel

end Host.TypesTest
