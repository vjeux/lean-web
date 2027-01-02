import EcmaEngine.ProgramOfProposalsTest

/-!
# What the proposals say of their objects and Records

The texts of TC39 that engines ship and that no edition has (spec 010 FR10): Deferred Imports Evaluation, RegExp Buffer Boundaries, Await Dictionary, the
Error Stack Accessor, `Error.captureStackTrace`, RegExp Legacy Features and Legacy reflection features for functions. The kernel looks at the program that has them all; which of them a profile has is a question of
its corrections. What they say of modules is in `EcmaEngine.ModulesOfProposalsTest`.
-/

namespace EcmaEngine.ProposalsTest

open Ecma Ecma.Notation Everywhere RealmTest

/-! ## Which profile has which -/

/-- The profiles whose engine lacks a proposal, or does something of it otherwise. -/
def whoHas (correction : Name) : List String := (Profile.all.filter (·.2.corrections.contains correction)).map (·.1)

/-- spec 010 FR10, spec 012 FR8: JavaScriptCore alone runs deferred imports; SpiderMonkey alone has the three assertions, `Promise.allKeyed` and the accessor on
`Error.prototype`; and `Error.captureStackTrace` is in all three, but test262 has no test of it. All three have the last match in `RegExp`, each in its own way, and `caller` and `arguments` on `Function.prototype`,
where test262 asks for them on the functions. Every correction of these texts is one of some profile, and not of all. -/
theorem profiles_have_what_their_engines_ship :
    [(n%"no-deferred-imports", ["v8", "spidermonkey"]), (n%"deferred-imports-in-javascriptcore", ["javascriptcore"]),
      (n%"no-source-phase-imports", ["v8", "javascriptcore"]),
      (n%"no-buffer-boundaries", ["v8", "javascriptcore"]), (n%"no-keyed-promises", ["v8", "javascriptcore"]),
      (n%"no-stack-on-the-prototype", ["v8", "javascriptcore"]), (n%"no-tests-of-captured-stacks", ["test262"]), (n%"stack-trace-accessor", ["v8"]),
      (n%"capture-stack-trace-takes-two", ["v8", "spidermonkey"]), (n%"capture-stack-trace-takes-none", ["javascriptcore"]),
      (n%"stack-trace-without-asking", ["javascriptcore"]), (n%"stack-in-spidermonkey", ["spidermonkey"]), (n%"iterators-of-the-draft", ["v8"]),
      (n%"legacy-features-of-every-match", ["v8", "spidermonkey", "javascriptcore"]), (n%"legacy-features-of-every-object", ["v8", "spidermonkey"]), (n%"legacy-setters-in-v8", ["v8"]),
      (n%"legacy-properties-in-spidermonkey", ["spidermonkey"]), (n%"multiline-in-javascriptcore", ["javascriptcore"]), (n%"replace-one-by-one", ["spidermonkey", "javascriptcore"]),
      (n%"replace-one-by-one-in-javascriptcore", ["javascriptcore"]), (n%"caller-on-the-prototype", ["v8", "spidermonkey", "javascriptcore"]),
      (n%"arguments-of-another-realm", ["javascriptcore"]), (n%"own-caller-of-a-function", ["test262"]),
      (n%"private-elements-of-a-fixed-object", ["v8", "spidermonkey"])].all
      (fun (x, who) => whoHas x == who) = true ∧
    Ecma.Gen.Es2026.AnnexB.Next.corrections.all (fun x => whoHas x != [] && (whoHas x).length < 5) = true := by
  decide +kernel

/-! ## Private elements -/

/-- spec 010 FR10 (`sec-privatefieldadd`, step 2, and `sec-initializeinstanceelements`, step 2.b, of Disallow Adding New Private Fields to Non-extensible Objects): what adds private elements to an
object asks first whether it is extensible. PrivateFieldAdd asks for each field, and InitializeInstanceElements once for all methods, for PrivateMethodOrAccessorAdd does not ask. The only other one that
calls that is a class definition, for a class that was just made. -/
theorem private_elements_ask :
    [n%"PrivateFieldAdd", n%"InitializeInstanceElements", n%"PrivateMethodOrAccessorAdd"].map (fun x =>
      (program.algs.find? x).map fun a => (UsesTest.usesOf a).contains (UsesTest.use .calls n%"IsExtensible")) = [some true, some true, some false] ∧
    ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .calls n%"PrivateMethodOrAccessorAdd")).map (·.id) =
      [n%"InitializeInstanceElements", n%"ClassDefinitionEvaluation@ClassTail.1"] := by
  decide +kernel

/-! ## Stacks -/

/-- The [[Get]] and [[Set]] of a property of an intrinsic object. -/
def accessorOf (object : Name) (key : Utf16) : Option (Option FunctionObject × Option FunctionObject × Bool × Bool) :=
  (program.intrinsics.find? object).bind fun i => i.properties.findSome? fun
    | .accessor (.string k) g s e c | .only _ _ (.accessor (.string k) g s e c) => if k == key then
        some ((g.bind fun | .function f => some f | _ => none), (s.bind fun | .function f => some f | _ => none), e, c) else none
    | _ => none

/-- spec 010 FR10 (`sec-get-error.prototype-stack`): `Error.prototype.stack` is an accessor property that is not enumerable and configurable. "The value of the [[Get]] attribute is a built-in
function that requires no arguments", "the value of the [[Set]] attribute is a built-in function that takes an argument _v_". -/
theorem stack_of_the_prototype :
    (accessorOf n%"Error.prototype" u%"stack").map (fun (g, s, e, c) => (g.map (·.length), s.map (·.length), e, c)) = some (some 0, some 1, false, true) := by
  decide +kernel

theorem usersOfTheStrategy : ∀ a ∈ algs program, ((UsesTest.usesOf a).contains (UsesTest.use .sets n%"ErrorCaptureStackTraceStrategy") == [n%"InitializeHostDefinedRealm"].contains a.id &&
    (UsesTest.usesOf a).contains (UsesTest.use .reads n%"ErrorCaptureStackTraceStrategy") == [n%"%Error.captureStackTrace%", n%"InitializeHostDefinedRealm"].contains a.id) = true := by by_parts

/-- spec 010 FR10 (`sec-error.capturestacktrace-getter`, `sec-error.capturestacktrace-setter`): the two functions are intrinsic objects of the realm that Error.captureStackTrace gives an object,
"a built-in function that takes no arguments" and one "that takes an argument _value_"; and [[ErrorCaptureStackTraceStrategy]] of a realm, which says "whether to use a data property or
an accessor property", is set where a realm is made and read by nothing else. -/
theorem captured_stacks :
    [(n%"ErrorCaptureStackTraceGetter", 0), (n%"ErrorCaptureStackTraceSetter", 1)].all (fun (x, n) => (program.intrinsics.find? x).any fun i =>
      match i.kind with | .function f => f.length == n && f.name == u%"" | _ => false) = true ∧
    ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .sets n%"ErrorCaptureStackTraceStrategy")).map (·.id) = [n%"InitializeHostDefinedRealm"] ∧
    ((algs program).filter fun a => (UsesTest.usesOf a).contains (UsesTest.use .reads n%"ErrorCaptureStackTraceStrategy")).map (·.id) = [n%"%Error.captureStackTrace%", n%"InitializeHostDefinedRealm"] :=
  ⟨by decide +kernel, ids_eq (fun a ha => (Bool.and_eq_true _ _ ▸ usersOfTheStrategy a ha).1) (by decide +kernel), ids_eq (fun a ha => (Bool.and_eq_true _ _ ▸ usersOfTheStrategy a ha).2) (by decide +kernel)⟩

end EcmaEngine.ProposalsTest
