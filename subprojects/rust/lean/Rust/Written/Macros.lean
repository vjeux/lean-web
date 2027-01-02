import Rust.Written.Bounds

/-!
# Macros inside of signatures and bodies (macro.invocation)

"A macro invocation expands a macro at compile time and replaces the invocation with the result of the macro" (macro.invocation.intro): as an expression, a pattern, a type or statements, by where
it stands. What it expands to is read by the production of that place, and stands there as a whole.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- What an invocation stands for. -/
inductive Expanded where
  /-- Words, which the grammar reads, and where they stand now. -/
  | words (all : List Word) (grammar : Ready.Grammar) (env : Env)
  /-- A macro that the compiler has inside, by its name and the one of the library that names it. -/
  | builtin (name : String) (id : MacroId) (env : Env)
  deriving Inhabited

/-- Words that the compiler itself writes for one of its macros: `$crate` in them is the crate that has the macro. -/
def wordsFor (id : MacroId) (expansion : Nat) (text : String) (bound : List (String × List Word)) : M (List Word) := do
  let mark ← newMarks id expansion [0]
  let bindings : Macro.Bindings := bound.map fun (name, words) => (name, .one words)
  match Macro.transcribeAll mark bindings 0 (template (bound.map (·.1)) text) with
  | .ok out => return out
  | .error _ => return []

/-- "Before the 2021 edition, `panic!("…")`" takes one string as it is: which macro of the library `panic!`, `unreachable!` and `assert!` stand for depends on the edition that they are written in. -/
def panicOf (name : String) (edition : Edition) : String :=
  let year := if edition.isFrom .e2021 then "2021" else "2015"
  if name == "unreachable" then s!"$crate::panic::unreachable_{year}!($all)" else s!"$crate::panic::panic_{year}!($all)"

/-- Expand an invocation in a body: its macro is found as everywhere (names.resolution.expansion.macros), now that all items are there. What it writes is read as the production `n`. -/
def expand (env : Env) (path : Names.Path) (words : List Word) (offset : Nat) (n : Name := .Expression) : L Expanded := do
  let outer := env.outer.getD offset
  let crate ← crateAt env
  if path.names.any (·.isWord "Self") then wrong "paths.simple.syntax" outer
  if recursionLimit crate.attributes ≤ env.depth then wrong "attributes.limits.recursion_limit.intro" outer
  match ← (seek env.module env.scope path : M Sought) with
  | .wait | .language _ => wrong "names.resolution.expansion.unresolved-invocations" outer
  | .found id =>
    let expansion ← (newExpansion env.expansion : M Nat)
    let world ← getThe World
    let definition := world.macros[id]!
    let source := world.crates[definition.crate]!
    /- The invocation stands in the expansion that has written it, and not in its own. -/
    (modify fun world => { world with invocations := world.invocations.push { module := env.module, scope := env.scope, path, expansion := env.expansion, found := id, offset := outer } } : M Unit)
    let env := { env with expansion, depth := env.depth + 1, outer := some outer }
    /- What the library writes may have what only the library has. -/
    let grammar ← (if source.isLibrary then grammarOf source.edition true else grammarOf crate.edition crate.isLibrary : M Ready.Grammar)
    match definition.body with
    | .rules rules =>
      let mark ← (newMarks id expansion (marksOfRules rules.rules) : M (Nat → Nat))
      match rules.expand grammar words mark (if crate.isLibrary then fun _ => none else wrongAsRead? (world.editionOf · env.module) false) with
      | .ok out => return .words out grammar env
      | .error (rule, _) => wrong rule outer
    /- "Function-like procedural macros may be invoked in any macro invocation position" (macro.proc.proc_macro.invocation/1): these are "Statements", "Expressions", "Patterns" and "Type expressions"
    (macro.proc.proc_macro.invocation/2, macro.proc.proc_macro.invocation/3, macro.proc.proc_macro.invocation/4, macro.proc.proc_macro.invocation/5). -/
    | .procedural _ function _ => return .words (← (runProcedural id grammar function path [words] outer : M (List Word))) grammar env
    | .builtin "cfg_select" =>
      let grammar ← (grammarAt ((path.names.getLast?.map (·.mark)).getD 0) env.module : M Ready.Grammar)
      let isValid (words : List Word) : Bool :=
        /- Only a lint refuses a semicolon behind an expression (`docs/spec-issues/rust-macros-as-statements.md`). -/
        let words := if n == .Expression && 1 < words.length && (words.getLast?).any (·.hasText ";") then words.dropLast else words
        /- Nothing is fine between statements, where the production asks for one. -/
        (n == .Statements && words.isEmpty) || (read grammar n words.toArray).toOption.any fun tree => (wrongAsRead? (world.editionOf · env.module) false tree).isNone
      return .words (← (ofChecked (select grammar crate.options outer isValid words) : M (List Word))) grammar env
    | .builtin name =>
      if ["core_panic", "std_panic", "unreachable"].contains name then
        let edition := world.editionOf ((path.names.head?.map (·.mark)).getD 0) env.module
        return .words (← (wordsFor id expansion (panicOf name edition) [("all", words)] : M (List Word))) grammar env
      return .builtin name id env

/-- Read what a macro has written as one production. What stands behind it is an error, and so is nothing at all: "It is a static error if the result cannot be parsed according to the expected expansion syntax of the
context where the macro invocation resides" (macros.fls_lakpily1zwfl/2; of function-like macros macros.fls_n8beqlt54rhy/2). That is, whichever macro wrote it, "If the macro invocation appears as part of an
expression-without-block, the output is required to constitute an expression" (macros.fls_nsh2vwx8oiw/1, macros.fls_l8j2jiuuao4f/1), "part of a pattern-without-range, the output is required to constitute a pattern"
(macros.fls_tu6kmwm4v9nj/1; of function-like macros macros.fls_xvemyqj5gc6g/1, which has more of them, `docs/spec-issues/rust-slips.md`), "part of a statement, the output is required to constitute zero or more statements" (macros.fls_3zn4dz19nyvq/1, macros.fls_stseor6tln22/1) and "part of a type specification without bounds, the
output is required to constitute a type" (macros.fls_t89sw6az99z7/1, macros.fls_u11o90szy68s/1). -/
def readAs (env : Env) (grammar : Ready.Grammar) (n : Name) (words : List Word) : L Node := do
  match read grammar n words.toArray with
  | .ok tree =>
    if !(← crateAt env).isLibrary then
      let world ← getThe World
      if let some (rule, _) := wrongAsRead? (world.editionOf · env.module) false tree then wrong rule (env.outer.getD 0)
    return tree
  | .error i =>
    (modify fun world => { world with broken := (words, i) } : M Unit)
    wrong (unit n) (env.outer.getD 0)

/-- What reads the parts of a tree again, each one level deeper. -/
structure Read where
  type : Env → Node → L Ty
  pattern : Env → Node → L Pat
  expr : Env → Node → L Expr
  block : Env → Node → L Block

/-- Whether the attributes of a part let it be compiled (cfg.attr.effect), and which are left. -/
def attributesAt (env : Env) (tree : Node) : L (Option (List Attribute)) := do
  match attributesOf tree with
  | [] => return some []
  | all =>
    let grammar ← (grammarOfModule env.module : M Ready.Grammar)
    (ofChecked (active grammar (← crateAt env).options all) : M (Option (List Attribute)))

/-- The same, and what is wrong with those that are left is looked at later. -/
def checkedAt (env : Env) (target : Target) (tree : Node) (around : List Attribute := []) : L (Option (List Attribute)) := do
  let found ← attributesAt env tree
  if let some these := found then (checkAttributes env.module env.scope target around these : M Unit)
  return found

/-- The parts that are compiled. -/
def those (env : Env) (trees : List Node) : L (List Node) := trees.filterM fun tree => return (← attributesAt env tree).isSome

/-- The same with their attributes looked at. -/
def checkedOnes (env : Env) (target : Target) (trees : List Node) (around : List Attribute := []) : L (List Node) :=
  trees.filterM fun tree => return (← checkedAt env target tree around).isSome

end Rust.Written
