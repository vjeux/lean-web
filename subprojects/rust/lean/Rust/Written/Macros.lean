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

/-- Expand an invocation in a body: its macro is found as everywhere (names.resolution.expansion.macros), now that all items are there. -/
def expand (env : Env) (path : Names.Path) (words : List Word) (offset : Nat) (fragment : Macro.Fragment := .expr) : L Expanded := do
  let outer := env.outer.getD offset
  let crate ← crateAt env
  if recursionLimit crate.attributes ≤ env.depth then wrong "attributes.limits.recursion_limit.intro" outer
  match ← (seek env.module env.scope path false : M Sought) with
  | .wait => wrong "names.resolution.expansion.unresolved-invocations" outer
  | .found id =>
    let expansion ← (newExpansion env.expansion : M Nat)
    let world ← getThe World
    let definition := world.macros[id]!
    let source := world.crates[definition.crate]!
    let env := { env with expansion, depth := env.depth + 1, outer := some outer }
    (modify fun world => { world with invocations := world.invocations.push { module := env.module, scope := env.scope, path, expansion := env.expansion, found := id, offset := outer } } : M Unit)
    /- What the library writes may have what only the library has. -/
    let grammar ← (if source.isLibrary then grammarOf source.edition true else grammarOf crate.edition crate.isLibrary : M Ready.Grammar)
    match definition.body with
    | .rules rules =>
      let mark ← (newMarks id expansion (marksOfRules rules.rules) : M (Nat → Nat))
      match rules.expand grammar words mark with
      | .ok out => return .words out grammar env
      | .error (rule, _) => wrong rule outer
    | .builtin "cfg_select" => return .words (← (ofChecked (select grammar crate.options outer fragment (words.length + 1) words) : M (List Word))) grammar env
    | .builtin name =>
      if ["core_panic", "std_panic", "unreachable"].contains name then
        let edition := world.editionOf ((path.names.head?.map (·.mark)).getD 0) env.module
        return .words (← (wordsFor id expansion (panicOf name edition) [("all", words)] : M (List Word))) grammar env
      return .builtin name id env

/-- Read what a macro has written as one production. What stands behind it is an error, and so is nothing at all. -/
def readAs (env : Env) (grammar : Ready.Grammar) (n : Name) (words : List Word) : L Node := do
  match read grammar n words.toArray with
  | .ok tree => return tree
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

/-- The parts that are compiled. -/
def those (env : Env) (trees : List Node) : L (List Node) := trees.filterM fun tree => return (← attributesAt env tree).isSome

end Rust.Written
