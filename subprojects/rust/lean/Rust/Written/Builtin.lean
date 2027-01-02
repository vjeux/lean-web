import Rust.Written.Blocks

/-!
# The macros that the compiler has inside

The library declares them with `#[rustc_builtin_macro]` and documents what each one does. "Expands to" stands there for what becomes an expression here.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- The file, the line and the column of a place, both from 1 on. Lines end as they do in the file, and a column counts characters. -/
def _root_.Rust.Names.World.lineOf (world : World) (offset : Nat) : String × Nat × Nat :=
  let (path, place) := world.placeOf offset
  match (world.files[path]?).bind String.fromUTF8? with
  | none => (path, 0, 0)
  | some text =>
    let before := (text.toList.filter (· != '\r')).take place
    let line := before.foldl (fun n c => if c == '\n' then n + 1 else n) 1
    let column := (before.reverse.takeWhile (· != '\n')).length + 1
    (path, line, column)

/-- "Returns a string that represents the current module path … leading back up to the crate root. The first component of the path returned is the name of the crate currently being compiled."
(core::module_path) -/
def modulePath (world : World) (module : ModId) : String :=
  "::".intercalate (go world.modules.size module)
where
  go : Nat → ModId → List String
    | 0, _ => []
    | most + 1, module =>
      let own := world.modules[world.realModule module]!
      match own.parent with
      | some around => go most around ++ [own.name]
      | none => [(world.crates[own.crate]!).name]

/-- "This macro will yield an expression of type `&'static str` which is the stringification of all the tokens passed to the macro." (core::stringify) Two tokens that stand beside each other in
a file do so in the string, and others have a space in between. Names are normalized in it (ident.normalization). -/
def stringOf (words : List Word) : String :=
  let all := words.flatMap fun word => flatten (.leaf word)
  let rec go : Option Token → List Word → String
    | _, [] => ""
    | before, word :: rest =>
      let token := word.token?
      let gap := match before, token with
        | some before, some own =>
          if before.offset + before.text.length == own.offset then ""
          else if [",", ";", ".", ":", "?", ")", "]"].contains own.text && own.offset == 0 then "" else " "
        | _, _ => ""
      gap ++ ((token.map Token.normalized).getD word.text) ++ go token rest
  go none all

/-- The arguments of an invocation, which are expressions with commas in between, and one can stand behind the last. Gives each, and how many words come before the next one. -/
def argumentsIn (env : Env) (grammar : Ready.Grammar) (words : List Word) (place : Nat) : L (List Node) := do
  if words.isEmpty then return []
  return inner (← readAs { env with outer := some place } grammar .CallParams words)

/-- The first argument, and the words behind its comma. -/
def firstArgument (env : Env) (grammar : Ready.Grammar) (words : List Word) (place : Nat) : L (Node × List Word) := do
  match (Macro.Fragment.expr.take grammar words.toArray 0 { known := Array.replicate (words.length + 1) [] }).1 with
  | some (own, behind) => return (← readAs { env with outer := some place } grammar .Expression own, words.drop (behind / 64 + 1))
  | none => wrong "expr.syntax" place

/-- Words until each comma that stands in no brackets. -/
def splitWords (words : List Word) : List (List Word) := go (words.length + 1) words []
where
  go : Nat → List Word → List Word → List (List Word)
    | 0, _, own => [own.reverse]
    | _, [], own => if own.isEmpty then [] else [own.reverse]
    | most + 1, word :: rest, own =>
      if word.hasText "," then own.reverse :: go most rest []
      else
        let length := Macro.treeLength 0 (word :: rest)
        go most (rest.drop (length - 1)) ((word :: rest.take (length - 1)).reverse ++ own)

def stringLiteral (text : String) (place : Nat) : Expr := .mk place (.literal (.str text) .str)

section
variable (go : Read)

/-- The value of an argument that has to be a literal, which a macro can have written: "`concat!("a", stringify!(x))`". -/
def literalArgument (env : Env) (tree : Node) (place : Nat) : L (LiteralValue × LiteralType × Bool) := do
  match (← go.expr { env with outer := some place } tree).is with
  | .literal value type => return (value, type, false)
  | .negate (.mk _ (.literal value type)) => return (value, type, true)
  | _ => wrong "core::concat" place

def stringArgument (env : Env) (tree : Option Node) (place : Nat) : L String := do
  let some tree := tree | wrong "core::concat" place
  match ← literalArgument go env tree place with
  | (.str text, _, _) => return text
  | _ => wrong "core::concat" place

/-- "Concatenates literals into a static string slice." (core::concat) Numbers are in it as `stringify!` gives them. -/
def concatenated (env : Env) (grammar : Ready.Grammar) (words : List Word) (place : Nat) : L String := do
  let parts ← (← argumentsIn env grammar words place).mapM fun own => do
    /- A floating point literal keeps the digits that it's written with. -/
    let written := match (flatten own).getLast? with
      | some (.token token _ _) => if token.is == Name.FLOAT_LITERAL then some ((if ((flatten own).head?).any (·.hasText "-") then "-" else "") ++ String.ofList ((token.body.toList).filter (· != '_'))) else none
      | _ => none
    if let some text := written then return text
    let (value, _, isNegative) ← literalArgument go env own place
    let text := match value with
      | .str text => text
      | .char c => c.toString
      | .bool own => toString own
      | .int n => toString n
      | _ => ""
    return (if isNegative then "-" else "") ++ text
  return String.join parts

/-- "Constructs parameters for the other string-formatting macros." (core::format_args) Its arguments are borrowed by temporaries that live as long as the value does (expr.super-macros.format_args):
`{ super let args = (&a, &b); super let args = [Argument::new_display(args.0), …]; unsafe { Arguments::new(template, &args) } }` -/
def formatIn (env : Env) (grammar : Ready.Grammar) (words : List Word) (isLine : Bool) (place : Nat) : L Expr := do
  let all ← argumentsIn env grammar words place
  let some first := all.head? | wrong "core::format_args" place
  let text ← stringArgument go env (some first) place
  let text := if isLine then text ++ "\n" else text
  /- "Named parameters are listed at the end of the argument list and have the syntax `identifier '=' expression`." (std::fmt) -/
  let nameOf' (own : Node) : Option Ident := match unwrappedExpr own with
    | .node .AssignmentExpression (left :: _) => match left.leaves with
      | [name] => name.ident?
      | _ => none
    | _ => none
  let arguments := all.drop 1
  let positional := (arguments.takeWhile fun own => (nameOf' own).isNone).length
  let named := arguments.drop positional
  if named.any fun own => (nameOf' own).isNone then wrong "std::fmt" place
  let names := named.filterMap nameOf'
  let some pieces := Format.piecesOf text | wrong "std::fmt" place
  let some build := Format.build positional (names.map (·.name)) pieces | wrong "std::fmt" place
  /- "A format string is required to use all of its arguments, otherwise it is a compile-time error." (std::fmt) -/
  if (List.range arguments.length).any fun i => !build.entries.any (·.1 == i) then wrong "std::fmt" place
  let values ← arguments.mapM fun own => go.expr { env with outer := some place } (if (nameOf' own).isSome then (inner (unwrappedExpr own)).getLastD own else own)
  /- "If a named parameter does not appear in the argument list, `format!` will reference a variable with that name in the current scope." (std::fmt) Only a string that stands in the invocation
  itself can name one. -/
  let mark := match flatten first with
    | [.token token _ mark] => if token.is == Name.STRING_LITERAL || token.is == Name.RAW_STRING_LITERAL then some mark else none
    | _ => none
  if mark.isNone && !build.captured.isEmpty then wrong "std::fmt" place
  let captured ← build.captured.toList.mapM fun name => do
    /- "Identifiers are normalized using Normalization Form C" (ident.normalization), and `rustc` leaves those in a format string as they are: one that isn't in that form is no variable's name
    (`docs/spec-issues/rust-lexical-differences.md`). -/
    if ({ is := .IDENTIFIER_OR_KEYWORD, body := name, offset := place } : Token).normalized != name then wrong "names.scopes.intro" place
    let name : Ident := { name, mark := mark.getD 0, offset := place }
    /- A variable with that name can be `r#type`, whose name is `type`. -/
    let isKeyword := grammar.classes.keywords.contains name.name && name.name != "self"
    let token : Token := if isKeyword then { is := .RAW_IDENTIFIER, body := "r#" ++ name.name, offset := place } else { is := .IDENTIFIER_OR_KEYWORD, body := name.name, offset := place }
    let words := [grammar.classes.word token (mark.getD 0)]
    go.expr env (← readAs { env with outer := some place } grammar .Expression words)
  let expr (is : ExprIs) : Expr := .mk place is
  if build.entries.isEmpty then
    /- "`fmt::Arguments::from_str()` constructs this representation from a `&'static str`." (core::fmt) -/
    let plain := String.join (pieces.map fun piece => match piece with
      | .text own => own
      | .place _ => "")
    return ← callOf ["fmt", "Arguments", "from_str"] [stringLiteral plain place] place
  let args ← unnamed "args"
  let entries ← unnamed "entries"
  let borrowed := (values ++ captured).map fun value => expr (.borrow false value)
  let made ← build.entries.toList.mapM fun (i, function) => callOf ["fmt", "rt", "Argument", function] [expr (.field (expr (.local args)) { name := toString i })] place
  let bytes := build.template ++ [0]
  let result ← callOf ["fmt", "Arguments", "new"] [expr (.literal (.bytes bytes) (.bytes bytes.length)), expr (.borrow false (expr (.local entries)))] place
  let super (id : LocalId) (value : Expr) : Stmt := .let (.ofVariable id false place) none (some value) none true
  return expr (.block none (.mk true [super args (expr (.tuple borrowed)), super entries (expr (.array made))] (some result) env.module true place))

/-- `k#offset_of(T, a.b)` and its kin, by which the library's macros reach what the compiler has inside. -/
def syntaxIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  let grammar ← (grammarOfModule env.module : M Ready.Grammar)
  let grammar ← (if grammar.isLibrary then pure grammar else grammarOf .e2024 true : M Ready.Grammar)
  let name := ((partsOf tree).filterMap fun part => (wordOf? part).map Word.text)[2]?.getD ""
  let all := splitWords (((part? .DelimTokenTree tree).map insideBrackets).getD [])
  let type (words : List Word) : L Ty := do go.type env (← readAs { env with outer := some place } grammar .«Type» words)
  let value (words : List Word) : L Expr := do go.expr env (← readAs { env with outer := some place } grammar .Expression words)
  match name, all with
  | "offset_of", [of, fields] =>
    /- `0.1` is one token that names two fields. -/
    let names := fields.flatMap fun word => ((word.text.splitOn ".").filter (!·.isEmpty)).map fun name => match word.ident? with
      | some own => own
      | none => ({ name, offset := place } : Ident)
    return .mk place (.offsetOf (← type of) names)
  | "type_ascribe", [of, to] => return .mk place (.ascribed (← value of) (← type to))
  | "wrap_binder", of :: rest => return .mk place (.wrapBinder (← value of) (← (rest.head?).mapM type))
  | "unwrap_binder", of :: rest => return .mk place (.unwrapBinder (← value of) (← (rest.head?).mapM type))
  | _, _ => missing s!"macro.invocation.intro: k#{name}" place

/-- "Asserts that a boolean expression is `true` at runtime. This will invoke the `panic!` macro if the provided expression cannot be evaluated to `true` at runtime." (core::assert) With `rustc` the condition can have
any type of which `!` gives a `bool`. -/
def assertion (env : Env) (id : MacroId) (words : List Word) (edition : Edition) (place : Nat) : L Expr := do
  let grammar ← (grammarOfModule env.module : M Ready.Grammar)
  let (condition', message) ← firstArgument env grammar words place
  let condition := words.take (words.length - message.length)
  let condition := if (condition.getLast?).any (·.hasText ",") then condition.dropLast else condition
  let literal := grammar.classes.word { is := .STRING_LITERAL, body := quoted ("assertion failed: " ++ stringOf condition), offset := place }
  let text := if message.isEmpty then "if !$condition { $crate::panicking::panic($text) }" else "if !$condition { " ++ panicOf "panic" edition ++ " }"
  let words ← (wordsFor id env.expansion text [("condition", [.fragment .Expression condition']), ("text", [literal]), ("all", message)] : M (List Word))
  go.expr env (← readAs env (← (grammarOf .e2024 true : M Ready.Grammar)) .Expression words)

/-- An invocation in the place of an expression: macros may be invoked in "Expressions and statements" (macro.invocation.expr). -/
def macroIn (env : Env) (spot : Spot) (tree : Node) : L Expr := do
  let place := env.at tree
  let (path, words) := invocationOf tree
  match ← expand env path words place with
  /- Only a lint refuses a semicolon behind the expression (`docs/spec-issues/rust-macros-as-statements.md`). -/
  | .words all grammar inside =>
    let all := if 1 < all.length && (all.getLast?).any (·.hasText ";") then all.dropLast else all
    go.expr { inside with spot } (← readAs inside grammar .Expression all)
  | .builtin name id inside =>
    /- "The maximum depth for potentially infinitely-recursive compile-time operations like macro expansion" (attributes.limits.recursion_limit.intro): what stands in its arguments is one deeper. -/
    let env := { env with depth := inside.depth }
    let world ← getThe World
    let crate ← crateAt env
    let grammar ← (grammarOfModule env.module : M Ready.Grammar)
    /- What a macro of the library passes on may have the library's syntax. -/
    let isOfLibrary := (path.names.head?).any fun own => own.mark != 0 && (world.crates[(world.macros[(world.marks[own.mark]!).source]!).crate]!).isLibrary
    let grammar ← (if isOfLibrary then grammarOf grammar.edition true else pure grammar : M Ready.Grammar)
    let file := (world.placeOf place).1
    let int (n : Nat) : Expr := .mk place (.literal (.int n) (.int ⟨32, false⟩))
    match name with
    | "format_args" | "const_format_args" => formatIn go env grammar words false place
    | "format_args_nl" => formatIn go env grammar words true place
    | "assert" => assertion go inside id words (world.editionOf ((path.names.head?.map (·.mark)).getD 0) env.module) place
    | "concat" => return stringLiteral (← concatenated go env grammar words place) place
    | "stringify" => return stringLiteral (stringOf words) place
    /- "The expanded expression has type `u32` and is 1-based" (core::line, core::column). -/
    | "line" => return int (world.lineOf place).2.1
    | "column" => return int (world.lineOf place).2.2
    | "file" => return stringLiteral file place
    | "module_path" => return stringLiteral (modulePath world env.module) place
    /- "Evaluates boolean combinations of configuration flags at compile-time." (core::cfg) -/
    | "cfg" =>
      let words := words.flatMap (metaWords true)
      match read grammar .ConfigurationPredicate (match words.getLast? with
        | some last => if last.hasText "," then words.dropLast.toArray else words.toArray
        | none => #[]) with
      | .ok tree => match predicateOf tree with
        | [own] => return .mk place (.literal (.bool (own.holds crate.options)) .bool)
        | _ => wrong "cfg.macro" place
      | .error _ => wrong "cfg.macro" place
    /- "Causes compilation to fail with the given error message when encountered." (core::compile_error) -/
    | "compile_error" => wrong "core::compile_error" place
    /- "If the named environment variable is present at compile time, this will expand into an expression of type `Option<&'static str>` whose value is `Some`" (core::option_env). None is here. -/
    | "option_env" => library ["option", "Option", "None"] place
    /- "This macro will expand to the value of the named environment variable at compile time" (core::env): one that the library's build script sets for the target. -/
    | "env" =>
      match linux.environment.lookup (← stringArgument go env (← argumentsIn env grammar words place).head? place) with
      | some value => return stringLiteral value place
      | none => wrong "core::env" place
    /- "Parses a file as an expression or an item according to the context. … The included file is placed in the surrounding code unhygienically." (core::include) A statement is an expression, too. -/
    | "include" =>
      let [path] ← argumentsIn env grammar words place | wrong "core::include" place
      let path := besideFile file (← stringArgument go env (some path) place)
      let (words, _) ← (wordsOfFile crate path "core::include" place false : M (Array Word × Nat))
      let grammar ← (grammarOf crate.edition crate.isLibrary : M Ready.Grammar)
      /- What stands behind the expression only a lint refuses. -/
      match (Macro.Fragment.expr.take grammar words 0 { known := Array.replicate (words.size + 1) [] }).1 with
      | some (own, _) => go.expr { inside with spot } (← readAs inside grammar .Expression own)
      | none => wrong "expr.syntax" place
    /- "The `include_str!` and `include_bytes!` macros do not apply these transformations." (input.tokenization) -/
    | "include_str" =>
      match (world.files[besideFile file (← stringArgument go env (← argumentsIn env grammar words place).head? place)]?).bind String.fromUTF8? with
      | some text => return stringLiteral text place
      | none => wrong "core::include_str" place
    | "include_bytes" =>
      match world.files[besideFile file (← stringArgument go env (← argumentsIn env grammar words place).head? place)]? with
      | some bytes => return .mk place (.literal (.bytes bytes.toList) (.bytes bytes.size))
      | none => wrong "core::include_bytes" place
    | "asm" => return .mk place (.asm false words)
    | "naked_asm" =>
      if !env.isNaked then wrong "asm.scope.naked_asm" place
      return .mk place (.asm true words)
    | other => missing s!"macro.invocation.intro: {other}!" place
end

end Rust.Written
