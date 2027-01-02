# Rust

The language Rust, whole: what a program means, what a compiler has to refuse, and what the texts of the language leave open, each by its name. Its library runs on that from its own source.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)). The plan is in [spec 073](specs/073-rust/spec.md).

**What is there:** the lexer and the parser of the language, which are the grammar of the [Rust Reference](https://doc.rust-lang.org/1.101.0/reference/) itself, run as it stands; macros by example, conditional compilation, the built-in derives, and for each built-in attribute what it may have and where it may stand; the modules of a crate with their imports, preludes and visibility; the grammar of the [FLS](https://rust-lang.github.io/fls/) as data; and a list of everything that these two texts leave open. Rust's own library goes through all of it: every macro of `core`, `alloc` and `std` is expanded, and each name in their 75,730 items, signatures and bodies, leads to what it refers to. **What is not there yet:** types, and everything that runs.

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Rust`. Each block below is a whole file, and `-- …` has what a command prints.

**What the texts leave open** has four types, and no name is in two of them. `Undefined` is what they call undefined behavior, `Undecided` what nobody has decided yet, `Unspecified` what can be one of several things, and `ByTarget` what the target or the compiler says. `rules` gives the places of each, rules of the Reference and statements of the FLS, whose sentences stand in the comments of the names:

```lean
import Rust.Gen.Open

#eval Rust.Undefined.race.rules
-- ["undefined.race", "concurrency.fls_isypweqewe78"]
#eval Rust.Undecided.liveness.rules
-- ["undefined.alias"]
#eval Rust.Unspecified.closureDropOrder.rules
-- ["destructors.operation", "ownership-and-deconstruction.fls_gjn2jnsal9gs"]
#eval Rust.ByTarget.overflowPanics.rules
-- ["behavior-not-considered-unsafe.integer-overflow"]
```

**A file is read in two steps**, by the edition that it is written for. `tokens` makes its tokens, and `readFile` its tree, whose nodes have the names of the Reference's productions. What no production reads is refused, with the rule and the place. That the tokens are the file, character by character, is `tokens_are_the_file`, and that a tree is one of the grammar over just these tokens is `read_sound`.

```lean
import Rust.Syntax.Input

open Rust Rust.Lexer Rust.Syntax

def text := "let r#fn = 0xff_u8 >>= 1.; // nothing"

#eval (tokens .e2024 identifiers text.toList).toOption.map (·.map Token.text)
-- some ["let", "r#fn", "=", "0xff_u8", ">>=", "1.", ";"]
#eval (readFile (ready .e2024) "fn main() { let x: Vec<Vec<u8>> = a * b + c; }".toUTF8).rule?
-- none
#eval (readFile (ready .e2024) "fn main() { let x = a == b == c; }".toUTF8).rule?
-- some "crate.syntax"
#eval (readFile (ready .e2024) "fn main() { b'é'; }".toUTF8).rule?
-- some "lex.token.byte.syntax"
```

`lake exe lean-web-rust read <file> …` reads files and says of each that it refuses where and why.

**A crate is loaded** with `loadCrate`, from its first file and a map that has all files by their paths. It gives a `World`: the modules with their names, the items, the macros, and where each came from. What breaks a rule is refused by its name, or is among the `problems`, of which there can be several.

```lean
import Rust.Names.Load

open Rust Rust.Names

def load (program : String) : World :=
  (loadCrate { name := "x", file := "x.rs" } { files := .ofList [("x.rs", program.toUTF8)] }).2

def colors := load "macro_rules! colors { ($($c:ident),*) => { pub enum Color { $($c),* } } } colors!{Red, Green} use Color::Red as Stop;"

#eval colors.problems.size
-- 0
#eval (colors.modules[0]!).entries.contains "Stop"
-- true
#eval (load "mod a { fn f() {} } use a::f;").problems.map (·.1)
-- #["vis.access"]
```

`lake exe lean-web-rust names <library>` does that with Rust's own library.

**An item is read** when somebody asks for it: `readDeclared` gives what its signature says, and `readBody` its body. In both every name has what it refers to, macros are expanded, and `for`, `while`, `?` and their like are the Rust that the Reference explains them by. `readFrom` reads all items from one on, and says what is wrong in them.

```lean
import Rust.Written.Crate

open Rust Rust.Names Rust.Written

def load (program : String) : World :=
  (loadCrate { name := "x", file := "x.rs" } { files := .ofList [("x.rs", program.toUTF8)] }).2

def wrongIn (program : String) : List (String × Nat) :=
  (readFrom (load program) 0 #[] 1000).2.1.toList.filterMap fun (_, trouble) => match trouble with
    | .refused rule offset => some (rule, offset)
    | .unsupported .. => none

#eval wrongIn "fn f(x: i32) -> i32 { let y = { let x = 2; x }; x + y }"
-- []
#eval wrongIn "fn f() -> i32 { { let x = 1; } x }"
-- [("names.scopes.intro", 32)]
#eval wrongIn "fn f<T>() { fn g(x: T) {} } trait A { pub fn h(); }"
-- [("names.scopes.generic-parameters.inner-items", 21)]
```

`lake exe lean-web-rust bodies <library>` does that with the library.

**A grammar is a function** from the names of its productions to what they say. The terms are those of `Rust.Grammar.Expr`, which has every form of both notations: a choice takes the first way that matches, and behind a cut no other way is tried.

```lean
import Rust.Gen.Reference.Grammar
import Rust.Gen.Fls.Grammar

open Rust.Grammar

example : Reference.rule .SliceType = .seq [.text "[", .name .Type, .text "]"] := rfl
example : Fls.rule .SliceTypeSpecification = .seq [.text "[", .name .ElementType, .text "]"] := rfl
```

## Where it comes from

`crates/rust-texts` reads both texts whole, prints each page back to compare it with the pinned one, and writes `lean/Rust/Gen/` from what it has read. `cargo run -p rust-texts -- counts` says how much there is of each form, and `cargo run -p rust-texts -- gen` writes the Lean again, and `cargo run -p rust-texts -- propose <directory of the Lean> …` says which definition does which sentence that has no mark yet. What the texts leave open is found by the words that they use for that: `spec-data/<text>/<version>/open.txt` has a line for each sentence with one of these words, and the generator stops at one that has none.

`crates/rust-tests` has the suites. `tests/programs` has 5,037 small programs, each with what the pinned `rustc` says of it, and the rule that forbids it where it's refused; `cargo run -p rust-tests -- rustc` asks the compiler again. For 1,964 refused ones that rule is only what this library printed when the line was written, and nobody has held it to its sentence yet: these have a `?` in front of it, and slices of their own, such as `names.unheld`. `spec-data/rust-reference/1.101.0/examples.txt` has programs on either side of what a sentence asks, with the text's answer and that of `rustc`; `first-runs.txt` beside it says how they went when the program was asked for them first. `tests/macros` has the crates with procedural macros that some of them use. `cargo run -p rust-tests -- add <text> <file>` puts programs in a shorter form, one in a line, behind those of a text. Where the two answers differ, `DIFFERENCES.md` says what is done here.
