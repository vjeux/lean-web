//! `cargo xtask axioms`: what every theorem rests on (spec 005 FR2, FR5, FR6), and that no definition reads on outside of the bounds (FR15). `lean/Axioms.lean`, beside
//! this crate's `src/`, reads the modules that stock Lean has built from the sources and says what it sees; this file runs it
//! and judges. Stock Lean compiles it as well, for `leanchecker` accepts every axiom: what finds one is as much to be trusted
//! as the kernel (FR11).

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

use anyhow::{Context as _, Result, bail};

use crate::cli::{Args, Verdict};
use crate::modules::Module;
use crate::repo::Repo;
use crate::stock::{self, Built, Stock};
use crate::tree::{self, Finding};
use crate::{deps, lean, processes};
use processors::in_parallel;

/// The list of accepted overrides (spec 005 FR5).
const OVERRIDES: &str = "docs/compiled-overrides.md";

/// The libraries where nothing is written `partial` or `unsafe` (spec 011 FR5).
const TOTAL: [&str; 2] = ["Ecma", "EcmaEngine"];

pub fn axioms(repo: &Repo, args: &Args) -> Result<Verdict> {
    let libraries: Vec<&str> = args.positional.iter().map(String::as_str).collect();
    check_libraries(repo, &libraries, args.flag("summary"), !args.flag("no-stock"))
}

/// Check every module of these libraries, or of all without one, built first; `summary` counts the theorems
/// instead of naming them.
pub fn check_libraries(repo: &Repo, libraries: &[&str], summary: bool, by_stock: bool) -> Result<Verdict> {
    let Built { stock, directory, modules } = match by_stock {
        true => stock::built(repo, libraries)?,
        false => {
            println!(
                "axioms: of what slean has built, which judges nothing: a landing looks at stock Lean's build"
            );
            stock::built_by_slean(repo, libraries)?
        }
    };
    let (facts, sizes) = facts(repo, &stock, &directory, &modules)?;
    let paths: BTreeMap<&str, &str> = modules.iter().map(|m| (m.name.as_str(), m.path.as_str())).collect();
    let mut findings = not_total(&modules);
    let mut by_axioms: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for fact in &facts {
        match fact {
            Fact::Theorem { name, axioms } => by_axioms.entry(axioms).or_default().push(name),
            Fact::Wrong { module, name, what } => {
                let path = paths.get(module.as_str()).copied().unwrap_or(module);
                findings.push(Finding::new(path, 0, format!("`{name}` {what}")));
            }
            Fact::Silent { module, name, function } => {
                findings.extend(goes_on(module, &paths, name, function))
            }
            Fact::Late { module, name, function, theorem } => {
                findings.push(is_late(module, &paths, name, function, theorem))
            }
            Fact::Made { module, name } => findings.extend(is_made_again(module, &paths, name)),
        }
    }
    let verdict = tree::report("axioms", &mut findings);
    let count: usize = by_axioms.values().map(Vec::len).sum();
    println!("axioms: {count} theorems in {} modules", modules.len());
    if !sizes.is_empty() {
        println!("  memory: {}", sizes.join(", "));
    }
    for (axioms, theorems) in &by_axioms {
        let on = if axioms.is_empty() { "no axiom" } else { &axioms.replace(',', ", ") };
        println!("  {} rest on {on}", theorems.len());
        if !summary {
            theorems.iter().for_each(|name| println!("    {name}"));
        }
    }
    Ok(verdict)
}

/// What there is to say about modules, which are built in a directory, and how much memory that took.
pub fn facts(
    repo: &Repo,
    stock: &Stock,
    built: &Path,
    modules: &[Module],
) -> Result<(Vec<Fact>, Vec<String>)> {
    let overrides = std::fs::read_to_string(repo.path(OVERRIDES)).unwrap_or_default();
    let program = stock.compiled(repo, PROGRAM)?;
    // All modules without a `main` take as long as the 29 programs together that are looked at one by one (Jan 1 2027).
    let of_group = |group: &Vec<&Module>| -> Result<(Vec<Fact>, String)> {
        let names: Vec<&str> = group.iter().map(|module| module.name.as_str()).collect();
        let name = if names.len() == 1 { names[0].to_string() } else { format!("{} modules", names.len()) };
        let mut command = stock.command(repo, &program, built);
        let found = facts_of(command.args(listed(&overrides)), &names);
        Ok((found.with_context(|| format!("looking at {name}"))?, name))
    };
    let groups = groups(modules);
    let (found, largest) = processes::watch(|| in_parallel(&groups, of_group));
    let mut facts = Vec::new();
    for found in found {
        facts.extend(found?.0);
    }
    Ok((facts, largest.map(|largest| format!("{} MB at the most", largest.megabytes)).into_iter().collect()))
}

/// The Lean program.
const PROGRAM: &str = "Axioms";

/// What the program says.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fact {
    /// A theorem written in a source file, and the axioms it rests on, separated by commas.
    Theorem {
        name: String,
        axioms: String,
    },
    Wrong {
        module: String,
        name: String,
        what: String,
    },
    /// A definition that uses a function of Lean's library which goes on silently outside of the bounds.
    Silent {
        module: String,
        name: String,
        function: String,
    },
    /// A definition whose compiled code calls a function that a `@[csimp]` theorem replaces, for it stands before the theorem.
    Late {
        module: String,
        name: String,
        function: String,
        theorem: String,
    },
    /// A definition that makes something before it is the function that its type says, and so again with each call.
    Made {
        module: String,
        name: String,
    },
}

impl Fact {
    /// The same of a theorem, whatever it rests on.
    pub fn without_axioms(self) -> Fact {
        match self {
            Fact::Theorem { name, .. } => Fact::Theorem { name, axioms: String::new() },
            wrong => wrong,
        }
    }
}

/// What is wrong with a definition that uses `ByteArray.get!` or one like it: nothing in a module of test cases.
fn goes_on(module: &str, paths: &BTreeMap<&str, &str>, name: &str, function: &str) -> Option<Finding> {
    let path = paths.get(module).copied().unwrap_or(module);
    let (instead, says) = match function.rsplit('.').next() {
        Some("set!") => ("`x.set i v h`, or `if h : i < x.size`", "leaves everything as it is"),
        _ => ("`x[i]!`, or `x[i]?`", "gives 0"),
    };
    let message = format!(
        "`{name}` uses `{function}`, which {says} outside of the bounds and says nothing, so that no check sees it: {instead} \
         (spec 005 FR15)"
    );
    (!deps::is_test(module)).then(|| Finding::new(path, 0, message))
}

/// What is wrong with a definition that stands before the theorem by which compiled code takes the quick one of two functions.
fn is_late(module: &str, paths: &BTreeMap<&str, &str>, name: &str, function: &str, theorem: &str) -> Finding {
    let message = format!(
        "the compiled code of `{name}` calls `{function}`, and not what the `@[csimp]` theorem `{theorem}` has in its place, for that stands \
         behind it: move the theorem before its users (spec 005 FR5)"
    );
    Finding::new(paths.get(module).copied().unwrap_or(module), 0, message)
}

/// What is wrong with a definition that makes something with `let` or `match` before it is a function: the compiler gives it all of its arguments at once, so that is made again with each call, also where
/// somebody keeps it with the first ones to ask it often. No result is wrong by that (Jan 1 2027: a table of the genders of CLDR's locales was made 134,559 times for the dates of one locale).
/// A module of tests is left out: what it makes is asked for once, and `Run.OnceTest` has such definitions to show what the command refuses.
fn is_made_again(module: &str, paths: &BTreeMap<&str, &str>, name: &str) -> Option<Finding> {
    let message = format!(
        "`{name}` makes something before it is the function that its type says, so the compiled code makes it again with each call: have a structure with what is made, and a function of it (spec 004 FR10)"
    );
    (!deps::is_test(module)).then(|| Finding::new(paths.get(module).copied().unwrap_or(module), 0, message))
}

/// Run the program on modules that can be imported together.
fn facts_of(program: &mut Command, modules: &[&str]) -> Result<Vec<Fact>> {
    let text = processes::answer(program, &modules.join("\n")).context(PROGRAM)?;
    text.lines()
        .map(|line| match line.split('\t').collect::<Vec<_>>()[..] {
            ["theorem", _, name, axioms] => Ok(Fact::Theorem { name: name.into(), axioms: axioms.into() }),
            ["wrong", module, name, what] => {
                Ok(Fact::Wrong { module: module.into(), name: name.into(), what: what.into() })
            }
            ["silent", module, name, function] => {
                Ok(Fact::Silent { module: module.into(), name: name.into(), function: function.into() })
            }
            ["made", module, name] => Ok(Fact::Made { module: module.into(), name: name.into() }),
            ["late", module, name, function, theorem] => Ok(Fact::Late {
                module: module.into(),
                name: name.into(),
                function: function.into(),
                theorem: theorem.into(),
            }),
            _ => bail!("{PROGRAM} printed `{line}`"),
        })
        .collect()
}

/// The modules in the groups that a process each imports: the ones that declare `main` alone, since two
/// `main`s cannot be imported together.
pub fn groups(modules: &[Module]) -> Vec<Vec<&Module>> {
    let (programs, others): (Vec<&Module>, Vec<&Module>) =
        modules.iter().partition(|module| is_program(module));
    let alone = programs.into_iter().map(|module| vec![module]);
    std::iter::once(others).filter(|group| !group.is_empty()).chain(alone).collect()
}

/// Whether a module declares `main`.
pub fn is_program(module: &Module) -> bool {
    lean::declarations(&module.text).iter().any(|declaration| declaration.name == "main")
}

/// The overrides the list names: the first cell of its tables, in backticks.
fn listed(overrides: &str) -> Vec<String> {
    let first =
        |line: &str| line.strip_prefix("| `").and_then(|l| l.split_once('`')).map(|(n, _)| n.to_string());
    overrides.lines().filter_map(first).collect()
}

/// Definitions written `partial` or `unsafe` in the libraries that are total throughout.
fn not_total(modules: &[Module]) -> Vec<Finding> {
    let mut findings = Vec::new();
    for module in modules.iter().filter(|m| TOTAL.contains(&m.library())) {
        for (i, line) in lean::split(&module.text).code.lines().enumerate() {
            // `@[inline]partial def` is one too; `partial'` and `partial_fixpoint` are other words.
            let words = line.split(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '\'' | '!' | '?'));
            for word in words.filter(|w| matches!(*w, "partial" | "unsafe")) {
                let message = format!("`{word}`: every definition of {} is total", module.library());
                findings.push(Finding::new(&module.path, i + 1, message));
            }
        }
    }
    findings
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;

    /// One theorem per rule that breaks it, and two that break none.
    const CASES: &str = "import Std
axiom bad : 1 = 2
theorem usesAxiom : 1 = 2 := bad
theorem usesSorry : 1 = 2 := sorry
theorem usesNative : 10 * 10 = 100 := by native_decide
partial def loop (n : Nat) : Nat := loop (n + 1)
theorem usesPartial : loop 0 = loop 0 := rfl
def fast (n : Nat) : Nat := n
@[implemented_by fast] def slow (n : Nat) : Nat := n + 0
theorem usesImplementedBy : slow 1 = 1 := rfl
@[implemented_by fast] def tested (n : Nat) : Nat := n + 0
theorem usesTested : tested 1 = 1 := rfl
unsafe def helper (n : Nat) : Nat := unsafeCast n
unsafe def counting (n : Nat) : Nat := helper n
@[implemented_by counting] def counted (n : Nat) : Nat := n + 0
theorem usesCounted : counted 1 = 1 := rfl
unsafe def stray (n : Nat) : Nat := unsafeCast (counting n)
unsafe axiom own : 1 = 2
unsafe def running (n : Nat) : Nat := let _ := own; n
@[implemented_by running] def ran (n : Nat) : Nat := n + 0
@[implemented_by fast] def alone (n : Nat) : Nat := n + 0
@[extern \"case\"] def foreign (n : Nat) : Nat := n
theorem usesExtern : foreign 1 = 1 := rfl
def two : IO Nat := pure 2
@[init two] def one : Nat := 1
theorem usesInit : one = 1 := rfl
partial def unreached (n : Nat) : Nat := unreached (n + 1)
inductive Shape | round | square deriving DecidableEq
theorem good : Shape.round ≠ Shape.square := by decide
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p
def byte (b : ByteArray) (i : Nat) : UInt8 := b.get! i + b[i]!
def patched (b : ByteArray) (f : FloatArray) : ByteArray × FloatArray := (b.set! 1 2, f.set! (f.get! 0).toUInt8.toNat 2)
theorem saysOfIt (b : ByteArray) : b.get! 0 = b.get! 0 := rfl
def sliced (b : ByteArray) (a : Array Nat) : UInt8 × Nat := (b.toByteSlice.get! 9, (a.toSubarray 0 2).get! 9)
partial def rounds (b : ByteArray) (n : Nat) : UInt8 := if n = 0 then b.get! 0 else rounds b (n - 1)
def matched (b : ByteArray) : Nat → UInt8 | 0 => 0 | n + 1 => b.get! n + matched b n
def square (n : Nat) : Nat → Option Nat :=
  let table := (List.range n).map fun k => (k, k * k)
  fun k => table.lookup k
def fromTable (table : List (Nat × Nat)) : Nat → Option Nat :=
  let own := table
  fun k => own.lookup k
";

    /// The facts about modules of a test, which stock Lean builds from their sources, each by itself.
    fn facts_about(modules: &[(&str, &str)], overrides: &str) -> Vec<Fact> {
        let repo = Repo::find().unwrap();
        let names: Vec<&str> = modules.iter().map(|(module, _)| *module).collect();
        let directory =
            std::env::temp_dir().join(format!("lean-web-axioms-{}-{}", names.join("-"), std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let stock = Stock::find(&repo).unwrap();
        for (module, source) in modules {
            let file = directory.join(format!("{module}.lean"));
            std::fs::write(&file, source).unwrap();
            let mut compile = stock.command(&repo, &stock.program("lean"), &directory);
            compile.arg("--root").arg(&directory).arg("-o").arg(file.with_extension("olean")).arg(&file);
            repo::output(&mut compile).unwrap();
        }
        let mut program = stock.command(&repo, &stock.compiled(&repo, PROGRAM).unwrap(), &directory);
        let facts = facts_of(program.args(listed(overrides)), &names).unwrap();
        std::fs::remove_dir_all(&directory).unwrap();
        facts
    }

    /// What is wrong in one module, and what each of its theorems rests on.
    fn look(module: &str, source: &str, overrides: &str) -> (Vec<String>, BTreeMap<String, String>) {
        let facts = facts_about(&[(module, source)], overrides);
        let (mut wrong, mut rests) = (Vec::new(), BTreeMap::new());
        for fact in facts {
            match fact {
                Fact::Theorem { name, axioms } => drop(rests.insert(name, axioms)),
                Fact::Wrong { name, what, .. } => wrong.push(format!("{name} {what}")),
                Fact::Silent { name, function, .. } => wrong.push(format!("{name} uses {function}")),
                Fact::Late { name, function, .. } => {
                    wrong.push(format!("{name} is before what is for {function}"))
                }
                Fact::Made { name, .. } => {
                    wrong.push(format!("{name} makes something before it is a function"))
                }
            }
        }
        wrong.sort();
        (wrong, rests)
    }

    /// spec 005 FR2, FR5, FR6, FR15: a theorem that rests on anything but the three axioms, or reaches a
    /// `partial` definition or an override, is refused with the way it got there; so is an override
    /// that is not listed. The others are accepted. What a listed override runs, and nothing else, may rest on the axioms that
    /// Lean has for its compiler; `counting` and its `helper` do, and `stray`, which no override runs, may not. A definition that reads on
    /// outside of the bounds is found, and a theorem that says something of such a read is not. So is a definition that makes a table before it is a function (spec 004 FR10), and not one that only names an argument.
    #[test]
    fn axioms_refuses_each_fault() {
        let list = "| `tested` | a test |\n| `counted` | another one |\n| `ran` | a third |\n";
        let (wrong, rests) = look("Cases", CASES, list);
        let expected = [
            "alone is `implemented_by fast`, and docs/compiled-overrides.md does not list it (spec 005 FR5)",
            "bad is an axiom, reached by `usesAxiom` → `bad`",
            "byte uses ByteArray.get!",
            "foreign is `extern`, reached by `usesExtern` → `foreign`",
            "lcProof is an axiom, reached by `stray` → `unsafeCast` → `unsafeCast._proof_1` → `lcProof`",
            "loop is `partial`, reached by `usesPartial` → `loop`",
            "matched uses ByteArray.get!",
            "one is `init two`, reached by `usesInit` → `one`",
            "own is an axiom, reached by `running` → `own`",
            "patched uses ByteArray.set!",
            "patched uses FloatArray.get!",
            "patched uses FloatArray.set!",
            "rounds uses ByteArray.get!",
            "sliced uses ByteSlice.get!",
            "sliced uses Subarray.get!",
            "slow is `implemented_by fast`, reached by `usesImplementedBy` → `slow`",
            "sorryAx is an axiom, reached by `usesSorry` → `sorryAx`",
            "square makes something before it is a function",
            "usesNative._native.native_decide.ax_1_1 is an axiom, reached by `usesNative` → `usesNative._native.native_decide.ax_1_1`",
        ];
        assert_eq!(wrong, expected);
        assert_eq!(rests["usesSorry"], "sorryAx");
        assert_eq!(rests["good"], "");
        assert_eq!(rests["classical"], "Classical.choice,Quot.sound,propext");
        assert_eq!(rests["usesCounted"], "");
        assert_eq!(rests.len(), 12);
    }

    /// spec 004 FR10: what is made again with each call is refused in every library, and not in a module of tests.
    #[test]
    fn what_is_made_again_is_refused_outside_of_tests() {
        let paths = [("Run.Mutations", "lean/Run/Mutations.lean")].into();
        let of = |module: &str| is_made_again(module, &paths, "goalsOf").map(|finding| finding.to_string());
        assert!(of("Run.Mutations").is_some_and(|said| said.starts_with("lean/Run/Mutations.lean") && said.contains("`goalsOf`")));
        assert_eq!(of("Run.OnceTest"), None);
    }

    /// spec 005 FR15: what goes on silently outside of the bounds is refused in every library and every runner, with what to write in its
    /// place, and not in the modules of test cases.
    #[test]
    fn silent_reads_are_refused() {
        let paths = [("Crypto.Hash.Sha2", "subprojects/crypto/lean/Crypto/Hash/Sha2.lean")].into();
        let of = |module: &str, function: &str| {
            goes_on(module, &paths, "word", function).map(|finding| finding.to_string())
        };
        let read = of("Crypto.Hash.Sha2", "ByteArray.get!").unwrap();
        assert!(
            read.starts_with("subprojects/crypto/lean/Crypto/Hash/Sha2.lean: `word` uses `ByteArray.get!`"),
            "{read}"
        );
        assert!(read.contains("gives 0") && read.contains("`x[i]!`"), "{read}");
        assert!(of("Run.Sha256", "FloatArray.set!").unwrap().contains("leaves everything as it is"));
        for module in ["Crypto.Test.Hash", "EcmaEngine.MathTest"] {
            assert_eq!(of(module, "ByteArray.get!"), None);
        }
    }

    /// spec 005 FR5: compiled code takes the quick one of two functions only where the theorem about them is known already, so a definition before it is refused. What the two functions are made of has to be
    /// before it, and what calls itself does.
    #[test]
    fn a_theorem_for_compiled_code_behind_its_users_is_refused() {
        let source = "def slow (n : Nat) : Nat := match n with | 0 => 0 | n + 1 => slow n + 1
def quick (n : Nat) : Nat := n
def before (n : Nat) : Nat := slow (n + 1) * 2
def passed (ns : List Nat) : List Nat := ns.map slow
def chosen (b : Bool) (n : Nat) : Nat := if b then n * 3 else let m := slow n; m * m
@[csimp] theorem slow_eq_quick : @slow = @quick := by funext n; induction n with | zero => rfl | succ n ih => rw [slow, ih]; rfl
def behind (n : Nat) : Nat := slow (n + 1) * 2
";
        let (wrong, _) = look("Order", source, "");
        let expected = [
            "before is before what is for slow",
            "chosen is before what is for slow",
            "passed is before what is for slow",
        ];
        assert_eq!(wrong, expected);
    }

    /// spec 005 FR15: a private definition is found by the name that it has in the source, in every module: those of two modules can have the
    /// same one, and one in a module of test cases, where it may be, hides no other.
    #[test]
    fn silent_reads_of_private_definitions_are_found() {
        let first = "private def hidden (b : ByteArray) : UInt8 := b.get! 0\n\
                     private partial def other (b : ByteArray) (n : Nat) : UInt8 := if n = 0 then b.get! 0 else other b (n - 1)\n";
        let second = "private def hidden (b : ByteArray) : UInt8 := b.get! 0\n\
                      def shown (b : ByteArray) : UInt8 := hidden b + inner 1 where inner (n : Nat) : UInt8 := b.get! n\n";
        let mut found: Vec<String> = facts_about(&[("CasesTest", first), ("Words", second)], "")
            .into_iter()
            .filter_map(|fact| match fact {
                Fact::Silent { module, name, function } => Some(format!("{module}: {name} uses {function}")),
                _ => None,
            })
            .collect();
        found.sort();
        let expected = [
            "CasesTest: hidden uses ByteArray.get!",
            "CasesTest: other uses ByteArray.get!",
            "Words: hidden uses ByteArray.get!",
            "Words: shown.inner uses ByteArray.get!",
        ];
        assert_eq!(found, expected);
    }

    /// spec 005 FR2: the three axioms are those of Lean's own library. A module that does not import it can declare another one with
    /// such a name, that says what it likes, and so can one that is called like a part of the library.
    #[test]
    fn an_axiom_of_ours_with_an_allowed_name_is_refused() {
        let source =
            "prelude\ninductive False : Prop\naxiom propext : False\ntheorem wrong : False := propext\n";
        for module in ["Own", "Std"] {
            let (wrong, rests) = look(module, source, "");
            assert_eq!(wrong, ["propext is an axiom, reached by `wrong` → `propext`"], "{module}");
            assert_eq!(rests["wrong"], "propext");
        }
    }

    /// spec 005 FR6: in the libraries of the machine and its model, nothing is written `partial` or
    /// `unsafe`, whether a theorem reaches it or not.
    #[test]
    fn partial_is_refused_in_total_libraries() {
        let text = "/-- not partial -/\npartial def f : Nat := f\ndef partial' := 1\n";
        let modules = [Module::new("lean/Ecma/A.lean", text), Module::new("lean/Run/A.lean", text)];
        let found: Vec<String> = not_total(&modules).iter().map(Finding::to_string).collect();
        assert_eq!(found, ["lean/Ecma/A.lean:2: `partial`: every definition of Ecma is total"]);
    }

    /// spec 005 FR6: `partial` and `unsafe` are found whatever they are written against, and not in the
    /// words that contain them.
    #[test]
    fn partial_is_found_as_a_word() {
        for (line, found) in [
            ("@[inline]partial def f := 1", 1),
            ("(unsafe f)", 1),
            ("private unsafe def f := 1", 1),
            ("partial_fixpoint", 0),
            ("def partial' := unsafe'", 0),
            ("def x := \"partial\" -- unsafe", 0),
        ] {
            assert_eq!(not_total(&[Module::new("lean/Ecma/A.lean", line)]).len(), found, "{line}");
        }
    }

    /// spec 005 FR2: every module is looked at, the ones with a `main` each on its own.
    #[test]
    fn executables_are_imported_alone() {
        let modules = [
            Module::new("lean/Ecma/A.lean", "def x := 1"),
            Module::new("lean/Run/A.lean", "def main : IO Unit := pure ()"),
            Module::new("lean/Run/B.lean", "namespace B\ndef main := 1\nend B"),
            Module::new("lean/Run/C.lean", "unsafe def main : IO Unit := pure ()"),
        ];
        let groups = |modules: &[Module]| -> Vec<Vec<String>> {
            let names = |group: Vec<&Module>| group.into_iter().map(|module| module.name.clone()).collect();
            groups(modules).into_iter().map(names).collect()
        };
        assert_eq!(groups(&modules), [vec!["Ecma.A", "Run.B"], vec!["Run.A"], vec!["Run.C"]]);
        assert_eq!(groups(&modules[1..2]), [["Run.A"]]);
    }
}
