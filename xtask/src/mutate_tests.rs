//! The tests of a library as a program for `cargo xtask mutate` (spec 004 FR13): `bin/lean-web-tests` in the copy. A `#guard` and a theorem of a module `…Test` that
//! is proved by `decide` or `rfl` is a claim about what runs, and where the copy makes a change, the compiled program can be asked whether it still holds: a test
//! that notices a change says so as a run that fails.
//!
//! The program takes a line `{"test": "<name>"}` and answers `{"holds": true}` or `{"holds": false}`; `tests.txt` beside it has the names. A `#guard` of a
//! definition is asked as its value, and a theorem that `decide` or `rfl` proves as `decide` of the type of its name: the name reaches what a module opens, and the
//! type keeps it. A `#guard` of another term has no name that the program can reach, and a theorem that is proved otherwise is no case. The module is written as the
//! copy is, from the `*Test` modules that the copy has.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::modules::Module;

/// Where the program's root is in the copy, and its name.
pub const ROOT: &str = "Mutate.Tests";
pub const PROGRAM: &str = "lean-web-tests";
/// The file beside the copy's lakefile with the names of the cases.
pub const NAMES: &str = "tests.txt";

/// A case: its name, and the Lean that says whether it holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub name: String,
    pub module: String,
    /// A term of type `Bool`.
    pub holds: String,
}

/// The name that a declaration has from the root: the namespaces that are open where it stands, and its own name.
fn full_name(spaces: &[String], name: &str) -> String {
    if spaces.is_empty() {
        return name.to_string();
    }
    format!("{}.{name}", spaces.join("."))
}

/// Whether a proof is one that says the statement is decided: `rfl`, `decide`, `decide +kernel`, each with `by` or not.
fn is_decided(proof: &str) -> bool {
    let proof = proof.trim();
    let proof = proof.strip_prefix("by").map_or(proof, str::trim);
    matches!(proof, "rfl" | "decide" | "decide +kernel")
}

/// Whether a term is a name, with the dots of its namespaces.
fn is_name(term: &str) -> bool {
    !term.is_empty() && term.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'')
}

/// The cases of one module, in the order of its text. A theorem with arguments is no case: a program can't choose them.
pub fn cases_of(module: &Module) -> Vec<Case> {
    let mut cases = Vec::new();
    let mut spaces: Vec<String> = Vec::new();
    let lines: Vec<&str> = module.text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        if let Some(rest) = line.strip_prefix("namespace ") {
            spaces.extend(rest.trim().split('.').map(str::to_string));
        } else if let Some(rest) = line.strip_prefix("end ") {
            let count = rest.trim().split('.').count();
            spaces.truncate(spaces.len().saturating_sub(count));
        } else if let Some(term) = line.strip_prefix("#guard ").map(str::trim).filter(|term| is_name(term)) {
            let name = full_name(&spaces, term);
            cases.push(Case { holds: name.clone(), name, module: module.name.clone() });
        } else if let Some(rest) = line.strip_prefix("theorem ") {
            // The statement stands between the name and `:=`, over several lines, and the proof after it, over the lines that are indented.
            let mut text = rest.to_string();
            let mut j = i;
            while !text.contains(":=") && j + 1 < lines.len() {
                j += 1;
                text.push('\n');
                text.push_str(lines[j]);
            }
            if let Some((head, proof)) = text.split_once(":=") {
                let mut proof = proof.to_string();
                while j + 1 < lines.len() && lines[j + 1].starts_with("  ") {
                    j += 1;
                    proof.push(' ');
                    proof.push_str(lines[j].trim());
                }
                let (name, statement) = head.split_once(char::is_whitespace).unwrap_or((head, ""));
                if is_decided(&proof) && statement.trim().starts_with(':') {
                    let name = full_name(&spaces, name);
                    let holds = format!("Mutate.Tests.decides (type_of% @{name})");
                    cases.push(Case { name, module: module.name.clone(), holds });
                }
            }
            i = j;
        }
        i += 1;
    }
    cases
}

/// Whether a module is one of tests of a library, whose cases the program has.
pub fn is_tests(module: &Module) -> bool {
    crate::deps::is_test(&module.name) && (module.text.contains("#guard") || module.text.contains("theorem "))
}

/// The module of the program, and the names of its cases: it imports the test modules, and asks each case when it is named. Those named in `left_out` are not
/// there: the caller leaves out a case whose Lean doesn't build.
pub fn program_module(modules: &[&Module], left_out: &BTreeSet<String>) -> (String, Vec<String>) {
    let tests: Vec<&Module> = modules.iter().copied().filter(|module| is_tests(module)).collect();
    let mut cases: Vec<Case> = tests.iter().flat_map(|module| cases_of(module)).collect();
    cases.retain(|case| !left_out.contains(&case.name));
    let mut out = String::new();
    for module in &tests {
        let _ = writeln!(out, "import {}", module.name);
    }
    out.push_str(concat!(
        "\n/-! The tests of the copy, as `lean-web-tests` asks them (spec 004 FR13): written by `cargo xtask mutate`, and in no other place. -/\n\n",
        "namespace Mutate.Tests\n\n",
        "/-- Whether a statement holds, by `decide`, as a program works it out: the type of a theorem, whose `Decidable` is found as the theorem's was. -/\n",
        "abbrev decides (p : Prop) [Decidable p] : Bool := decide p\n\n",
        "/-- Whether a case holds, by its name; `none` for one that is no case. -/\n",
        "def holds : String → Option Bool\n",
    ));
    for case in &cases {
        let _ = writeln!(out, "  | {:?} => some ({})", case.name, case.holds);
    }
    out.push_str(concat!(
        "  | _ => none\n\n",
        "/-- The name of a case in a line `{\"test\": \"<name>\"}`. -/\n",
        "def named (line : String) : Option String := do\n",
        "  let rest ← (line.splitOn \"\\\"test\\\":\").getLast?\n",
        "  let rest := (rest.dropWhile (· == ' ')).toString\n",
        "  ((rest.drop 1).toString.splitOn \"\\\"\").head?\n\n",
        "end Mutate.Tests\n\n",
        "def main : IO Unit := do\n",
        "  let stdin ← IO.getStdin\n",
        "  let stdout ← IO.getStdout\n",
        "  repeat\n",
        "    let line ← stdin.getLine\n",
        "    if line.isEmpty then break\n",
        "    let answer := match Mutate.Tests.named line >>= Mutate.Tests.holds with\n",
        "      | some true => \"{\\\"holds\\\": true}\"\n",
        "      | some false => \"{\\\"holds\\\": false}\"\n",
        "      | none => \"{\\\"unknown\\\": true}\"\n",
        "    stdout.putStrLn answer\n",
        "    stdout.flush\n",
    ));
    (out, cases.into_iter().map(|case| case.name).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13: a `#guard` of a name is a case and one of another term none; a theorem that `decide` proves is one, and one with arguments or that another
    /// tactic proves none; each by its name in its namespaces.
    #[test]
    fn cases_are_the_decided_tests() {
        let text = "import A\n\nnamespace A.B\n\ndef ok : Bool := true\n\n#guard ok\n#guard 1 + 1 == 2\n\ntheorem small : 2 < 3 := by decide\n\ntheorem two (n : Nat) : n = n := rfl\n\ntheorem long :\n    1 = 1 ∧\n    2 = 2 := by\n  decide +kernel\n\ntheorem other : True := by trivial\n\nend A.B\n";
        let module = Module::new("lean/A/BTest.lean", text);
        let cases = cases_of(&module);
        let names: Vec<&str> = cases.iter().map(|case| case.name.as_str()).collect();
        assert_eq!(names, ["A.B.ok", "A.B.small", "A.B.long"]);
        assert_eq!(cases[1].holds, "Mutate.Tests.decides (type_of% @A.B.small)");
        let (lean, names) = program_module(&[&module], &BTreeSet::new());
        assert!(lean.contains("import A.BTest") && lean.contains("| \"A.B.ok\" => some (A.B.ok)"));
        assert_eq!(names.len(), 3);
        let (_, names) = program_module(&[&module], &BTreeSet::from(["A.B.small".to_string()]));
        assert_eq!(names, ["A.B.ok", "A.B.long"]);
        // The program reads the name of a question that `serde_json` writes, without a space, and with one.
        assert!(lean.contains("line.splitOn \"\\\"test\\\":\"") && lean.contains("dropWhile (· == ' ')"));
    }

    /// Only when asked for: `LEAN_WEB_TESTS_OF=<directory> cargo test -p xtask written_for_a_directory -- --ignored` writes the module for the tests of a directory
    /// to `target/lean-web-tests/`, for a look at it.
    #[test]
    #[ignore]
    fn written_for_a_directory() {
        let directory = std::env::var("LEAN_WEB_TESTS_OF").unwrap();
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let mut modules = Vec::new();
        let mut open = vec![root.join(&directory)];
        while let Some(place) = open.pop() {
            for entry in std::fs::read_dir(&place).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    open.push(path);
                } else if path.extension().is_some_and(|own| own == "lean") {
                    let relative = path.strip_prefix(root).unwrap().to_string_lossy().into_owned();
                    modules.push(Module::new(&relative, &std::fs::read_to_string(&path).unwrap()));
                }
            }
        }
        modules.sort_by(|a, b| a.name.cmp(&b.name));
        let (lean, names) = program_module(&modules.iter().collect::<Vec<_>>(), &BTreeSet::new());
        let out = root.join("target/lean-web-tests");
        std::fs::create_dir_all(&out).unwrap();
        std::fs::write(out.join("Tests.lean"), lean).unwrap();
        std::fs::write(out.join(NAMES), names.join("\n") + "\n").unwrap();
    }
}
