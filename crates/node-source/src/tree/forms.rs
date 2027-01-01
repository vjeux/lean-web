//! Small functions of C++, each for one form of the language, as a module of Lean with calls of them (spec 021 FR25): a file of `tests/forms`, and beside it the calls, one on each line with what the
//! compiled program gives, `bit_field 9 = 109`. An answer that is a `double` or a `float` is there by the bits of the `double`, `d4715268809856909312`; `undefined` is a call that C++ gives no meaning; and
//! `not yet` behind an answer says that the generator does not know the form, so that the call has to stop as missing.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::io::Read;
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use generated::Files;
use processors::in_parallel;

use super::json::Tree;
use super::lean::asking;
use super::lower::{Lowering, returned};
use super::program::{Program, Ty};
use super::{expr, lean, pieces, variables};
use crate::owners::Whose;

/// A number of a call as it is written: `-3`, `0x18p-1`, `d2.5`, `1/3`, `a`.
fn given(word: &str, ty: &Ty) -> Result<String> {
    Ok(match ty {
        Ty::Double | Ty::Single => {
            let word = word.trim_start_matches('d').trim_end_matches('f');
            let x = if let Some(hex) = word.strip_prefix("0x") {
                let (n, p) = hex.split_once('p').unwrap_or((hex, "0"));
                i64::from_str_radix(n, 16)? as f64 * 2f64.powi(p.parse()?)
            } else if let Some((a, b)) = word.split_once('/') {
                a.parse::<f64>()? / b.parse::<f64>()?
            } else {
                word.parse().with_context(|| format!("the number `{word}`"))?
            };
            match ty {
                Ty::Double => format!("(show Double from EcmaEngine.Binary64.ofBits {})", x.to_bits()),
                _ => format!("(Single.ofBits {})", (x as f32).to_bits()),
            }
        }
        Ty::Whole("Int8") if word.parse::<i64>().is_err() => {
            format!("({} : Int8)", word.bytes().next().context("a character")? as i8)
        }
        _ => expr::literal(word, ty)?,
    })
}

/// What a call has to give, as `Node.Cpp.given` says it; nothing where nobody has said it.
pub fn wanted(answer: &str) -> String {
    let answer = answer.trim();
    if answer.ends_with("not yet") {
        return "missing".to_string();
    }
    match answer.strip_prefix('d') {
        Some(bits) => format!("1 {bits}"),
        None if answer.is_empty() || ["undefined", "unsupported"].contains(&answer) => answer.to_string(),
        None => format!("0 {answer}"),
    }
}

/// The module, and why a function stops, by its name.
pub fn module(tree: impl Read, calls: &str, name: &str) -> Result<(String, BTreeMap<String, String>)> {
    let tree = Tree::read_all(std::iter::once(Ok(tree)))?;
    let mut l = Lowering::of(Program::of(&tree));
    l.has_through = true;
    (l.hands, l.p.has_streams) = (Some(std::rc::Rc::new(super::hand::Hands::read()?)), true);
    let named =
        l.p.defined
            .values()
            .filter_map(|id| Some((l.p.qualified.get(id)?.strip_prefix("sample::")?.to_string(), *id)));
    let by_name: BTreeMap<String, u32> = named.collect();
    let mut asked = Vec::new();
    for call in calls.lines().filter(|call| !call.trim().is_empty()) {
        let (call, answer) = call.split_once(" = ").unwrap_or((call, ""));
        let mut words = call.split_whitespace();
        let own = words.next().context("a call")?;
        let id = *by_name.get(own).with_context(|| format!("`{own}` is not in the file"))?;
        let (f, _) = l.function(id).context("a function")?;
        let n = l.p.node(id);
        let params = n.inner.iter().filter(|c| l.p.node(**c).kind == "ParmVarDecl");
        let params: Vec<Ty> = params.map(|c| l.p.ty(l.p.node(*c).whole_type(), *c)).collect::<Result<_>>()?;
        let mut args = String::new();
        for (word, ty) in words.zip(&params) {
            write!(args, " {}", given(word, ty)?)?;
        }
        let shown = match returned(&l.p, n, id)?.0 {
            Ty::Double | Ty::Single => "shownDouble",
            Ty::Whole(_) => "shown",
            other => bail!("`{own}` gives {other:?}"),
        };
        asked.push((
            call.trim().to_string(),
            format!("{shown} (← {f}\u{ab}{f}\u{bb}{args})"),
            wanted(answer),
        ));
    }
    let begun = l.finish()?;
    let all = pieces::of(std::mem::take(&mut l.done));
    let all = super::circles::cut(&mut l, all);
    let sizes = l.cells()?;
    let (tables, variables) = variables(&mut l)?;
    let numbers = super::enumerators(&l)?;
    let asks = asking(&all);
    anyhow::ensure!(asks.outside.is_empty(), "small functions ask for nothing from elsewhere");
    let with_asks = |text: &str| -> String {
        text.split('\u{ab}')
            .enumerate()
            .map(|(i, part)| match part.split_once('\u{bb}') {
                Some((f, rest)) if i > 0 => format!("{}{rest}", asks.given(f)),
                _ => part.to_string(),
            })
            .collect()
    };
    let (before, behind) = super::through(&l, &asks);
    let functions: String =
        lean::modules(all, |_| String::new(), usize::MAX).into_iter().map(|(_, _, text)| text).collect();
    let mut out = format!(
        "import Node.Cpp.Std.All\n\nset_option linter.all false\nset_option maxRecDepth 100000\n\nnamespace {name}\n\n{ALONE}{sizes}{tables}{variables}{numbers}{before}{functions}{behind}"
    );
    writeln!(out, "/-- What is done before `main`. -/\ndef begin : M Unit := do")?;
    begun.iter().for_each(|(_, f)| writeln!(out, "  {f}{}", asks.given(f)).unwrap());
    writeln!(
        out,
        "  pure ()\n\n/-- The calls, each with what the compiled program gives. -/\ndef calls : List (String × M String × String) := ["
    )?;
    for (i, (call, text, wanted)) in asked.iter().enumerate() {
        let end = if i + 1 == asked.len() { "]" } else { "," };
        writeln!(out, "  ({call:?}, do return {}, {wanted:?}){end}", with_asks(text))?;
    }
    writeln!(out, "\nend {name}")?;
    Ok((out, l.refused))
}

/// What a test opens: nothing is around its program.
const ALONE: &str = "open Node.Cpp\n\nlocal instance : Surroundings := alone\n\n";

/// The files of `tests/forms` that ask nothing of C++'s library but what every file has.
const TESTS: &[&str] =
    &["forms", "numbers", "printing", "read-1", "read-2", "read-3", "read-4", "read-5", "tables"];

/// Where their modules are.
pub const DIRECTORY: &str = "lean/Node/Cpp/Forms";

/// The directories of `tests/joined`, each a program of two files that a linker joins: what one file has and the other asks for, and what each has for itself under the same name. One of them has functions that
/// are refused, by the linker's names in `refused.txt`: a call of these stops, and that answer is not the compiler's.
const JOINED: &[&str] = &["shared", "circles", "refused", "library"];

/// The modules of the programs of two files, by their paths in `DIRECTORY`.
pub fn joined<T: Read>(programs: &Path, tree: impl Fn(&Path) -> Result<T> + Sync) -> Result<Files> {
    let one = |name: &&str| -> Result<(String, String)> {
        let own = programs.join(name);
        let calls = std::fs::read_to_string(own.join("calls.txt"))
            .with_context(|| format!("reading the calls of {name}"))?;
        // The linker's names of what is refused, in a program that has something of it.
        let refused = own.join("refused.txt");
        let refused = if refused.is_file() { std::fs::read_to_string(refused)? } else { String::new() };
        let refused: BTreeSet<String> = refused.lines().map(str::to_string).collect();
        let parts = ["one.cc", "two.cc"].map(|file| {
            super::linked::part(tree(&own.join(file))?, file, None, &refused)
                .with_context(|| format!("reading {name}/{file}"))
        });
        let parts = parts.into_iter().collect::<Result<Vec<_>>>()?;
        if let Some((of, why)) = parts.iter().flat_map(|part| &part.refused).next() {
            bail!("{name}: `{of}` is not read whole: {why}");
        }
        let owner = |name: &str| {
            ensure!(refused.contains(name), "`{name}` is in none of its files");
            Ok(Whose::Refused)
        };
        let whole = super::linked::link(parts, owner, &[], &[])?;
        // Only a call through a pointer can lead elsewhere, and there is nobody here that a pointer could be from.
        let mut others = Vec::new();
        for ((_, name), of) in &whole.outside {
            let any = " _".repeat(of.types.len());
            others.push(format!("{name} := fun{any} => missing \"a function of others\""));
        }
        let others = match others.is_empty() {
            true => "{}".to_string(),
            false => format!("{{ {} := {{ {} }} }}", super::linked::GIVEN, others.join(", ")),
        };
        let title = format!("Joined{}{}", name[..1].to_uppercase(), &name[1..]);
        let text = whole.in_one(&calls)?;
        let module = format!(
            "import Node.Cpp.Std.All\n\n/-! `crates/node-source/tests/joined/{name}`, two files as one program, as `cargo run -p node-source -- forms` makes it: change these files or the calls, and run this. -/\n\nset_option linter.all false\nset_option maxRecDepth 100000\n\nnamespace Node.Cpp.Forms.{title}Test\n\n{ALONE}{text}\n/-- What a call through a pointer does that leads to none of the program's own functions. -/\ndef others : Outside := {others}\n\n/-- spec 021 FR25: each call gives what the program gives that g++ makes of the two files. -/\ndef are_as_compiled : Bool := (calls others).all fun (_, call, wanted) => given variables (begin_ others) call == wanted\n\n#guard are_as_compiled\n\nend Node.Cpp.Forms.{title}Test\n"
        );
        Ok((format!("{title}Test.lean"), module))
    };
    in_parallel(JOINED, one).into_iter().collect()
}

/// The modules of these files, by their paths in `DIRECTORY`: tests, each of which holds its calls to the compiled program. `tree` gives clang's tree of a file.
pub fn tests<T: Read>(files: &Path, tree: impl Fn(&Path) -> Result<T> + Sync) -> Result<Files> {
    let one = |name: &&str| -> Result<(String, String)> {
        let calls = std::fs::read_to_string(files.join(format!("{name}.txt")))
            .with_context(|| format!("reading the calls of {name}"))?;
        let title: String = name.split('-').map(|w| w[..1].to_uppercase() + &w[1..]).collect();
        let module_name = format!("Node.Cpp.Forms.{title}Test");
        let (text, _) = module(tree(&files.join(format!("{name}.cc")))?, &calls, &module_name)
            .with_context(|| format!("reading {name}.cc"))?;
        let end = format!("\nend {module_name}\n");
        let body = text.strip_suffix(&end).context("the end of a module")?;
        let head = format!(
            "/-! `crates/node-source/tests/forms/{name}.cc`, as `cargo run -p node-source -- forms` makes it: change that file or its calls, and run this. -/\n\nset_option linter.all false"
        );
        let body = body.replacen("set_option linter.all false", &head, 1);
        let holds = "\n/-- spec 021 FR25: each call gives what the program gives that clang makes of the file. -/\ndef are_as_compiled : Bool := calls.all fun (_, call, wanted) => given variables begin call == wanted\n\n#guard are_as_compiled\n";
        Ok((format!("{title}Test.lean"), format!("{body}{holds}{end}")))
    };
    let all = in_parallel(TESTS, one);
    all.into_iter().collect()
}
