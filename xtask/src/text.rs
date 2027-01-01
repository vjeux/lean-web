//! `cargo xtask replay --text`: every declaration checked once more, from a text of it (spec 005 FR3). Stock Lean's `leanexport`
//! writes the declarations of the modules that stock Lean has built, with all that they use down to Lean's own library, and
//! `con-leche`, which comes with stock Lean, checks them from that text and reads nothing else. This file runs the two, and holds what
//! they say to what the text has, and the text to the theorems of the sources: a checker that accepts a text accepts what is in it,
//! and says nothing of what is not.

use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead as _, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context as _, Result, ensure};
use processors::in_parallel_up_to;
use serde_json::Value;

use crate::axioms::{self, Fact};
use crate::cli::Verdict;
use crate::modules::Module;
use crate::repo::Repo;
use crate::stock::{Built, Stock};
use crate::{lean, processes};

/// Where a text is until it is checked: over a gigabyte for all modules.
const TEXTS: &str = "target/replay/text";

/// What a thread of the checker gets, in MiB: twice what it needs, for the text takes 2 GiB beside the threads. With more threads
/// than these it is no faster.
const OF_A_THREAD: u64 = 1_000;
const MOST_THREADS: u64 = 64;

/// What writes the text of a program, and then what checks it, in MiB: 1,835 at most of eleven of them (Jan 1 2027).
const OF_A_PROGRAM: u64 = 2_500;

/// The kinds of declarations, each a line of a text.
const KINDS: [&str; 6] = ["axiom", "def", "inductive", "opaque", "quot", "thm"];

/// What a text has.
#[derive(Debug, Default, PartialEq, Eq)]
struct Text {
    declarations: usize,
    theorems: BTreeSet<String>,
}

/// Read a text. Each name, level, term and declaration is a line, where a name goes on from an earlier one by its number:
/// `{"in":4,"str":{"pre":1,"str":"nil"}}`, and a declaration begins with its kind: `{"thm":{"name":4,…}}`.
fn read(path: &Path) -> Result<Text> {
    let file = fs::File::open(path).with_context(|| format!("reading {}", path.display()))?;
    let mut names = vec![String::new()];
    let mut text = Text::default();
    for line in BufReader::with_capacity(1 << 20, file).lines() {
        let line = line?;
        let kind = line.strip_prefix("{\"").and_then(|rest| rest.split_once('"')).map(|(kind, _)| kind);
        match kind {
            Some("in") => {
                let name = name(&serde_json::from_str(&line)?, &names);
                names.push(name.with_context(|| format!("a text with the name `{line}`"))?);
            }
            Some(kind) if KINDS.contains(&kind) => {
                text.declarations += 1;
                if kind == "thm" {
                    let line: Value = serde_json::from_str(&line)?;
                    let name = number(&line["thm"]["name"]).and_then(|number| names.get(number));
                    text.theorems.insert(name.context("a text with a theorem that has no name")?.clone());
                }
            }
            Some(_) => {}
            None => return Err(anyhow::anyhow!("a text with the line `{line}`")),
        }
    }
    Ok(text)
}

fn number(value: &Value) -> Option<usize> {
    value.as_u64().and_then(|number| usize::try_from(number).ok())
}

/// The name of a line, which is the next one: `EcmaEngine.laws`, `_private.Run.Input.0.found`.
fn name(line: &Value, names: &[String]) -> Option<String> {
    let (part, last) = match (&line["str"], &line["num"]) {
        (Value::Null, part) => (part, part["i"].as_u64()?.to_string()),
        (part, _) => (part, part["str"].as_str()?.to_string()),
    };
    let before = names.get(number(&part["pre"])?)?;
    let name = if before.is_empty() { last } else { format!("{before}.{last}") };
    (number(&line["in"])? == names.len()).then_some(name)
}

/// A name without the marks that Lean prints around a part that is no identifier.
fn plain(name: &str) -> String {
    name.replace(['«', '»'], "")
}

/// The first thing that a program has said.
fn first<'a>(said: impl IntoIterator<Item = &'a str>) -> &'a str {
    said.into_iter().map(str::trim).find(|line| !line.is_empty()).unwrap_or("it says nothing")
}

/// Have a text checked, and say how many declarations were accepted.
fn accepted(checker: &mut Command, text: &Path) -> Result<usize> {
    let done = checker.arg(text).output().context("starting con-leche")?;
    let said = String::from_utf8_lossy(&[done.stdout, done.stderr].concat()).into_owned();
    let lines: Vec<&str> = said.lines().filter(|line| !line.starts_with("con-leche: stats:")).collect();
    let says = first(lines.iter().copied());
    ensure!(done.status.success(), "{says} ({})", processes::ended(done.status));
    let count = |line: &&str| {
        let count = line.strip_prefix("con-leche: accepted ")?;
        count.strip_suffix(" declarations (--verified)")?.parse().ok()
    };
    lines.iter().find_map(count).with_context(|| format!("con-leche does not say what it accepts: {says}"))
}

/// What writes the texts of modules, and what checks them.
struct Texts<'a> {
    repo: &'a Repo,
    stock: &'a Stock,
    /// Where the modules are that stock Lean has built.
    built: &'a Path,
    /// Where the texts go.
    directory: PathBuf,
}

impl Texts<'_> {
    /// Have the declarations of modules written, or of them the named ones, always with all that they use.
    fn write(&self, modules: &[&str], named: Option<&[String]>) -> Result<PathBuf> {
        let path = self.directory.join(format!("{}.ndjson", modules[0]));
        let file = fs::File::create(&path).with_context(|| format!("creating {}", path.display()))?;
        let mut command = self.stock.command(self.repo, &self.stock.program("leanexport"), self.built);
        command.args(modules);
        if let Some(named) = named {
            command.arg("--").args(named);
        }
        let done = command.stdout(file).stderr(Stdio::piped()).output().context("starting leanexport")?;
        let said = String::from_utf8_lossy(&done.stderr);
        ensure!(done.status.success(), "{} ({})", first(said.lines()), processes::ended(done.status));
        // A name that it does not find it leaves out, says so, and ends well.
        ensure!(said.trim().is_empty(), "leanexport: {}", first(said.lines()));
        Ok(path)
    }

    /// What a text has, every declaration of which was accepted.
    fn check(&self, path: &Path) -> Result<Text> {
        let text = read(path)?;
        let mut checker = self.stock.command(self.repo, &self.stock.program("con-leche"), self.built);
        let threads = processes::jobs(OF_A_THREAD).min(MOST_THREADS);
        let accepted = accepted(checker.arg(format!("--jobs={threads}")), path)?;
        let has = text.declarations;
        ensure!(accepted == has, "con-leche accepts {accepted} declarations, and the text has {has}");
        Ok(text)
    }

    /// Write, check and remove a text.
    fn pass(&self, modules: &[&str], named: Option<&[String]>) -> Result<Text> {
        let path = self.write(modules, named)?;
        let text = self.check(&path)?;
        fs::remove_file(&path).with_context(|| format!("removing {}", path.display()))?;
        Ok(text)
    }

    /// Check modules that can be imported together, with every declaration or only with their theorems and what these use: how many
    /// declarations were accepted, and how many theorems of the modules are among them, which has to be all of them.
    fn modules(&self, modules: &[Module], only_theorems: bool) -> Result<(usize, usize)> {
        let (facts, _) = axioms::facts(self.repo, self.stock, self.built, modules)?;
        let theorems = facts.into_iter().filter_map(|fact| match fact {
            Fact::Theorem { name, .. } => Some(name),
            Fact::Wrong { .. } | Fact::Silent { .. } | Fact::Late { .. } | Fact::Made { .. } => None,
        });
        let theorems: Vec<String> = theorems.collect();
        let names: Vec<&str> = modules.iter().map(|module| module.name.as_str()).collect();
        // Of a program it is what it runs, for the libraries that it imports are checked without it.
        let is_program = modules.len() == 1 && axioms::is_program(&modules[0]);
        let main = is_program.then(|| "main".to_string());
        let named: Vec<String> = theorems.iter().cloned().chain(main).collect();
        let mut text = match is_program || only_theorems {
            true if named.is_empty() => Text::default(),
            true => self.pass(&names, Some(&named))?,
            false => self.pass(&names, None)?,
        };
        let left = |text: &Text| -> Vec<String> {
            theorems.iter().filter(|name| !text.theorems.contains(&plain(name))).cloned().collect()
        };
        // Asked for all, it leaves out what a module keeps to itself and does not use.
        let private = left(&text);
        if !private.is_empty() {
            let more = self.pass(&names, Some(&private))?;
            text.declarations += more.declarations;
            text.theorems.extend(more.theorems);
        }
        let missing = left(&text).into_iter().chain(modules.iter().flat_map(|module| not_in(&text, module)));
        let missing: Vec<String> = missing.collect();
        ensure!(missing.is_empty(), "the text does not have the theorem {}", missing[0]);
        Ok((text.declarations, theorems.len()))
    }
}

/// The theorems that the source of a module has and the text has not. The names above are what the build says of itself, and these
/// are read from the source by this program.
fn not_in(text: &Text, module: &Module) -> Vec<String> {
    let theorems = lean::declarations(&module.text).into_iter().filter(|it| it.kind == lean::Kind::Theorem);
    let own = |name: &str| format!("_private.{}.0.{name}", module.name);
    let is_there = |name: &str| text.theorems.contains(name) || text.theorems.contains(&own(name));
    // `theorem $name` is what a macro writes.
    theorems.map(|it| it.name).filter(|name| !name.contains('$') && !is_there(name)).collect()
}

/// Check what stock Lean has built of these modules from a text of it.
pub fn check(repo: &Repo, built: &Built, modules: &[Module], only_theorems: bool) -> Result<Verdict> {
    let texts = Texts { repo, stock: &built.stock, built: &built.directory, directory: repo.path(TEXTS) };
    fs::create_dir_all(&texts.directory)
        .with_context(|| format!("creating {}", texts.directory.display()))?;
    let (mut declarations, mut theorems, mut good) = (0, 0, true);
    let groups = axioms::groups(modules);
    let of_group = |group: &&Vec<&Module>| {
        let own: Vec<Module> = group.iter().map(|module| (*module).clone()).collect();
        texts.modules(&own, only_theorems).map_err(|why| {
            let more = if own.len() > 1 { format!(" and {} more", own.len() - 1) } else { String::new() };
            format!("{}{more}: {why:#}", own[0].name)
        })
    };
    // The text of everything that a build of all libraries has takes its time on many processors, and more than half of the memory. Those of the programs take one each: one after the other they were 200 s of a cycle with nothing beside them (Jan 1 2027).
    let (large, small): (Vec<_>, Vec<_>) = groups.iter().partition(|group| group.len() > 1);
    let (done, largest) = processes::watch(|| {
        let mut done: Vec<Result<(usize, usize), String>> = large.iter().map(of_group).collect();
        done.extend(in_parallel_up_to(processes::jobs(OF_A_PROGRAM) as usize, &small, of_group));
        done
    });
    for one in done {
        match one {
            Ok((all, ours)) => (declarations, theorems) = (declarations + all, theorems + ours),
            Err(why) => {
                println!("replay --text: {why}");
                good = false;
            }
        }
    }
    println!(
        "replay --text: {declarations} declarations accepted in {} texts, with {theorems} theorems written in {} modules",
        groups.len(),
        modules.len()
    );
    if let Some(largest) = largest {
        println!("  memory: {largest}");
    }
    Ok(Verdict::pass_if(good))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;

    /// Modules of a test that stock Lean builds from a source, and their texts.
    struct Place {
        repo: Repo,
        stock: Stock,
        root: PathBuf,
    }

    impl Place {
        fn new(name: &str) -> Place {
            let repo = Repo::find().unwrap();
            let root = std::env::temp_dir().join(format!("lean-web-text-{name}-{}", std::process::id()));
            fs::create_dir_all(&root).unwrap();
            Place { stock: Stock::find(&repo).unwrap(), repo, root }
        }

        fn texts(&self) -> Texts<'_> {
            Texts { repo: &self.repo, stock: &self.stock, built: &self.root, directory: self.root.clone() }
        }

        fn build(&self, module: &str, source: &str) -> Vec<Module> {
            let file = self.root.join(format!("{module}.lean"));
            fs::write(&file, source).unwrap();
            let mut lean = self.stock.command(&self.repo, &self.stock.program("lean"), &self.root);
            lean.arg("--root").arg(&self.root).arg(&file).arg("-o").arg(file.with_extension("olean"));
            repo::output(&mut lean).unwrap();
            vec![Module::new(&format!("lean/{module}.lean"), source)]
        }
    }

    impl Drop for Place {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    const RIGHT: &str = "prelude\ninductive T : Prop where\n  | t\ntheorem right : T := T.t\ntheorem more : T := right\n\
        private theorem hidden : T := T.t\ntheorem «two words» : T := more\n";

    /// spec 005 FR3: every theorem of a module is accepted from its text, one that the module keeps to itself and one with a strange
    /// name too; an axiom that is not allowed is refused, and so is a proof that Lean's kernel was told not to look at.
    #[test]
    fn theorems_are_checked_from_a_text() {
        let place = Place::new("theorems");
        let texts = place.texts();
        let right = place.build("Right", RIGHT);
        // With `T` and its `T.recOn`, and the hidden theorem in a text of its own, where `T` is again.
        assert_eq!(texts.modules(&right, false).unwrap(), (7, 4));
        assert_eq!(texts.modules(&right, true).unwrap(), (5, 4));
        let refused = |module: &str, source: &str| {
            let modules = place.build(module, source);
            [false, true]
                .map(|only_theorems| format!("{:#}", texts.modules(&modules, only_theorems).unwrap_err()))
        };
        for why in refused("Axiom", &format!("{RIGHT}axiom other : T\ntheorem on_other : T := other\n")) {
            assert!(why.contains("non-standard axiom (other)"), "{why}");
        }
        let unchecked = "set_option debug.skipKernelTC true in\ntheorem wrong : 1 = 2 := by decide +kernel\n";
        let modules = place.build("Wrong", unchecked);
        let why = format!("{:#}", texts.modules(&modules, true).unwrap_err());
        assert!(why.contains("con-leche: ") && why.contains("wrong"), "{why}");
        // A program is checked by what it runs.
        let program = place.build("Program", "theorem one : 1 = 1 := rfl\ndef main : IO Unit := pure ()\n");
        let (declarations, theorems) = texts.modules(&program, false).unwrap();
        assert!(theorems == 1 && (10..5_000).contains(&declarations), "{declarations}");
        // What the source has is asked for as well: here the build is of another source.
        let more =
            Module::new("lean/Right.lean", &format!("{RIGHT}namespace N\ntheorem gone : T := T.t\nend N\n"));
        let why = texts.modules(&[more], false).unwrap_err().to_string();
        assert_eq!(why, "the text does not have the theorem N.gone");
    }

    /// spec 005 FR3: what is accepted is held to what the text has, and the text to the theorems that there are: a text from which
    /// something is gone is refused by the checker or by what is counted.
    #[test]
    fn a_text_that_lacks_something_is_refused() {
        let place = Place::new("lacks");
        let texts = place.texts();
        let modules = place.build("Right", RIGHT);
        let path = texts.write(&["Right"], None).unwrap();
        let whole = fs::read_to_string(&path).unwrap();
        let has = texts.check(&path).unwrap();
        assert_eq!((has.declarations, has.theorems.len()), (5, 3));
        assert!(
            has.theorems.contains("two words") && !has.theorems.contains("_private.Right.0.hidden"),
            "{has:?}"
        );
        let check = |text: String| {
            fs::write(&path, text).unwrap();
            texts.check(&path)
        };
        // A theorem that another one uses.
        let line = whole.lines().find(|line| line.starts_with("{\"thm\"")).unwrap();
        let why = format!("{:#}", check(whole.replace(&format!("{line}\n"), "")).unwrap_err());
        assert!(why.starts_with("con-leche: "), "{why}");
        // The checker accepts a text of nothing, in which no theorem is.
        assert_eq!(check(whole.lines().next().unwrap().to_string()).unwrap(), Text::default());
        assert!(check("not a text\n".to_string()).is_err());
        let gone = texts.pass(&["Right"], Some(&["nobody".to_string()])).unwrap_err().to_string();
        assert!(gone.contains("nobody not found"), "{gone}");
        assert_eq!(modules.len(), 1);
    }
}
