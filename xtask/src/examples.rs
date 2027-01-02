//! `cargo xtask examples`: the examples of texts, written before their Lean (spec 006 FR17). `spec-data/<text>/<version>/examples.txt` has them, `conformance::examples` says its form, and the suite
//! `<sub-project>/examples` runs them all in every landing that reaches it. This command asks the program that a sub-project names for the answers, and shows what a text has.

use std::collections::BTreeSet;
use std::path::PathBuf;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::examples::{self, Examples, FILE, Of, TEXT};
use conformance::grouped;
use versions::{DEFAULT_SET, Versions};

use crate::cli::{Args, Verdict};
use crate::coverage::{Listed, State, Texts};
use crate::layout::{self, Crate};
use crate::programs;
use crate::repo::{self, Repo};
use crate::tree::{self, Finding, Tree};

/// What an engine or a program does otherwise than its text (spec 004 FR26).
const DISAGREEMENTS: &str = "docs/disagreements.md";

/// `cargo xtask examples [--ask] <text>`.
pub fn examples(repo: &Repo, args: &Args) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let [name] = &args.positional[..] else { bail!("which text?") };
    let versions = Versions::load(&repo.root)?;
    let version = versions.set(DEFAULT_SET)?.version(name)?.to_string();
    let texts = Texts::of(repo)?;
    let part = texts.parts().remove(name).with_context(|| format!("no text is called `{name}`"))?;
    let path = format!("{part}spec-data/{name}/{version}/{FILE}");
    let file = repo.path(&path);
    ensure!(
        file.is_file(),
        "{path} is not there: write a sentence by its name in `cargo xtask coverage --sentences {name}`, and under it, 2 spaces behind, an input on either side of the place where the answer \
         changes, each as the program of that part reads it"
    );
    if args.flag("ask") {
        ask(repo, &tree, &versions, &part, std::slice::from_ref(&file))?;
    }
    let text = std::fs::read_to_string(&file).with_context(|| format!("reading {path}"))?;
    let read = Examples::read(&text).with_context(|| path.clone())?;
    let mut wrong: Vec<Finding> = read.wrong().into_iter().map(|why| Finding::new(&path, 0, why)).collect();
    // Each stands at a sentence that is there, and those that say what must be and have neither examples nor a line are told.
    let units = texts.units(repo, &|text, _| text == name)?;
    let named = |unit: &Listed| unit.unit.replace(' ', "_");
    let names: BTreeSet<String> = units.iter().map(named).collect();
    let gone = read.sentences.iter().filter(|(_, sentence, _)| !names.contains(sentence));
    wrong.extend(
        gone.map(|(_, sentence, _)| Finding::new(&path, 0, format!("{name} has no sentence `{sentence}`"))),
    );
    // What a program does otherwise than the text is a disagreement like any other, with its row there.
    let page = tree.files.get(DISAGREEMENTS).map_or("", String::as_str);
    let is_told = |case: &str| page.lines().any(|line| line.contains(&format!("`{case}`")));
    for (example, who) in read.others(&examples::is_same) {
        let case = format!("{name}/{example}");
        if !is_told(&case) {
            let why = format!(
                "{who} says something else than the text at `{case}`: that has its row in {DISAGREEMENTS}, with this name"
            );
            wrong.push(Finding::new(&path, 0, why));
        }
    }
    let verdict = tree::report("examples", &mut wrong);
    let of = |is_one: &dyn Fn(&Of) -> bool| read.sentences.iter().filter(|(.., of)| is_one(of)).count();
    let by_text =
        read.all().filter(|(_, example)| example.right().is_some_and(|(who, _)| who == TEXT)).count();
    let has: BTreeSet<&str> = read.sentences.iter().map(|(_, sentence, _)| sentence.as_str()).collect();
    let is_open =
        |unit: &&Listed| !matches!(unit.state, State::LeftOut(_)) && !has.contains(named(unit).as_str());
    println!(
        "{name}: {} sentences have {} examples, {} of them with the text's own answer; {} can have none; {} other units have neither",
        grouped(of(&|of| matches!(of, Of::Examples(_)))),
        grouped(read.all().count()),
        grouped(by_text),
        grouped(of(&|of| matches!(of, Of::None(_)))),
        grouped(units.iter().filter(is_open).count()),
    );
    Ok(verdict)
}

/// Have the program of a part asked, which writes what it says into these files.
fn ask(repo: &Repo, tree: &Tree, versions: &Versions, part: &str, files: &[PathBuf]) -> Result<()> {
    let of_part = |own: &Crate| layout::folder(own.sub_project) == part && own.metadata.examples.is_some();
    let all: Vec<Crate> = layout::crates(tree)?.into_iter().filter(of_part).collect();
    let [Crate { name, metadata, .. }] = &all[..] else {
        bail!("{} crates of {part} say whom to ask for examples, `[package.metadata.examples]`", all.len())
    };
    let inputs = metadata.examples.as_ref().map(|own| &own.inputs[..]).unwrap_or_default();
    let input = inputs.first().with_context(|| format!("{name} names no input whose program is asked"))?;
    let mut command = repo::cargo(repo);
    command.args(programs::run_of(name)).args(["examples", "ask"]);
    command.arg(versions.set(DEFAULT_SET)?.directory(input)?).args(files);
    let status = command.status().context("running cargo")?;
    ensure!(status.success(), "{name} could not ask ({status})");
    Ok(())
}
