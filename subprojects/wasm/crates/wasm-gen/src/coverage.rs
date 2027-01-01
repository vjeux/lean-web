//! `wasm-gen coverage`: the units that the text has, and what holds back each that is not in the library yet (spec 004 FR25).
//!
//! Every unit comes from the text, and what a definition of the source waits for from what `gen` writes. Each paragraph of the
//! document is in one place:
//!
//! - what shows definitions of the source (`$${rule: …}`) is the source's, whose definitions are units; those that only show how the
//!   document writes its notation are none;
//! - an operation of the embedding interface, a function of the chapter on numerics, and a rule of the appendix on soundness are a unit
//!   each, with all that their section says;
//! - so are other formulas, productions, tables and lists of steps, the functions and types of the validation algorithm, the limits
//!   of implementations, the profiles, the theorems and the three indices;
//! - the formula of a function that the source leaves to the document belongs to the source's unit, which waits for it: that of
//!   `\fcopysign_N` is what `$fcopysign_` waits for. The section with its title is a unit too, for what its words say beside the formula;
//! - a paragraph that says what must be is a unit, and every other one is prose that somebody has to look at, notes too.
//!
//! What makes a unit of the document true here is its mark (`marks.rs`).
//!
//! The JavaScript API and the Web API are in the same repository, and are texts of their own.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use spectec::il::*;

use crate::lean::{Generated, Status};
use crate::source::Source;
use wasm_texts::rst::{Block, Of, is_step, plain, sections};

const DOCUMENT: &str = "document/core";
const CHAPTERS: &[&str] = &["intro", "syntax", "valid", "exec", "binary", "text", "appendix"];

/// The document about metadata of code beside it, whose pages are read as a chapter.
const METADATA: (&str, &str) = ("metadata", "document/metadata/code");

const SENTENCE: &str = "a sentence that says what must be";
/// A paragraph where no word says that it asks for something.
const UNREAD: &str = "somebody to look at it";
const WRITTEN: &str = "the formulas, tables and productions that the document writes itself";
/// The source has a definition too, and nobody has held the two to each other.
const BESIDE: &str = "a comparison with the definition that the source has too";
/// The generator reads the formula, and nobody has held the words beside it to that.
const WORDS: &str = "a comparison of its words with the formula";
const CUSTOM: &str = "the custom sections and annotations";

pub struct Unit {
    pub name: String,
    pub kind: &'static str,
    pub waits: Option<&'static str>,
    /// Why there is nothing to do, where a mark says so and a second agent has read that.
    pub excluded: Option<&'static str>,
    pub uses: Vec<String>,
    /// The words of the document, and none for a definition of the source.
    pub says: String,
}

/// The files that are read, by their paths in the text, each with how many units are from it.
pub type Read = BTreeMap<String, usize>;

/// The units of the text, and the files that they are from. `corrected` is the source that `gen` writes in Lean, and `generated` what it
/// writes.
pub fn units(
    source: &Source,
    corrected: &Source,
    generated: &Generated,
    directory: &Path,
) -> Result<(Vec<Unit>, Read)> {
    let mut read: Read =
        source.files.0.iter().filter(|name| !name.is_empty()).map(|name| (name.clone(), 0)).collect();
    let mut out = definitions(source, corrected, generated, &mut read)?;
    let functions = Functions::of(source, directory)?;
    let chapters = CHAPTERS.iter().map(|chapter| (*chapter, format!("{DOCUMENT}/{chapter}")));
    for (chapter, place) in chapters.chain([(METADATA.0, METADATA.1.to_string())]) {
        let folder = directory.join(&place);
        let entries = fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))?;
        let mut names = Vec::new();
        for entry in entries {
            let name = entry?.file_name().to_string_lossy().into_owned();
            // The document's own tool makes the index of instructions, which is a program there.
            let is_text = name.ends_with(".rst") || name.starts_with("index-");
            // The first page of a chapter only lists the others.
            let is_text = is_text && name != "index.rst";
            names.extend(
                name.rsplit_once('.').filter(|_| is_text).map(|(stem, _)| (stem.to_string(), name.clone())),
            );
        }
        names.sort_unstable();
        ensure!(!names.is_empty(), "no text in {}", folder.display());
        for (name, own) in &names {
            let file = folder.join(own);
            let text = fs::read_to_string(&file)?;
            let of_page = document(&format!("{chapter}/{name}"), &text, &functions);
            let of_page = of_page.with_context(|| format!("in {}", file.display()))?;
            read.insert(format!("{place}/{own}"), of_page.len());
            out.extend(of_page);
        }
    }
    let mut seen = BTreeSet::new();
    match out.iter().find(|unit| !seen.insert(&unit.name)) {
        Some(twice) => bail!("two units have the name {}", twice.name),
        None => Ok((out, read)),
    }
}

// The source.

/// Each definition by its name, which has a `$` if it is a function.
fn definitions(
    source: &Source,
    corrected: &Source,
    generated: &Generated,
    read: &mut Read,
) -> Result<Vec<Unit>> {
    ensure!(generated.errors.is_empty(), "the generator stops: {}", generated.errors.join("; "));
    let waits = |status: &Status| match status {
        Status::Generated(_) | Status::Replaced(_) => Some(None),
        Status::NotYet(what) => Some(Some(*what)),
        // It shows how the document writes something, and defines nothing.
        Status::LeftOut(_) => None,
    };
    let mut out = Vec::new();
    for d in members(source) {
        let (x, kind) = match &d.it {
            TypD(x, ..) => (x, "structure"),
            RelD(x, ..) => (x, "definition"),
            DecD(x, ..) => (x, "algorithm"),
            GramD(x, ..) => (x, "production"),
            HintD(..) | RecD(_) => continue,
        };
        // What the text defines, and what became of it: a function that the source leaves to the document has its clauses only there.
        let is_same = |other: &&Def| {
            std::mem::discriminant(&other.it) == std::mem::discriminant(&d.it)
                && defines(other) == Some(&x.it)
        };
        let status = generated.all.iter().find(|(name, ..)| *name == x.it).map(|(.., status)| status);
        let (Some(status), Some(correct)) = (status, members(corrected).find(is_same)) else {
            bail!("the generator does not have {}", x.it)
        };
        let Some(waits) = waits(status) else { continue };
        *read.entry(source.files.0[usize::from(d.at.left.file)].clone()).or_default() += 1;
        let name = if matches!(d.it, DecD(..)) { format!("${}", x.it) } else { x.it.to_string() };
        out.push(Unit { name, kind, waits, excluded: None, uses: used(correct), says: String::new() });
    }
    // What defines nothing is no unit, so nothing needs it.
    let names: BTreeSet<String> = out.iter().map(|unit| unit.name.clone()).collect();
    out.iter_mut().for_each(|unit| unit.uses.retain(|name| names.contains(name) && *name != unit.name));
    Ok(out)
}

/// The definitions, those that need each other one by one.
fn members(source: &Source) -> impl Iterator<Item = &Def> {
    source
        .defs
        .iter()
        .flat_map(|d| if let RecD(ds) = &d.it { ds.as_slice() } else { std::slice::from_ref(d) })
}

fn defines(d: &Def) -> Option<&Name> {
    match &d.it {
        TypD(x, ..) | RelD(x, ..) | DecD(x, ..) | GramD(x, ..) => Some(&x.it),
        HintD(..) | RecD(_) => None,
    }
}

fn used(d: &Def) -> Vec<String> {
    let all = free_def(d);
    let functions = all.def.iter().map(|x| format!("${x}"));
    let others = [&all.typ, &all.rel, &all.gram].into_iter().flatten().map(|x| x.to_string());
    let mut out: Vec<String> = functions.chain(others).collect();
    out.sort_unstable();
    out
}

// The document.

/// Whether a paragraph says what must be.
fn is_requirement(text: &str) -> bool {
    let words: Vec<String> =
        text.split(|c: char| !c.is_alphabetic()).filter(|w| !w.is_empty()).map(str::to_lowercase).collect();
    words.iter().any(|w| ["must", "shall", "required", "cannot"].contains(&w.as_str()))
        || words.windows(2).any(|two| two[0] == "not" && two[1] == "allowed")
}

/// What is between `{` and `}` after `sign`.
fn argument<'t>(text: &'t str, sign: &str) -> Option<&'t str> {
    Some(text.split_once(sign)?.1.split_once('}')?.0)
}

/// The function that a formula or a title starts with: `iadd` of `\iadd_N(i_1, i_2)`, and `rectify` of `\F{rectify}(z)`.
fn function(text: &str) -> Option<&str> {
    let text = text.trim_start().trim_start_matches(":math:`").strip_prefix('\\')?;
    let text = text.strip_prefix("F{").or(text.strip_prefix("X{")).unwrap_or(text);
    let end = text.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(text.len());
    Some(&text[..end]).filter(|name| !name.is_empty())
}

/// The functions of the source, by the names that the document can have for them: whether the source defines them itself, or leaves
/// them to the document.
#[derive(Default)]
struct Functions(BTreeMap<String, bool>);

impl Functions {
    fn of(source: &Source, directory: &Path) -> Result<Functions> {
        let mut own: BTreeMap<String, bool> = BTreeMap::new();
        for d in members(source) {
            if let DecD(x, _, _, clauses) = &d.it {
                own.insert(x.it.to_string(), !clauses.is_empty());
            }
        }
        let mut out = Functions::default();
        for name in source.files.0.iter().filter(|name| !name.is_empty()) {
            let path = directory.join(name);
            out.read(
                &own,
                &fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?,
            );
        }
        Ok(out)
    }

    /// A function can be shown under another name: `def $ibits_(N, iN(N)) : bit* hint(show $bits_($IN(%),%))`.
    fn read(&mut self, own: &BTreeMap<String, bool>, text: &str) {
        let word =
            |s: &str| s.split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap_or(s).to_string();
        for line in text.lines().filter_map(|line| line.strip_prefix("def $")) {
            let name = word(line);
            let Some(is_own) = own.get(&name) else { continue };
            let shown = line.split_once("hint(show $").map(|(_, shown)| word(shown));
            for name in shown.into_iter().chain([name]) {
                *self.0.entry(Functions::key(&name)).or_insert(true) &= is_own;
            }
        }
    }

    fn key(name: &str) -> String {
        name.chars().filter(|c| c.is_ascii_alphanumeric()).map(|c| c.to_ascii_lowercase()).collect()
    }

    /// Whether the source defines the function itself; none if it does not have it. The document has one for each sign, `idivu` and
    /// `idivs`, and writes a width in a name, `iextendMs`.
    fn is_own(&self, name: &str) -> Option<bool> {
        let is_word = name.starts_with(|c: char| c.is_ascii_lowercase());
        let end = name.find(|c: char| is_word && c.is_ascii_uppercase()).unwrap_or(name.len());
        let key = Functions::key(&name[..end]);
        let without_sign = key.strip_suffix(['u', 's']);
        [Some(key.as_str()), without_sign].into_iter().flatten().find_map(|key| self.0.get(key).copied())
    }

    /// What a definition of these functions waits for in the document. None if the source leaves one of them to it: then the source's
    /// unit waits for this, and for what else is defined beside it.
    fn waits(&self, names: &[&str]) -> Option<&'static str> {
        let all: Vec<Option<bool>> = names.iter().map(|name| self.is_own(name)).collect();
        if all.contains(&Some(false)) {
            None
        } else if !all.is_empty() && all.iter().all(Option::is_some) {
            Some(BESIDE)
        } else {
            Some(WRITTEN)
        }
    }
}

/// The functions that a formula defines.
fn defined(formula: &str) -> Vec<&str> {
    let left = |line: &'_ str| line.find("&=&").or_else(|| line.find(" = "));
    let mut out: Vec<&str> = formula.lines().filter_map(|line| function(&line[..left(line)?])).collect();
    out.sort_unstable();
    out.dedup();
    out
}

fn document(file: &str, text: &str, functions: &Functions) -> Result<Vec<Unit>> {
    let mut out = Vec::new();
    let mut add = |name: String, kind: &'static str, waits: &'static str, says: &str| {
        let says = says.to_string();
        let name = format!("{file}: {name}");
        out.push(Unit { name, kind, waits: Some(waits), excluded: None, uses: vec![], says });
    };
    let name = file.rsplit('/').next().unwrap_or(file);
    if name.starts_with("index-") {
        // Tables are units as a whole.
        add("the index".into(), "table", "the indices of the document", text);
        return Ok(out);
    }
    for section in sections(text)? {
        let path = &section.path;
        let of = |of: Of| section.blocks.iter().filter(move |b| b.of == of);
        // What the section as a whole defines, with everything in it but notes.
        let is_whole = if name == "embedding" && section.title.contains("\\F{") {
            let operation = argument(&section.title, "\\F{").unwrap_or_default().replace("\\_", "_");
            add(operation, "algorithm", "the embedding interface", &section.says());
            true
        } else if of(Of::Formula).any(|b| b.text.contains("\\frac")) {
            add(path.clone(), "definition", "the rules that the document writes itself", &section.says());
            true
        } else if let Some(f) =
            function(&section.title).filter(|_| name == "numerics" && section.title.contains('('))
        {
            add(path.clone(), "algorithm", functions.waits(&[f]).unwrap_or(WORDS), &section.says());
            true
        } else {
            false
        };
        if name == "profiles" && section.title.contains(" Profile (") {
            let (profile, _) = section.title.split_once(" (").unwrap_or((&section.title, ""));
            add(profile.to_string(), "definition", "the profiles of the specification", &section.says());
        }
        // Only the chapter on execution has steps; elsewhere a list with numbers is text like any other.
        let has_steps = name == "instructions" && file.starts_with("exec/");
        if !is_whole && has_steps && of(Of::Text).any(|b| is_step(&b.text)) {
            let steps = "the steps that the document writes itself";
            add(format!("{path}, the steps"), "algorithm", steps, &section.says());
        }
        let (mut paragraphs, mut formulas, mut tables, mut programs, mut in_steps) = (0, 0, 0, 0, false);
        for Block { of, indent, text } in &section.blocks {
            match of {
                Of::Quotes => {}
                Of::Aside => {
                    paragraphs += 1;
                    add(format!("{path}, paragraph {paragraphs}, a note"), "prose", UNREAD, text);
                }
                _ if is_whole => {}
                // An example, or what is said to come out of one.
                Of::Program if name != "algorithm" => {
                    programs += 1;
                    add(format!("{path}, example {programs}"), "data", "examples and test vectors", text);
                }
                Of::Program => {
                    for line in text.lines().map(str::trim) {
                        for (word, kind) in
                            [("func ", "algorithm"), ("type ", "structure"), ("var ", "structure")]
                        {
                            // Two functions can have one name, with other parameters. Some are declared and not defined.
                            if let Some(rest) = line.strip_prefix(word) {
                                let name = rest.split('=').next().unwrap_or(rest).trim_end();
                                add(name.to_string(), kind, "the validation algorithm of the appendix", text);
                            }
                        }
                    }
                }
                Of::Table => {
                    tables += 1;
                    add(format!("{path}, table {tables}"), "table", WRITTEN, text);
                }
                Of::Formula => {
                    let productions: Vec<&str> =
                        text.lines().filter_map(|line| argument(line, "\\production{")).collect();
                    let waits = if name == "custom" { CUSTOM } else { WRITTEN };
                    productions
                        .iter()
                        .for_each(|production| add(production.to_string(), "production", waits, text));
                    if productions.is_empty() {
                        formulas += 1;
                        if let Some(waits) = functions.waits(&defined(text)) {
                            add(format!("{path}, formula {formulas}"), "definition", waits, text);
                        }
                    }
                }
                Of::Text => {
                    in_steps = has_steps && (is_step(text) || in_steps && *indent > 0);
                    if in_steps {
                        continue;
                    }
                    let theorem = text.trim_start().strip_prefix("**").and_then(|p| p.split_once(".**"));
                    if let Some((theorem, _)) = theorem {
                        add(theorem.to_string(), "requirement", "the theorems of the appendix", text);
                        continue;
                    }
                    if name == "implementation" && text.starts_with("* ") {
                        for limit in text.split("\n* ") {
                            let limit = plain(limit.trim_start_matches("* "));
                            let name = format!("{path}: {limit}");
                            add(name, "requirement", "the limits of implementations", &limit);
                        }
                        continue;
                    }
                    paragraphs += 1;
                    let what = format!("{path}, paragraph {paragraphs}");
                    if name != "changes" && is_requirement(text) {
                        add(what, "requirement", SENTENCE, text);
                    } else {
                        add(what, "prose", UNREAD, text);
                    }
                }
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The units of a page, where the source defines `$iadd_` and leaves `$fabs_` and `$ibits_`, which it shows as `$bits_`, to it.
    fn units_of(file: &str, text: &str) -> Vec<String> {
        let mut functions = Functions::default();
        let own = [("iadd_".to_string(), true), ("fabs_".to_string(), false), ("ibits_".to_string(), false)];
        functions.read(
            &own.into(),
            "def $iadd_(N, n, n) : n\ndef $fabs_(N, n) : n\ndef $ibits_(N, n) : n hint(show $bits_($IN(%),%))\n",
        );
        let units = document(file, text, &functions).unwrap();
        units.iter().map(|u| format!("{} | {} | {}", u.name, u.kind, u.waits.unwrap_or("-"))).collect()
    }

    /// spec 004 FR25, spec 016 FR1: every paragraph is what its words say, or prose that nobody has looked at; places that show the
    /// source, comments and entries of the index are nothing of their own.
    #[test]
    fn each_paragraph_is_in_one_place() {
        let text = "
.. index:: module
   pair: a; b
.. _syntax-module:

Modules
-------

An implementation must do *this*.

It can do that. [#f]_

.. note::
   It must not be counted.

   Nor this.

Imports
~~~~~~~

$${syntax: import}

.. [#f] As it likes.
   And more.

.. old
   A comment, which must not be read.

Each :ref:`type <syntax-type>` stays. It cannot change,
nor can its name.
";
        assert_eq!(
            units_of("syntax/modules", text),
            [
                "syntax/modules: Modules, paragraph 1 | requirement | a sentence that says what must be",
                "syntax/modules: Modules, paragraph 2 | prose | somebody to look at it",
                "syntax/modules: Modules, paragraph 3, a note | prose | somebody to look at it",
                "syntax/modules: Modules, paragraph 4, a note | prose | somebody to look at it",
                "syntax/modules: Modules, Imports, paragraph 1, a note | prose | somebody to look at it",
                "syntax/modules: Modules, Imports, paragraph 2 | requirement | a sentence that says what must be",
            ]
        );
        assert!(sections(".. raw:: html\n\n   text\n").is_err());
    }

    /// spec 004 FR25, spec 016 FR1: a definition in the document is a unit of its own, or belongs to the function that the source
    /// leaves to it, and what stands under its title is in it.
    #[test]
    fn definitions_of_the_document_are_units() {
        let numerics = "
Numerics
--------

.. math::
   \\begin{array}{lll}
   \\bits_{\\IN}(i) &=& \\ibits_N(i) \\\\

   \\end{array}

.. math::
   \\F{limit}(N) &=& 2^N

:math:`\\iadd_N(i_1, i_2)`
..........................

* Return the result of adding them, which must be a number.

.. math::
   \\iadd_N(i_1, i_2) &=& i_1 + i_2

:math:`\\fabs_N(z)`
...................

* Return it.
";
        assert_eq!(
            units_of("exec/numerics", numerics),
            [
                "exec/numerics: Numerics, formula 2 | definition | the formulas, tables and productions that the document writes itself",
                "exec/numerics: Numerics, iadd_N(i_1, i_2) | algorithm | a comparison with the definition that the source has too",
                "exec/numerics: Numerics, fabs_N(z) | algorithm | a comparison of its words with the formula",
            ]
        );
        let rule = "
Store
~~~~~

* It must be valid.

.. math::
   \\frac{
     a
   }{
     b
   }
";
        assert_eq!(
            units_of("appendix/properties", rule),
            ["appendix/properties: Store | definition | the rules that the document writes itself"]
        );
        let steps = "
Blocks
~~~~~~

1. Push it.

   a. If so, then:

      Stop.

Then go on.
";
        assert_eq!(
            units_of("exec/instructions", steps),
            [
                "exec/instructions: Blocks, the steps | algorithm | the steps that the document writes itself",
                "exec/instructions: Blocks, paragraph 1 | prose | somebody to look at it",
            ]
        );
    }

    /// spec 004 FR25, spec 016 FR1: what the appendices define or ask for.
    #[test]
    fn appendices_have_their_units() {
        let operation = ":math:`\\F{module\\_decode}(\\byte^\\ast) : \\module`\n....................................\n\n1. It must be there.\n";
        assert_eq!(
            units_of("appendix/embedding", operation),
            ["appendix/embedding: module_decode | algorithm | the embedding interface"]
        );
        let limits = "Structure\n.........\n\n* the number of :ref:`types <syntax-type>` in a module\n* the length of a |NAME|\n";
        assert_eq!(
            units_of("appendix/implementation", limits),
            [
                "appendix/implementation: Structure: the number of types in a module | requirement | the limits of implementations",
                "appendix/implementation: Structure: the length of a NAME | requirement | the limits of implementations",
            ]
        );
        let algorithm = ".. code-block:: pseudo\n\n   func is_num(t : val_type) : bool =\n     true\n\n   var vals : val_stack\n\n   is_num(I32)\n";
        assert_eq!(
            units_of("appendix/algorithm", algorithm),
            [
                "appendix/algorithm: is_num(t : val_type) : bool | algorithm | the validation algorithm of the appendix",
                "appendix/algorithm: vals : val_stack | structure | the validation algorithm of the appendix",
            ]
        );
        let productions = ".. math::\n   \\production{name} & x \\\\\n\n   \\production{map} & y \\\\\n";
        assert_eq!(
            units_of("appendix/custom", productions),
            [
                "appendix/custom: name | production | the custom sections and annotations",
                "appendix/custom: map | production | the custom sections and annotations",
            ]
        );
        let example = "Order\n.....\n\n.. note::\n\n   For example,\n\n   .. code-block:: none\n\n      (module\n\n        (@custom \"A\" \"a\"))\n\n   will result in\n\n   .. code-block:: none\n\n      custom section \"A\"\n";
        assert_eq!(
            units_of("appendix/custom", example),
            [
                "appendix/custom: Order, paragraph 1, a note | prose | somebody to look at it",
                "appendix/custom: Order, example 1 | data | examples and test vectors",
                "appendix/custom: Order, paragraph 2, a note | prose | somebody to look at it",
                "appendix/custom: Order, example 2 | data | examples and test vectors",
            ]
        );
        assert_eq!(
            units_of("appendix/properties", "**Theorem (Progress).**\nIf it is valid, it steps.\n"),
            ["appendix/properties: Theorem (Progress) | requirement | the theorems of the appendix"]
        );
    }

    fn read(path: &str) -> String {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        fs::read_to_string(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
    }

    /// The lines behind a bar in the comments of a module of Lean, with one space between words.
    fn quoted(module: &str) -> Vec<String> {
        let text = read(&format!("subprojects/wasm/lean/Wasm/{module}.lean"));
        let comments = text.split("/-").skip(1).filter_map(|part| part.split_once("-/"));
        let lines = comments.flat_map(|(comment, _)| comment.trim_start_matches('-').lines());
        lines.filter_map(|line| line.trim_start().strip_prefix("| ")).map(words).collect()
    }

    /// The lines of a page's formulas or programs, in the core specification.
    fn lines_of(page: &str, of: Of) -> Vec<String> {
        lines_of_pin("wasm/20261211", page, of)
    }

    /// The same for a page of any pin.
    fn lines_of_pin(pin: &str, page: &str, of: Of) -> Vec<String> {
        let all = sections(&read(&format!("external/{pin}/{page}"))).unwrap();
        let blocks = all.iter().flat_map(|section| &section.blocks).filter(|block| block.of == of);
        blocks.flat_map(|block| block.text.lines()).map(words).filter(|line| !line.is_empty()).collect()
    }

    fn words(line: &str) -> String {
        line.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// spec 016 FR16, spec 060 FR12: what is quoted of the validation algorithm is its pseudo code, line for line, and no line of it is left out.
    #[test]
    fn the_validation_algorithm_is_quoted_whole() {
        let mut quoted = quoted("Algorithm");
        let mut page = lines_of("document/core/appendix/algorithm.rst", Of::Program);
        assert!(page.len() > 250, "{} lines", page.len());
        quoted.sort_unstable();
        page.sort_unstable();
        assert_eq!(quoted, page);
    }

    /// spec 016 FR15: each operation of the appendix on embedding is there under its name, as the document says it and as it runs.
    #[test]
    fn the_embedding_interface_is_complete() {
        let page = sections(&read("external/wasm/20261211/document/core/appendix/embedding.rst")).unwrap();
        let named =
            |title: &str| title.split_once("\\F{")?.1.split_once('}').map(|(name, _)| name.replace('\\', ""));
        let operations: Vec<String> = page.iter().filter_map(|section| named(&section.title)).collect();
        assert_eq!(operations.len(), 36, "{operations:?}");
        for module in ["Embed", "Embedding"] {
            let text = read(&format!("subprojects/wasm/lean/Wasm/{module}.lean"));
            let has = |name: &str| {
                text.lines().any(|line| {
                    let words: Vec<&str> = line.split(' ').collect();
                    matches!(words.as_slice(), ["def" | "inductive", own, ..] if *own == name)
                })
            };
            let missing: Vec<&String> = operations.iter().filter(|name| !has(name)).collect();
            assert_eq!(missing, Vec::<&String>::new(), "{module}");
        }
    }

    /// spec 016 FR17, spec 060 FR12: what is quoted of the productions for custom sections, annotations and code metadata is what the pages say, and none of
    /// them is left out.
    #[test]
    fn productions_of_custom_sections_are_quoted() {
        let metadata = "document/metadata/code";
        let pages = [
            ("Custom", vec!["document/core/appendix/custom.rst".to_string()], 20),
            ("Metadata", vec![format!("{metadata}/binary.rst"), format!("{metadata}/text.rst")], 8),
        ];
        for (module, pages, most) in pages {
            let quoted = quoted(module);
            let page: Vec<String> = pages.iter().flat_map(|page| lines_of(page, Of::Formula)).collect();
            let wrong: Vec<&String> = quoted.iter().filter(|line| !page.contains(line)).collect();
            assert_eq!(wrong, Vec::<&String>::new());
            let productions: Vec<&String> =
                page.iter().filter(|line| line.contains("\\production{")).collect();
            assert!(productions.len() > most, "{module}: {} productions", productions.len());
            let missing: Vec<&&String> = productions.iter().filter(|line| !quoted.contains(line)).collect();
            assert_eq!(missing, Vec::<&&String>::new());
        }
    }

    /// spec 016 FR17, spec 060 FR12: every line of a production that the extended name section adds or changes is quoted, and what is quoted is what its page says.
    #[test]
    fn productions_of_extended_names_are_quoted() {
        let page = "document/core/appendix/custom.rst";
        let of_proposal = lines_of_pin("wasm-extended-name-section/2026-09-10", page, Of::Formula);
        let of_release = lines_of(page, Of::Formula);
        let quoted: Vec<String> =
            ["Names/Binary", "Names/Text"].iter().flat_map(|name| quoted(name)).collect();
        let wrong: Vec<&String> = quoted.iter().filter(|line| !of_proposal.contains(line)).collect();
        assert_eq!(wrong, Vec::<&String>::new());
        let new: Vec<&String> = of_proposal.iter().filter(|line| !of_release.contains(line)).collect();
        assert!(new.len() > 30, "{} lines", new.len());
        let missing: Vec<&&String> = new.iter().filter(|line| !quoted.contains(line)).collect();
        assert_eq!(missing, Vec::<&&String>::new());
    }

    /// spec 004 FR25, spec 016 FR1: what `gen` does not write yet waits for its construct, and what a definition needs are units.
    #[test]
    fn definitions_wait_for_what_is_not_generated() {
        let text = "syntax n = nat\ndef $g(n) : n hint(builtin)\ndef $f(n) : n\ndef $f(n) = $g($(n + 1))";
        let source = Source::of(&[("1-test.spectec".to_string(), text.to_string())]).unwrap();
        // What only a correction adds is no unit: the text does not have it.
        let corrected =
            Source::of(&[("1-test.spectec".to_string(), format!("{text}\nsyntax m = nat"))]).unwrap();
        let mut read = Read::new();
        let generated = crate::lean::language(&corrected).unwrap();
        let found = definitions(&source, &corrected, &generated, &mut read).unwrap();
        // Each counts for the file that it is in.
        assert_eq!(read, [("1-test.spectec".to_string(), 3)].into());
        let shown: Vec<String> =
            found.iter().map(|u| format!("{} {:?} {}", u.name, u.waits, u.uses.join(" "))).collect();
        assert_eq!(
            shown,
            [
                "n None ",
                "$g Some(\"a function that the document defines, without clauses\") n",
                "$f None $g n"
            ]
        );
    }
}
