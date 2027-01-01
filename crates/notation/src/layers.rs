//! Which texts go together in which program (`spec-data/ecma262/<edition>/layers.txt`; docs/notation.md, "Later texts").
//!
//! A layer is a program around which others can be: that of an edition with its annex, with the texts that the layer adds, in their order. Its
//! namespace is inside of that of the layer that it is in, so that it only defines what differs from there; its modules can stand anywhere.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use versions::Versions;

use crate::edition::{self, Edition};

/// The file of an edition that has them.
const LAYERS: &str = "layers.txt";

/// `Later.Intl: ecma402/13, temporal-intl in lean/Intl/Gen/Later`: a program with two texts more than the layer `Later` has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layer {
    /// Behind the namespace of the program with the annex: `Later.Intl`.
    pub name: String,
    /// The texts that it adds, by their names, in their order.
    pub texts: Vec<String>,
    /// The directory of its modules.
    pub lean: PathBuf,
}

impl Layer {
    /// The name of the layer that it is in, if it is in one.
    pub fn outer(&self) -> Option<&str> {
        Some(self.name.rsplit_once('.')?.0)
    }

    /// What the names of its modules start with: `Intl.Gen.Later` for `lean/Intl/Gen/Later`.
    pub fn modules(&self) -> Result<String> {
        let within = self.lean.strip_prefix("lean").context("a layer whose modules are not in lean/")?;
        Ok(within.iter().map(|part| part.to_string_lossy()).collect::<Vec<_>>().join("."))
    }
}

/// The layers of an edition, each after the one that it is in.
pub fn layers(edition: &Edition) -> Result<Vec<Layer>> {
    let path = edition.data.join(LAYERS);
    match path.is_file() {
        true => parse(&edition::read(&path)?).with_context(|| format!("in {}", path.display())),
        false => Ok(vec![]),
    }
}

/// The texts of an input: the edition itself, or those of its layers that are of that input. A chapter can be a text of its own. ECMA-404 comes after no edition.
pub fn of_input(edition: Edition, input: &str, versions: &Versions) -> Result<Vec<Edition>> {
    if edition.input == input {
        return Ok(vec![edition]);
    }
    if input == edition::JSON {
        return Ok(vec![Edition::json(versions)?]);
    }
    // Those of other inputs need not be here.
    let layers = layers(&edition)?;
    let mut names: Vec<&String> = Vec::new();
    for name in layers.iter().flat_map(|layer| &layer.texts) {
        if !names.contains(&name) && edition.input_of(name)? == input {
            names.push(name);
        }
    }
    ensure!(!names.is_empty(), "no text of `{input}` comes after {}", edition.name);
    names.into_iter().map(|name| edition.later(versions, name)).collect()
}

/// Read them: one on a line, `<name>: <texts> in <directory>`.
pub fn parse(text: &str) -> Result<Vec<Layer>> {
    let mut out: Vec<Layer> = Vec::new();
    for line in text.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let read = || {
            let (name, rest) = line.split_once(": ")?;
            let (texts, lean) = rest.rsplit_once(" in ")?;
            let texts = texts.split(", ").map(str::to_string).collect();
            Some(Layer { name: name.to_string(), texts, lean: Path::new(lean).to_path_buf() })
        };
        let layer = read().with_context(|| format!("not `<name>: <texts> in <directory>`: {line}"))?;
        ensure!(out.iter().all(|other| other.name != layer.name), "two layers are called {}", layer.name);
        ensure!(
            out.iter().all(|other| other.lean != layer.lean),
            "two layers are in {}",
            layer.lean.display()
        );
        if let Some(outer) = layer.outer() {
            let is_there = out.iter().any(|other| other.name == outer);
            ensure!(is_there, "{} is in {outer}, which is no layer above it", layer.name);
        }
        out.push(layer);
        // What is made of a text is in a directory with its name, without its version.
        let last = out.last().expect("just put there");
        let mut texts = Vec::new();
        for text in texts_of(&out, last) {
            let name = text.split('/').next().unwrap_or(text);
            ensure!(!texts.contains(&name), "{} has {name} twice", last.name);
            texts.push(name);
        }
    }
    Ok(out)
}

/// The texts of a layer, those of the layers that it is in first.
pub fn texts_of<'a>(layers: &'a [Layer], layer: &'a Layer) -> Vec<&'a str> {
    let outer = layer.outer().and_then(|outer| layers.iter().find(|other| other.name == outer));
    let theirs = outer.map(|outer| texts_of(layers, outer)).unwrap_or_default();
    theirs.into_iter().chain(layer.texts.iter().map(String::as_str)).collect()
}

/// The texts of these layers of an edition, each once. One that is not fetched is an error, whoever asks: what is made of it is committed, and whoever wrote the rest without it would take that away.
pub fn texts(edition: &Edition, layers: &[Layer], versions: &Versions) -> Result<Vec<Edition>> {
    let mut texts: Vec<Edition> = Vec::new();
    for name in layers.iter().flat_map(|layer| &layer.texts) {
        if texts.iter().all(|text| text.name != *name) {
            texts.push(edition.later(versions, name)?);
        }
    }
    Ok(texts)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR10: a layer has the texts of those that it is in and its own, in this order.
    #[test]
    fn a_layer_has_the_texts_around_it() {
        let text = "# Which texts go together.\n\nLater: a in lean/A/Gen/Later\nIntl: b/13 in lean/B/Gen\n\
                    Later.Intl: b/13, c in lean/B/Gen/Later\n";
        let layers = parse(text).expect("they read");
        let texts: Vec<_> = layers.iter().map(|layer| texts_of(&layers, layer)).collect();
        assert_eq!(texts, [vec!["a"], vec!["b/13"], vec!["a", "b/13", "c"]]);
        let modules: Vec<_> = layers.iter().map(|layer| layer.modules().expect("it is in lean/")).collect();
        assert_eq!(modules, ["A.Gen.Later", "B.Gen", "B.Gen.Later"]);
        let outer: Vec<_> = layers.iter().map(Layer::outer).collect();
        assert_eq!(outer, [None, None, Some("Later")]);
    }

    /// spec 010 FR10: a list that means two things is refused.
    #[test]
    fn a_layer_is_there_once() {
        for (text, expected) in [
            ("Later a in lean/A", "not `<name>: <texts> in <directory>`: Later a in lean/A"),
            ("A: a in lean/A\nA: b in lean/B", "two layers are called A"),
            ("A: a in lean/A\nB: b in lean/A", "two layers are in lean/A"),
            ("A.B: a in lean/A\nA: b in lean/B", "A.B is in A, which is no layer above it"),
            ("A: a in lean/A\nA.B: b, a in lean/B", "A.B has a twice"),
            ("A: a/1 in lean/A\nA.B: b, a/2 in lean/B", "A.B has a twice"),
        ] {
            assert_eq!(parse(text).expect_err(text).to_string(), expected);
        }
    }
}
