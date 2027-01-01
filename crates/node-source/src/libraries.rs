//! The libraries of C that Node is built with, as Lean (spec 021 FR25): each function of `config::LIBRARIES` from clang's tree of it.

use std::path::Path;

use anyhow::{Context, Result};
use generated::Files;
use processors::in_parallel;

use crate::clang::{Clang, Written};
use crate::config::{LIBRARIES, Library};
use crate::tree::{self, Source};

/// A library, read whole.
pub fn read(clang: &Clang, library: &Library) -> Result<Source> {
    let trees = in_parallel(library.files, |file| clang.tree(library, file));
    let trees: Vec<Written> = trees.into_iter().collect::<Result<_>>()?;
    let files = library.files.iter().map(|file| format!("{}/{file}", library.folder)).collect();
    Source::read(trees, files).with_context(|| library.folder.to_string())
}

/// The modules of all of them, below `lean/Node/Gen`.
pub fn modules(clang: &Clang) -> Result<Files> {
    let mut out = Files::new();
    for library in LIBRARIES {
        out.extend(tree::library(&read(clang, library)?, library)?.0);
    }
    Ok(out)
}

/// Where clang writes: beside what is built.
pub fn scratch(root: &Path) -> std::path::PathBuf {
    root.join("target/node-source")
}
