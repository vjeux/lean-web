//! The files below a folder.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};

/// All of them, sorted.
pub fn below(folder: &Path) -> Result<Vec<PathBuf>> {
    let (mut found, mut open) = (Vec::new(), vec![folder.to_path_buf()]);
    while let Some(folder) = open.pop() {
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let path = entry?.path();
            if path.is_dir() { open.push(path) } else { found.push(path) }
        }
    }
    found.sort();
    Ok(found)
}

/// Those with one of these endings.
pub fn of(folder: &Path, endings: &[&str]) -> Result<Vec<PathBuf>> {
    Ok(below(folder)?.into_iter().filter(|path| endings.contains(&ending(path).as_str())).collect())
}

/// What a name ends with, in lowercase: `bmp` of `a.BMP`.
pub fn ending(path: &Path) -> String {
    path.extension().unwrap_or_default().to_string_lossy().to_lowercase()
}

/// The name by which our program knows the format of a file, by its ending. An ending that nobody has asked about yet is its own name.
pub fn format(path: &Path) -> String {
    match ending(path).as_str() {
        "apng" => "png",
        "cur" => "ico",
        "jpg" => "jpeg",
        own => own,
    }
    .to_string()
}

/// The same, but for a file that is another one than its name says: who shows a picture looks at its first bytes.
pub fn format_of(path: &Path) -> Result<String> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    Ok(if bytes.starts_with(b"\x89PNG\r\n\x1a\n") { "png".to_string() } else { format(path) })
}

/// The name without its ending.
pub fn stem(path: &Path) -> String {
    path.file_stem().unwrap_or_default().to_string_lossy().into_owned()
}
