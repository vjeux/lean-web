//! The lists of Firefox's reference tests: which picture a file has to look like, or that nothing of it is shown.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};

/// What a list asks of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub file: PathBuf,
    /// The picture beside it, or none where nothing is to be shown.
    pub picture: Option<PathBuf>,
    /// By how much a pixel may differ, and how many of them.
    pub most: u16,
    pub pixels: usize,
}

/// A page that shows the file whose name follows it.
const WRAPPER: &str = "wrapper.html?";
const BLANK: &str = "about:blank";

/// The lines of the lists below a folder that are about one file and one picture. `is_picture` says which names are pictures.
pub fn below(folder: &Path) -> Result<Vec<Line>> {
    let mut all = Vec::new();
    let mut open = vec![folder.to_path_buf()];
    while let Some(folder) = open.pop() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&folder)
            .with_context(|| format!("reading {}", folder.display()))?
            .map(|entry| Ok(entry?.path()))
            .collect::<Result<_>>()?;
        entries.sort();
        for path in entries {
            if path.is_dir() {
                open.push(path);
            } else if path.file_name().is_some_and(|name| name == "reftest.list") {
                all.extend(std::fs::read_to_string(&path)?.lines().filter_map(|line| read(line, &folder)));
            }
        }
    }
    Ok(all)
}

fn read(line: &str, folder: &Path) -> Option<Line> {
    let words: Vec<&str> = line.split_whitespace().take_while(|word| !word.starts_with('#')).collect();
    let at = words.iter().position(|word| *word == "==")?;
    // What runs only somewhere, or never, is not asked of anybody else.
    if words[..at].iter().any(|word| word.starts_with("skip") || *word == "HTTP") {
        return None;
    }
    let [file, picture] = words[at + 1..] else { return None };
    let own = |name: &str| folder.join(name.strip_prefix(WRAPPER).unwrap_or(name));
    let (file, picture) = (own(file), (picture != BLANK).then(|| own(picture)));
    if !file.is_file() || picture.as_ref().is_some_and(|picture| !picture.is_file()) {
        return None;
    }
    let (most, pixels) = words[..at].iter().find_map(|word| fuzzy(word)).unwrap_or((0, 0));
    Some(Line { file, picture, most, pixels })
}

/// `fuzzy(0-1,0-926)`: a difference of 1 in up to 926 pixels.
fn fuzzy(word: &str) -> Option<(u16, usize)> {
    let (most, pixels) = word.strip_prefix("fuzzy(")?.strip_suffix(')')?.split_once(',')?;
    let last = |range: &str| range.rsplit('-').next()?.parse::<usize>().ok();
    Some((last(most)? as u16, last(pixels)?))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: a line of a list names a file and its picture or none, with how far off it may be. Pages, and what isn't there, are left alone.
    #[test]
    fn lists_are_read() {
        let folder = std::env::temp_dir().join(format!("images-tests-lists-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        for name in ["a.bmp", "a.png", "reftest.list"] {
            std::fs::write(
                folder.join(name),
                "fuzzy(0-1,0-926) == a.bmp a.png # why\n== wrapper.html?a.bmp about:blank\n",
            )
            .unwrap();
        }
        let line = |picture: Option<&str>, most, pixels| Line {
            file: folder.join("a.bmp"),
            picture: picture.map(|name| folder.join(name)),
            most,
            pixels,
        };
        assert_eq!(below(&folder).unwrap(), [line(Some("a.png"), 1, 926), line(None, 0, 0)]);
        for other in [
            "include x/reftest.list",
            "!= a.bmp a.png",
            "skip == a.bmp a.png",
            "== a.html a.png",
            "== a.bmp b.png",
            "# == a.bmp a.png",
            "",
        ] {
            assert_eq!(read(other, &folder), None, "{other}");
        }
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
