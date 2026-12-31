//! `images/bmp`: bitmaps, icons and cursors (spec 066 FR6, FR10): BMP Suite, whose page has a picture for each file that is no broken one, Firefox's reference tests, the tests of the crate
//! `image`, and the sums of Wuffs, which has some of BMP Suite as well.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Cause, Inputs, NO_TEST, Over, Suite, Verdict};
use serde_json::Value;

use crate::answers::{self, Files, Profile, Said, What};
use crate::lists;

pub struct Bmp;

/// The endings of the files of this suite.
const ENDINGS: [&str; 3] = ["bmp", "ico", "cur"];

fn format(path: &Path) -> &'static str {
    if ending(path) == "bmp" { "bmp" } else { "ico" }
}

fn ending(path: &Path) -> String {
    path.extension().unwrap_or_default().to_string_lossy().to_lowercase()
}

/// The files below a folder, sorted.
fn below(folder: &Path) -> Result<Vec<PathBuf>> {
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

fn said(who: &str, profile: Profile, what: What) -> Option<Said> {
    Some(Said { who: who.to_string(), profile, what })
}

/// Whose rules a file of BMP Suite is read by: those of Microsoft's pages, or where they have no such header, number of bits or compression those of Chromium, which takes the most of them.
fn form(path: &Path) -> Result<Profile> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let number = |at: usize, size: usize| {
        bytes
            .get(at..at + size)
            .unwrap_or_default()
            .iter()
            .rev()
            .fold(0u64, |all, byte| all << 8 | u64::from(*byte))
    };
    let (head, bits, compression) = match number(14, 4) {
        12 => (12, number(24, 2), 0),
        size => (size, number(28, 2), number(30, 4)),
    };
    let is_there =
        [12, 40, 108, 124].contains(&head) && [0, 1, 4, 8, 16, 24, 32].contains(&bits) && compression <= 5;
    Ok(if is_there { Profile::Text } else { Profile::Chromium })
}

/// The rows of BMP Suite's page: each file with the pictures that it can look like.
fn rows(page: &str) -> Vec<(String, Vec<String>)> {
    let cell = |row: &str, i: usize| row.split("<td").nth(i + 1).unwrap_or_default().to_string();
    let named = |cell: &str| -> Vec<String> {
        cell.split("src=\"").skip(1).filter_map(|rest| Some(rest.split_once('"')?.0.to_string())).collect()
    };
    let of = |row: &str| {
        let first = cell(row, 0);
        let name = first.split_once('>')?.1.split('<').next()?.trim().to_string();
        name.ends_with(".bmp").then(|| (name, named(&cell(row, 2))))
    };
    page.split("<tr").skip(1).filter_map(of).collect()
}

impl Suite for Bmp {
    fn name(&self) -> &str {
        "bmp"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        Ok(files(inputs)?.cases(format).0)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        answers::converse(case, program)
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        unreachable!("a case is judged where it is asked")
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let why = "nobody says what it shows";
        Ok(files(inputs)?
            .cases(format)
            .1
            .into_iter()
            .map(|id| (id, Cause::left_out(why, Some(NO_TEST))))
            .collect())
    }
}

fn files(inputs: &Inputs) -> Result<Files> {
    let mut files = Files::default();
    let suite = inputs.directory("bmpsuite")?.join("suite/bmpsuite-2.8");
    let page =
        std::fs::read_to_string(suite.join("html/bmpsuite.html")).context("reading the page of BMP Suite")?;
    let rows = rows(&page);
    ensure!(rows.len() == 91, "the page of BMP Suite has {} files", rows.len());
    for (name, pictures) in &rows {
        let pictures: Vec<PathBuf> = pictures
            .iter()
            .filter(|name| name.ends_with(".png"))
            .map(|name| suite.join("html").join(name))
            .collect();
        let what = What::Picture { files: pictures.clone(), most: 0, pixels: 0 };
        files.say(
            &format!("bmpsuite/{name}"),
            &suite.join(name),
            if pictures.is_empty() { None } else { said("BMP Suite", form(&suite.join(name))?, what) },
        )?;
    }
    let firefox = inputs.directory("firefox-images")?.join("image/test");
    for line in lists::below(&firefox.join("reftest"))? {
        if ENDINGS.contains(&ending(&line.file).as_str()) {
            let name = line.file.strip_prefix(&firefox)?.display().to_string();
            let what = match line.picture {
                Some(other) if ENDINGS.contains(&ending(&other).as_str()) => What::Like(other),
                Some(picture) => What::Picture { files: vec![picture], most: line.most, pixels: line.pixels },
                None => What::Blank,
            };
            files.say(&format!("firefox/{name}"), &line.file, said("Firefox", Profile::Firefox, what))?;
        }
    }
    for path in below(&firefox)?.iter().filter(|path| ENDINGS.contains(&ending(path).as_str())) {
        files.say(&format!("firefox/{}", path.strip_prefix(&firefox)?.display()), path, None)?;
    }
    let image = inputs.directory("image-rs-tests")?.join("tests");
    for path in below(&image)?.iter().filter(|path| ENDINGS.contains(&ending(path).as_str())) {
        let own = path.strip_prefix(&image)?;
        let picture = own
            .strip_prefix("images")
            .ok()
            .map(|own| image.join("reference").join(format!("{}.png", own.display())));
        // Chromium has this crate for bitmaps, and a reader of its own for icons.
        let profile = if format(path) == "bmp" { Profile::Chromium } else { Profile::Text };
        let what = match picture.filter(|picture| picture.is_file()) {
            Some(picture) => {
                said("image", profile, What::Picture { files: vec![picture], most: 0, pixels: 0 })
            }
            None if own.starts_with("bad") => said("image", Profile::Text, What::Broken),
            None => None,
        };
        files.say(&format!("image/{}", own.display()), path, what)?;
    }
    let wuffs = inputs.directory("wuffs-images")?;
    for path in
        below(&wuffs.join("test/data"))?.iter().filter(|path| ENDINGS.contains(&ending(path).as_str()))
    {
        files.say(&format!("wuffs/{}", path.strip_prefix(wuffs.join("test/data"))?.display()), path, None)?;
    }
    for (list, folder) in [
        ("test/nia-checksums-of-data.txt", None),
        ("test/3pdata/nia-checksums-of-bmpsuite.txt", Some(&suite)),
    ] {
        let text = std::fs::read_to_string(wuffs.join(list)).with_context(|| format!("reading {list}"))?;
        for line in text.lines().filter(|line| line.ends_with(".bmp") && !line.starts_with('#')) {
            let words: Vec<&str> = line.split(' ').collect();
            let [_, crc, path] = words[..] else { continue };
            let what = said("Wuffs", Profile::Text, What::Sum(crc.to_string()));
            let own = path.trim_start_matches("test/data/").trim_start_matches("test/3pdata/bmpsuite/");
            // Its list is of BMP Suite 2.7, which lacks some of the files.
            match folder {
                None => files.say(&format!("wuffs/{own}"), &wuffs.join(path), what)?,
                Some(suite) if rows.iter().any(|(name, _)| name == own) => {
                    files.say(&format!("bmpsuite/{own}"), &suite.join(own), what)?
                }
                Some(_) => {}
            }
        }
    }
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: a row of BMP Suite's page has the file and the pictures that it can look like, and none for a broken one.
    #[test]
    fn the_page_of_bmp_suite_is_read() {
        let page = "<tr><th>File</th></tr> <tr>\n <td class=q>q/a.bmp</td>\n <td>3</td>\n <td class=b><img src=\"a.png\"><br> or <img src=\"a-0.png\"></td>\n <td><img src=\"../q/a.bmp\"></td></tr>\
                    <tr><td class=bad>b/c.bmp</td><td>3</td><td class=b>N/A</td><td><img src=\"../b/c.bmp\"></td></tr>";
        let own = rows(page);
        assert_eq!(
            own,
            [
                ("q/a.bmp".to_string(), vec!["a.png".to_string(), "a-0.png".to_string()]),
                ("b/c.bmp".to_string(), vec![])
            ]
        );
    }
}
