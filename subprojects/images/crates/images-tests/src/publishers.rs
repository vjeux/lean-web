//! Who publishes files of more than one format, with what they show: Firefox, by lists and pages of its tests and by programs in C++, the crate `image`, by a picture beside each file, and Wuffs, by sums of its own files and of
//! those of other projects.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Cause, NO_TEST};

use crate::answers::{Files, Profile, Said, What};
use crate::folders::{self, ending};
use crate::gtests::{self, Known};
use crate::lists;

pub fn said(who: &str, profile: Profile, what: What) -> Option<Said> {
    Some(Said { who: who.to_string(), profile, what })
}

/// The files of which nobody says anything, for the list of what a suite leaves out.
pub fn left_out(silent: Vec<String>) -> Vec<(String, Cause)> {
    let why = "nobody says what it shows";
    silent.into_iter().map(|id| (id, Cause::left_out(why, Some(NO_TEST)))).collect()
}

/// The color behind the picture in Firefox's `wrapper.html`, and in `green-background.html`.
const GROUND: [u8; 3] = [10, 100, 250];
const GREEN: [u8; 3] = [0, 255, 0];
/// The color behind a file that a page shows without more.
const WHITE: [u8; 3] = [255; 3];

/// Firefox's `image/test`. In the lists a file stands beside a page with the color of each pixel, beside another file that looks the same, or beside nothing; one page of its other tests has such lines too; and programs in C++ know a
/// color or two.
pub fn firefox(files: &mut Files, folder: &Path, endings: &[&str]) -> Result<()> {
    let is_own = |path: &Path| endings.contains(&ending(path).as_str());
    let name = |path: &Path| -> Result<String> {
        let own = path.strip_prefix(folder)?.display().to_string();
        Ok(format!("firefox/{}", own.trim_start_matches("reftest/")))
    };
    let reference = |path: &Path| ["png", "html"].contains(&ending(path).as_str());
    for line in lists::below(&folder.join("reftest"))?.iter().filter(|line| is_own(&line.file)) {
        let what = match &line.picture {
            None => What::Blank,
            // A page that shows the file when all of its frames have been there, and one with the picture that it ends with.
            Some(page) if line.page.as_deref() == Some("delaytest.html") => {
                What::Last { file: pictured(page)?, ground: WHITE }
            }
            Some(other) if is_own(other) => What::Like(other.clone()),
            Some(other) if reference(other) => What::Picture {
                files: vec![other.clone()],
                most: line.most,
                pixels: line.pixels,
                ground: line.page.as_deref().map(|_| GROUND),
            },
            // A picture of another format that has to look like this file: that is for the suite of that format.
            Some(_) => continue,
        };
        files.say(&name(&line.file)?, &line.file, said("Firefox", Profile::Firefox, what))?;
    }
    for (file, ground, other) in operators(&folder.join("mochitest"))? {
        if is_own(&file) {
            let what = What::Last { file: other, ground };
            files.say(&name(&file)?, &file, said("Firefox", Profile::Firefox, what))?;
        }
    }
    programs(files, folder, endings, &name)?;
    for path in folders::of(folder, endings)? {
        files.say(&name(&path)?, &path, None)?;
    }
    Ok(())
}

/// What Firefox's programs in C++ know of its files.
pub fn programs(
    files: &mut Files,
    folder: &Path,
    endings: &[&str],
    name: &dyn Fn(&Path) -> Result<String>,
) -> Result<()> {
    for (file, known) in gtests::files(&folder.join("gtest"))? {
        if endings.contains(&ending(&file).as_str()) {
            let what = match known {
                Known::Broken => What::Blank,
                Known::Shows(own, most) => What::Shows(own, most),
                Known::Frames(frames, most) => What::Plays(frames, most),
                Known::Element(size) => What::Element(size),
            };
            files.say(&name(&file)?, &file, said("Firefox", Profile::Firefox, what))?;
        }
    }
    Ok(())
}

/// The one picture of a page.
fn pictured(page: &Path) -> Result<PathBuf> {
    let text = std::fs::read_to_string(page)?;
    let name = text.split_once("<img src=\"").and_then(|(_, rest)| rest.split_once('"'));
    Ok(page.with_file_name(name.with_context(|| format!("no picture in {}", page.display()))?.0))
}

/// The lines of `test_animation_operators.html`: an animation, what stands behind it on its page, and the file that it looks like in the end.
fn operators(folder: &Path) -> Result<Vec<(PathBuf, [u8; 3], PathBuf)>> {
    let page = folder.join("test_animation_operators.html");
    let text = std::fs::read_to_string(&page).with_context(|| format!("reading {}", page.display()))?;
    let found: Vec<_> = text.lines().filter_map(|line| operator(line, folder)).collect();
    ensure!(found.len() > 9, "{} animations in {}", found.len(), page.display());
    Ok(found)
}

fn operator(line: &str, folder: &Path) -> Option<(PathBuf, [u8; 3], PathBuf)> {
    let (file, other) = line.trim().strip_prefix("\"== ")?.split_once('"')?.0.split_once(' ')?;
    let (file, ground) = match file.strip_prefix("green-background.html?") {
        Some(file) => (file, GREEN),
        None => (file, WHITE),
    };
    Some((folder.join(file), ground, folder.join(other)))
}

/// The crate `image`: of each file the still picture, and of an animation every frame, as `ball.png.anim_07.png`.
pub fn image(files: &mut Files, folder: &Path, endings: &[&str], profile: Profile) -> Result<()> {
    let references = folder.join("reference");
    let frames = folders::of(&references, &["png"])?;
    for path in folders::of(&folder.join("images"), endings)? {
        let own = path.strip_prefix(folder.join("images"))?.display().to_string();
        let id = format!("image/{own}");
        let still = references.join(format!("{own}.png"));
        if still.is_file() {
            let what = What::Picture { files: vec![still], most: 0, pixels: 0, ground: None };
            files.say(&id, &path, said("image", profile, what))?;
        }
        let start = references.join(format!("{own}.anim_")).display().to_string();
        let own: Vec<PathBuf> =
            frames.iter().filter(|path| path.display().to_string().starts_with(&start)).cloned().collect();
        let what = (!own.is_empty()).then_some(What::Frames(own));
        files.say(&id, &path, what.and_then(|what| said("image", profile, what)))?;
    }
    Ok(())
}

/// The files of another project that Wuffs has sums of: its list, how the names begin there, and where a file is by its name, with its case.
pub struct Summed<'a> {
    pub list: &'a str,
    pub find: &'a dyn Fn(&str) -> Option<(String, PathBuf)>,
}

/// The sums of Wuffs: of its own files and of those of others.
pub fn wuffs(
    files: &mut Files,
    folder: &Path,
    endings: &[&str],
    others: &[Summed<'_>],
    profile: Profile,
) -> Result<()> {
    wuffs_with(files, folder, endings, others, profile, true)
}

/// The same, and with `takes_bad` the sums that its list calls `BAD` too: those of what its program wrote up to an error. Of a format that the program reads only in part (WebP, whose animations version
/// 0.3 doesn't read) such a sum is of nothing that the file has.
pub fn wuffs_with(
    files: &mut Files,
    folder: &Path,
    endings: &[&str],
    others: &[Summed<'_>],
    profile: Profile,
    takes_bad: bool,
) -> Result<()> {
    let own = |name: &str| Some((format!("wuffs/{name}"), folder.join("test/data").join(name)));
    let all = std::iter::once((
        "test/nia-checksums-of-data.txt".to_string(),
        "test/data/".to_string(),
        &own as &dyn Fn(&str) -> _,
    ))
    .chain(others.iter().map(|one| {
        (
            format!("test/3pdata/nia-checksums-of-{}.txt", one.list),
            format!("test/3pdata/{}/", one.list),
            one.find,
        )
    }));
    for (list, start, find) in all {
        let text = std::fs::read_to_string(folder.join(&list)).with_context(|| format!("reading {list}"))?;
        let mut found = 0;
        for line in text.lines().filter(|line| !line.starts_with('#')) {
            let words: Vec<&str> = line.split(' ').collect();
            let [verdict, sum, path] = words[..] else { continue };
            if verdict == "BAD" && !takes_bad {
                continue;
            }
            if endings.contains(&ending(Path::new(path)).as_str()) {
                let name = path.strip_prefix(&start).with_context(|| format!("{path} in {list}"))?;
                // The suites have changed a little since.
                if let Some((id, file)) = find(name).filter(|(_, file)| file.is_file()) {
                    files.say(&id, &file, said("Wuffs", profile, What::Sum(sum.to_string())))?;
                    found += 1;
                }
            }
        }
        ensure!(found > 0, "no file with a sum in {list}");
    }
    Ok(())
}

/// The pictures of Blink's tests, by the names that they have without the folders in which Chromium has sorted some since Wuffs took them.
pub fn blink(files: &mut Files, folder: &Path, endings: &[&str]) -> Result<BTreeMap<String, PathBuf>> {
    let mut names = BTreeMap::new();
    for path in folders::of(folder, endings)? {
        let own = path.strip_prefix(folder)?.display().to_string();
        let own = own.trim_start_matches("third_party/blink/web_tests/images/resources/").to_string();
        files.say(&format!("chromium/{own}"), &path, None)?;
        names.insert(own, path);
    }
    ensure!(!names.is_empty(), "no such file of Chromium");
    Ok(names)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: a line of Firefox's page about animations names a file, which can stand on green, and what it looks like in the end.
    #[test]
    fn a_page_has_lines_about_animations() {
        let of = |line: &str| operator(line, Path::new("t"));
        assert_eq!(
            of("  \"== keep.gif green.png\","),
            Some(("t/keep.gif".into(), WHITE, "t/green.png".into()))
        );
        let clear = of("  \"== green-background.html?clear.webp green.png\",");
        assert_eq!(clear, Some(("t/clear.webp".into(), GREEN, "t/green.png".into())));
        for other in ["  \"!= source.png grey.png\",", "  // == a b", "var x = \"== \";"] {
            assert_eq!(of(other), None, "{other}");
        }
    }
}
