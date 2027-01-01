//! `images/png`: PNG files and animations (spec 066 FR1, FR10): PngSuite with the numbers that its author has for each, Firefox's reference tests, which show most of it again, libpng's own test
//! files, which its `makepng` has filled by a rule for each name, the tests of the crate `image` with every frame, and the sums of Wuffs for its own files, PngSuite's and Chromium's. Beside them stand the cases of `tests/profiles/png/`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Cause, Inputs, NO_TEST, Over, Suite, Verdict};
use serde_json::Value;

use crate::answers::{self, Files, Profile, Said, Source, What};
use crate::folders::{self, ending, stem};
use crate::{lists, makepng, rows};

pub struct Png;

const ENDINGS: [&str; 2] = ["png", "apng"];

/// The color behind the picture in Firefox's `wrapper.html`.
const GROUND: [u8; 3] = [10, 100, 250];

impl Suite for Png {
    fn name(&self) -> &str {
        "png"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = files(inputs)?.cases(|_| "png").0;
        all.extend(rows::cases(inputs.own(), "png")?);
        Ok(all)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        if case.id.starts_with(rows::START) {
            rows::converse(case, program)
        } else {
            answers::converse(case, program)
        }
    }

    fn judge(&self, _: &Case, _: &Value) -> Verdict {
        unreachable!("a case is judged where it is asked")
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        let why = "nobody says what it shows";
        let silent = files(inputs)?.cases(|_| "png").1;
        Ok(silent.into_iter().map(|id| (id, Cause::left_out(why, Some(NO_TEST)))).collect())
    }
}

fn said(who: &str, profile: Profile, what: What) -> Option<Said> {
    Some(Said { who: who.to_string(), profile, what })
}

fn files(inputs: &Inputs) -> Result<Files> {
    let mut files = Files::default();
    let suite = inputs.directory("pngsuite")?;
    pngsuite(&mut files, suite)?;
    firefox(&mut files, &inputs.directory("firefox-images")?.join("image/test/reftest"))?;
    libpng(&mut files, &inputs.directory("libpng-tests")?.join("contrib"), suite)?;
    image(&mut files, &inputs.directory("image-rs-tests")?.join("tests"))?;
    let chromium = inputs.directory("chromium-images")?;
    wuffs(&mut files, inputs.directory("wuffs-images")?, suite, chromium)?;
    for path in folders::of(chromium, &ENDINGS)? {
        files.say(&format!("chromium/{}", short(&path, chromium)?), &path, None)?;
    }
    Ok(files)
}

/// The name of a file below a folder, without the long way to Blink's tests.
fn short(path: &Path, folder: &Path) -> Result<String> {
    let own = path.strip_prefix(folder)?.display().to_string();
    Ok(own.trim_start_matches("third_party/blink/web_tests/images/resources/").to_string())
}

/// PngSuite: a list with the numbers of each file, and broken ones, whose names begin with an `x`.
fn pngsuite(files: &mut Files, suite: &Path) -> Result<()> {
    for path in folders::of(&suite.join("png"), &ENDINGS)? {
        let name = stem(&path);
        let id = format!("pngsuite/{name}");
        let list = suite.join("json").join(format!("{name}.json"));
        let numbers = list.is_file().then_some(What::Exact(Source::Numbers(list)));
        files.say(&id, &path, numbers.and_then(|what| said("PngSuite", Profile::Text, what)))?;
        if name.starts_with('x') {
            files.say(&id, &path, said("PngSuite", Profile::Text, What::Broken))?;
        }
    }
    Ok(())
}

/// Firefox's lists. A file stands there beside a page with the color of each pixel, beside another file that looks the same, or beside nothing.
fn firefox(files: &mut Files, folder: &Path) -> Result<()> {
    for line in lists::below(folder)?.iter().filter(|line| ENDINGS.contains(&ending(&line.file).as_str())) {
        let what = match &line.picture {
            None => What::Blank,
            Some(other) if ENDINGS.contains(&ending(other).as_str()) => What::Like(other.clone()),
            // A page that shows the file when all of its frames have been there, and one with the picture that it ends with.
            Some(page) if line.page.as_deref() == Some("delaytest.html") => What::Last(pictured(page)?),
            Some(page) if ending(page) == "html" => {
                let ground = line.page.as_deref().map(|_| GROUND);
                What::Picture { files: vec![page.clone()], most: line.most, pixels: line.pixels, ground }
            }
            // A picture of another format that has to look like this file: that is for the suite of that format.
            Some(_) => continue,
        };
        let id = format!("firefox/{}", line.file.strip_prefix(folder)?.display());
        files.say(&id, &line.file, said("Firefox", Profile::Firefox, what))?;
    }
    for path in folders::of(folder, &ENDINGS)? {
        files.say(&format!("firefox/{}", path.strip_prefix(folder)?.display()), &path, None)?;
    }
    Ok(())
}

/// The one picture of a page.
fn pictured(page: &Path) -> Result<PathBuf> {
    let text = std::fs::read_to_string(page)?;
    let name = text.split_once("<img src=\"").and_then(|(_, rest)| rest.split_once('"'));
    Ok(page.with_file_name(name.with_context(|| format!("no picture in {}", page.display()))?.0))
}

/// libpng's own files. What its `tests/pngtest-all` asks of each: that it is read without a word, or that something is wrong.
fn libpng(files: &mut Files, folder: &Path, suite: &Path) -> Result<()> {
    for path in folders::of(&folder.join("testpngs"), &ENDINGS)? {
        let own = path.strip_prefix(folder)?;
        let name = stem(&path);
        let beside =
            own.parent().and_then(Path::file_name).unwrap_or_default().to_string_lossy().into_owned();
        let what = match beside.as_str() {
            "testpngs" if makepng::is_one(&name) => Some(What::Exact(Source::Makepng(name))),
            "badpal" => Some(What::Broken),
            // These two are for how a file is written again, and nothing is said of reading them.
            "crashers" if !name.starts_with("stale_") => Some(What::Broken),
            "png-3" => Some(What::Right),
            _ => None,
        };
        let id = format!("libpng/{}", own.display());
        files.say(&id, &path, what.and_then(|what| said("libpng", Profile::Text, what)))?;
    }
    // Its README: the files with `bas` are PngSuite's, those with an `i` in front are the same pictures in an interlaced file, and the others stand for files of PngSuite that may not be given away.
    for path in folders::of(&folder.join("pngsuite"), &ENDINGS)? {
        let name = stem(&path);
        let list = suite.join("json").join(format!("{name}.json"));
        let plain = name.strip_prefix('i').map(|name| folder.join("pngsuite").join(format!("{name}.png")));
        let what = match plain {
            Some(plain) => Some(What::Like(plain)),
            None if list.is_file() => Some(What::Exact(Source::Numbers(list))),
            None => None,
        };
        let id = format!("libpng/{}", path.strip_prefix(folder)?.display());
        files.say(&id, &path, what.and_then(|what| said("libpng", Profile::Text, what)))?;
    }
    Ok(())
}

/// The crate `image`: of each file the still picture, and of an animation every frame, as `ball.png.anim_07.png`.
fn image(files: &mut Files, folder: &Path) -> Result<()> {
    let references = folder.join("reference");
    let frames = folders::of(&references, &ENDINGS)?;
    for path in folders::of(&folder.join("images"), &ENDINGS)? {
        let own = path.strip_prefix(folder.join("images"))?.display().to_string();
        let id = format!("image/{own}");
        let still = references.join(format!("{own}.png"));
        if still.is_file() {
            let what = What::Picture { files: vec![still], most: 0, pixels: 0, ground: None };
            files.say(&id, &path, said("image", Profile::Text, what))?;
        }
        let start = references.join(format!("{own}.anim_")).display().to_string();
        let own: Vec<PathBuf> =
            frames.iter().filter(|path| path.display().to_string().starts_with(&start)).cloned().collect();
        let what = (!own.is_empty()).then_some(What::Frames(own));
        files.say(&id, &path, what.and_then(|what| said("image", Profile::Text, what)))?;
    }
    Ok(())
}

/// The sums of Wuffs: of its own files, of PngSuite and of those that Chromium's tests show.
fn wuffs(files: &mut Files, folder: &Path, suite: &Path, chromium: &Path) -> Result<()> {
    // Its copy of Chromium's files has them without the folders in which Chromium has sorted some since then.
    let mut names: BTreeMap<String, PathBuf> = BTreeMap::new();
    for path in folders::of(chromium, &ENDINGS)? {
        names.insert(short(&path, chromium)?, path);
    }
    let lists = [
        ("test/nia-checksums-of-data.txt", "test/data/"),
        ("test/3pdata/nia-checksums-of-pngsuite.txt", "test/3pdata/pngsuite/"),
        ("test/3pdata/nia-checksums-of-blinksuite.txt", "test/3pdata/blinksuite/"),
    ];
    for (list, start) in lists {
        let text = std::fs::read_to_string(folder.join(list)).with_context(|| format!("reading {list}"))?;
        for line in text.lines().filter(|line| !line.starts_with('#')) {
            let words: Vec<&str> = line.split(' ').collect();
            let [_, sum, path] = words[..] else { continue };
            if !ENDINGS.contains(&ending(Path::new(path)).as_str()) {
                continue;
            }
            let own = path.strip_prefix(start).with_context(|| format!("{path} in {list}"))?;
            let (id, file) = match start {
                "test/data/" => (format!("wuffs/{own}"), Some(folder.join(path))),
                "test/3pdata/pngsuite/" => {
                    let file = suite.join("png").join(own);
                    (format!("pngsuite/{}", own.trim_end_matches(".png")), file.is_file().then_some(file))
                }
                _ => (format!("chromium/{own}"), names.get(own).cloned()),
            };
            if let Some(file) = file {
                files.say(&id, &file, said("Wuffs", Profile::Text, What::Sum(sum.to_string())))?;
            }
        }
    }
    ensure!(!names.is_empty(), "no PNG file of Chromium");
    Ok(())
}
