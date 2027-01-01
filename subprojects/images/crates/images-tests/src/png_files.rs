//! `images/png`: PNG files and animations (spec 066 FR1, FR10): PngSuite with the numbers that its author has for each, Firefox's tests, which show most of it again, libpng's own test
//! files, which its `makepng` has filled by a rule for each name, the tests of the crate `image` with every frame, and the sums of Wuffs for its own files, PngSuite's, Chromium's and Go's. Beside them stand the cases of `tests/profiles/png/`.

use std::path::Path;

use anyhow::Result;
use conformance::{Asked, Case, Cause, Inputs, Over, Suite, Verdict};
use serde_json::Value;

use crate::answers::{self, Files, Profile, Source, What};
use crate::folders::{self, stem};
use crate::publishers::{self, Summed, said};
use crate::{makepng, rows};

pub struct Png;

const ENDINGS: [&str; 2] = ["png", "apng"];

impl Suite for Png {
    fn name(&self) -> &str {
        "png"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = files(inputs)?.cases().0;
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
        Ok(publishers::left_out(files(inputs)?.cases().1))
    }
}

fn files(inputs: &Inputs) -> Result<Files> {
    let mut files = Files::default();
    let suite = inputs.directory("pngsuite")?;
    pngsuite(&mut files, suite)?;
    publishers::firefox(&mut files, &inputs.directory("firefox-images")?.join("image/test"), &ENDINGS)?;
    libpng(&mut files, &inputs.directory("libpng-tests")?.join("contrib"), suite)?;
    publishers::image(
        &mut files,
        &inputs.directory("image-rs-tests")?.join("tests"),
        &ENDINGS,
        Profile::Text,
    )?;
    let chromium = publishers::blink(&mut files, inputs.directory("chromium-images")?, &ENDINGS)?;
    let go = inputs.directory("golang-images")?.join("testdata");
    let others = [
        Summed {
            list: "pngsuite",
            find: &|name| {
                let id = format!("pngsuite/{}", name.trim_end_matches(".png"));
                Some((id, suite.join("png").join(name)))
            },
        },
        Summed {
            list: "blinksuite",
            find: &|name| chromium.get(name).map(|path| (format!("chromium/{name}"), path.clone())),
        },
        Summed { list: "golangsuite", find: &|name| Some((format!("go/{name}"), go.join(name))) },
    ];
    publishers::wuffs(&mut files, inputs.directory("wuffs-images")?, &ENDINGS, &others, Profile::Text)?;
    Ok(files)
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
