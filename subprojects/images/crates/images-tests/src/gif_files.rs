//! `images/gif`: GIF files (spec 066 FR2, FR10): the sums of Wuffs for its own files, of which half are made for one defect each, and for Chromium's and Go's, the tests of the crate `image` with every frame, and Firefox's tests.
//! Beside them stand the cases of `tests/profiles/gif/`.

use std::path::Path;

use anyhow::Result;
use conformance::{Asked, Case, Cause, Inputs, Over, Suite, Verdict};
use serde_json::Value;

use crate::answers::{self, Files, Profile, What};
use crate::publishers::{self, Summed, said};
use crate::rows;

pub struct Gif;

const ENDINGS: [&str; 1] = ["gif"];

impl Suite for Gif {
    fn name(&self) -> &str {
        "gif"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = files(inputs)?.cases().0;
        all.extend(rows::cases(inputs.own(), "gif")?);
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
    let firefox = inputs.directory("firefox-images")?.join("image/test");
    frames_beyond_the_screen(&mut files, &firefox.join("reftest/gif"))?;
    publishers::firefox(&mut files, &firefox, &ENDINGS)?;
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
            list: "blinksuite",
            find: &|name| chromium.get(name).map(|path| (format!("chromium/{name}"), path.clone())),
        },
        Summed { list: "golangsuite", find: &|name| Some((format!("go/{name}"), go.join(name))) },
    ];
    publishers::wuffs(&mut files, inputs.directory("wuffs-images")?, &ENDINGS, &others, Profile::Text)?;
    Ok(files)
}

/// `truncated-framerect.html`, whose pictures have to look like those of `truncated-framerect-ref.html`, where they stand as far to the right and down as the first two say that their only frame does.
fn frames_beyond_the_screen(files: &mut Files, folder: &Path) -> Result<()> {
    let by = (136, 136);
    for (name, other, by) in [
        ("truncated-framerect-ref.gif", "truncated-framerect-interlaced-ref.gif", (0, 0)),
        ("truncated-framerect.gif", "truncated-framerect-ref.gif", by),
        ("truncated-framerect-interlaced.gif", "truncated-framerect-interlaced-ref.gif", by),
    ] {
        let what = What::Moved { file: folder.join(other), by };
        files.say(
            &format!("firefox/gif/{name}"),
            &folder.join(name),
            said("Firefox", Profile::Firefox, what),
        )?;
    }
    Ok(())
}
