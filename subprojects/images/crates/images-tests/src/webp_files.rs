//! `images/webp`: WebP files (spec 066 FR4, FR10): the sums of `dwebp`, libwebp's own program, for the files of its suite, the sums of Wuffs for its own files, libwebp's and Chromium's, and the tests of the
//! crate `image` with every frame.

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Cause, Inputs, Over, Suite, Verdict};
use serde_json::Value;

use crate::answers::{self, Files, Profile, What};
use crate::publishers::{self, Summed, said};

pub struct Webp;

const ENDINGS: [&str; 1] = ["webp"];

impl Suite for Webp {
    fn name(&self) -> &str {
        "webp"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        Ok(files(inputs)?.cases().0)
    }

    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        answers::converse(case, program)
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
    let suite = inputs.directory("libwebp-test-data")?;
    dwebp(&mut files, suite)?;
    publishers::image(
        &mut files,
        &inputs.directory("image-rs-tests")?.join("tests"),
        &ENDINGS,
        Profile::Text,
    )?;
    let chromium = publishers::blink(&mut files, inputs.directory("chromium-images")?, &ENDINGS)?;
    let others = [
        Summed {
            list: "blinksuite",
            find: &|name| chromium.get(name).map(|path| (format!("chromium/{name}"), path.clone())),
        },
        Summed { list: "webpsuite", find: &|name| Some((format!("libwebp/{name}"), suite.join(name))) },
    ];
    publishers::wuffs_with(
        &mut files,
        inputs.directory("wuffs-images")?,
        &ENDINGS,
        &others,
        Profile::Text,
        false,
    )?;
    Ok(files)
}

/// `libwebp_tests.md5`: of each file of the suite the MD5 of what `dwebp` writes in the forms that it has. That of the form PAM is of the picture's red, green, blue and alpha, as they are.
fn dwebp(files: &mut Files, suite: &std::path::Path) -> Result<()> {
    let list =
        std::fs::read_to_string(suite.join("libwebp_tests.md5")).context("reading libwebp_tests.md5")?;
    let mut found = 0;
    for line in list.lines() {
        let Some((sum, name)) = line.split_once("  ") else { continue };
        let Some(file) = name.strip_suffix(".pam") else { continue };
        files.say(
            &format!("libwebp/{file}"),
            &suite.join(file),
            said("libwebp", Profile::Text, What::Pam(sum.to_string())),
        )?;
        found += 1;
    }
    ensure!(found > 0, "no sum of the form PAM in libwebp_tests.md5");
    Ok(())
}
