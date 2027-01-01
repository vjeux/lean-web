//! `images/jpeg`: JPEG files (spec 066 FR3, FR7, FR10): Firefox's tests, the pictures that stand beside the files of the crates `jpeg-decoder` and `image`, the sums of Wuffs for its own files, Chromium's and Go's, Go's own tests,
//! the sums of libjpeg-turbo for its own files, and 18 photographs, one for each way up that Exif can say. Beside them stand the cases of `tests/profiles/jpeg/`.
//!
//! What others give out as the picture of a file is mostly what libjpeg-turbo makes of it, without the colors of a profile and the way up of Exif, so our program is asked for that.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Cause, Inputs, Over, Suite, Verdict};
use serde_json::Value;

use crate::answers::{self, Files, Holds, Part, Profile, Source, What};
use crate::folders::{self, stem};
use crate::publishers::{self, Summed, said};
use crate::{png, rows, sums};

pub struct Jpeg;

const ENDINGS: [&str; 2] = ["jpg", "jpeg"];

impl Suite for Jpeg {
    fn name(&self) -> &str {
        "jpeg"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = files(inputs)?.cases().0;
        all.extend(rows::cases(inputs.own(), "jpeg")?);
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
    // `jpg-progressive-1000.html`, which has to look like a page whose picture isn't there.
    let scans = "jpeg/jpg-progressive-1000.jpg";
    let blank = said("Firefox", Profile::Firefox, What::Blank);
    files.say(&format!("firefox/{scans}"), &firefox.join("reftest").join(scans), blank)?;
    publishers::firefox(&mut files, &firefox, &ENDINGS)?;
    jpeg_decoder(&mut files, &inputs.directory("jpeg-decoder-tests")?.join("tests"))?;
    let image = inputs.directory("image-rs-tests")?.join("tests");
    // This one turns a picture as Exif says.
    publishers::image(&mut files, &image, &ENDINGS, Profile::LibjpegUpright)?;
    let chromium = publishers::blink(&mut files, inputs.directory("chromium-images")?, &ENDINGS)?;
    let testdata = inputs.directory("golang-images")?.join("testdata");
    go(&mut files, &testdata)?;
    let others = [
        Summed {
            list: "blinksuite",
            find: &|name| chromium.get(name).map(|path| (format!("chromium/{name}"), path.clone())),
        },
        Summed { list: "golangsuite", find: &|name| Some((format!("go/{name}"), testdata.join(name))) },
    ];
    let wuffs = inputs.directory("wuffs-images")?;
    publishers::wuffs(&mut files, wuffs, &ENDINGS, &others, Profile::Libjpeg)?;
    libjpeg_turbo(&mut files, inputs.directory("libjpeg-turbo-tests")?)?;
    upright(&mut files, inputs.directory("exif-orientation-examples")?)?;
    Ok(files)
}

/// The crate `jpeg-decoder`. Beside each file stands its picture, of which each sample may be off by 3, and by nothing where the file has lost nothing (`tests/reftest/mod.rs`). Five files have a profile of 254 bytes in parts
/// that are right or not, and of two others its tests know how some bytes of what isn't a picture begin (`tests/lib.rs`).
fn jpeg_decoder(files: &mut Files, folder: &Path) -> Result<()> {
    let who = "jpeg-decoder";
    let pictures = folder.join("reftest/images");
    for path in folders::of(&pictures, &ENDINGS)? {
        let name = path.strip_prefix(&pictures)?.display().to_string();
        let id = format!("jpeg-decoder/{name}");
        // One is a PNG file in truth, and is on the list of those that the crate leaves out.
        if folders::format_of(&path)? != "jpeg" {
            continue;
        }
        let beside = path.with_extension("png");
        let is_exact = name.starts_with("lossless/");
        let is_wide = png::read(&std::fs::read(&beside)?)?.samples.iter().any(|v| v % 257 != 0);
        let (profile, what) = if is_exact && is_wide {
            (Profile::Text, What::Exact(Source::Png(beside)))
        } else {
            let most = if is_exact { 0 } else { 3 };
            let pixels = if is_exact { 0 } else { usize::MAX };
            (Profile::Libjpeg, What::Picture { files: vec![beside], most, pixels, ground: None })
        };
        files.say(&id, &path, said(who, profile, what))?;
        let parts: &[(Part, usize, &[u8])] = match name.as_str() {
            "mozilla/jpg-srgb-icc.jpg" => &[(Part::Icc, 36, b"acsp")],
            "ycck.jpg" => &[(Part::Exif, 0, b"II*\0\x08\0\0\0"), (Part::Xmp, 0, b"<?xpacket")],
            _ => &[],
        };
        for (part, at, bytes) in parts {
            let holds = Holds { at: *at, bytes: bytes.to_vec(), is_all: false };
            files.say(&id, &path, said(who, Profile::Text, What::Part(*part, Some(holds))))?;
        }
    }
    for path in folders::of(&folder.join("icc"), &ENDINGS)? {
        let all = Holds { at: 0, bytes: (1..=254).collect(), is_all: true };
        let holds = (stem(&path) == "icc_chunk_order").then_some(all);
        let id = format!("jpeg-decoder/icc/{}", stem(&path));
        files.say(&id, &path, said(who, Profile::Text, What::Part(Part::Icc, holds)))?;
    }
    Ok(())
}

/// Go's own tests (`image/decode_test.go`, `image/jpeg/reader_test.go`): a PNG file that a JPEG file is made from, or that Go has decoded, of which no sample may be off by more than 8; and pairs of a sequential and a progressive file with the
/// same samples. Go takes the nearest sample of a smaller component, as the picture by the text does.
fn go(files: &mut Files, folder: &Path) -> Result<()> {
    let id = |name: &str| format!("go/{name}.jpeg");
    for (file, other) in [
        ("video-001", "video-001"),
        ("video-001.progressive", "video-001"),
        ("video-001.221212", "video-001.221212"),
        ("video-001.cmyk", "video-001.cmyk"),
        ("video-001.rgb", "video-001.rgb"),
        ("video-001.progressive.truncated", "video-001.progressive.truncated"),
        ("video-005.gray", "video-005.gray"),
    ] {
        let picture = folder.join(format!("{other}.png"));
        let what = What::Picture { files: vec![picture], most: 8, pixels: usize::MAX, ground: None };
        files.say(&id(file), &folder.join(format!("{file}.jpeg")), said("Go", Profile::Text, what))?;
    }
    for path in folders::of(folder, &ENDINGS)? {
        let name = stem(&path);
        let other = name.strip_suffix(".progressive").map(|name| folder.join(format!("{name}.jpeg")));
        let what = other.filter(|other| other.is_file()).map(What::Like);
        files.say(&id(&name), &path, what.and_then(|what| said("Go", Profile::Text, what)))?;
    }
    Ok(())
}

/// The tests of libjpeg-turbo that are about its own files, and not about what its encoder wrote before: the file, and the name of its sum, which ends with the part that `djpeg` was asked for (`CMakeLists.txt`). One more file has the same coefficients as
/// another one: `jpegtran` makes the same of them.
fn libjpeg_turbo(files: &mut Files, folder: &Path) -> Result<()> {
    let list = std::fs::read_to_string(folder.join("CMakeLists.txt"))?;
    let at = |name: &str| folder.join("testimages").join(name);
    let who = "libjpeg-turbo";
    let id = |name: &str| format!("libjpeg-turbo/{name}");
    for (section, file, name) in [
        ("monkey12.jpg", "monkey12.jpg", "EXAMPLE_DECOMPRESS"),
        ("testorig.jpg", "testorig.jpg", "EXAMPLE_DECOMPRESS"),
        ("testorig.jpg", "testorig.jpg", "420_ISLOW_SKIP15_31"),
        ("testorig.jpg", "testimgari.jpg", "420_ISLOW_ARI_SKIP16_139"),
        ("testorig.jpg", "testimgari.jpg", "420_ISLOW_ARI_CROP53x53_4_4"),
    ] {
        let start = format!("set(JPEGIMG ${{TESTIMAGES}}/{section})");
        let own = list.split_once(&start).with_context(|| format!("no `{start}`"))?.1;
        let start = format!("set(MD5_PPM_{name} ");
        let sum = own.split_once(&start).and_then(|(_, rest)| rest.split_once(')'));
        let sum = sum.with_context(|| format!("no `{start}`"))?.0.to_string();
        ensure!(sum.len() == 32, "`{sum}` is no sum");
        let what = What::Ppm(sums::Cut::of(name)?, sum);
        files.say(&id(file), &at(file), said(who, Profile::Libjpeg, what))?;
    }
    let what = What::Like(at("testimgari.jpg"));
    files.say(&id("testimgint.jpg"), &at("testimgint.jpg"), said(who, Profile::Libjpeg, what))?;
    Ok(())
}

/// Two photographs, each nine times: with each number that Exif has for the way up, and with 0, which is none. All of them are upright where somebody looks at the number.
fn upright(files: &mut Files, folder: &Path) -> Result<()> {
    for name in ["Landscape", "Portrait"] {
        let own = |number: u32| folder.join(format!("{name}_{number}.jpg"));
        for number in 0..=8 {
            for profile in [Profile::Chromium, Profile::Firefox, Profile::Webkit] {
                let what = What::Alike(own(1));
                files.say(
                    &format!("upright/{name}_{number}"),
                    &own(number),
                    said("its author", profile, what),
                )?;
            }
        }
    }
    Ok(())
}
