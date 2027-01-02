//! The cases of `tests/profiles/wgsl/`, `tests/profiles/khronos/` and `tests/profiles/khronos-gles/` (spec 004 FR20, spec 067 FR4, FR8, FR11): what a browser, or WebGPU's conformance suite, does otherwise
//! than a text. The input is a line:
//!
//! - a module of WGSL, for which a profile gives `a module` or `an error`;
//! - `run <module>`: a compute shader behind the declarations of `programs::BUFFERS`, whose buffers are all 0 before. A profile gives the first four numbers of `ru`, in hexadecimal digits, or `an error` if that is no
//!   module or no pipeline;
//! - `texels <format> <bytes>`: a block of a compressed texture. A profile gives the first component of each texel as the bits of an `f32`, the texels of a row on a line.
//! - `frame <red> <green> <blue> <alpha>`: a frame of a video whose pixels have these numbers from 0 to 255, as an external texture (WebGPU §6.4.1). A profile gives what `textureLoad` has for a pixel, 255 times each number and
//!   as the nearest whole one, in hexadecimal digits, or `an error` where there are no such textures.
//! - `glsl <request>`: shaders of GLSL ES, as the program is asked for them (`webgl.rs`). A profile gives `a shader` where one compiles, `a program` where two link, the numbers of the outputs of one that ran,
//!   or `an error`. Where all browsers go against the text, the Lean does as they do (`DIFFERENCES.md`), and `text:` has what the text asks for.
//!
//! Browsers were asked for these when the cases were written, and the comments of each say which and when. The suite `shaders/profiles` holds our Lean to the files, and the comparisons with browsers
//! (`browser.rs`) hold each browser to what they say of it, before they look for anything else.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Asked, Case, GIVEN, Given, Inputs, Over, Suite, Verdict};
use serde_json::{Value, json};

use crate::blocks::Blocks;
use crate::programs::{BUFFERS, COUNT};

pub struct Profiles;

/// Where the cases are, from the root of the repository. The names of those of `wgsl` stand alone in the suite.
const FOLDERS: [(&str, &str); 4] = [
    ("tests/profiles/wgsl", ""),
    ("tests/profiles/khronos", "khronos/"),
    ("tests/profiles/khronos-gles", "khronos-gles/"),
    ("tests/profiles/webgpu", "webgpu/"),
];

/// What a case asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Input {
    Module(String),
    Run(String),
    Texels(Blocks),
    Frame([u8; 4]),
    Glsl(Value),
}

/// The shader that reads a pixel of a frame.
pub const OF_A_FRAME: &str = "@group(0) @binding(0) var t: texture_external; @group(0) @binding(1) var<storage, read_write> o: vec4u; \
     @compute @workgroup_size(1) fn main() { o = vec4u(round(textureLoad(t, vec2u(0)) * 255)); }";

impl Input {
    pub fn read(line: &str) -> Result<Input> {
        if let Some(code) = line.strip_prefix("run ") {
            return Ok(Input::Run(code.to_string()));
        }
        if let Some(pixel) = line.strip_prefix("frame ") {
            let all = pixel.split(' ').map(str::parse).collect::<Result<Vec<u8>, _>>()?;
            return Ok(Input::Frame(all.try_into().ok().context("a pixel has four numbers")?));
        }
        if let Some(request) = line.strip_prefix("glsl ") {
            return Ok(Input::Glsl(serde_json::from_str(request).context("a request is an object of JSON")?));
        }
        let Some(texels) = line.strip_prefix("texels ") else { return Ok(Input::Module(line.to_string())) };
        let (format, data) = texels.split_once(' ').context("`texels` has a format and bytes")?;
        Ok(Input::Texels(Blocks::of(format, data)?))
    }
}

/// The three buffers that a module reads, all 0.
pub fn zeros() -> [String; 3] {
    std::array::from_fn(|_| "00000000".repeat(COUNT))
}

/// What is asked to run a module that the program has as 1, with these bytes in the buffers that it reads: the pipeline, 2, and the buffers from 10 on.
pub fn preparations(buffers: &[String; 3]) -> Vec<Value> {
    let mut asks =
        vec![json!({ "ask": "compute pipeline", "id": 2, "module": 1, "entry": "main", "constants": [] })];
    for (i, digits) in buffers.iter().enumerate() {
        asks.push(json!({ "ask": "buffer", "id": 10 + i, "size": digits.len() / 2 }));
        asks.push(json!({ "ask": "write", "buffer": 10 + i, "offset": 0, "data": digits }));
        asks.push(json!({ "ask": "buffer", "id": 13 + i, "size": digits.len() / 2 }));
    }
    asks
}

/// The question that runs it.
pub fn dispatch(buffers: &[String; 3]) -> Value {
    let size = buffers[0].len() / 2;
    let bindings: Vec<Value> = (0..6)
        .map(|i| json!({ "group": 0, "binding": i, "buffer": 10 + i, "offset": 0, "size": size }))
        .collect();
    json!({ "ask": "dispatch", "pipeline": 2, "count": [1, 1, 1], "bindings": bindings })
}

/// What is asked to read a frame behind the module: its pipeline, 2, the frame as a texture with one pixel, 3, and the buffer, 15, that the numbers come into.
fn reading(pixel: [u8; 4]) -> Vec<Value> {
    let data = pixel.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
    let view = json!({
        "texture": 3, "format": "rgba8unorm", "dimension": "2d", "aspect": "all", "baseMipLevel": 0, "mipLevelCount": 1, "baseArrayLayer": 0,
        "arrayLayerCount": 1, "swizzle": "rgba", "can be filtered": true,
    });
    vec![
        json!({ "ask": "compute pipeline", "id": 2, "module": 1, "entry": "main", "constants": [] }),
        json!({ "ask": "texture", "id": 3, "format": "rgba8unorm", "size": [1, 1, 1], "volume": false, "levels": 1, "samples": 1 }),
        json!({ "ask": "write texels", "texture": 3, "level": 0, "layer": 0, "aspect": "all", "first": [0, 0, 0], "count": [1, 1, 1], "data": data }),
        json!({ "ask": "buffer", "id": 15, "size": 16 }),
        json!({ "ask": "dispatch", "pipeline": 2, "count": [1, 1, 1], "bindings": [
            { "group": 0, "binding": 0, "view": view }, { "group": 0, "binding": 1, "buffer": 15, "offset": 0, "size": 16 }] }),
        json!({ "ask": "read", "buffer": 15, "offset": 0, "size": 16 }),
    ]
}

/// The first numbers of a buffer, by its bytes.
pub fn numbers_of(digits: &str) -> Result<String> {
    let number = |i: usize| -> Result<String> {
        let own = digits.get(8 * i..8 * i + 8).context("a buffer has 16 bytes at least")?;
        Ok(format!("{:08x}", u32::from_str_radix(own, 16)?.swap_bytes()))
    };
    Ok((0..4).map(number).collect::<Result<Vec<_>>>()?.join(" "))
}

/// Rows of texels, by the bits of the first component of each.
pub fn rows_of(all: &[u32], width: usize) -> Vec<String> {
    let row = |row: &[u32]| row.iter().map(|bits| format!("{bits:08x}")).collect::<Vec<_>>().join(" ");
    all.chunks(width).map(row).collect()
}

/// What the program says at the end, as the files have it.
pub fn given(answer: &Value, width: usize) -> Result<Vec<String>> {
    if answer.get("refused").is_some() || answer.get("error").is_some() {
        return Ok(vec!["an error".into()]);
    }
    if answer.get("compiles").is_some() {
        return Ok(vec!["a shader".into()]);
    }
    if answer.get("links").is_some() {
        return Ok(vec!["a program".into()]);
    }
    if let Some(out) = answer.get("out").and_then(Value::as_array) {
        return Ok(vec![out.iter().map(Value::to_string).collect::<Vec<_>>().join(" ")]);
    }
    if let Some(digits) = answer.get("data").and_then(Value::as_str) {
        return Ok(vec![numbers_of(digits)?]);
    }
    if let Some(texels) = answer.get("texels") {
        let texels: Vec<Vec<u32>> = serde_json::from_value(texels.clone())?;
        let first: Option<Vec<u32>> = texels.iter().map(|own| own.first().copied()).collect();
        return Ok(rows_of(&first.context("a texel has a component")?, width));
    }
    Ok(vec!["a module".into()])
}

/// The cases of a folder by their names, in their order.
pub fn all(root: &Path) -> Result<Vec<(String, Given)>> {
    let mut found = Vec::new();
    for (folder, before) in FOLDERS {
        let folder = root.join(folder);
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let path = entry?.path();
            // A page that asks a browser has a directory, with what each one answered.
            if path.is_dir() {
                continue;
            }
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
            ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
            let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.to_string())?;
            found.push((format!("{before}{name}"), given));
        }
    }
    found.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

/// What the text asks for, where no profile does so.
const TEXT: &str = "text";

/// A case for each profile that a file says something of.
fn cases_of(name: &str, given: &Given) -> Result<Vec<Case>> {
    let input = Input::read(&given.input).with_context(|| name.to_string())?;
    let case = |(profile, gives): (&String, &Vec<String>)| -> Result<Case> {
        let module = |code: &str| json!({ "ask": "module", "id": 1, "profile": profile, "code": code });
        let (request, then, width) = match &input {
            Input::Module(code) => (module(code), Vec::new(), 0),
            Input::Run(code) => {
                let mut then = preparations(&zeros());
                then.push(dispatch(&zeros()));
                then.push(json!({ "ask": "read", "buffer": 15, "offset": 0, "size": 16 }));
                (module(&format!("{BUFFERS}{code}")), then, 0)
            }
            Input::Frame(pixel) => (module(OF_A_FRAME), reading(*pixel), 0),
            Input::Glsl(request) => (request.clone(), Vec::new(), 0),
            Input::Texels(blocks) => {
                let mut question = blocks.question();
                question["ask"] = json!("image");
                question["data"] = question["bytes"].take();
                let width = question["width"].as_u64().context("an image has a width")?;
                (question, Vec::new(), width)
            }
        };
        Ok(Case {
            id: format!("{name}/{profile}"),
            request,
            expected: json!({ "gives": gives, "notYet": given.not_yet.contains(profile), "then": then, "width": width }),
        })
    };
    given.gives.iter().filter(|(name, _)| *name != TEXT).map(case).collect()
}

impl Suite for Profiles {
    fn name(&self) -> &str {
        "profiles"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (name, given) in all(&inputs.own().join("../../.."))? {
            cases.extend(cases_of(&name, &given)?);
        }
        Ok(cases)
    }

    /// A module that is run has more questions behind the first, and the last one has its numbers.
    fn converse(&self, case: &Case, program: &mut Asked<'_>) -> Result<Verdict, Over> {
        let mut answer = program.ask(&case.request)?;
        for question in case.expected["then"].as_array().into_iter().flatten() {
            if answer.get("refused").is_some() {
                break;
            }
            answer = program.ask(question)?;
        }
        Ok(self.judge(case, &answer))
    }

    /// The Lean gives what the file says of a profile, or something else where it says `not yet`.
    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let width = case.expected["width"].as_u64().and_then(|n| usize::try_from(n).ok()).unwrap_or(0).max(1);
        let ours = match given(answer, width) {
            Ok(ours) => ours,
            Err(why) => return Verdict::fail(format!("gives nothing that a file can have: {why:#}")),
        };
        match (json!(ours) == case.expected["gives"], case.expected["notYet"] == true) {
            (true, false) | (false, true) => Verdict::pass(),
            (true, true) => Verdict::fail("does so by now, and the file says `not yet`"),
            (false, false) => Verdict::fail(format!("gives {}", ours.join(", "))),
        }
    }
}

/// Hold a browser to what the files say of it: `ask` has what it says, as the files have it, or nothing for what the comparison has no page for. How many cases that were.
pub fn held(
    root: &Path,
    browser: &str,
    mut ask: impl FnMut(&Input) -> Result<Option<Vec<String>>>,
) -> Result<usize> {
    let mut count = 0;
    for (name, given) in all(root)? {
        let Some(gives) = given.gives.get(browser) else { continue };
        let Some(theirs) = ask(&Input::read(&given.input)?).with_context(|| name.clone())? else { continue };
        if theirs != *gives {
            let (theirs, gives) = (theirs.join(", "), gives.join(", "));
            bail!("{browser} gives `{theirs}` for {name}, and the case says `{gives}`");
        }
        count += 1;
    }
    ensure!(count > 0, "no case says what {browser} does");
    Ok(count)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR20, spec 067 FR11: a profile has to give what its file says of it, and something else where the file says `not yet`.
    #[test]
    fn a_profile_is_held_to_its_file() {
        let text =
            "# not yet: firefox\n# Why.\n\nconst a = 1--2;\n\nstandard:\na module\nfirefox:\nan error\n";
        let cases = cases_of("minus", &Given::read(text).unwrap()).unwrap();
        let ids: Vec<&str> = cases.iter().map(|case| case.id.as_str()).collect();
        assert_eq!(ids, ["minus/firefox", "minus/standard"]);
        assert_eq!(
            cases[0].request,
            json!({ "ask": "module", "id": 1, "profile": "firefox", "code": "const a = 1--2;" })
        );
        let (taken, refused) =
            (json!({ "taken": true, "messages": [] }), json!({ "refused": "x", "place": 0 }));
        assert_eq!(Profiles.judge(&cases[1], &taken), Verdict::pass());
        assert_eq!(Profiles.judge(&cases[1], &refused), Verdict::fail("gives an error"));
        assert_eq!(Profiles.judge(&cases[0], &taken), Verdict::pass());
        assert_ne!(Profiles.judge(&cases[0], &refused), Verdict::pass());
    }

    /// spec 004 FR20, spec 067 FR8, FR11: what a shader writes, and the texels of a block, are held to a file number by number.
    #[test]
    fn numbers_are_held_to_their_file() {
        let of = |input: &str, gives: &str| {
            let text = format!("# Why.\n\n{input}\n\nstandard:\n{gives}\n");
            cases_of("one", &Given::read(&text).unwrap()).unwrap().remove(0)
        };
        let run = of("run fn main() {}", "c1c1c1c1 00000001 00000000 00000000");
        assert!(run.request["code"].as_str().unwrap().ends_with("fn main() {}"));
        let last = run.expected["then"].as_array().unwrap().last().unwrap();
        assert_eq!(*last, json!({ "ask": "read", "buffer": 15, "offset": 0, "size": 16 }));
        let numbers = |digits: &str| Profiles.judge(&run, &json!({ "data": digits }));
        assert_eq!(numbers("c1c1c1c1010000000000000000000000"), Verdict::pass());
        assert_ne!(numbers("c0c1c1c1010000000000000000000000"), Verdict::pass());
        assert_ne!(Profiles.judge(&run, &json!({ "refused": "x", "place": 0 })), Verdict::pass());

        let rows = "00000001 00000002 00000003 00000004\n".repeat(4);
        let block = of("texels bc4-r-unorm ff0088c6fa88c6fa", rows.trim_end());
        assert_eq!(
            (block.request["ask"].as_str(), block.request["width"].as_u64()),
            (Some("image"), Some(4))
        );
        assert_eq!(block.request["data"], "ff0088c6fa88c6fa");
        let texels = |last: u32| {
            let mut all: Vec<[u32; 4]> = (0..16).map(|i| [i % 4 + 1, 9, 9, 9]).collect();
            all[15][0] = last;
            Profiles.judge(&block, &json!({ "texels": all }))
        };
        assert_eq!(texels(4), Verdict::pass());
        assert_ne!(texels(5), Verdict::pass());
        assert!(Input::read("texels bc4-r-unorm").is_err() && Input::read("texels bc9 00").is_err());
    }

    /// spec 004 FR20, spec 067 FR4: shaders of GLSL ES are asked for as the examples ask, and what comes is held to the file.
    #[test]
    fn shaders_of_glsl_are_held_to_their_file() {
        let of = |input: &str, gives: &str| {
            let text = format!("# Why.\n\nglsl {input}\n\nstandard:\n{gives}\n");
            cases_of("one", &Given::read(&text).unwrap()).unwrap().remove(0)
        };
        let compiled = of(r#"{"ask":"compile","stage":"fragment","source":["a"]}"#, "a shader");
        assert_eq!(compiled.request, json!({ "ask": "compile", "stage": "fragment", "source": ["a"] }));
        let refused = json!({ "error": "x", "line": 1, "string": 0 });
        assert_eq!(Profiles.judge(&compiled, &json!({ "compiles": true })), Verdict::pass());
        assert_eq!(Profiles.judge(&compiled, &refused), Verdict::fail("gives an error"));
        let linked = of(r#"{"ask":"link","vertex":["a"],"fragment":["b"]}"#, "a program");
        assert_eq!(Profiles.judge(&linked, &json!({ "links": true })), Verdict::pass());
        let ran = of(r#"{"ask":"shade","fragment":["a"]}"#, "44 -1\ntext:\n24 -1");
        assert_eq!(Profiles.judge(&ran, &json!({ "out": [44, -1] })), Verdict::pass());
        assert_ne!(Profiles.judge(&ran, &json!({ "out": [24, -1] })), Verdict::pass());
        assert!(Input::read("glsl [").is_err());
    }

    /// spec 004 FR20: a browser that gives something else than a file says of it is told, and one of which no file says anything.
    #[test]
    fn browsers_are_held_to_the_files() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let of = |input: &Input| -> Vec<String> {
            let is_it =
                |(_, given): &(String, Given)| Input::read(&given.input).is_ok_and(|own| own == *input);
            all(&root).unwrap().into_iter().find(is_it).unwrap().1.gives["chromium"].clone()
        };
        assert!(held(&root, "chromium", |input| Ok(Some(of(input)))).unwrap() > 10);
        let mut left = 3;
        let wrong = held(&root, "chromium", |input| {
            left -= 1;
            Ok(Some(if left == 0 { vec!["something else".into()] } else { of(input) }))
        });
        assert!(wrong.is_err());
        assert!(held(&root, "nobody", |_| Ok(Some(Vec::new()))).is_err());
        assert!(held(&root, "chromium", |_| Ok(None)).is_err());
    }
}
