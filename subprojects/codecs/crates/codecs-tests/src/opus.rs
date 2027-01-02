//! The program of RFC 6716 with the changes of RFC 8251, which is asked for the answers of examples of Opus (spec 006 FR17, spec 068 FR19). It is taken out of the two texts and compiled with
//! nothing changed but that `opus.c` asks it: that needs a C compiler (`CC`, or `cc`), and takes some seconds the first time. No suite needs it.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use codecs_c::source::opus_files;
use conformance::examples::Asks;
use conformance::{Limits, Outcome, Program as Run, Worker, once};
use serde_json::{Value, json};

const DRIVER: &str = include_str!("opus.c");

/// What its own `Makefile` says, and that no product and sum are worked out as one: a `float` has the digits of its type.
const FLAGS: &[&str] = &[
    "-std=gnu89",
    "-O2",
    "-w",
    "-ffp-contract=off",
    "-DUSE_ALLOCA",
    "-Drestrict=",
    "-DOPUS_VERSION=\"1.0.0\"",
    "-DOPUS_BUILD",
];

pub struct Opus(Worker);

impl Opus {
    /// From the directory of RFC 6716, beside whose own that of RFC 8251 is.
    pub fn of(rfc: &Path) -> Result<Opus> {
        let program = Run { path: built(rfc)?, args: Vec::new() };
        Ok(Opus(Worker::new(program, Limits { steps: 0, time: Duration::from_secs(60), memory: 2_048 })))
    }

    fn answer(&mut self, question: &str) -> Result<Value> {
        match self.0.ask(&json!(question))? {
            Outcome::Answer(answer) => Ok(answer),
            other => bail!("the program of RFC 6716 gives no answer to {question}: {other:?}"),
        }
    }
}

impl Asks for Opus {
    fn name(&self) -> &str {
        "opus"
    }

    fn version(&mut self) -> Result<String> {
        let answer = self.answer("version")?;
        Ok(format!("{}+rfc8251", answer["version"].as_str().context("its version is a text")?))
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        let Some(question) = question(request) else { return Ok(None) };
        let answer = self.answer(&question)?;
        ensure!(answer.is_object(), "the program of RFC 6716 answers {answer}");
        Ok(Some(answer))
    }
}

/// The line of `opus.c` that asks the same as this request of the library's program; none for one that it does not know.
pub fn question(request: &Value) -> Option<String> {
    let texts = |of: &Value| -> Option<String> {
        let all: Option<Vec<&str>> = of.as_array()?.iter().map(Value::as_str).collect();
        Some(all?.join(" "))
    };
    let number = |name: &str, or: u64| request.get(name).map_or(Some(or), Value::as_u64);
    Some(match request["opus"].as_str()? {
        "decode" => {
            let layout = request.get("layout").map_or(Some("-"), Value::as_str)?;
            let (rate, channels, depth) =
                (number("rate", 48_000)?, number("channels", 1)?, number("depth", 32)?);
            format!("decode {rate} {channels} {depth} {layout} {}", texts(&request["packets"])?)
        }
        "frames" => {
            let is_delimited = request.get("delimited").map_or(Some(false), Value::as_bool)?;
            format!("frames {} {}", u8::from(is_delimited), request["packet"].as_str()?)
        }
        "read" => format!("read {} {}", or_nothing(request["bytes"].as_str()?), texts(&request["symbols"])?),
        "write" => format!("write {} {}", number("size", 1275)?, texts(&request["symbols"])?),
        "ilog" => {
            let all: Option<Vec<String>> =
                request["of"].as_array()?.iter().map(|own| Some(own.as_u64()?.to_string())).collect();
            format!("ilog {}", all?.join(" "))
        }
        _ => return None,
    })
}

fn or_nothing(bytes: &str) -> &str {
    if bytes.is_empty() { "-" } else { bytes }
}

/// The driver with the program of the RFC, compiled once beside this one.
fn built(rfc: &Path) -> Result<PathBuf> {
    let text = |name: &str| -> Result<String> {
        let all = rfc.parent().and_then(Path::parent).context("the directory of the inputs")?;
        let of = all.join(name);
        // Whatever its version is, there is one.
        let mut found = Vec::new();
        for own in std::fs::read_dir(&of).with_context(|| format!("reading {}", of.display()))? {
            let path = own?.path().join(format!("{name}.txt"));
            found.extend(path.is_file().then_some(path));
        }
        let [path] = &found[..] else { bail!("{} versions of {name}", found.len()) };
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
    };
    let (files, sources) = opus_files(&text("rfc6716")?, &text("rfc8251")?)?;
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    once("opus", "driver", &(&compiler, FLAGS, DRIVER, &files), |own| {
        let mut directories = std::collections::BTreeSet::new();
        for (path, text) in &files {
            let path = own.join(path);
            let directory = path.parent().context("a directory")?;
            std::fs::create_dir_all(directory)?;
            directories.insert(directory.to_path_buf());
            std::fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
        }
        std::fs::write(own.join("driver.c"), DRIVER)?;
        let mut command = Command::new(&compiler);
        command
            .args(FLAGS)
            .args(directories.iter().map(|own| format!("-I{}", own.display())))
            .arg("driver.c");
        // The driver has this one in it.
        command.args(sources.iter().filter(|path| !path.ends_with("/opus_decoder.c")));
        let done = command.args(["-lm", "-o", "driver"]).current_dir(own).output()?;
        let said = String::from_utf8_lossy(&done.stderr);
        ensure!(done.status.success(), "{compiler} failed ({}): {said}", done.status);
        Ok(own.join("driver"))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR11, spec 006 FR17: the program of the RFC is asked what the library is asked, and nothing for a request that it has no question for.
    #[test]
    fn requests_of_opus_are_questions() {
        let of = |request: Value| question(&request);
        let request = json!({ "opus": "decode", "channels": 2, "packets": ["fc00", "-960"] });
        assert_eq!(of(request).as_deref(), Some("decode 48000 2 32 - fc00 -960"));
        let request = json!({ "opus": "frames", "packet": "00" });
        assert_eq!(of(request).as_deref(), Some("frames 0 00"));
        let request = json!({ "opus": "read", "bytes": "", "symbols": ["logp:1"] });
        assert_eq!(of(request).as_deref(), Some("read - logp:1"));
        let request = json!({ "opus": "write", "size": 3, "symbols": ["bits:5,3"] });
        assert_eq!(of(request).as_deref(), Some("write 3 bits:5,3"));
        assert_eq!(of(json!({ "headers": "h264", "stream": "00" })), None);
    }
}
