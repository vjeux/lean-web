//! FFmpeg, which is asked for the answers of examples (spec 006 FR17, spec 068 FR19). It is built from its pinned source with nothing in it but what `ffmpeg.c` asks: that
//! needs `make` and a C compiler (`CC`, or `cc`), and takes half a minute the first time. No suite needs it.

use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::examples::Asks;
use conformance::{Limits, Outcome, Program, Worker};
use serde_json::{Value, json};

const DRIVER: &str = include_str!("ffmpeg.c");

/// What is built of it. `h264_metadata` is what has the reader of H.264's headers.
const BUILT: &[&str] = &[
    "--disable-everything",
    "--disable-autodetect",
    "--disable-x86asm",
    "--disable-doc",
    "--disable-network",
    "--disable-programs",
    "--disable-avdevice",
    "--disable-avfilter",
    "--disable-avformat",
    "--disable-swscale",
    "--disable-swresample",
    "--enable-decoder=h264",
    "--enable-parser=h264",
    "--enable-bsf=h264_metadata",
];

const DEFINES: &[&str] = &["-DHAVE_AV_CONFIG_H", "-D_GNU_SOURCE", "-D_ISOC11_SOURCE"];

pub struct Ffmpeg(Worker);

impl Ffmpeg {
    /// From the directory of its source.
    pub fn of(source: &Path) -> Result<Ffmpeg> {
        let program = Program { path: built(source)?, args: Vec::new() };
        Ok(Ffmpeg(Worker::new(program, Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 })))
    }

    fn answer(&mut self, question: &str) -> Result<Value> {
        match self.0.ask(&json!(question))? {
            Outcome::Answer(answer) => Ok(answer),
            other => bail!("FFmpeg gives no answer to {question}: {other:?}"),
        }
    }
}

impl Asks for Ffmpeg {
    fn name(&self) -> &str {
        "ffmpeg"
    }

    fn version(&mut self) -> Result<String> {
        let answer = self.answer("version")?;
        Ok(answer["version"].as_str().context("its version is a text")?.to_string())
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        let Some(question) = question(request) else { return Ok(None) };
        let answer = self.answer(&question)?;
        ensure!(answer.is_object(), "FFmpeg answers {answer}");
        Ok(answer.get("unasked").is_none().then_some(answer))
    }
}

/// The line of `ffmpeg.c` that asks the same as this request of the library's program; none for one that it does not know.
fn question(request: &Value) -> Option<String> {
    let stream = request["stream"].as_str()?;
    if let Some(codec) = request["pictures"].as_str() {
        return Some(format!("pictures {codec} {stream}"));
    }
    let codec = request["headers"].as_str()?;
    let names: Option<Vec<&str>> = request["elements"].as_array()?.iter().map(Value::as_str).collect();
    Some(format!("headers {codec} {stream} {}", names?.join(",")))
}

/// The driver with FFmpeg's libraries. They are built once, beside this program.
fn built(source: &Path) -> Result<PathBuf> {
    let source = source.canonicalize().with_context(|| format!("no source in {}", source.display()))?;
    let compiler = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let mut key = DefaultHasher::new();
    (&source, &compiler, BUILT, DEFINES, DRIVER).hash(&mut key);
    let here = std::env::current_exe().context("where this program is")?;
    let directory = here.with_file_name(format!("ffmpeg-{:016x}", key.finish()));
    let program = directory.join("driver");
    if program.is_file() {
        return Ok(program);
    }
    eprintln!("compiling FFmpeg in {}", directory.display());
    // Several of these programs may be started at once, and each compiles for itself then.
    let own = directory.with_extension(std::process::id().to_string());
    std::fs::create_dir_all(&own).with_context(|| format!("creating {}", own.display()))?;
    run(Command::new(source.join("configure"))
        .arg(format!("--cc={compiler}"))
        .args(BUILT)
        .current_dir(&own))?;
    // It would otherwise ask git which commit it is of, and be told of another repository's.
    let release = source.join("RELEASE");
    let release =
        std::fs::read_to_string(&release).with_context(|| format!("reading {}", release.display()))?;
    let mut make = Command::new("make");
    make.arg("--silent")
        .arg(format!("-j{}", processors::share()))
        .arg(format!("REVISION={}", release.trim()));
    run(make.current_dir(&own))?;
    let driver = own.join("driver.c");
    std::fs::write(&driver, DRIVER).with_context(|| format!("writing {}", driver.display()))?;
    let mut link = Command::new(&compiler);
    link.args(["-O1", "-w", "-I."]).arg("-I").arg(&source).args(DEFINES).args(["-o", "driver", "driver.c"]);
    link.args(["libavcodec/libavcodec.a", "libavutil/libavutil.a", "-lm", "-lpthread"]);
    run(link.current_dir(&own))?;
    std::fs::create_dir_all(&directory).with_context(|| format!("creating {}", directory.display()))?;
    std::fs::rename(own.join("driver"), &program)
        .with_context(|| format!("creating {}", program.display()))?;
    std::fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
    Ok(program)
}

/// Run a command, and say what it said when it fails.
fn run(command: &mut Command) -> Result<()> {
    let done = command.output().with_context(|| format!("starting {command:?}"))?;
    let said = String::from_utf8_lossy(&done.stderr);
    ensure!(done.status.success(), "{command:?} failed ({}): {said}", done.status);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR17: FFmpeg is asked what the library is asked, and nothing for a request that it has no question for.
    #[test]
    fn requests_are_questions() {
        let request = json!({ "headers": "h264", "stream": "000001", "elements": ["a", "b[1]"] });
        assert_eq!(question(&request).as_deref(), Some("headers h264 000001 a,b[1]"));
        let request = json!({ "pictures": "h264", "stream": "000001" });
        assert_eq!(question(&request).as_deref(), Some("pictures h264 000001"));
        assert_eq!(question(&json!({ "headers": "h264", "stream": "000001" })), None);
        assert_eq!(question(&json!({ "codec": "vp9", "frames": [] })), None);
    }
}
