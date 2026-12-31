//! A program that stands for a runner and writes down what that is asked and what it answers (spec 004 FR13).
//!
//! The cases of a comparison are its own: they come from a seed, and each crate makes them in its way. But it asks our program line by line, as every one does (spec 004 FR18), and is told by its path where that is. So `mutate` gives it `cargo xtask` in
//! the runner's place, with two variables: `LEAN_WEB_KEEP=<directory>`, and `LEAN_WEB_KEPT=<runner>`. That one starts a helper between its input and the runner, another one between the runner and its output, and becomes the runner itself, so that
//! whoever watches its memory or stops it has the right process. A helper passes on every line, and has written it down before: the first ones of each process, `<directory>/<process>.asked` and `.said`, where a line of one belongs to the same of the other.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs::File;
use std::io::{BufRead as _, BufReader, Write as _};
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use anyhow::{Context as _, Result};
use conformance::mutations::Kept;

use crate::repo::Repo;

/// What it is told: where to write, and what it stands for.
pub const KEEP: &str = "LEAN_WEB_KEEP";
pub const KEPT: &str = "LEAN_WEB_KEPT";

/// What a helper is told: the file that it writes.
const HELPS: &str = "LEAN_WEB_KEEP_HELPS";

/// How many lines of a process are written down, and how many bytes.
const LINES: usize = 2_000;
const BYTES: usize = 32 << 20;

/// What this program does when it stands for a runner; nothing when nobody has told it to.
pub fn in_its_place() -> Option<Result<ExitCode>> {
    let directory = std::env::var_os(KEEP)?;
    Some(match std::env::var_os(HELPS) {
        Some(file) => help(Path::new(&file)),
        None => stand(Path::new(&directory)),
    })
}

/// A copy of this program that stays: cargo puts a new one in its place when somebody builds it meanwhile, and a comparison starts the runner again and again.
pub fn of_itself(repo: &Repo) -> Result<PathBuf> {
    let place = repo.path("target/mutate/in-its-place");
    // The system still has the one that runs, also when its file is gone.
    let running = Path::new("/proc/self/exe");
    let own = if running.exists() {
        running.into()
    } else {
        std::env::current_exe().context("where this program is")?
    };
    let new = place.with_extension(std::process::id().to_string());
    std::fs::create_dir_all(place.parent().context("a file is in a directory")?)?;
    std::fs::copy(&own, &new).with_context(|| format!("copying {}", own.display()))?;
    std::fs::rename(&new, &place).with_context(|| format!("creating {}", place.display()))?;
    Ok(place)
}

/// Start both helpers, and become the runner.
fn stand(directory: &Path) -> Result<ExitCode> {
    let own = std::env::current_exe().context("where this program is")?;
    let helper = |end: &str| {
        let mut command = Command::new(&own);
        command.env(HELPS, directory.join(format!("{}.{end}", std::process::id()))).stderr(Stdio::null());
        command
    };
    let mut asked = helper("asked").stdin(Stdio::inherit()).stdout(Stdio::piped()).spawn()?;
    let mut said = helper("said").stdin(Stdio::piped()).stdout(Stdio::inherit()).spawn()?;
    let runner: OsString = std::env::var_os(KEPT).with_context(|| format!("{KEPT} is not set"))?;
    let mut command = Command::new(&runner);
    command.args(std::env::args_os().skip(1)).env_remove(KEEP).env_remove(KEPT);
    command.stdin(asked.stdout.take().context("no output of the first helper")?);
    command.stdout(said.stdin.take().context("no input of the second helper")?);
    // It comes back only when the runner could not be started.
    Err(command.exec()).with_context(|| format!("starting {}", runner.to_string_lossy()))
}

fn help(file: &Path) -> Result<ExitCode> {
    // Whoever has the number of an earlier process writes nothing: its lines would belong to others.
    let mut file = File::create_new(file).ok();
    let (mut input, mut output) = (BufReader::new(std::io::stdin().lock()), std::io::stdout().lock());
    let (mut lines, mut bytes, mut line) = (0, 0, Vec::new());
    loop {
        line.clear();
        if input.read_until(b'\n', &mut line)? == 0 {
            return Ok(ExitCode::SUCCESS);
        }
        lines += 1;
        bytes += line.len();
        if lines <= LINES && bytes <= BYTES {
            file.as_mut().map_or(Ok(()), |file| file.write_all(&line))?;
        }
        // Who listened can be gone, as when it had enough.
        if output.write_all(&line).and_then(|()| output.flush()).is_err() {
            return Ok(ExitCode::SUCCESS);
        }
    }
}

/// What was written down in a directory, each question once, and at most so many of them, evenly over all processes.
pub fn read(directory: &Path, most: usize) -> Result<Vec<Kept>> {
    let mut paths = Vec::new();
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        let path = entry?.path();
        if path.extension().is_some_and(|end| end == "asked") {
            paths.push(path);
        }
    }
    paths.sort();
    let lines = |path: &Path| -> Result<Vec<String>> {
        let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let text = String::from_utf8_lossy(&bytes);
        // One that was cut off is no line.
        Ok(text
            .split_inclusive('\n')
            .filter_map(|line| line.strip_suffix('\n'))
            .map(str::to_string)
            .collect())
    };
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut found = Vec::new();
    for path in paths {
        let said = path.with_extension("said");
        if !said.is_file() {
            continue;
        }
        for (asked, said) in lines(&path)?.into_iter().zip(lines(&said)?) {
            if !asked.trim().is_empty() && seen.insert(asked.clone()) {
                found.push(Kept { asked, said });
            }
        }
    }
    let step = found.len().div_ceil(most.max(1)).max(1);
    Ok(found.into_iter().step_by(step).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR13: what a runner is asked and what it answers is written down side by side, a question once, and a line that nobody has answered or that was cut off is no case.
    #[test]
    fn questions_are_kept_with_their_answers() {
        let directory = std::env::temp_dir().join(format!("lean-web-keep-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let write = |name: &str, text: &str| std::fs::write(directory.join(name), text).unwrap();
        write("1.asked", "{\"a\":1}\n{\"a\":2}\n{\"a\":3}\n");
        write("1.said", "1\n2\n");
        write("2.asked", "{\"a\":2}\n{\"a\":4}\n");
        write("2.said", "2\n4");
        write("3.asked", "{\"a\":5}\n");
        let kept = |asked: &str, said: &str| Kept { asked: asked.into(), said: said.into() };
        assert_eq!(read(&directory, 10).unwrap(), [kept("{\"a\":1}", "1"), kept("{\"a\":2}", "2")]);
        assert_eq!(read(&directory, 1).unwrap(), [kept("{\"a\":1}", "1")]);
        std::fs::remove_dir_all(&directory).unwrap();
    }
}
