//! The log of a suite's last run: how every run ended. The scoreboard (spec 004 FR14) and the expectations
//! can be made from it without running anything again.

use std::fs::File;
use std::io::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};

use crate::expectations::{Key, part_of};
use crate::judge::{Status, Verdict};
use crate::runs::Mode;

/// The first line: what ran.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ran {
    pub slices: Vec<String>,
    /// The commit.
    pub origin: String,
    /// The step budget of each run.
    pub steps: u64,
    /// How many runs of the slices were left out, for how they end is known and it takes long.
    pub left: usize,
}

/// Every other line: a run, and how it ended.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Logged {
    pub test: String,
    pub mode: Mode,
    pub status: Status,
    pub why: String,
    /// The steps the run took, when it answered.
    pub steps: Option<u64>,
    /// How long it could run: without what it waited for a processor.
    pub seconds: f64,
    /// The most memory that its runner had, in MiB. Those of the runs before it in the same process count as well.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub megabytes: Option<u64>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub parts: Vec<Part>,
}

/// A part of a run that has an end of its own: a subtest of a page (spec 004 FR2).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Part {
    /// What it is called in its run. No other part of the run is.
    pub name: String,
    pub status: Status,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub why: String,
}

impl Part {
    pub fn verdict(&self) -> Verdict {
        Verdict { status: self.status, why: self.why.clone() }
    }
}

impl Logged {
    pub fn key(&self) -> Key {
        (self.test.clone(), self.mode)
    }

    pub fn verdict(&self) -> Verdict {
        Verdict { status: self.status, why: self.why.clone() }
    }

    /// Its parts, each as what the expectations call it.
    pub fn parts(&self) -> impl Iterator<Item = (Key, &Part)> {
        self.parts.iter().map(|part| ((part_of(&self.test, &part.name), self.mode), part))
    }

    /// What it counts for: each of its parts, and the run itself when it has none or did not end well.
    pub fn statuses(&self) -> impl Iterator<Item = Status> {
        let itself = (self.parts.is_empty() || self.status != Status::Pass).then_some(self.status);
        itself.into_iter().chain(self.parts.iter().map(|part| part.status))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Log {
    pub ran: Ran,
    pub runs: Vec<Logged>,
}

impl Log {
    pub fn read(text: &str) -> Result<Log> {
        let mut lines = text.lines().enumerate();
        let (_, first) = lines.next().context("the log of the last run is empty")?;
        let ran = serde_json::from_str(first).context("reading what the last run was of")?;
        let read = |(i, line)| serde_json::from_str(line).with_context(|| format!("line {}", i + 1));
        let runs = lines.map(read).collect::<Result<_>>().context("reading the log of the last run")?;
        Ok(Log { ran, runs })
    }

    /// The log of the last run that is there. One that was cut off has left what it knew beside it, and then this is
    /// the log of a run before the last.
    pub fn of_last_run(path: &Path) -> Result<Log> {
        ensure!(
            !unfinished(path).exists(),
            "the last run was cut off, and {} has what it knew: `--resume` goes on with it",
            unfinished(path).display()
        );
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        Log::read(&text)
    }

    pub fn write(&self, path: &Path) -> Result<()> {
        make_directory(path)?;
        std::fs::write(path, self.text()?).with_context(|| format!("writing {}", path.display()))
    }

    fn text(&self) -> Result<String> {
        let mut text = line(&self.ran)?;
        for run in &self.runs {
            text += &line(run)?;
        }
        Ok(text)
    }
}

fn line(value: &impl Serialize) -> Result<String> {
    Ok(serde_json::to_string(value)? + "\n")
}

fn make_directory(path: &Path) -> Result<()> {
    let directory = path.parent().context("the log has no directory")?;
    std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))
}

/// Where a run writes its log while it goes on.
pub(crate) fn unfinished(path: &Path) -> PathBuf {
    let mut name = path.file_name().unwrap_or_default().to_os_string();
    name.push(".part");
    path.with_file_name(name)
}

/// The log of a run that goes on: each result is in it as soon as it is known, for a run takes hours and a machine can
/// stop.
pub struct Going {
    file: File,
    path: PathBuf,
}

impl Going {
    /// Start a log, or go on with one that was cut off, whose results come first.
    pub fn start(path: &Path, log: &Log) -> Result<Going> {
        make_directory(path)?;
        let path = unfinished(path);
        let mut file = File::create(&path).with_context(|| format!("creating {}", path.display()))?;
        file.write_all(log.text()?.as_bytes()).with_context(|| format!("writing {}", path.display()))?;
        Ok(Going { file, path })
    }

    /// The results of a run that was cut off. It has to have been of the same runs on the same commit: then whatever is
    /// not in it ends as it would have ended.
    pub fn left(path: &Path, ran: &Ran) -> Result<Vec<Logged>> {
        let path = unfinished(path);
        let text = std::fs::read_to_string(&path);
        let text = text.with_context(|| format!("no run was cut off: reading {}", path.display()))?;
        // The last line may have been cut off as well.
        let whole = text.rfind('\n').map_or("", |end| &text[..=end]);
        let log = Log::read(whole)?;
        ensure!(
            log.ran == *ran,
            "the run that was cut off was another one: of {} on {}, with {} steps a run and {} runs left out",
            log.ran.slices.join(", "),
            log.ran.origin,
            log.ran.steps,
            log.ran.left
        );
        Ok(log.runs)
    }

    pub fn add(&mut self, run: &Logged) -> Result<()> {
        let written = self.file.write_all(line(run)?.as_bytes());
        written.with_context(|| format!("writing {}", self.path.display()))
    }

    /// The run is over, and its results are in the log.
    pub fn end(self) -> Result<()> {
        std::fs::remove_file(&self.path).with_context(|| format!("removing {}", self.path.display()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR16, spec 004 FR14: what a run has left is read as it was written, a line for each run.
    #[test]
    fn the_last_run_can_be_read_again() {
        let ran = Ran { slices: vec!["a".into()], origin: "commit 1".into(), steps: 7, left: 2 };
        let run = |test: &str, mode, status, steps| Logged {
            test: test.into(),
            mode,
            status,
            why: "it \"says\"\nso".into(),
            steps,
            seconds: 0.5,
            megabytes: None,
            parts: Vec::new(),
        };
        let part = |name: &str, status, why: &str| Part { name: name.into(), status, why: why.into() };
        let runs = vec![
            run("a/b.js", Mode::Strict, Status::Fail, Some(3)),
            Logged { megabytes: Some(70), ..run("a/c", Mode::Only, Status::Crash, None) },
            Logged {
                parts: vec![part("one", Status::Pass, ""), part("the | other", Status::Fail, "1 is not 2")],
                ..run("a/d", Mode::Only, Status::Pass, None)
            },
        ];
        let log = Log { ran, runs };
        let path = std::env::temp_dir().join(format!("lean-web-log-{}/a.jsonl", std::process::id()));
        log.write(&path).unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::remove_dir_all(path.parent().unwrap()).unwrap();
        assert_eq!(text.lines().count(), 4);
        // spec 004 FR2: a part stands behind its run, and is counted, and so is a run that has none or did not end well.
        let parts = r#","parts":[{"name":"one","status":"pass"},{"name":"the | other","status":"fail","why":"1 is not 2"}]}"#;
        assert!(text.lines().nth(3).unwrap().ends_with(parts), "{text}");
        let keys: Vec<String> = log.runs[2].parts().map(|((test, _), _)| test).collect();
        assert_eq!(keys, ["a/d | one", "a/d | the | other"]);
        assert_eq!(log.runs[2].statuses().collect::<Vec<_>>(), [Status::Pass, Status::Fail]);
        let stopped = Logged { status: Status::Timeout, ..log.runs[2].clone() };
        assert_eq!(stopped.statuses().collect::<Vec<_>>(), [Status::Timeout, Status::Pass, Status::Fail]);
        assert_eq!(log.runs[1].statuses().collect::<Vec<_>>(), [Status::Crash]);
        assert_eq!(
            text.lines().nth(1).unwrap(),
            r#"{"test":"a/b.js","mode":"strict","status":"fail","why":"it \"says\"\nso","steps":3,"seconds":0.5}"#
        );
        assert_eq!(Log::read(&text).unwrap(), log);
        assert!(Log::read("").is_err());
    }

    /// spec 003 FR16, spec 002 FR13: a run that is cut off leaves what it knew, and only the same run goes on with it. Until
    /// then nothing takes an older log for the last one.
    #[test]
    fn a_run_that_was_cut_off_goes_on() {
        let directory = std::env::temp_dir().join(format!("lean-web-going-{}", std::process::id()));
        let path = directory.join("a.jsonl");
        let ran = Ran { slices: vec!["a".into()], origin: "commit 1".into(), steps: 7, left: 0 };
        let run = |test: &str| Logged {
            test: test.into(),
            mode: Mode::Only,
            status: Status::Pass,
            why: String::new(),
            steps: None,
            seconds: 1.0,
            megabytes: None,
            parts: Vec::new(),
        };
        assert!(Going::left(&path, &ran).unwrap_err().to_string().contains("no run was cut off"));
        let empty = Log { ran: ran.clone(), runs: vec![] };
        empty.write(&path).unwrap();
        let mut going = Going::start(&path, &empty).unwrap();
        going.add(&run("a/1")).unwrap();
        going.add(&run("a/2")).unwrap();
        // It stops in the middle of a line.
        going.file.write_all(b"{\"test\":\"a/3").unwrap();
        drop(going);
        assert!(Log::of_last_run(&path).unwrap_err().to_string().contains("was cut off"));
        assert_eq!(Going::left(&path, &ran).unwrap(), [run("a/1"), run("a/2")]);
        for other in [Ran { origin: "commit 2".into(), ..ran.clone() }, Ran { steps: 8, ..ran.clone() }] {
            assert!(Going::left(&path, &other).unwrap_err().to_string().contains("was another one"));
        }
        let log = Log { ran, runs: vec![run("a/1")] };
        let going = Going::start(&path, &log).unwrap();
        log.write(&path).unwrap();
        going.end().unwrap();
        assert_eq!(Log::of_last_run(&path).unwrap(), log);
        std::fs::remove_dir_all(&directory).unwrap();
    }
}
