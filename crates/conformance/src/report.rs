//! The scoreboard of a suite (spec 004 FR14): counts per status, what changed since the last release,
//! and the slowest runs. It reads the log of the last run; it runs nothing.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Result, ensure};

use crate::expectations::{Cause, Expectations, Key, is_in, show_key};
use crate::judge::Status;
use crate::log::{Log, Logged, Ran};
use crate::runs::Mode;

/// How many of the slowest runs are shown.
const SLOWEST: usize = 10;

/// A table of the counts, for the slices the expectations name, and what stands out. The last run has to
/// have been of all of them: the counts of a part would pass for the counts of the suite, and what did not
/// run for progress since the release.
///
/// `released` is the last release and its expectations file, when there is one. A run that passes with more
/// than `landing` steps is long.
pub fn report(
    title: &str,
    log: &Log,
    expected: &Expectations,
    released: Option<(&str, &Expectations)>,
    landing: u64,
) -> Result<String> {
    let Log { ran, runs } = log;
    let covered = |slice: &str| ran.slices.iter().any(|of| is_in(slice, of));
    let missing: Vec<&str> = expected.slices.iter().map(String::as_str).filter(|s| !covered(s)).collect();
    ensure!(
        missing.is_empty(),
        "the last run was not of the whole suite; it left out {}",
        missing.join(", ")
    );
    ensure!(
        ran.left == 0 || ran.steps > landing,
        "the last run was for a landing, and left {} runs to the cycle: `--budget cycle` has all",
        ran.left
    );
    // What was left out counts as what it is listed as.
    let has_run: BTreeSet<Key> = runs.iter().map(Logged::key).collect();
    let left: Vec<(&Key, &Cause)> = expected.listed().filter(|(key, _)| !has_run.contains(key)).collect();
    ensure!(
        left.len() == ran.left,
        "the last run left out {} runs, and {} that are listed have not run: the expectations have changed since",
        ran.left,
        left.len()
    );
    let Ran { origin, steps, .. } = &ran;
    let total = runs.len() + left.len();
    let mut out = format!("{title}, on {origin}, at most {steps} steps a run: {total} runs\n\n");

    let header: Vec<&str> = Status::ALL.iter().map(|s| s.name()).collect();
    writeln!(out, "| slice | runs | {} |", header.join(" | "))?;
    writeln!(out, "|---|{}", "---|".repeat(1 + Status::ALL.len()))?;
    let all: Vec<(&str, Status)> = (runs.iter())
        .flat_map(|run| run.statuses().map(|status| (run.test.as_str(), status)))
        .chain(left.iter().map(|((test, _), cause)| (test.as_str(), cause.status)))
        .collect();
    let mut row = |name: &str, is_there: &dyn Fn(&str) -> bool| {
        let there: Vec<Status> = all.iter().filter(|(test, _)| is_there(test)).map(|(_, s)| *s).collect();
        let counts = Status::ALL.map(|status| there.iter().filter(|s| **s == status).count());
        writeln!(out, "| {name} | {} | {} |", there.len(), counts.map(|n| n.to_string()).join(" | "))
    };
    for slice in &expected.slices {
        row(slice, &|test| is_in(test, slice))?;
    }
    row("all", &|_| true)?;
    if !left.is_empty() {
        writeln!(
            out,
            "\n{} of them were not run again: they are listed as long, or as cut short with the cycle's budget.",
            left.len()
        )?;
    }

    out.push('\n');
    match released {
        None => out.push_str("No release yet to compare with.\n"),
        Some((tag, before)) => {
            // Only what the release ran can have changed since.
            let mut now: BTreeMap<Status, usize> = BTreeMap::new();
            for (_, status) in all.iter().filter(|(test, _)| before.runs(test)) {
                *now.entry(*status).or_default() += 1;
            }
            writeln!(out, "Since {tag}, in the slices it ran:")?;
            for status in Status::ALL.iter().filter(|s| **s != Status::Pass) {
                let (was, is) = (before.count(*status), now.get(status).copied().unwrap_or(0));
                writeln!(out, "- {}: {was} → {is}", status.name())?;
            }
        }
    }

    // As they are listed, with what explains them.
    let mut reasons: BTreeMap<Cause, usize> = BTreeMap::new();
    for run in runs {
        if let Some(cause) = Cause::of(&run.verdict(), run.steps, landing) {
            let explained = expected.of(&run.key()).filter(|l| l.explained.is_some() && l.covers(&cause));
            *reasons.entry(explained.cloned().unwrap_or(cause)).or_default() += 1;
        }
    }
    for (_, cause) in left {
        *reasons.entry(cause.clone()).or_default() += 1;
    }
    let mut reasons: Vec<(Cause, usize)> = reasons.into_iter().collect();
    reasons.sort_by_key(|(_, runs)| std::cmp::Reverse(*runs));
    writeln!(out, "\n{} reasons:", reasons.len())?;
    for (cause, runs) in reasons {
        writeln!(out, "- {runs} {cause}")?;
    }

    let mut slowest: Vec<&Logged> = runs.iter().collect();
    slowest
        .sort_by(|a, b| (b.steps, b.seconds).partial_cmp(&(a.steps, a.seconds)).expect("times are numbers"));
    writeln!(
        out,
        "\n{}:",
        if slowest.iter().any(|run| run.steps.is_some()) { "Most steps" } else { "Slowest" }
    )?;
    for run in slowest.iter().take(SLOWEST) {
        // The cases of a sub-project have no steps.
        let steps = match (run.steps, run.mode) {
            (Some(steps), _) => format!("{steps} steps, "),
            (None, Mode::Only) => String::new(),
            (None, _) => "no answer, ".to_string(),
        };
        writeln!(out, "- {}: {steps}{:.2} s, {}", show_key(&run.key()), run.seconds, run.status.name())?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LOG: &str = r#"{"slices":["a","b"],"origin":"commit 1","steps":40,"left":0}
{"test":"a/w.js","mode":"strict","status":"fail","why":"w","steps":5,"seconds":0.1}
{"test":"a/x.js","mode":"strict","status":"pass","why":"","steps":21,"seconds":0.1}
{"test":"a/y.js","mode":"strict","status":"fail","why":"w","steps":30,"seconds":0.3}
{"test":"b/z.js","mode":"module","status":"timeout","why":"out of time","steps":null,"seconds":9.0}
"#;

    /// spec 004 FR14: the scoreboard counts every status per slice, says what changed since the last
    /// release, and names the slowest runs.
    #[test]
    fn scoreboard_counts_and_compares() {
        let expected = Expectations::read("run a\nrun b\n").unwrap();
        let first = report("demo", &Log::read(LOG).unwrap(), &expected, None, 20).unwrap();
        for part in [
            "demo, on commit 1, at most 40 steps a run: 4 runs",
            "| slice | runs | pass | fail | crash | timeout | skip |",
            "| a | 3 | 1 | 2 | 0 | 0 | 0 |",
            "| b | 1 | 0 | 0 | 0 | 1 | 0 |",
            "| all | 4 | 1 | 2 | 0 | 1 | 0 |",
            "No release yet",
            "3 reasons:\n- 2 fail: w\n- 1 long: passes, with more steps than a landing waits for\n- 1 timeout: out of time",
            "Most steps:\n- a/y.js [strict]: 30 steps, 0.30 s, fail\n- a/x.js",
        ] {
            assert!(first.contains(part), "no `{part}` in:\n{first}");
        }
        let before =
            Expectations::read("run a\n\nfail: w\n  a/v.js [strict]\n  a/w.js [strict]\n  a/y.js [strict]\n")
                .unwrap();
        let second = report("demo", &Log::read(LOG).unwrap(), &expected, Some(("v1", &before)), 20).unwrap();
        assert!(second.contains("Since v1, in the slices it ran:\n- fail: 3 → 2\n"), "{second}");
        assert!(second.contains("- timeout: 0 → 0"), "{second}");
        assert!(Log::read("{").is_err());
    }

    /// spec 004 FR14, spec 002 FR13: a run of a part of the suite makes no scoreboard, and what is missing
    /// is named; nor does one that left the long runs out.
    #[test]
    fn the_scoreboard_needs_the_whole_suite() {
        let expected = Expectations::read("run a/b\nrun c\n").unwrap();
        for (slices, missing) in [
            (r#"["a/b","c"]"#, None),
            (r#"["a","c"]"#, None),
            (r#"["a/b"]"#, Some("left out c")),
            (r#"["a/b/x.js","c"]"#, Some("left out a/b")),
            (r#"["a/bc","c"]"#, Some("left out a/b")),
            (r#"[]"#, Some("left out a/b, c")),
        ] {
            let made = report(
                "demo",
                &Log::read(&format!("{{\"slices\":{slices},\"origin\":\"x\",\"steps\":1,\"left\":0}}\n"))
                    .unwrap(),
                &expected,
                None,
                1,
            );
            match missing {
                None => assert!(made.is_ok(), "{slices}"),
                Some(what) => assert!(made.unwrap_err().to_string().ends_with(what), "{slices}"),
            }
        }
        let some = LOG.replace("\"left\":0", "\"left\":2");
        let expected = Expectations::read("run a\nrun b\n").unwrap();
        let landing = report("demo", &Log::read(&some).unwrap(), &expected, None, 40);
        assert!(landing.unwrap_err().to_string().contains("left 2 runs to the cycle"));
        // What was left out counts as what it is listed as; when that is not the same any more, nobody can say.
        let changed =
            report("demo", &Log::read(&some).unwrap(), &expected, None, 20).unwrap_err().to_string();
        assert!(changed.contains("the expectations have changed since"), "{changed}");
        let expected =
            "run a\nrun b\n\nlong: l\n  a/l.js [strict]\n\ntimeout: out of steps\n  b/t.js [strict]\n";
        let expected = Expectations::read(expected).unwrap();
        let cycle = report("demo", &Log::read(&some).unwrap(), &expected, None, 20).unwrap();
        for part in [
            "6 runs",
            "| all | 6 | 2 | 2 | 0 | 2 | 0 |",
            "2 of them were not run again",
            "1 timeout: out of steps",
        ] {
            assert!(cycle.contains(part), "no `{part}` in:\n{cycle}");
        }
    }
}
