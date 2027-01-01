//! The report of a release check, `target/check/release.json` (spec 004 FR10, Annex D; spec 007 FR11): the notes of a release have no number that is not in it. It is made of what the checks have
//! written, and of nothing that somebody types: each check's time and memory, each suite's runs for every version set, the records of the mutations, and the commits with their `Requirements:` lines. What it
//! cannot have yet it names in `missing`, so that nobody takes an empty list for one that was looked at.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result};
use conformance::{Status, Summary};
use serde::Serialize;

use crate::commits::labelled;
use crate::repo::{self, Repo};
use crate::{own_suites, suites};

/// Where the report is.
pub const FILE: &str = "target/check/release.json";

/// Where the cycle keeps how each check went.
const TIMES: &str = "target/cycle/outputs/times.json";

/// What the report has.
#[derive(Debug, Default, Serialize)]
pub struct Report {
    pub commit: String,
    /// When the check began and ended, in seconds since 1970.
    pub began: u64,
    pub ended: u64,
    pub sets: Vec<String>,
    /// Each check with how long it took and the most memory that it had, in MiB, the last time that it ran.
    pub checks: BTreeMap<String, Went>,
    /// For each suite and version set: its runs by status, and what those that do not pass say, with how many say it.
    pub suites: BTreeMap<String, BTreeMap<String, Runs>>,
    /// For each text whose mutations were tried, how many there are, and how many nothing noticed.
    pub mutations: BTreeMap<String, Mutations>,
    /// For each requirement that a commit since the last release says how far it is, what the last such line says.
    pub requirements: BTreeMap<String, String>,
    /// The commits since the last release by the lane that each names.
    pub commits_by_lane: BTreeMap<String, usize>,
    /// What the report is to have and has not yet, each with why.
    pub missing: Vec<String>,
}

#[derive(Debug, Default, Serialize, serde::Deserialize)]
pub struct Went {
    pub seconds: f64,
    pub megabytes: u64,
}

#[derive(Debug, Default, Serialize)]
pub struct Runs {
    pub counts: BTreeMap<Status, usize>,
    pub unexpected: usize,
    /// What the runs say that do not pass, each with how many.
    pub reasons: Vec<(String, usize)>,
}

#[derive(Debug, Default, Serialize)]
pub struct Mutations {
    pub all: usize,
    pub survived: usize,
    pub not_reached: usize,
}

/// Make the report of a check that began then and ran these version sets, and write it. What it says, in short.
pub fn write(repo: &Repo, sets: &[String], began: u64) -> Result<String> {
    let report = of(repo, sets, began)?;
    let path = repo.path(FILE);
    std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
    std::fs::write(&path, serde_json::to_string_pretty(&report)?)
        .with_context(|| format!("writing {FILE}"))?;
    let runs: usize =
        report.suites.values().flat_map(|of_set| of_set.values()).flat_map(|runs| runs.counts.values()).sum();
    Ok(format!(
        "{FILE}: {} checks, {} suites with {runs} runs, the mutations of {} texts, {} requirements, {} commits; not in it yet: {}",
        report.checks.len(),
        report.suites.len(),
        report.mutations.len(),
        report.requirements.len(),
        report.commits_by_lane.values().sum::<usize>(),
        report.missing.len()
    ))
}

fn of(repo: &Repo, sets: &[String], began: u64) -> Result<Report> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let mut report = Report {
        commit: git(&["rev-parse", "HEAD"])?.trim().to_string(),
        began,
        ended: crate::clock::seconds()?,
        sets: sets.to_vec(),
        ..Report::default()
    };
    let times = std::fs::read_to_string(repo.path(TIMES)).unwrap_or_default();
    report.checks = serde_json::from_str(&times).unwrap_or_default();
    let tree = crate::tree::Tree::load(repo)?;
    let names = suites::SUITES
        .iter()
        .map(ToString::to_string)
        .chain(own_suites::all(&tree)?.into_iter().map(|own| own.name));
    for suite in names {
        for set in sets {
            let Ok(Summary { counts, unexpected, reasons, .. }) = suites::last_summary(repo, &suite, set)
            else {
                report.missing.push(format!("{suite} with `{set}`: it wrote no summary"));
                continue;
            };
            let reasons = reasons.iter().map(|reason| (reason.cause.to_string(), reason.runs)).collect();
            report
                .suites
                .entry(suite.clone())
                .or_default()
                .insert(set.clone(), Runs { counts, unexpected, reasons });
        }
    }
    for (entry, record) in crate::measures::all_mutated(&tree)? {
        let all: usize = record.places.values().sum();
        report
            .mutations
            .insert(entry, Mutations { all, survived: record.survived, not_reached: record.not_reached });
    }
    let last =
        git(&["describe", "--tags", "--abbrev=0", "--match", "v0.*"]).ok().map(|tag| tag.trim().to_string());
    let range = last.as_ref().map_or("HEAD".to_string(), |tag| format!("{tag}..HEAD"));
    let log = git(&["log", "--reverse", "--format=%B%x01", &range])?;
    for message in log.split('\u{1}').filter(|message| !message.trim().is_empty()) {
        let lane = labelled(message, "Lane:").into_iter().next().unwrap_or_else(|| "no lane".to_string());
        *report.commits_by_lane.entry(lane).or_default() += 1;
        for line in labelled(message, "Requirements:") {
            if let Some((named, status)) = line.split_once(": ") {
                report.requirements.insert(named.trim().to_string(), status.trim().to_string());
            }
        }
    }
    if last.is_none() {
        report.missing.push("the last release: there is none, so all commits count".to_string());
    }
    report.missing.extend(
        [
            "what `fetch --latest` finds newer than the pins: the daily report of it is to be built (spec 004 FR10)",
            "the benchmarks: `bench` is to be built (spec 004 FR12)",
            "the programs of `tests/profiles/` that a profile does `not yet`: `profiles` writes no record of them yet (spec 004 FR20)",
            "the entries of `DIFFERENCES.md` since the last release: there is no release to compare with yet",
            "the steps that each timeout took with the release's budget: the summaries have the reasons only",
        ]
        .map(str::to_string),
    );
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10, spec 007 FR11: the report has every check, suite and commit that there is, and names what it cannot have yet; a suite that wrote nothing is named, and never counted with no runs.
    #[test]
    fn the_report_has_what_the_checks_wrote() {
        let scratch = crate::repo::Scratch::new("release");
        let repo = &scratch.0;
        let message = "One (spec 002 FR11)\n\nLane: net\nRequirements: spec 002 FR11: complete\nRead-by: nobody yet\nRan: all\nNot-run: nothing";
        scratch.commit(&[("a.txt", Some("a"))], message);
        let times = repo.path(TIMES);
        std::fs::create_dir_all(times.parent().unwrap()).unwrap();
        std::fs::write(
            &times,
            r#"{"test262":{"seconds":2247.0,"busy":1.0,"processors":160,"megabytes":44423}}"#,
        )
        .unwrap();
        std::fs::create_dir_all(repo.path("target/conformance")).unwrap();
        let summary = r#"{"unexpected":0,"stale":0,"counts":{"pass":6374,"fail":8},"reasons":[]}"#;
        std::fs::write(suites::summary_file(repo, "test262", "latest"), summary).unwrap();
        let report = of(repo, &["latest".to_string()], 1).unwrap();
        assert_eq!(report.checks["test262"].megabytes, 44423);
        assert_eq!(report.suites["test262"]["latest"].counts[&Status::Pass], 6374);
        assert_eq!(report.requirements["spec 002 FR11"], "complete");
        assert_eq!(report.commits_by_lane["net"], 1);
        assert!(report.missing.iter().any(|what| what.contains("bench")));
        assert!(!report.missing.iter().any(|what| what.starts_with("test262 with")));
    }
}
