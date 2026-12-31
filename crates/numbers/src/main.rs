#![forbid(unsafe_code)]
//! `numbers --node <program> --lean <program> [--seed <n>] [--count <n>] [--seconds <n>] [--case <calculation>]
//! [--different <file>]`: compare the exact model's Numbers with Node's (spec 012 FR10).
//!
//! It takes one seed, or as many from there on as start within `--seconds`; or only the calculations given by
//! `--case`. Each calculation whose results differ is a line of the file `--different`, which `--case` takes.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("numbers: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// Compare, print a line for each operation, and say whether all results agree.
fn run(args: &[String]) -> Result<bool> {
    let (mut node, mut lean, mut different) = (None, None, None);
    let (mut seed, mut count, mut seconds) = (1_u64, 20_000, 0);
    let mut given = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let value = args.next().with_context(|| format!("{arg} needs a value"))?;
        match arg.as_str() {
            "--node" => node = Some(PathBuf::from(value)),
            "--lean" => lean = Some(PathBuf::from(value)),
            "--different" => different = Some(PathBuf::from(value)),
            "--case" => given.push(value.clone()),
            "--seed" => seed = value.parse()?,
            "--count" => count = value.parse()?,
            "--seconds" => seconds = value.parse()?,
            _ => bail!("no option {arg}"),
        }
    }
    let node = node.context("which Node: --node <program>")?;
    let lean = lean.context("which Lean program: --lean <program>")?;
    let tallies = if given.is_empty() {
        let started = Instant::now();
        let first = seed;
        let mut tallies = numbers::compare(&node, &lean, numbers::cases(seed, count))?;
        while started.elapsed() < Duration::from_secs(seconds) {
            seed += 1;
            for (operation, tally) in numbers::compare(&node, &lean, numbers::random_cases(seed, count))? {
                tallies.entry(operation).or_default().add(tally);
            }
        }
        println!("seeds {first} to {seed}, {count} of each kind for each");
        tallies
    } else {
        numbers::compare(&node, &lean, given)?
    };
    for (operation, tally) in &tallies {
        println!(
            "{operation:7} {:>8} the same, {:>5} different, {:>5} unknown",
            tally.same,
            tally.different.len(),
            tally.unknown
        );
        for (line, ours, theirs) in tally.different.iter().take(10) {
            println!("  {line}: {ours}, and Node gives {theirs}");
        }
    }
    let same: usize = tallies.values().map(|tally| tally.same).sum();
    let differing: Vec<&str> =
        tallies.values().flat_map(|tally| &tally.different).map(|(line, ..)| line.as_str()).collect();
    if let Some(file) = different {
        let text: String = differing.iter().map(|line| format!("{line}\n")).collect();
        std::fs::write(&file, text).with_context(|| format!("writing {}", file.display()))?;
    }
    let cases = (same + differing.len(), differing.len());
    conformance::Compared::of(std::path::Path::new("."), cases, [])?.say()?;
    Ok(differing.is_empty())
}
