//! `cargo xtask unread`: the commits on `main` that nobody else has read yet, by lane, the oldest first, with how many lines each changes (spec 002 FR11). What works lands first and is read
//! on `main`, so a landed commit says `Read-by: nobody yet`, and its message cannot change afterwards. Whoever reads it signs it in `read.txt` then (`--sign`), as `readings.txt` has it for units;
//! on Jan 1 2027 there were 223 such commits since Dec 31, 15:00, and nothing counted them.
//!
//! A line of `read.txt` is `<commit> <lane> <when it was written> <subject>`: a rebase gives a commit another hash, and the time at which it was written and its subject stay. The reader is another lane
//! than the one that wrote it, and has read all of it; a part is said in the commit's own `Read-by:` before it lands.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::commits;
use crate::lanes::Lanes;
use crate::repo::{self, Repo};

/// Who has read which landed commit, a line for each.
pub const FILE: &str = "read.txt";

/// From when on commits land unread (spec 006 DEC-23): Dec 31 2026, 15:00 UTC.
const SINCE: u64 = 1_798_729_200;

/// So many are shown of a lane, and the rest are counted.
const SHOWN: usize = 12;

/// A commit on `main` that somebody else still has to read.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Unread {
    hash: String,
    lane: String,
    written: u64,
    subject: String,
    /// The lines that it adds and removes, without what generators write.
    lines: usize,
}

/// A signature: this lane has read the commit that was written then and is called so.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Signed {
    lane: String,
    written: u64,
    subject: String,
}

impl Signed {
    /// `<commit> <lane> <when> <subject>`, where the commit is for whoever reads the file.
    fn of(line: &str) -> Result<Signed> {
        let wrong =
            || format!("`{line}` is no line of {FILE}: `<commit> <lane> <when it was written> <subject>`");
        let mut words = line.splitn(4, ' ');
        let (_, lane, written, subject) = (words.next(), words.next(), words.next(), words.next());
        let (Some(lane), Some(written), Some(subject)) = (lane, written, subject) else { bail!(wrong()) };
        Ok(Signed {
            lane: lane.to_string(),
            written: written.parse().with_context(wrong)?,
            subject: subject.to_string(),
        })
    }

    fn is_of(&self, commit: &Unread) -> bool {
        self.written == commit.written && self.subject == commit.subject
    }
}

/// What the file says, and what is wrong with it.
fn signed(text: &str) -> (Vec<Signed>, Vec<String>) {
    let (mut all, mut wrong) = (Vec::new(), Vec::new());
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        match Signed::of(line) {
            Ok(own) => all.push(own),
            Err(why) => wrong.push(format!("{why:#}")),
        }
    }
    (all, wrong)
}

/// The commits of `main` since `SINCE` that say that nobody has read them, the oldest first, and the signatures of them.
fn on_main(repo: &Repo, main: &str, since: u64) -> Result<Vec<Unread>> {
    let format = "--format=%x01%h%x00%at%x00%s%x00%B%x00";
    let log = repo::output(repo.command("git").args([
        "log",
        "--reverse",
        "--no-merges",
        &format!("--since=@{since}"),
        "--numstat",
        format,
        main,
    ]))?;
    let mut found = Vec::new();
    for entry in log.split('\u{1}').filter(|entry| !entry.trim().is_empty()) {
        let parts: Vec<&str> = entry.splitn(5, '\0').collect();
        let [hash, written, subject, message, stat] = parts[..] else { bail!("reading the log of {main}") };
        if !commits::waits_for_a_reader(message) {
            continue;
        }
        let lane =
            commits::labelled(message, "Lane:").into_iter().next().unwrap_or_else(|| "no lane".to_string());
        found.push(Unread {
            hash: hash.to_string(),
            lane,
            written: written.parse().context("reading when a commit was written")?,
            subject: subject.to_string(),
            lines: lines(stat),
        });
    }
    Ok(found)
}

/// The lines that `--numstat` counts, without those of files that generators write: nobody reads those.
fn lines(stat: &str) -> usize {
    let one = |line: &str| -> Option<usize> {
        let mut words = line.split('\t');
        let (added, removed, path) = (words.next()?, words.next()?, words.next()?);
        if crate::generate::is_generated(path) {
            return Some(0);
        }
        // A binary file has `-`: a line of it.
        Some(added.parse().unwrap_or(1) + removed.parse().unwrap_or(0))
    };
    stat.lines().filter_map(one).sum()
}

/// What nobody has read, by lane, and how many commits and lines that is.
fn show(left: &[&Unread], now: u64) -> String {
    let mut by_lane: BTreeMap<&str, Vec<&Unread>> = BTreeMap::new();
    for commit in left {
        by_lane.entry(&commit.lane).or_default().push(commit);
    }
    let lines: usize = left.iter().map(|commit| commit.lines).sum();
    let mut out = format!(
        "{} commits on main that nobody else has read yet, with {lines} lines (spec 002 FR11)",
        left.len()
    );
    if let Some(oldest) = left.iter().map(|commit| commit.written).min() {
        let _ = write!(out, "; the oldest is {} hours old", now.saturating_sub(oldest) / 3600);
    }
    out.push('\n');
    let mut lanes: Vec<(&str, Vec<&Unread>)> = by_lane.into_iter().collect();
    lanes.sort_by_key(|(_, own)| std::cmp::Reverse(own.len()));
    for (lane, own) in lanes {
        let lines: usize = own.iter().map(|commit| commit.lines).sum();
        let _ = writeln!(out, "\n{lane}: {} commits, {lines} lines", own.len());
        for commit in own.iter().take(SHOWN) {
            let _ = writeln!(
                out,
                "  {} {} {:>6} lines  {}",
                commit.hash, commit.written, commit.lines, commit.subject
            );
        }
        if own.len() > SHOWN {
            let _ = writeln!(out, "  and {} more", own.len() - SHOWN);
        }
    }
    let _ = write!(
        out,
        "\nWho has read one signs it: `cargo xtask unread --sign <lane> <commit>…`, which writes {FILE}."
    );
    out
}

/// `cargo xtask unread [--sign <lane> <commit>…]`.
pub fn unread(repo: &Repo, args: &Args) -> Result<Verdict> {
    let main = args.value("main").unwrap_or("origin/main");
    let since = match args.value("since") {
        Some(seconds) => seconds
            .parse()
            .with_context(|| format!("`--since {seconds}` is no time in seconds since 1970"))?,
        None => SINCE,
    };
    let all = on_main(repo, main, since)?;
    let text = std::fs::read_to_string(repo.path(FILE)).unwrap_or_default();
    let (signatures, wrong) = signed(&text);
    ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
    if let Some(lane) = args.value("sign") {
        let lanes = Lanes::of(repo)?.names();
        ensure!(lanes.contains(lane), "`{lane}` is no lane of xtask/lanes.toml");
        let mut new = text.clone();
        for asked in &args.positional {
            let commit =
                all.iter().find(|commit| commit.hash.starts_with(asked.as_str()) && asked.len() >= 7);
            let commit =
                commit.with_context(|| format!("{asked} is no commit on {main} that waits for a reader"))?;
            ensure!(commit.lane != *lane, "{} is {lane}'s own: another lane reads it", commit.hash);
            if signatures.iter().any(|own| own.lane == *lane && own.is_of(commit)) {
                continue;
            }
            let _ = writeln!(new, "{} {lane} {} {}", commit.hash, commit.written, commit.subject);
        }
        std::fs::write(repo.path(FILE), new).with_context(|| format!("writing {FILE}"))?;
    }
    let text = std::fs::read_to_string(repo.path(FILE)).unwrap_or_default();
    let signatures = signed(&text).0;
    let is_read =
        |commit: &&Unread| signatures.iter().any(|own| own.lane != commit.lane && own.is_of(commit));
    let left: Vec<&Unread> = all.iter().filter(|commit| !is_read(commit)).collect();
    println!("{}", show(&left, crate::clock::seconds()?));
    Ok(Verdict::Pass)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 002 FR11: every landed commit that says that nobody has read it is counted, by lane and by lines, until another lane signs it; a rebase changes nothing of that, and its own lane cannot sign it.
    #[test]
    fn what_nobody_has_read_on_main_is_counted() {
        let scratch = Scratch::new("unread");
        let repo = &scratch.0;
        let message = |subject: &str, lane: &str, reader: &str| {
            format!(
                "{subject} (spec 002 FR11)\n\nLane: {lane}\nRead-by: {reader}\nRan: all\nNot-run: nothing"
            )
        };
        scratch.commit(&[("xtask/lanes.toml", Some(LANES))], &message("Lanes", "coordinator", "parser"));
        let one = scratch.commit(&[("a.rs", Some("1\n2\n3"))], &message("One", "net", "nobody yet"));
        scratch.commit(&[("b.rs", Some("1"))], &message("Two", "net", "crypto"));
        let three =
            scratch.commit(&[("c.rs", Some("1\n2"))], &message("Three", "crypto", "nobody yet (the tests)"));
        let run = |words: &[&str]| -> Result<Verdict> {
            let argv: Vec<String> = ["unread", "--main", "HEAD", "--since", "0"]
                .iter()
                .chain(words)
                .map(ToString::to_string)
                .collect();
            match crate::cli::parse(crate::COMMANDS, &argv) {
                Ok(crate::cli::Request::Run(_, args)) => unread(repo, &args),
                _ => panic!("{argv:?}"),
            }
        };
        let said = |words: &[&str]| {
            run(words).unwrap();
            let text = std::fs::read_to_string(repo.path(FILE)).unwrap_or_default();
            let all = on_main(repo, "HEAD", 0).unwrap();
            let signatures = signed(&text).0;
            let left: Vec<String> = all
                .iter()
                .filter(|commit| !signatures.iter().any(|own| own.lane != commit.lane && own.is_of(commit)))
                .map(|commit| format!("{} {} {}", commit.lane, commit.subject, commit.lines))
                .collect();
            left
        };
        assert_eq!(said(&[]), ["net One (spec 002 FR11) 3", "crypto Three (spec 002 FR11) 2"]);
        assert_eq!(said(&["--sign", "net", &three]), ["net One (spec 002 FR11) 3"]);
        // Its own lane does not read it, nobody who is no lane does, and a commit that nobody waits for is none to sign.
        assert!(run(&["--sign", "net", &one]).is_err() && run(&["--sign", "nobody", &one]).is_err());
        assert!(run(&["--sign", "crypto", "0000000"]).is_err());
        // What is signed is known by its time and subject, whatever hash a rebase gives the commit.
        let text = std::fs::read_to_string(repo.path(FILE)).unwrap();
        std::fs::write(repo.path(FILE), text.replacen(&three, "0000000", 1)).unwrap();
        assert_eq!(said(&[]), ["net One (spec 002 FR11) 3"]);
        std::fs::write(repo.path(FILE), "a line\n").unwrap();
        assert!(run(&[]).is_err());
    }

    const LANES: &str = "[net]\nfree = \"x\"\n\n[crypto]\nfree = \"x\"\n\n[coordinator]\nfree = \"x\"\n\n[parser]\nfree = \"x\"\n";
}
