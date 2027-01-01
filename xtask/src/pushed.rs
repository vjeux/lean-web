//! What only this machine has (spec 006 FR10). A machine ends without a word, and with it everything that nobody else has: on Jan 1 2027 a whole text of CSS went so, which its lane had committed twice and pushed never. The rule to push had been
//! there. So `pre-push` and `full-check` refuse to begin with what only this machine has, and `build` says at its end how much that is.
//!
//! What another place has git knows itself, by the branches below `refs/remotes/` that it moves when a push has gone through. `cargo xtask push <branch>` is such a push where this clone has no address of the other place, and only a pipe that somebody has
//! joined to `git receive-pack` there: git speaks over the input and output of this command. What is in no commit goes along as a commit on top, which nothing here sees.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs::File;
use std::io::{Read, Write};
use std::os::fd::AsFd as _;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, UNIX_EPOCH};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::grouped;

use crate::cli::{Args, Verdict};
use crate::lanes::{self, Lanes};
use crate::progress::{HUB, ago};
use crate::repo::{self, Repo};
use crate::{clock, commits, counts, fetch, gates};

/// The message of the commit that has what is in no other, before the lines that say whose it is.
const SNAPSHOT: &str = "wip: what is in no commit yet";

/// The line of it that says which checkout it is of, by a number: a second checkout of the same lane must not take its place.
const CHECKOUT: &str = "Checkout:";

/// What begins so waits for its landing, and only commits land.
const HANDED: &str = "ready/";

/// A file in no commit that is larger than this, in MiB, is no source: it would go to the other place, and stay there.
const LARGEST: u64 = 50;

/// How long the other side may take for its first word.
const ANSWERS: Duration = Duration::from_secs(60);

/// How many names of files or commits are shown.
const SHOWN: usize = 5;

/// What only this machine has of what is checked out.
#[derive(Debug, Default, PartialEq, Eq)]
struct Only {
    /// The commits that are on no branch of another place.
    commits: usize,
    /// The files that are in no commit at all, or are another one in the newest that another place has of these.
    files: BTreeSet<String>,
    /// How many files that is together, with those that the commits change.
    all: usize,
    /// When the oldest of it was written, in seconds since 1970.
    since: u64,
}

impl Only {
    fn of(repo: &Repo) -> Result<Only> {
        let git = |args: &[&str]| repo::output(repo.command("git").args(args));
        let (mut commits, mut changed) = (0, BTreeSet::new());
        let mut since = u64::MAX;
        for entry in git(&[
            "log",
            "-z",
            "--format=%x01%ct",
            "--name-only",
            "--no-renames",
            "HEAD",
            "--not",
            "--remotes",
        ])?
        .split('\u{1}')
        .skip(1)
        {
            let mut words = entry.split(['\0', '\n']).filter(|word| !word.is_empty());
            commits += 1;
            since = since.min(words.next().context("a commit has its time")?.parse()?);
            changed.extend(words.map(str::to_string));
        }
        let files = without_a_commit(repo)?;
        let written = |file: &String| -> Option<u64> {
            let time = std::fs::symlink_metadata(repo.path(file)).ok()?.modified().ok()?;
            Some(time.duration_since(UNIX_EPOCH).ok()?.as_secs())
        };
        since = files.iter().filter_map(written).fold(since, u64::min);
        let all = changed.union(&files).count();
        Ok(Only { commits, files, all, since: if since == u64::MAX { clock::seconds()? } else { since } })
    }

    fn is_nothing(&self) -> bool {
        self.commits == 0 && self.files.is_empty()
    }

    /// `2 commits and 3 files that are in none, 14 files together, the oldest of it for 3 h 10`.
    fn show(&self, now: u64) -> String {
        let (commits, files, all) = (grouped(self.commits), grouped(self.files.len()), grouped(self.all));
        let what = match (self.commits, self.files.len()) {
            (0, _) => format!("{files} files that are in no commit"),
            (_, 0) => format!("{commits} commits, with {all} files"),
            _ => format!("{commits} commits and {files} files that are in none, {all} files together"),
        };
        format!("{what}, the oldest of it for {}", ago(now, self.since))
    }
}

/// The files that are another one here than in the commit that is checked out, new ones with them.
fn not_as_committed(repo: &Repo) -> Result<BTreeSet<String>> {
    let status = ["status", "--porcelain", "-z", "--untracked-files=all", "--no-renames"];
    let list = repo::output(repo.command("git").args(status))?;
    Ok(list.split('\0').filter_map(|line| line.get(3..)).map(str::to_string).collect())
}

/// Those of them that are too large for a source.
fn large<'a>(repo: &Repo, files: &'a BTreeSet<String>) -> Vec<&'a str> {
    let size = |file: &str| std::fs::symlink_metadata(repo.path(file)).map_or(0, |about| about.len());
    files.iter().map(String::as_str).filter(|file| size(file) > LARGEST * 1024 * 1024).collect()
}

/// The files that are in no commit, or not as they are in the one on top of this that another place has of them.
fn without_a_commit(repo: &Repo) -> Result<BTreeSet<String>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let mut least = not_as_committed(repo)?;
    if least.is_empty() {
        return Ok(least);
    }
    let here = git(&["rev-parse", "HEAD"])?;
    let there = ["for-each-ref", "--format=%(objectname) %(parent) %(contents:subject)", "refs/remotes"];
    let end = format!(" {} {SNAPSHOT}", here.trim());
    let there: BTreeSet<String> =
        git(&there)?.lines().filter_map(|line| line.strip_suffix(&end)).map(str::to_string).collect();
    // To compare them git writes all of them down, and that is done only where something is to be compared.
    if there.is_empty() || !large(repo, &least).is_empty() {
        return Ok(least);
    }
    let tree = tree_of_now(repo)?;
    for commit in there {
        let other = git(&["diff-tree", "-r", "-z", "--name-only", "--no-renames", &commit, &tree])?;
        let other: BTreeSet<String> =
            other.split('\0').filter(|name| !name.is_empty()).map(str::to_string).collect();
        if other.len() < least.len() {
            least = other;
        }
    }
    Ok(least)
}

/// The tree that a commit of everything here would have, new files with it. The index stays as it is.
fn tree_of_now(repo: &Repo) -> Result<String> {
    let git_path = |name: &str| -> Result<std::path::PathBuf> {
        Ok(repo.path(repo::output(repo.command("git").args(["rev-parse", "--git-path", name]))?.trim()))
    };
    let own = git_path(&format!("index-of-push-{}", std::process::id()))?;
    std::fs::copy(git_path("index")?, &own).with_context(|| format!("writing {}", own.display()))?;
    let git = |args: &[&str]| repo::output(repo.command("git").args(args).env("GIT_INDEX_FILE", &own));
    let tree = git(&["add", "--all"]).and_then(|_| git(&["write-tree"]));
    std::fs::remove_file(&own).with_context(|| format!("removing {}", own.display()))?;
    Ok(tree?.trim().to_string())
}

/// The name of the remote that the branches of all lanes are at, `hub` as in `progress`, when this clone knows it. Whoever has cloned the public repository has another place for their work, and nobody here tells them where.
fn place(repo: &Repo) -> Result<Option<String>> {
    let there = format!("refs/remotes/{HUB}");
    let knows = repo::output(repo.command("git").args(["for-each-ref", "--count=1", &there]))?;
    Ok((!knows.is_empty() || address(repo, HUB).is_some()).then(|| HUB.to_string()))
}

/// Where a remote is, when this clone knows that: one that somebody fills through a pipe has no address.
fn address(repo: &Repo, remote: &str) -> Option<String> {
    let address =
        repo::output(repo.command("git").args(["config", "--get", &format!("remote.{remote}.url")]));
    address.ok().map(|address| address.trim().to_string()).filter(|address| !address.is_empty())
}

/// What `pre-push` and `full-check` begin with: nothing when another place has all that they check. A machine that lands makes new commits of those that are there, and is only told.
pub fn check(repo: &Repo) -> Result<Verdict> {
    let Some((says, refuses)) = judged(repo, counts::is_own())? else { return Ok(Verdict::Pass) };
    println!("{says}");
    Ok(Verdict::pass_if(!refuses))
}

/// What there is to say of it, and whether that is a refusal.
fn judged(repo: &Repo, lands: bool) -> Result<Option<(String, bool)>> {
    let only = Only::of(repo)?;
    if only.is_nothing() {
        return Ok(None);
    }
    let shown = only.show(clock::seconds()?);
    Ok(Some(match place(repo)? {
        Some(place) if !lands => (
            format!(
                "Nothing is checked before it is somewhere else, too (spec 006 FR10): only this machine has {shown}. {}",
                how_to_push(repo, &place)?
            ),
            true,
        ),
        _ => (format!("only this machine has {shown}"), false),
    }))
}

/// The line at the end of a build that somebody has started by hand.
pub fn said(repo: &Repo) -> Result<Option<String>> {
    let (only, place) = (Only::of(repo)?, place(repo)?);
    let Some(place) = place.filter(|_| !only.is_nothing()) else { return Ok(None) };
    let (shown, how) = (only.show(clock::seconds()?), how_to_push(repo, &place)?);
    Ok(Some(format!("Only this machine has {shown}. {how}")))
}

/// The command that pushes what is checked out to where the branches of all lanes are.
fn how_to_push(repo: &Repo, place: &str) -> Result<String> {
    let lane = lane(repo)?.unwrap_or_else(|| "<lane>".to_string());
    let with = format!("`cargo xtask push state/{lane}-<what>` takes along what is in no commit");
    Ok(match address(repo, place) {
        Some(_) => format!(
            "`git push {place} HEAD:refs/heads/state/{lane}-<what>` pushes the commits. {with}: join its input and output to `git receive-pack <repository>` there"
        ),
        None => {
            format!("{with}: join its input and output to `git receive-pack <repository>` where `{place}` is")
        }
    })
}

/// Whose the commits are that `main` does not have, by the line `Lane:` of the newest that has one. What `main` has says nothing of who is at work here.
fn lane(repo: &Repo) -> Result<Option<String>> {
    let own =
        repo::output(repo.command("git").args(["log", "-z", "--format=%B", "HEAD", "--not", "origin/main"]));
    let own = own.unwrap_or_default();
    Ok(own.split('\0').flat_map(|message| commits::labelled(message, "Lane:")).next())
}

/// The lane that a branch is called by, `state/<lane>` or `state/<lane>-<what>`: the longest name that fits.
fn lane_of(branch: &str, lanes: &BTreeSet<String>) -> Option<String> {
    let (_, name) = branch.split_once('/')?;
    let fits = |lane: &&String| {
        name.strip_prefix(lane.as_str()).is_some_and(|rest| rest.is_empty() || rest.starts_with('-'))
    };
    lanes.iter().filter(fits).max_by_key(|lane| lane.len()).cloned()
}

/// `cargo xtask push <branch>`. It speaks to `git receive-pack` over its output, so that whatever it says goes to the other one.
pub fn push(repo: &Repo, args: &Args) -> Result<Verdict> {
    let [branch] = &args.positional[..] else { bail!("to which branch?") };
    let remote = match args.value("to") {
        Some(name) => name.to_string(),
        None => place(repo)?.unwrap_or_else(|| HUB.to_string()),
    };
    if branch.starts_with(HANDED) {
        can_land(repo)?;
    }
    // Even what is not handed over goes nowhere with another name in it: a place that has it keeps it.
    let people = commits::of_people_since(repo, &repo.merge_base()?)?;
    ensure!(people.is_empty(), "nothing of it is pushed:\n{}", people.join("\n"));
    let input = File::from(std::io::stdin().as_fd().try_clone_to_owned().context("its input")?);
    let output = File::from(std::io::stdout().as_fd().try_clone_to_owned().context("its output")?);
    let said = push_over(repo, (&remote, branch), args.flag("over"), (input, output), ANSWERS)?;
    eprintln!("{said}");
    Ok(Verdict::Pass)
}

/// What waits for its landing is refused there for its messages too, and everything of other lanes that is checked with it has waited for that.
fn can_land(repo: &Repo) -> Result<()> {
    let found = gates::wrong_in_commits(repo)?;
    ensure!(
        found.is_empty(),
        "no landing takes these commits, and `cargo xtask commits` says it too:\n{}",
        found.join("\n")
    );
    Ok(())
}

/// Push what is checked out over these streams, and say what is there now.
fn push_over(
    repo: &Repo,
    (remote, branch): (&str, &str),
    takes_its_place: bool,
    (input, output): (impl Read + Send + 'static, impl Write + Send + 'static),
    answers: Duration,
) -> Result<String> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    ensure!(
        branch.contains('/') && !branch.starts_with("refs/"),
        "`{branch}` is no name of a lane's branch, as `state/<lane>` and `ready/<lane>-<what>` are: what goes to `main` the coordinator lands (spec 006 FR10)"
    );
    let new = all_of_it(repo, branch)?;
    let there = format!("refs/remotes/{remote}/{branch}");
    let old = git(&["rev-parse", "--verify", "--quiet", &format!("{there}^{{commit}}")]).ok();
    let gone = match &old {
        Some(old) => dropped(repo, old.trim(), &new, &format!("{remote}/{branch}"))?,
        None => Vec::new(),
    };
    ensure!(
        gone.is_empty() || takes_its_place,
        "{branch} has commits there that nothing else has, and that this does not have:\n{}\nGive this another name, or `--over` when nobody needs them",
        gone.iter().map(|own| format!("  {own}")).collect::<Vec<_>>().join("\n")
    );
    // A remote of its own, so that no address or option of the one that this clone may have for it counts. Where it records what has gone through is that one's.
    let mut push = repo.command("sh");
    push.args(["-c", AS_OTHERS, "sh", "git"]);
    for setting in [
        "remote.lean-web-push.url=fd::3,4",
        &format!("remote.lean-web-push.fetch=+refs/heads/*:refs/remotes/{remote}/*"),
        // It would ask over the same streams what the other side has, and both would wait for each other.
        "push.negotiate=false",
    ] {
        push.args(["-c", setting]);
    }
    // What somebody else has put there since this clone has looked stays.
    push.args([
        "push",
        "--no-follow-tags",
        &format!("--force-with-lease=refs/heads/{branch}"),
        "lean-web-push",
    ]);
    push.arg(format!("{new}:refs/heads/{branch}")).env("GIT_ALLOW_PROTOCOL", "fd");
    let is_through = joined(push, input, output, answers)?;
    let is_there = || git(&["rev-parse", "--verify", "--quiet", &there]).is_ok_and(|own| own.trim() == new);
    ensure!(
        is_through && is_there(),
        "{branch} is not at {} there: what git has said is above. `stale info` is a branch in which somebody else has put something since this clone has looked",
        &new[..11]
    );
    let mut said = format!("{branch} is at {} there, which {remote}/{branch} says here", &new[..11]);
    let files = git(&["diff-tree", "-r", "-z", "--name-only", "--no-renames", "HEAD", &new])?;
    let files = files.split('\0').filter(|name| !name.is_empty()).count();
    if files > 0 {
        let _ = write!(said, ", with {} files that are in no commit here", grouped(files));
    }
    Ok(said)
}

/// The commit that is checked out, or one on top of it with everything that is in none.
fn all_of_it(repo: &Repo, branch: &str) -> Result<String> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let here = git(&["rev-parse", "HEAD"])?.trim().to_string();
    let files = not_as_committed(repo)?;
    if files.is_empty() {
        return Ok(here);
    }
    let some = |files: &[&str]| {
        let more = files.len().saturating_sub(SHOWN);
        let shown = files.iter().take(SHOWN).copied().collect::<Vec<_>>().join(", ");
        if more > 0 { format!("{shown} and {} more", grouped(more)) } else { shown }
    };
    ensure!(
        !branch.starts_with(HANDED),
        "what is handed over is in commits, and these files are in none: {}",
        some(&files.iter().map(String::as_str).collect::<Vec<_>>())
    );
    let large = large(repo, &files);
    ensure!(
        large.is_empty(),
        "these files have more than {LARGEST} MB each and are in no commit: {}. What is no source belongs below `target/`",
        some(&large)
    );
    let tree = tree_of_now(repo)?;
    let mut message = format!("{SNAPSHOT}\n\n{CHECKOUT} {}\n", checkout(repo)?);
    // `progress` counts the branch as this lane's.
    let lanes = match repo.path(lanes::FILE).is_file() {
        true => Lanes::of(repo)?.names(),
        false => BTreeSet::new(),
    };
    if let Some(lane) = lane_of(branch, &lanes).map_or_else(|| lane(repo), |lane| Ok(Some(lane)))? {
        let _ = writeln!(message, "Lane: {lane}");
    }
    Ok(git(&["commit-tree", &tree, "-p", &here, "-m", &message])?.trim().to_string())
}

/// A number for this checkout, by where it is.
fn checkout(repo: &Repo) -> Result<String> {
    let path = repo.root.canonicalize().context("finding the checkout")?;
    Ok(fetch::sha256(path.as_os_str().as_encoded_bytes())[..12].to_string())
}

/// The commits that nobody would have any more with `new` in the place of `old`, which the branch `name` has. One that was changed or has other commits below it now still has the time when it was written; and what was in no commit at an earlier push of this checkout
/// is what it was made of since.
fn dropped(repo: &Repo, old: &str, new: &str, name: &str) -> Result<Vec<String>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let times = git(&["log", "--format=%at", new, "--not", old])?;
    let times: BTreeSet<&str> = times.lines().collect();
    let of_this = format!("{CHECKOUT} {}", checkout(repo)?);
    let other = format!("--exclude={name}");
    let log = git(&["log", "-z", "--format=%at %h %B", old, "--not", new, &other, "--remotes"])?;
    let mut found = Vec::new();
    for entry in log.split('\0').filter(|entry| !entry.is_empty()) {
        let (time, commit) = entry.split_once(' ').context("a commit has its time")?;
        let subject = commit.lines().next().unwrap_or_default();
        let is_snapshot = subject.ends_with(SNAPSHOT);
        let is_kept =
            if is_snapshot { commit.lines().any(|line| line == of_this) } else { times.contains(time) };
        if !is_kept {
            found.push(subject.to_string());
        }
    }
    Ok(found)
}

/// Hands on its input and its output as the streams 3 and 4, which are what git is told to speak over, for it needs its own two for itself. Without `unsafe`, which is forbidden here, a program of ours can give another one no more than three.
const AS_OTHERS: &str = "exec 3<&0 4>&1 1>&2 </dev/null; exec \"$@\"";

/// Run a command with its two streams joined to these. Whether it succeeded.
fn joined(
    mut command: Command,
    mut input: impl Read + Send + 'static,
    mut output: impl Write + Send + 'static,
    answers: Duration,
) -> Result<bool> {
    // Whoever starts this by itself waits for nobody: with no word from the other side there is none.
    let (say, heard) = mpsc::channel();
    let (give, take) = mpsc::channel();
    std::thread::spawn(move || {
        let mut first = vec![0; 1 << 16];
        let read = input.read(&mut first).map(|read| first[..read].to_vec());
        let _ = say.send(read);
        // Its end is the end of what the other side says, and there may be none: nobody waits for this thread.
        if let Ok(mut to) = take.recv() {
            let _ = std::io::copy(&mut input, &mut to);
        }
    });
    const HOW: &str = "`git receive-pack <repository>` has to be joined to the input and output of this command, on the machine where the repository is";
    let first = match heard.recv_timeout(answers) {
        Ok(first) => first.context("reading what the other side says")?,
        Err(_) => bail!("nobody has said a word in {} s: {HOW}", answers.as_secs()),
    };
    ensure!(!first.is_empty(), "the other side has ended without a word: {HOW}");
    // It begins with the length of its first line, in hexadecimal digits.
    ensure!(
        first.len() > 4 && first[..4].iter().all(u8::is_ascii_hexdigit),
        "the other side says `{}`, and that is not git: {HOW}",
        String::from_utf8_lossy(&first).chars().take(80).collect::<String>().trim()
    );
    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().context("starting git")?;
    let (mut to, mut from) =
        (child.stdin.take().context("no input")?, child.stdout.take().context("no output")?);
    let back = std::thread::spawn(move || std::io::copy(&mut from, &mut output).and_then(|_| output.flush()));
    // One that has ended already says so itself.
    if to.write_all(&first).is_ok() {
        let _ = give.send(to);
    }
    let status = child.wait().context("waiting for git")?;
    // The other side ends when it has said how it went, and what git says after that goes nowhere. Git itself knows whether it is there.
    let _ = back.join().expect("it only copies");
    Ok(status.success())
}

#[cfg(test)]
mod tests {
    use std::process::{Child, ChildStdin, ChildStdout};

    use super::*;
    use crate::repo::Scratch;

    /// A clone that knows the commit of `main` of another place, and that place.
    fn two(name: &str) -> (Scratch, Scratch) {
        let (here, there) = (Scratch::new(name), Scratch::new(&format!("{name}-there")));
        here.commit(&[(".gitignore", Some("target/")), ("a.txt", Some("one"))], "One\n\nLane: net");
        here.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        here.git(&["update-ref", "refs/remotes/hub/main", "HEAD"]);
        // Git writes this down for the commits that `commit-tree` makes, too.
        here.git(&["config", "user.name", "Christopher Chedeau"]);
        here.git(&["config", "user.email", "vjeuxx@gmail.com"]);
        there.git(&["fetch", "--quiet", here.0.root.to_str().unwrap(), "+HEAD:refs/heads/main"]);
        (here, there)
    }

    fn receiving(there: &Scratch) -> (Child, ChildStdout, ChildStdin) {
        let mut command = there.0.command("git");
        let mut child =
            command.args(["receive-pack", "."]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let (to, from) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
        (child, from, to)
    }

    fn pushed(here: &Scratch, there: &Scratch, branch: &str, takes_its_place: bool) -> Result<String> {
        let (mut child, from, to) = receiving(there);
        let said = push_over(&here.0, ("hub", branch), takes_its_place, (from, to), Duration::from_secs(60));
        child.wait().unwrap();
        said
    }

    fn write(at: &Scratch, name: &str, text: &str) {
        std::fs::write(at.0.path(name), text).unwrap();
    }

    fn judge(here: &Scratch) -> (String, bool) {
        judged(&here.0, false).unwrap().unwrap_or_default()
    }

    /// spec 006 FR10: `pre-push` and `full-check` refuse a commit that no other place has, and what is in no commit, with the command that pushes it; a machine that lands is only told, and so is a clone that does not know where the branches of all lanes are.
    #[test]
    fn what_only_this_machine_has_is_refused() {
        let (here, _there) = two("push-only");
        assert_eq!(judged(&here.0, false).unwrap(), None);
        write(&here, "new.txt", "new\n");
        let (says, refuses) = judge(&here);
        assert!(
            refuses && says.contains("only this machine has 1 files that are in no commit, the"),
            "{says}"
        );
        // Nobody knows by what `main` has who is at work here.
        assert!(says.contains("`cargo xtask push state/<lane>-<what>`"), "{says}");
        here.commit(&[("a.txt", Some("two"))], "Two\n\nLane: net");
        here.commit(&[("a.txt", Some("three"))], "Three\n\nLane: net");
        write(&here, "a.txt", "four\n");
        let (says, refuses) = judge(&here);
        assert!(
            refuses && says.contains("2 commits and 1 files that are in none, 2 files together"),
            "{says}"
        );
        assert!(says.contains("`cargo xtask push state/net-<what>`"), "{says}");
        let (says, refuses) = judged(&here.0, true).unwrap().unwrap();
        assert!(!refuses && says.starts_with("only this machine has 2 commits"), "{says}");
        // What is below an ignored directory is made here, and nobody asks for it.
        here.git(&["add", "--all"]);
        here.git(&["commit", "--quiet", "--message", "Four\n\nLane: net"]);
        here.git(&["update-ref", "refs/remotes/hub/state/net", "HEAD"]);
        std::fs::create_dir(here.0.path("target")).unwrap();
        write(&here, "target/made.txt", "made\n");
        assert_eq!(judged(&here.0, false).unwrap(), None);
        // Whoever has only cloned the public repository has nowhere else to push to.
        for name in ["refs/remotes/hub/state/net", "refs/remotes/hub/main"] {
            here.git(&["update-ref", "-d", name]);
        }
        let (says, refuses) = judge(&here);
        assert!(!refuses && says.starts_with("only this machine has 3 commits, with 2 files"), "{says}");
        assert_eq!(said(&here.0).unwrap(), None);
        // One that has an address of the place where all are is told how git pushes there.
        here.git(&["config", "remote.hub.url", "ssh://somewhere/else.git"]);
        assert!(judge(&here).0.contains("`git push hub HEAD:refs/heads/state/net-<what>`"));
    }

    /// spec 006 FR10: a push brings the commits and what is in none, and this clone records what the other place has then. A change after that is again one that only this machine has, and nothing here is another one by it.
    #[test]
    fn a_push_brings_everything_there() {
        let (here, there) = two("push");
        here.commit(&[("b.txt", Some("b"))], "Two\n\nLane: net");
        write(&here, "a.txt", "changed\n");
        write(&here, "new.txt", "new\n");
        let before = (here.git(&["status", "--porcelain"]), here.git(&["rev-parse", "HEAD"]));
        let said = pushed(&here, &there, "state/net-a", false).unwrap();
        assert!(said.contains("2 files that are in no commit here"), "{said}");
        assert_eq!((here.git(&["status", "--porcelain"]), here.git(&["rev-parse", "HEAD"])), before);
        for (file, text) in [("a.txt", "changed\n"), ("b.txt", "b\n"), ("new.txt", "new\n")] {
            assert_eq!(there.git(&["show", &format!("state/net-a:{file}")]), text);
        }
        assert!(there.git(&["log", "-1", "--format=%B", "state/net-a"]).contains("\nLane: net\n"));
        assert_eq!(judged(&here.0, false).unwrap(), None);
        // One of the two files is another one now: the other one is there.
        write(&here, "new.txt", "newer\n");
        assert!(judge(&here).0.contains("has 1 files that are in no commit"), "{}", judge(&here).0);
        pushed(&here, &there, "state/net-a", false).unwrap();
        assert_eq!(judged(&here.0, false).unwrap(), None);
        // The same with a commit that was written again: nobody loses anything by that.
        here.git(&["add", "--all"]);
        here.git(&["commit", "--quiet", "--amend", "--message", "Two, with the rest\n\nLane: net"]);
        pushed(&here, &there, "state/net-a", false).unwrap();
        assert_eq!(there.git(&["rev-parse", "state/net-a"]), here.git(&["rev-parse", "HEAD"]));
        // What is handed over is in commits.
        write(&here, "new.txt", "newest\n");
        let why = pushed(&here, &there, "ready/net-a", false).unwrap_err().to_string();
        assert!(why.contains("these files are in none: new.txt"), "{why}");
        for name in ["main", "refs/heads/state/net"] {
            assert!(
                pushed(&here, &there, name, false).unwrap_err().to_string().contains("the coordinator lands")
            );
        }
    }

    /// spec 006 FR10: what is handed over has the messages that a landing wants; here each of four that stopped one, and one that is right.
    #[test]
    fn what_no_landing_takes_is_not_handed_over() {
        let here = Scratch::new("push-messages");
        let lanes = "[net]\nfree = \"it writes no text here\"\n";
        let spec = "# Spec 069: Net\n\n## Requirements\n\n- **FR1 — One.** It MUST be.\n";
        let files = [
            ("xtask/lanes.toml", Some(lanes)),
            ("specs/069-net/spec.md", Some(spec)),
            ("external.toml", Some("")),
            ("versions.toml", Some("[latest]\n")),
            ("lean/Ecma.lean", Some("def one := 1\n")),
        ];
        here.commit(&files, "One\n\nLane: net");
        here.git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
        let end = "Lane: net\nRequirements: spec 069 FR1: complete\nRead-by: nobody yet\nRan: the tests\nNot-run: the cycle";
        let of = |message: &str| {
            here.git(&["reset", "--quiet", "--hard", "origin/main"]);
            here.commit(&[("a.txt", Some(message))], message);
            can_land(&here.0).err().map(|why| why.to_string()).unwrap_or_default()
        };
        assert_eq!(of(&format!("Say one (spec 069 FR1)\n\n{end}")), "");
        // Written in two parts, or this file would name a spec that is not there.
        let other = format!("spec {}", 925);
        for (message, says) in [
            (format!("Repair: the one was none (spec 069 FR1)\n\n{end}"), "is not `Repair:"),
            (format!("Say one (spec 069 FR1)\n\nAs {other} has it.\n\n{end}"), other.as_str()),
            (
                "Say one (spec 069 FR1)\n\nLane: net\nRequirements: spec 069 FR1: complete".to_string(),
                "`Ran:`",
            ),
            (format!("Say one (spec 069 FR1)\n\n{}", end.replace("Lane: net", "Lane: nobody")), "`nobody`"),
        ] {
            let why = of(&message);
            assert!(why.contains(says), "{message}: {why}");
        }
    }

    /// spec 006 FR10: a push takes the place of no commit that nobody else has, unless it is told to: one that this clone knows, one that somebody has put there since, and what another checkout of the same lane had in no commit.
    #[test]
    fn a_push_loses_nothing() {
        let (here, there) = two("push-lose");
        here.commit(&[("b.txt", Some("b"))], "Two\n\nLane: net");
        pushed(&here, &there, "state/net-a", false).unwrap();
        here.git(&["reset", "--quiet", "--hard", "HEAD^"]);
        // Each commit has a time of its own.
        here.git(&[
            "commit",
            "--quiet",
            "--allow-empty",
            "--date",
            "2026-01-01T00:00:00Z",
            "--message",
            "Other",
        ]);
        let why = pushed(&here, &there, "state/net-a", false).unwrap_err().to_string();
        assert!(why.contains("that this does not have:\n") && why.contains(" Two\n"), "{why}");
        assert!(pushed(&here, &there, "state/net-b", false).is_ok());
        assert!(pushed(&here, &there, "state/net-a", true).is_ok());
        // Another clone has pushed since: git itself refuses that.
        let other = there.commit(&[], "Somebody else's");
        there.git(&["update-ref", "refs/heads/state/net-a", &other]);
        write(&here, "c.txt", "c\n");
        let why = pushed(&here, &there, "state/net-a", true).unwrap_err().to_string();
        assert!(why.contains("is not at") && why.contains("stale info"), "{why}");
        // What is in no commit in another checkout of the same commit.
        pushed(&here, &there, "state/net-c", false).unwrap();
        let second = Scratch::new("push-second");
        second.git(&[
            "fetch",
            "--quiet",
            here.0.root.to_str().unwrap(),
            "+refs/remotes/*:refs/remotes/*",
            "+HEAD:refs/heads/x",
        ]);
        second.git(&["checkout", "--quiet", "x"]);
        second.git(&["config", "user.name", "Christopher Chedeau"]);
        second.git(&["config", "user.email", "vjeuxx@gmail.com"]);
        write(&second, "d.txt", "d\n");
        let why = pushed(&second, &there, "state/net-c", false).unwrap_err().to_string();
        assert!(why.contains(SNAPSHOT), "{why}");
        write(&here, "c.txt", "c, and more\n");
        assert!(pushed(&here, &there, "state/net-c", false).is_ok());
    }

    /// spec 006 FR10, FR15: what a lane has in no commit is counted as that lane's, whoever has written the commit below it.
    #[test]
    fn a_branch_is_called_by_its_lane() {
        let lanes = ["check", "compression-unicode", "compression", "net"].map(str::to_string).into();
        let of = |branch: &str| lane_of(branch, &lanes).unwrap_or_default();
        assert_eq!(
            [of("state/net"), of("state/net-quic"), of("ready/check-2-more")],
            ["net", "net", "check"]
        );
        assert_eq!(
            [of("state/compression-unicode-a"), of("state/compression-a")],
            ["compression-unicode", "compression"]
        );
        assert_eq!([of("state/network"), of("net"), of("state/")], [""; 3]);
    }

    /// spec 006 FR10: whoever calls it with nobody at the other end hears how it is joined, after a while and not never; and so does one whose other end is no git.
    #[test]
    fn a_push_without_another_side_says_how() {
        let (here, _there) = two("push-alone");
        here.commit(&[], "Two");
        let short = Duration::from_millis(200);
        let to = |answers: Duration, input: Box<dyn Read + Send>| {
            push_over(&here.0, ("hub", "state/net"), false, (input, std::io::sink()), answers)
                .unwrap_err()
                .to_string()
        };
        let long = Duration::from_secs(60);
        assert!(
            to(long, Box::new(std::io::empty()))
                .starts_with("the other side has ended without a word: `git receive-pack")
        );
        assert!(to(long, Box::new(&b"Welcome\n"[..])).contains("says `Welcome`, and that is not git"));
        let (mut child, from, to_it) = {
            let mut child =
                Command::new("sleep").arg("60").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            let (from, to) = (child.stdout.take().unwrap(), child.stdin.take().unwrap());
            (child, from, to)
        };
        assert!(to(short, Box::new(from)).starts_with("nobody has said a word in 0 s"));
        drop(to_it);
        child.kill().unwrap();
        child.wait().unwrap();
        assert!(here.git(&["for-each-ref", "refs/remotes/hub/state"]).is_empty());
    }
}
