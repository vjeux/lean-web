//! What a branch brings to main (spec 006 FR13, FR15): main's tree with what the branch has changed since it left it. So a count of a branch asks the readers only for what it has changed: on Jan 2 2027, 391
//! branches stood beside main, each was counted with all of its own texts and those of the commit where it had left main, and that took hours. Of these 177 had nothing that main did not have by then, and 44
//! stood within a newer one.
//!
//! What lands is seldom the branch as it was: it's brought onto the newest main, several commits become one, and somebody goes on from there on either side. So of a file that both have changed it's asked first
//! whether one of them has only gone on from what the other has: as main has had it once, it's as main has it now; and where the branch has had it as main has it now, it's as the branch has it. All others are
//! merged by their lines, and where both have changed the same ones, main's stay and the file is counted among these (`Put::stays`).

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::Write as _;
use std::process::Stdio;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, ensure};

use crate::repo::{self, Repo};

/// Main, for whoever puts branches on it.
pub struct Main<'a> {
    repo: &'a Repo,
    commit: String,
    tree: String,
    /// Each file as main has had it at any time.
    had: HashSet<(String, String)>,
}

/// A branch on main.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Put {
    /// A commit behind main that has all of it, which no name leads to.
    pub commit: String,
    /// The files in which both have changed the same lines, so that it has main's of these.
    pub stays: BTreeSet<String>,
}

/// A file that is another one in the second of two commits: its path and its two versions.
struct Changed {
    path: String,
    old: String,
    new: String,
}

/// Whether git names no file by this hash.
fn is_none(hash: &str) -> bool {
    hash.bytes().all(|byte| byte == b'0')
}

/// What `--raw` says: `:100644 100644 <old> <new> M<tab><path>`.
fn changed(raw: &str) -> Vec<Changed> {
    let read = |line: &str| {
        let (about, path) = line.strip_prefix(':')?.split_once('\t')?;
        let mut words = about.split(' ').skip(2).map(str::to_string);
        Some(Changed { path: path.to_string(), old: words.next()?, new: words.next()? })
    };
    raw.lines().filter_map(read).collect()
}

const RAW: [&str; 3] = ["--raw", "--no-abbrev", "--no-renames"];

impl<'a> Main<'a> {
    pub fn of(repo: &'a Repo, commit: &str) -> Result<Main<'a>> {
        let git = |args: &[&str]| repo::output(repo.command("git").args(args));
        let log = git(&[&["log", "--first-parent", "--format="], &RAW[..], &[commit]].concat())?;
        let had = changed(&log).into_iter().filter(|own| !is_none(&own.new)).map(|own| (own.path, own.new));
        Ok(Main {
            repo,
            commit: commit.to_string(),
            tree: git(&["rev-parse", "--verify", &format!("{commit}^{{tree}}")])?.trim().to_string(),
            had: had.collect(),
        })
    }

    fn git(&self, args: &[&str]) -> Result<String> {
        repo::output(self.repo.command("git").args(args))
    }

    /// A branch with what it has changed since a commit of its own that main has, `left`; none when main has all of that.
    pub fn with(&self, left: &str, commit: &str) -> Result<Option<Put>> {
        if left == commit {
            return Ok(None);
        }
        let between = |from: &str, to: &str| -> Result<Vec<Changed>> {
            Ok(changed(&self.git(&[&["diff"], &RAW[..], &[from, to]].concat())?))
        };
        let of_main: BTreeMap<String, String> =
            between(left, &self.commit)?.into_iter().map(|own| (own.path, own.new)).collect();
        let log = self.git(&[&["log", "--format="], &RAW[..], &[&format!("{left}..{commit}")]].concat())?;
        let its: HashSet<(String, String)> = changed(&log)
            .into_iter()
            .flat_map(|own| [(own.path.clone(), own.old), (own.path, own.new)])
            .collect();
        // Only where both have changed a file, each in another way.
        let (mut as_main, mut as_branch) = (BTreeSet::new(), BTreeMap::new());
        for Changed { path, new, .. } in between(left, commit)? {
            let Some(there) = of_main.get(&path).filter(|there| **there != new && !is_none(there)) else {
                continue;
            };
            if is_none(&new) {
                continue;
            }
            if self.had.contains(&(path.clone(), new.clone())) {
                as_main.insert(path);
            } else if its.contains(&(path.clone(), there.clone())) {
                as_branch.insert(path, new);
            }
        }
        let base = format!("--merge-base={left}");
        let merge = |more: &[&str]| -> Result<(String, BTreeSet<String>)> {
            let start = ["merge-tree", "--write-tree", "--name-only", "--no-messages", &base];
            let mut git = self.repo.command("git");
            let out = git
                .args([&start[..], more, &[&self.commit, commit]].concat())
                .output()
                .context("running git")?;
            // It ends with 1 when some of it is in conflict.
            ensure!(
                matches!(out.status.code(), Some(0 | 1)),
                "git merge-tree: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let said = String::from_utf8(out.stdout).context("paths are in UTF-8")?;
            let mut lines = said.lines().map(str::to_string);
            Ok((lines.next().context("git merge-tree names a tree")?, lines.collect()))
        };
        let is_decided = |path: &String| as_main.contains(path) || as_branch.contains_key(path);
        let mut stays = merge(&[])?.1;
        stays.retain(|path| !is_decided(path));
        let (mut tree, left_over) = merge(&["-X", "ours"])?;
        // One that somebody has removed has no lines in which main's could stay.
        as_main.extend(left_over.into_iter().filter(|path| !as_branch.contains_key(path)));
        if !as_main.is_empty() || !as_branch.is_empty() {
            tree = self.with_files(&tree, &as_main, &as_branch)?;
        }
        if tree == self.tree {
            return Ok(None);
        }
        let commit = self.git(&["commit-tree", &tree, "-p", &self.commit, "-m", "A branch on main"])?;
        Ok(Some(Put { commit: commit.trim().to_string(), stays }))
    }

    /// The same tree with these files as main has them, or none where it has none, and with those as these versions are.
    fn with_files(
        &self,
        tree: &str,
        as_main: &BTreeSet<String>,
        others: &BTreeMap<String, String>,
    ) -> Result<String> {
        const NONE: &str = "0000000000000000000000000000000000000000";
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let mut lines = String::new();
        for path in as_main {
            let there = self.git(&["ls-tree", &self.commit, "--", path])?;
            match there.split_whitespace().collect::<Vec<_>>()[..] {
                [mode, _, hash, ..] => lines += &format!("{mode} {hash}\t{path}\n"),
                _ => lines += &format!("0 {NONE}\t{path}\n"),
            }
        }
        others.iter().for_each(|(path, hash)| lines += &format!("100644 {hash}\t{path}\n"));
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let index = std::env::temp_dir().join(format!("lean-web-index-{}-{number}", std::process::id()));
        let git = |args: &[&str], input: &str| -> Result<String> {
            let mut git = self.repo.command("git");
            git.args(args).env("GIT_INDEX_FILE", &index).stdin(Stdio::piped()).stdout(Stdio::piped());
            let mut git = git.spawn().context("running git")?;
            git.stdin.take().context("it reads its input")?.write_all(input.as_bytes())?;
            let out = git.wait_with_output()?;
            ensure!(out.status.success(), "git {}: {}", args.join(" "), out.status);
            Ok(String::from_utf8(out.stdout)?.trim().to_string())
        };
        let made = git(&["read-tree", tree], "")
            .and_then(|_| git(&["update-index", "--index-info"], &lines))
            .and_then(|_| git(&["write-tree"], ""));
        let _ = std::fs::remove_file(&index);
        made
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// The files of a commit with what they say, `<path>: <line> <line>`.
    fn files(scratch: &Scratch, commit: &str) -> Vec<String> {
        let all = scratch.git(&["ls-tree", "-r", "--name-only", commit]);
        let say = |path: &str| {
            let text = scratch.git(&["show", &format!("{commit}:{path}")]);
            format!("{path}: {}", text.split_whitespace().collect::<Vec<_>>().join(" "))
        };
        all.lines().map(say).collect()
    }

    /// spec 006 FR15, FR13: a branch is main with what it has changed since it left it. Of a file that both have changed the one that has gone on from the other's says all; of others each has its lines, and where
    /// both have changed the same ones main's stay, which is said. One of which main has everything brings nothing.
    #[test]
    fn a_branch_is_main_with_its_changes() {
        let scratch = Scratch::new("on-main");
        let all = ["landed", "further", "both", "same", "gone", "left"];
        let start: Vec<(&str, Option<&str>)> =
            all.iter().map(|path| (*path, Some("1\n2\n3\n4\n5"))).collect();
        let left = scratch.commit(&start, "One");
        let on_branch = scratch.commit(
            &[
                ("landed", Some("1\n2\n3\n4\n5\nby the lane")),
                ("further", Some("1\n2\n3\n4\n5\nby the lane")),
                ("both", Some("the lane's\n2\n3\n4\n5")),
                ("same", Some("the lane's\n2\n3\n4\n5")),
                ("gone", Some("1\n2\n3\n4\n5\nmore")),
                ("new", Some("one")),
            ],
            "What lands",
        );
        scratch.commit(&[("further", Some("1\n2\n3\n4\n5\nby the lane, further"))], "More");
        let branch = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        scratch.git(&["checkout", "--quiet", "--detach", &left]);
        // It lands with something of others in the same commit, and main goes on.
        scratch.commit(
            &[
                ("landed", Some("1\n2\n3\n4\n5\nby the lane")),
                ("further", Some("1\n2\n3\n4\n5\nby the lane")),
                ("both", Some("1\n2\n3\n4\nmain's")),
                ("same", Some("main's\n2\n3\n4\n5")),
                ("gone", None),
                ("left", None),
            ],
            "Several at once",
        );
        scratch.commit(&[("landed", Some("1\n2\n3\n4\n5\nrepaired"))], "A repair");
        let commit = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        let main = Main::of(&scratch.0, &commit).unwrap();
        let put = main.with(&left, &branch).unwrap().unwrap();
        assert_eq!(
            files(&scratch, &put.commit),
            [
                "both: the lane's 2 3 4 main's",
                "further: 1 2 3 4 5 by the lane, further",
                "landed: 1 2 3 4 5 repaired",
                "new: one",
                "same: main's 2 3 4 5",
            ]
        );
        assert_eq!(put.stays, ["gone", "same"].map(str::to_string).into());
        assert_eq!(scratch.git(&["rev-parse", &format!("{}^", put.commit)]).trim(), commit);
        // What has landed whole, by whatever name, brings nothing, and neither does one that main has in it.
        scratch.git(&["checkout", "--quiet", "--detach", &left]);
        let landed = scratch.commit(&[("landed", Some("1\n2\n3\n4\n5\nby the lane"))], "One of these files");
        assert_eq!(main.with(&left, &landed).unwrap(), None);
        assert_eq!(main.with(&left, &left).unwrap(), None);
        // A file that only the branch has removed is gone.
        scratch.git(&["checkout", "--quiet", "--detach", &left]);
        let removed = scratch.commit(&[("landed", None), ("new", Some("two"))], "Take it out");
        let put = main.with(&left, &removed).unwrap().unwrap();
        assert!(!files(&scratch, &put.commit).iter().any(|file| file.starts_with("gone")));
        assert_eq!(put.stays, ["landed".to_string()].into());
        let _ = on_branch;
    }
}
