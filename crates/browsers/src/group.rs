//! The processes of a browser. It has one for each site and some more, so how much memory it takes and how it is ended is about
//! all of them: they are one process group.

use std::collections::BTreeSet;
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};

use anyhow::{Context as _, Result};

/// Waits until its input ends, which it does when whoever started it is gone. Then it ends the group that is its first argument, and removes the
/// directory that is its second one.
const GUARD: &str = "read -r _; kill -KILL -- \"-$0\"; rm -rf -- \"$1\"";

/// The processes that a program starts, itself among them. They are ended when this is dropped.
pub struct Group {
    first: Child,
    /// Ends them where nothing is dropped, for this program was killed. It has a group of its own, since a whole group can be killed.
    guard: Child,
}

impl Group {
    /// Start a program that keeps what it writes in a directory.
    pub fn start(command: &mut Command, profile: &Path) -> Result<Group> {
        let program = command.get_program().to_owned();
        let started =
            command.process_group(0).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn();
        let mut first = started.with_context(|| format!("starting {}", program.display()))?;
        let guard = Command::new("sh")
            .args(["-c", GUARD, &first.id().to_string()])
            .arg(profile)
            .process_group(0)
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn();
        match guard {
            Ok(guard) => Ok(Group { first, guard }),
            Err(why) => {
                let _ = first.kill();
                let _ = first.wait();
                Err(why).context("starting the guard of a browser")
            }
        }
    }

    /// How the first process ended, if it did.
    pub fn ended(&mut self) -> Option<ExitStatus> {
        self.first.try_wait().ok().flatten()
    }

    /// The files that they have mapped, such as libraries.
    pub fn files(&self) -> BTreeSet<PathBuf> {
        let maps = members(self.first.id())
            .into_iter()
            .filter_map(|pid| std::fs::read_to_string(format!("/proc/{pid}/maps")).ok());
        // `<from>-<to> <rights> <offset> <device> <inode>   <path>`
        let of = |maps: String| -> Vec<PathBuf> {
            maps.lines().filter_map(|line| line.find('/').map(|at| PathBuf::from(&line[at..]))).collect()
        };
        maps.flat_map(of).collect()
    }

    /// The memory that they have for themselves, in MiB, where the system says it. What they share is counted for none.
    pub fn memory(&self) -> u64 {
        members(self.first.id()).into_iter().filter_map(own_memory).sum::<u64>() / 1024
    }
}

impl Drop for Group {
    fn drop(&mut self) {
        // The standard library ends only the first process, and the workspace has no unsafe code to call the system with.
        drop(self.guard.stdin.take());
        let _ = self.guard.wait();
        let _ = self.first.kill();
        let _ = self.first.wait();
    }
}

/// The processes of a group.
fn members(group: u32) -> Vec<u32> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Some(pid) = entry.file_name().to_str().and_then(|name| name.parse().ok()) else { continue };
        // `<pid> (<name>) <state> <parent> <group> …`: the name can have spaces and parentheses.
        let stat = std::fs::read_to_string(entry.path().join("stat")).unwrap_or_default();
        let after = stat.rsplit_once(") ").map_or("", |(_, after)| after);
        if after.split(' ').nth(2) == Some(group.to_string().as_str()) {
            found.push(pid);
        }
    }
    found
}

/// The resident memory of a process that no file has, in KiB, as long as it is its own.
fn own_memory(pid: u32) -> Option<u64> {
    if processors::shares_its_memory(pid) {
        return None;
    }
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let line = status.lines().find_map(|line| line.strip_prefix("RssAnon:"))?;
    line.trim().strip_suffix(" kB")?.trim().parse().ok()
}

#[cfg(test)]
mod tests {
    use std::io::{BufRead as _, BufReader};
    use std::time::{Duration, Instant};

    use super::*;

    /// A directory for a test, which is not there yet.
    fn directory(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("lean-web-group-{}-{name}", std::process::id()))
    }

    fn wait_until(is_so: impl Fn() -> bool) -> bool {
        let deadline = Instant::now() + Duration::from_secs(5);
        while !is_so() && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(5));
        }
        is_so()
    }

    /// spec 004 FR6: all the processes that a program starts count, and end with it.
    #[test]
    fn a_group_has_all_the_processes_and_ends_them() {
        let mut command = Command::new("sh");
        let mut group =
            Group::start(command.args(["-c", "sleep 100 & sleep 100 & wait"]), &directory("three")).unwrap();
        let id = group.first.id();
        assert!(wait_until(|| members(id).len() == 3));
        assert!(group.ended().is_none() && group.memory() < 100);
        // the C library, whatever it is called here
        assert!(
            group.files().iter().any(|path| path.to_string_lossy().contains("libc")),
            "{:?}",
            group.files()
        );
        drop(group);
        assert!(wait_until(|| members(id).is_empty()));
    }

    /// spec 004 FR6: a program that is not there is an error, and one that ends says how.
    #[test]
    fn a_group_says_how_it_ended() {
        assert!(Group::start(&mut Command::new("/no/such/program"), &directory("none")).is_err());
        let mut group = Group::start(Command::new("sh").args(["-c", "exit 3"]), &directory("ends")).unwrap();
        let deadline = Instant::now() + Duration::from_secs(5);
        while group.ended().is_none() && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(group.ended().and_then(|status| status.code()), Some(3));
    }

    /// The program of the next test: it starts a group, says which one, and would go on.
    #[test]
    #[ignore = "is started by another test"]
    fn one_that_is_killed() {
        let own = std::env::var("PROFILE").unwrap();
        let group =
            Group::start(Command::new("sh").args(["-c", "sleep 100 & wait"]), Path::new(&own)).unwrap();
        println!("\nstarted {}", group.first.id());
        std::thread::sleep(Duration::from_secs(100));
    }

    /// spec 004 FR6: a comparison that is killed drops nothing, and its browsers and their directories go all the same.
    #[test]
    fn a_group_ends_with_who_started_it() {
        let profile = directory("killed");
        std::fs::create_dir_all(profile.join("cache")).unwrap();
        let mut starter = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "group::tests::one_that_is_killed", "--ignored", "--nocapture"])
            .env("PROFILE", &profile)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let said = BufReader::new(starter.stdout.take().unwrap()).lines().map_while(Result::ok);
        let id = said.filter_map(|line| line.strip_prefix("started ")?.parse().ok()).next().unwrap();
        assert!(wait_until(|| members(id).len() == 2) && profile.exists());
        starter.kill().unwrap();
        starter.wait().unwrap();
        assert!(wait_until(|| members(id).is_empty() && !profile.exists()));
    }
}
