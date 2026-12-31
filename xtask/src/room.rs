//! The memory and the processors that all programs share which one command starts from many threads (spec 004 FR10). `progress` counts eight branches at the same time, and each of them asks every reader that nobody has asked yet.
//! On Dec 31 2026 that took two machines down within ten minutes: `node-source` starts a clang for each processor, and four of them had 92 GB together. So whoever starts a reader, a generator or a build
//! takes a part of what there is for as long as that runs, and waits when so much is not left; and what it starts is told how many processors it has. One that takes more than it says, with all that it starts itself, is named.

use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, LazyLock, Mutex, PoisonError};
use std::time::Duration;

use anyhow::{Context as _, Result};
use serde::Deserialize;

use crate::processes;

/// What a program takes with all that it starts, in MiB, somewhat more than was measured: by itself, and for each processor that it keeps busy with another program. In a manifest `{ megabytes = 1_536, of-each = 256 }`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Needs {
    pub megabytes: u64,
    #[serde(default)]
    pub of_each: u64,
}

/// One whose manifest says nothing of it: a gigabyte.
impl Default for Needs {
    fn default() -> Needs {
        Needs { megabytes: 1_024, of_each: 0 }
    }
}

/// A build of some of our programs: the compiler of one crate can take 2 GB, and that of each other one 400 MB.
pub const A_BUILD: Needs = Needs { megabytes: 3_000, of_each: 400 };

/// What nobody else has of the memory that programs may have, in MiB.
#[derive(Debug)]
struct Room {
    all: u64,
    processors: u64,
    left: Mutex<u64>,
    has_more: Condvar,
}

/// A part of it, until it is dropped, and with how many processors.
#[must_use]
struct Part<'a> {
    room: &'a Room,
    megabytes: u64,
    processors: u64,
}

/// How much of the free memory is given away: this program takes some itself, and others can take more than they say.
const SHARE: (u64, u64) = (3, 4);

/// The least number of processors that is waited for: with fewer a program that can use many is so slow that all others wait for it.
const FEW: u64 = 8;

/// How often somebody looks at what a program takes.
const LOOK: Duration = Duration::from_millis(250);

/// All of it: three quarters of what was free when somebody first asked.
static ROOM: LazyLock<Room> =
    LazyLock::new(|| Room::of(processes::free_memory() * SHARE.0 / SHARE.1, processors::share() as u64));

/// Run a program that needs this, as soon as there is so much left, and give what it has written.
pub fn output(command: &mut Command, needs: Needs) -> Result<Output> {
    ROOM.output(command, needs)
}

/// The same for one that has to succeed: its standard output, or an error with what it said.
pub fn said(command: &mut Command, needs: Needs) -> Result<String> {
    crate::repo::text_of(command, |command| output(command, needs))
}

/// Of so many things that take this much each in this program itself, as many as can be done at the same time: what is not given away is for them.
pub fn at_once(most: usize, megabytes: u64) -> usize {
    beside(ROOM.all, most, megabytes)
}

fn beside(given: u64, most: usize, megabytes: u64) -> usize {
    usize::try_from(processes::fitting_in(given * (SHARE.1 - SHARE.0) / SHARE.0, most as u64, megabytes))
        .unwrap_or(1)
}

impl Room {
    fn of(all: u64, processors: u64) -> Room {
        Room { all, processors: processors.max(1), left: Mutex::new(all), has_more: Condvar::new() }
    }

    /// As much as it needs with all processors, or with as many as are left memory for. One that needs more than there is at all gets all of it, and runs alone.
    fn take(&self, needs: Needs) -> Part<'_> {
        let with = |processors: u64| needs.megabytes + needs.of_each * processors;
        let least = with(FEW.min(self.processors)).min(self.all);
        let mut left = self.left.lock().unwrap_or_else(PoisonError::into_inner);
        while *left < least {
            left = self.has_more.wait(left).unwrap_or_else(PoisonError::into_inner);
        }
        // Half of what is left, for the next one comes right behind it; but no less than what it waited for.
        let most = (*left / 2).max(least);
        let fits = most.saturating_sub(needs.megabytes).checked_div(needs.of_each);
        let processors = fits.unwrap_or(self.processors).clamp(1, self.processors);
        let megabytes = with(processors).min(*left);
        *left -= megabytes;
        Part { room: self, megabytes, processors }
    }

    fn output(&self, command: &mut Command, needs: Needs) -> Result<Output> {
        let part = self.take(needs);
        // Our own tools go by the first of these, and cargo by the other.
        for name in [processors::SHARE, "CARGO_BUILD_JOBS"] {
            command.env(name, part.processors.to_string());
        }
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let child = command.spawn()?;
        let (pid, is_over) = (child.id(), AtomicBool::new(false));
        std::thread::scope(|scope| {
            let watching = scope.spawn(|| {
                let mut most = 0;
                while !is_over.load(Ordering::Relaxed) {
                    // One that is over soon is seen once.
                    most = most.max(
                        processes::taken_below(&[pid]).iter().map(|took| took.together).max().unwrap_or(0),
                    );
                    std::thread::park_timeout(LOOK);
                }
                most
            });
            let output = child.wait_with_output();
            is_over.store(true, Ordering::Relaxed);
            watching.thread().unpark();
            let most = watching.join().unwrap_or_default();
            let says = needs.megabytes + needs.of_each * part.processors;
            if most > says {
                eprintln!(
                    "{} took {most} MB with {} processors, and says {says}: `takes` in its Cargo.toml (spec 004 FR10)",
                    command.get_program().display(),
                    part.processors
                );
            }
            output.context("waiting for it")
        })
    }
}

impl Drop for Part<'_> {
    fn drop(&mut self) {
        *self.room.left.lock().unwrap_or_else(PoisonError::into_inner) += self.megabytes;
        // Each waits for another amount.
        self.room.has_more.notify_all();
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::AtomicU64;

    use super::*;

    /// spec 004 FR10: what many threads start never takes more together than there is, also on a machine with little memory; a program with a process for each processor gets fewer of them there; and one that
    /// needs more than there is at all runs alone, and does not wait for ever.
    #[test]
    fn programs_share_the_memory() {
        // Four branches with readers like ours, and with a build each.
        let readers = [(6_000, 0), (1_500, 300), (2_500, 0), (1_000, 0), (3_000, 400), (900, 0)];
        for all in [200_000, 60_000, 16_000, 4_000] {
            let room = Room::of(all, 160);
            let (now, most) = (AtomicU64::new(0), AtomicU64::new(0));
            std::thread::scope(|scope| {
                for (megabytes, of_each) in readers.repeat(4) {
                    let (room, now, most) = (&room, &now, &most);
                    scope.spawn(move || {
                        let part = room.take(Needs { megabytes, of_each });
                        let took = megabytes + of_each * part.processors;
                        assert!(part.megabytes == took || took > all, "{took} of {all}");
                        let together = now.fetch_add(part.megabytes, Ordering::SeqCst) + part.megabytes;
                        most.fetch_max(together, Ordering::SeqCst);
                        std::thread::sleep(Duration::from_millis(1));
                        now.fetch_sub(part.megabytes, Ordering::SeqCst);
                    });
                }
            });
            assert_eq!((now.into_inner(), most.into_inner() <= all), (0, true), "{all}");
            assert_eq!(*room.left.lock().unwrap(), all);
        }
        let of = |all: u64, megabytes: u64, of_each: u64| {
            let room = Room::of(all, 160);
            let part = room.take(Needs { megabytes, of_each });
            (part.processors, part.megabytes)
        };
        // One without processes of its own can use every processor; for the others it is a question of how much each of these takes.
        assert_eq!(of(60_000, 6_000, 0), (160, 6_000));
        assert_eq!(of(200_000, 1_500, 300), (160, 49_500));
        assert_eq!(of(60_000, 1_500, 300), (95, 30_000));
        assert_eq!(of(3_000, 1_500, 300), (5, 3_000));
        assert_eq!(of(1_000, 6_000, 300), (1, 1_000));
        // Of 200, 60, 24 and 4 GB a quarter is for what this program does itself.
        let at_once = [200_000, 60_000, 24_000, 4_000].map(|free| beside(free * SHARE.0 / SHARE.1, 8, 1_800));
        assert_eq!(at_once, [8, 8, 3, 1]);
    }

    /// spec 004 FR10: a program hears how many processors it has, and what it writes comes back whole; and an end that is no success is told as it is.
    #[test]
    fn a_program_hears_what_it_has() {
        let room = Room::of(3_000, 160);
        let mut command = Command::new("sh");
        command.args(["-c", "echo $LEAN_WEB_PROCESSORS $CARGO_BUILD_JOBS; echo no >&2; exit 3"]);
        let output = room.output(&mut command, Needs { megabytes: 1_500, of_each: 300 }).unwrap();
        assert_eq!(
            (output.stdout, output.stderr, output.status.code()),
            (b"5 5\n".to_vec(), b"no\n".to_vec(), Some(3))
        );
        assert_eq!(*room.left.lock().unwrap(), 3_000);
        assert!(
            room.output(&mut Command::new("no-such-program"), Needs { megabytes: 1, of_each: 0 }).is_err()
        );
        assert_eq!(*room.left.lock().unwrap(), 3_000);
    }
}
