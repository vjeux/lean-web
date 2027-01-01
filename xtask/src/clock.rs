//! The clock, which this program reads here and nowhere else (spec 004 FR10). What depends on the time gets it from whoever calls it, so that a test says what time it is, and says the same on every day. On Jan 1 2027 a test failed on
//! every machine, and with it every check before a hand-off: it asked git for what was there before second 1, and git reads a small number as a day of this month. All landings of the day before had passed.
//!
//! No test reads the clock: here it has the time of `of_tests`, and so has git in a repository of a test (`Scratch`), for what it makes and for what it takes a date from. Whether another day gives another answer is asked with `cargo xtask tests --on <day>`.

use std::time::SystemTime;
#[cfg(not(test))]
use std::time::UNIX_EPOCH;

use anyhow::{Result, bail, ensure};

/// The seconds since 1970.
pub fn seconds() -> Result<u64> {
    Ok(now()?.as_secs())
}

/// The milliseconds since 1970.
pub fn milliseconds() -> Result<u128> {
    Ok(now()?.as_millis())
}

#[cfg(not(test))]
fn now() -> Result<std::time::Duration> {
    use anyhow::Context as _;
    SystemTime::now().duration_since(UNIX_EPOCH).context("reading the clock")
}

/// The time that the system gives to what is written now, which is held to other files' times and to nothing else. A test can have it: the files of a test are as old as the test.
pub fn of_files() -> SystemTime {
    SystemTime::now()
}

/// When the tests run: on Dec 29 2026, at noon in UTC, unless somebody asks for another day.
#[cfg(test)]
pub fn of_tests() -> u64 {
    std::env::var(ON).map_or(1_798_545_600, |said| said.parse().expect("seconds since 1970"))
}

/// The variable that says it, in seconds since 1970: `cargo xtask tests --on <day>` tells it to the programs with the tests.
pub const ON: &str = "LEAN_WEB_TESTS_ON";

/// A time in seconds since 1970 as its minute in UTC, `2027-01-01 14:05 UTC`.
pub fn minute_of(seconds: u64) -> String {
    let (mut days, minutes) = (seconds / 86_400, seconds % 86_400 / 60);
    let is_leap = |year: u64| year.is_multiple_of(4) && !year.is_multiple_of(100) || year.is_multiple_of(400);
    let mut year = 1970;
    while days >= 365 + u64::from(is_leap(year)) {
        days -= 365 + u64::from(is_leap(year));
        year += 1;
    }
    let lengths = [31, 28 + u64::from(is_leap(year)), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    let mut month = 0;
    while days >= lengths[month] {
        days -= lengths[month];
        month += 1;
    }
    format!("{year}-{:02}-{:02} {:02}:{:02} UTC", month + 1, days + 1, minutes / 60, minutes % 60)
}

/// Noon in UTC of a day such as `2028-02-29`, in seconds since 1970.
pub fn of_day(day: &str) -> Result<u64> {
    let parts: Vec<u64> = day.split('-').map_while(|part| part.parse().ok()).collect();
    let [year @ 1970..=9999, month @ 1..=12, date @ 1..=31] = parts[..] else {
        bail!("`{day}` is no day: write it as 2028-02-29")
    };
    let is_leap = |year: u64| year.is_multiple_of(4) && !year.is_multiple_of(100) || year.is_multiple_of(400);
    let of_month = |month: u64| match month {
        2 => 28 + u64::from(is_leap(year)),
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    };
    ensure!(date <= of_month(month), "{day} is no day: that month has {}", of_month(month));
    let days = (1970..year).map(|year| 365 + u64::from(is_leap(year))).sum::<u64>()
        + (1..month).map(of_month).sum::<u64>()
        + date
        - 1;
    Ok(days * 86_400 + 43_200)
}

#[cfg(test)]
fn now() -> Result<std::time::Duration> {
    Ok(std::time::Duration::from_secs(of_tests()))
}

/// Say to git in a test what time it is: for what it makes, and for a date that it reads, such as `2 hours ago`.
#[cfg(test)]
pub fn tell_git(command: &mut std::process::Command) -> &mut std::process::Command {
    let now = of_tests();
    let date = format!("@{now} +0000");
    command
        .env("GIT_TEST_DATE_NOW", now.to_string())
        .env("GIT_AUTHOR_DATE", &date)
        .env("GIT_COMMITTER_DATE", date)
        .env("TZ", "UTC")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::{Repo, Scratch};
    use crate::tree::Tree;

    /// spec 004 FR10: nobody but this module reads the clock in `cargo xtask`, and no test of any crate does. A time that runs from one moment to another (`Instant`) is no clock.
    #[test]
    fn nobody_else_reads_the_clock() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let reads = ["SystemTime", "::now()"].concat();
        let mut others = Vec::new();
        for (path, text) in tree.under("", ".rs").filter(|(path, _)| *path != "xtask/src/clock.rs") {
            let in_tests = text.find("#[cfg(test)]\nmod ").unwrap_or(text.len());
            let is_ours = path.starts_with("xtask/");
            others
                .extend(text.match_indices(&reads).filter(|(at, _)| is_ours || *at > in_tests).map(|_| path));
        }
        assert!(others.is_empty(), "{others:?}");
    }

    /// spec 004 FR10: a day is told by its name, and what is none is refused.
    #[test]
    fn a_day_has_its_seconds() {
        let of = |day: &str| of_day(day).ok().map(|seconds| seconds - 43_200);
        let days = [("1970-01-01", 0), ("2026-12-29", 1_798_502_400), ("2028-02-29", 1_835_395_200)];
        assert!(days.iter().all(|(day, seconds)| of(day) == Some(*seconds)));
        assert_eq!((of("2028-03-01"), of("2000-02-29")), (Some(1_835_481_600), Some(951_782_400)));
        assert_eq!(of_day("2026-12-29").unwrap(), 1_798_545_600);
        for none in [
            "",
            "2027",
            "2027-02-29",
            "2100-02-29",
            "2027-13-01",
            "2027-04-31",
            "2027-04-00",
            "1-2-3",
            "a-b-c",
            "2027-1-1-1",
        ] {
            assert_eq!(of(none), None, "{none}");
        }
    }

    /// spec 004 FR10: in a repository of a test the time stands still, also for git.
    #[test]
    fn time_stands_still_for_a_test() {
        let scratch = Scratch::new("clock");
        scratch.commit(&[("a", Some("1"))], "One");
        let now = seconds().unwrap();
        assert_eq!((now, milliseconds().unwrap()), (of_tests(), u128::from(of_tests()) * 1000));
        assert_eq!(scratch.git(&["log", "-1", "--format=%at %ct"]).trim(), format!("{now} {now}"));
        let of = |repo: &Repo| {
            let mut command = repo.command("git");
            crate::repo::output(command.args(["rev-parse", "--since=2 hours ago"])).unwrap()
        };
        assert_eq!(of(&scratch.0).trim(), format!("--max-age={}", now - 7200));
    }
}
