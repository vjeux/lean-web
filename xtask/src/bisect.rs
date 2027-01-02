//! Which commit broke it (spec 004 FR10): the search over a range of commits, without git. Commits are
//! numbered from the oldest.

use std::collections::BTreeSet;

use anyhow::Result;

/// What a probe says about one commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tried {
    Good,
    Bad,
    /// It could not be tried there, which says nothing about the commit.
    Unknown,
}

/// What the search found for one probe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    /// The first bad commit: the one before it is good.
    Commit(usize),
    /// Good at the first and bad at the second. So many of those between them were tried, from one end to the other, and none could be.
    Between(usize, usize, usize),
    /// Bad on the commit that was good: what has changed is not in the commits.
    Before,
    /// Good on the newest commit, when it is tried again.
    NotAgain,
}

/// A stretch between two commits that cannot be tried is long when it is more than one in so many of the commits that are left.
const LONG: usize = 8;

/// Where the first bad commit of a probe is.
struct Range {
    good: usize,
    /// Whether the good commit was tried, and is not only known from before.
    is_sure: bool,
    bad: usize,
    unknown: BTreeSet<usize>,
    found: Option<Found>,
}

impl Range {
    /// Whether trying a commit says something about this probe.
    fn learns(&self, commit: usize) -> bool {
        let is_end = commit == self.good && !self.is_sure;
        let is_inside = self.good < commit && commit < self.bad && !self.unknown.contains(&commit);
        self.found.is_none() && (is_end || is_inside)
    }

    fn learn(&mut self, commit: usize, tried: Tried) {
        match tried {
            Tried::Good => (self.good, self.is_sure) = (commit, true),
            Tried::Bad if commit == self.good => self.found = Some(Found::Before),
            Tried::Bad => self.bad = commit,
            // What was known from before stands.
            Tried::Unknown if commit == self.good => self.is_sure = true,
            Tried::Unknown => drop(self.unknown.insert(commit)),
        }
    }

    /// The commit that says most: the good end first, and then the middle of what nobody knows. Commits that cannot be tried stand mostly in a row, as all do from before a pin has changed. So what lies between two of them is asked last, and only the middle of a long stretch: each
    /// try halves a gap at one of the ends, where one by one it took as many builds as there are such commits (75 in a cycle of Jan 2 2027).
    fn next(&self) -> Option<usize> {
        if self.learns(self.good) {
            return Some(self.good);
        }
        if self.found.is_some() {
            return None;
        }
        let inside = self.unknown.range(self.good + 1..self.bad).copied();
        let known: Vec<usize> = std::iter::once(self.good).chain(inside).chain([self.bad]).collect();
        let gaps = || {
            known.windows(2).map(|two| (two[1] - two[0], two[0], two[1])).filter(|(length, ..)| *length > 1)
        };
        let is_at_an_end = |(_, from, to): &(usize, usize, usize)| *from == self.good || *to == self.bad;
        let is_long = |(length, ..): &(usize, usize, usize)| length * LONG > self.bad - self.good;
        let longest = gaps().filter(is_at_an_end).max().or_else(|| gaps().filter(is_long).max());
        longest.map(|(_, from, to)| (from + to) / 2)
    }

    fn found(&self) -> Found {
        self.found.unwrap_or(match self.bad - self.good {
            1 => Found::Commit(self.bad),
            _ => Found::Between(self.good, self.bad, self.unknown.range(self.good + 1..self.bad).count()),
        })
    }
}

/// Search for what broke each probe. A probe is good at the commit `good` names for it and bad at `newest`,
/// as far as is known; both are tried first. `try_at` tries some probes on one commit. Trying a commit costs
/// a build, so every probe that learns from it is tried along, and none is built twice.
pub fn search(
    newest: usize,
    good: &[usize],
    mut try_at: impl FnMut(usize, &[usize]) -> Result<Vec<Tried>>,
) -> Result<Vec<Found>> {
    let range =
        |&good: &usize| Range { good, is_sure: false, bad: newest, unknown: BTreeSet::new(), found: None };
    let mut ranges: Vec<Range> = good.iter().map(range).collect();
    let all: Vec<usize> = (0..ranges.len()).collect();
    for (range, tried) in ranges.iter_mut().zip(try_at(newest, &all)?) {
        match tried {
            Tried::Good => range.found = Some(Found::NotAgain),
            _ if range.good == newest => range.found = Some(Found::Before),
            _ => {}
        }
    }
    loop {
        let learners = |commit: usize| -> Vec<usize> {
            all.iter().copied().filter(|&probe| ranges[probe].learns(commit)).collect()
        };
        let wanted = ranges.iter().filter_map(Range::next);
        // Of those that say something about as many probes, the newest.
        let Some(commit) = wanted.max_by_key(|&commit| (learners(commit).len(), commit)) else { break };
        let probes = learners(commit);
        for (probe, tried) in probes.iter().zip(try_at(commit, &probes)?) {
            ranges[*probe].learn(commit, tried);
        }
    }
    Ok(ranges.iter().map(Range::found).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Search a history where each probe is a string, one letter per commit: `g`ood, `b`ad, `?` cannot be
    /// tried. The result, and the commits that were built.
    fn run(probes: &[(&str, usize)]) -> (Vec<Found>, Vec<usize>) {
        let newest = probes[0].0.len() - 1;
        let good: Vec<usize> = probes.iter().map(|(_, good)| *good).collect();
        let mut built = Vec::new();
        let found = search(newest, &good, |commit, wanted| {
            assert!(!wanted.is_empty(), "a build for nothing");
            assert!(!built.contains(&commit), "commit {commit} is built twice");
            built.push(commit);
            Ok(wanted
                .iter()
                .map(|&probe| match probes[probe].0.as_bytes()[commit] {
                    b'g' => Tried::Good,
                    b'b' => Tried::Bad,
                    _ => Tried::Unknown,
                })
                .collect())
        });
        (found.unwrap(), built)
    }

    /// spec 004 FR10: the search names the first bad commit, wherever it is, in few builds.
    #[test]
    fn the_first_bad_commit_is_found() {
        for bad in 1..=20 {
            let history = "g".repeat(bad) + &"b".repeat(21 - bad);
            let (found, built) = run(&[(&history, 0)]);
            assert_eq!(found, [Found::Commit(bad)], "{history}");
            assert!(built.len() <= 7, "{} builds for {history}", built.len());
        }
        // What was broken, mended and broken again: a commit that is bad after one that is good.
        assert_eq!(run(&[("gbbggbb", 0)]).0, [Found::Commit(5)]);
    }

    /// spec 004 FR10: several probes are searched for together: each gets its own commit, from its own last
    /// good one, and what a build says about the others is used. `run` checks that none is built twice.
    #[test]
    fn probes_share_the_builds() {
        let found = run(&[("ggggggggbbbbbbbb", 0), ("ggbbbbbbbbbbbbbb", 0), ("bbbbggggggggggbb", 4)]).0;
        assert_eq!(found, [Found::Commit(8), Found::Commit(2), Found::Commit(14)]);
        // The first probe is good at the end of the second one, so its own end is not worth a build.
        let (found, built) = run(&[("ggggggb", 0), ("bbbgggb", 3)]);
        assert_eq!(found, [Found::Commit(6), Found::Commit(6)]);
        assert_eq!(built, [6, 3, 4, 5]);
        // Every pair of first bad commits, from the oldest commit and from the last good one.
        for (one, two) in (1..=9).flat_map(|one| (1..=9).map(move |two| (one, two))) {
            let history = |bad: usize| "g".repeat(bad) + &"b".repeat(10 - bad);
            for (from_one, from_two) in [(0, 0), (one - 1, 0), (0, two - 1), (one - 1, two - 1)] {
                let found = run(&[(&history(one), from_one), (&history(two), from_two)]).0;
                assert_eq!(found, [Found::Commit(one), Found::Commit(two)]);
            }
        }
    }

    /// spec 004 FR10: no commit is blamed for what does not happen again, or happens on the good commit too.
    #[test]
    fn what_no_commit_broke_is_told_apart() {
        assert_eq!(run(&[("gggggg", 0)]).0, [Found::NotAgain]);
        assert_eq!(run(&[("bbbbbb", 0)]).0, [Found::Before]);
        assert_eq!(run(&[("ggb", 2)]).0, [Found::Before]);
        assert_eq!(run(&[("ggg", 2)]).0, [Found::NotAgain]);
    }

    /// spec 004 FR10, spec 002 FR13: a commit that cannot be tried is neither good nor bad; when it is next to
    /// the first bad one, the search says between which commits that is.
    #[test]
    fn commits_that_cannot_be_tried_are_said() {
        assert_eq!(run(&[("ggg?bbb", 0)]).0, [Found::Between(2, 4, 1)]);
        assert_eq!(run(&[("g?????b", 0)]).0, [Found::Between(0, 6, 5)]);
        assert_eq!(run(&[("g??gbb?b", 0)]).0, [Found::Commit(4)]);
        // The good commit is one by what was written down, also when it cannot be tried again.
        assert_eq!(run(&[("?gbb", 0)]).0, [Found::Commit(2)]);
    }

    /// spec 004 FR10: many commits in a row that cannot be tried cost a few builds, and the search finds the ends of the row exactly, wherever it is; a commit that is broken on one side of them is found as ever, and so is one between two that only fail to build.
    #[test]
    fn a_row_that_cannot_be_tried_is_passed_over() {
        let history = |good: usize, unknown: usize, bad: usize| {
            "g".repeat(good) + &"?".repeat(unknown) + &"b".repeat(bad)
        };
        for (good, unknown, bad) in [(1, 75, 48), (20, 75, 29), (60, 40, 24), (100, 3, 21), (1, 122, 1)] {
            let (found, built) = run(&[(&history(good, unknown, bad), 0)]);
            let [Found::Between(from, to, tried)] = found[..] else { panic!("{found:?}") };
            assert_eq!((from, to), (good - 1, good + unknown));
            assert!(tried >= 2 && built.len() <= 24, "{} builds for {good} {unknown} {bad}", built.len());
        }
        for bad in [5, 90, 120] {
            let mut of: Vec<u8> = (0..124).map(|i| if i < bad { b'g' } else { b'b' }).collect();
            of[20..80].fill(b'?');
            assert_eq!(run(&[(std::str::from_utf8(&of).unwrap(), 0)]).0, [Found::Commit(bad)]);
        }
        // Two that do not build, and what was broken is between them.
        let mut of: Vec<u8> = (0..100).map(|i| if i < 50 { b'g' } else { b'b' }).collect();
        (of[49], of[24]) = (b'?', b'?');
        let found = run(&[(std::str::from_utf8(&of).unwrap(), 0)]).0;
        assert_eq!(found, [Found::Between(48, 50, 1)]);
    }
}
