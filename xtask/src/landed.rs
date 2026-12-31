//! What is on main, and what only the branches of the lanes have (spec 006 FR10, FR13). What sits on a branch nobody else has: no landing check has run on it, nobody reads it, and a count of all branches together doesn't show that main is
//! without it. On Dec 31 2026 a third of all that was written had been on branches for days, and no number said so. So `progress` says it before anything else, and `next` tells it to the lane before it shows what comes next.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use conformance::grouped;
use serde::{Deserialize, Serialize};

use crate::coverage::{Listed, State};

/// Units by their texts.
type Units = BTreeMap<String, BTreeSet<String>>;

/// How many texts of a branch are named, those with most units.
const SHOWN: usize = 6;

/// What main has, and what is only somewhere else.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Landed {
    /// The commit of main.
    main: String,
    /// How many units are written there; how many of them somebody else has read, and how many do nothing yet.
    written: usize,
    read: usize,
    unused: usize,
    /// How many are written of texts that are not on the machine that has counted, so that nobody knew there where.
    #[serde(default)]
    not_known: BTreeMap<String, usize>,
    /// What each branch has that main does not, by its name.
    only: BTreeMap<String, OnlyThere>,
}

/// What a branch or a checkout has and main does not.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OnlyThere {
    /// Whose it is.
    lane: String,
    /// Written there.
    written: Units,
    /// Read there by somebody else than who wrote it, or who said that it asks for nothing.
    read: Units,
    /// Said there to ask for nothing, where main has nobody who has looked at it.
    nothing: Units,
}

fn is_written(state: &State) -> bool {
    matches!(state, State::Done | State::ReadOnce | State::Unused { .. })
}

/// Whether somebody else has read what is there: what is written, or that it asks for nothing.
fn is_read(state: &State) -> bool {
    matches!(state, State::Done | State::LeftOut(_) | State::Unused { is_read: true, .. })
}

fn asks_for_nothing(state: &State) -> bool {
    matches!(state, State::NothingYet | State::LeftOut(_))
}

/// How far main's units are, by their texts and names.
pub struct OnMain<'a>(BTreeMap<(&'a str, &'a str), &'a State>);

impl<'a> OnMain<'a> {
    pub fn of(units: &'a [Listed]) -> OnMain<'a> {
        OnMain(units.iter().map(|own| ((own.text.as_str(), own.unit.as_str()), &own.state)).collect())
    }

    fn state(&self, text: &str, unit: &str) -> Option<&'a State> {
        self.0.get(&(text, unit)).copied()
    }
}

impl OnlyThere {
    fn of_lane(lane: &str) -> OnlyThere {
        OnlyThere { lane: lane.to_string(), ..OnlyThere::default() }
    }

    /// Say of a unit how far it is there, beside how far main has it.
    fn add(&mut self, unit: &Listed, on_main: &OnMain<'_>) {
        let there = on_main.state(&unit.text, &unit.unit);
        let has = |is_so: fn(&State) -> bool| there.is_some_and(is_so);
        let units = match &unit.state {
            state if is_written(state) && !has(is_written) => &mut self.written,
            state if asks_for_nothing(state) && !has(is_written) && !has(asks_for_nothing) => {
                &mut self.nothing
            }
            state if is_read(state) && !has(is_read) => &mut self.read,
            _ => return,
        };
        units.entry(unit.text.clone()).or_default().insert(unit.unit.clone());
    }

    /// The same without what main has now.
    fn without(mut self, on_main: &OnMain<'_>) -> OnlyThere {
        for (units, is_there) in [
            (&mut self.written, is_written as fn(&State) -> bool),
            (&mut self.read, is_read),
            (&mut self.nothing, |state| asks_for_nothing(state) || is_written(state)),
        ] {
            for (text, own) in units.iter_mut() {
                own.retain(|unit| !on_main.state(text, unit).is_some_and(is_there));
            }
            units.retain(|_, own| !own.is_empty());
        }
        self
    }

    fn is_empty(&self) -> bool {
        [&self.written, &self.read, &self.nothing].iter().all(|units| units.is_empty())
    }

    /// `1,204 written (rfc5280 900, x509 300 and 2 texts more), 30 read a second time, 12 said to ask for nothing`.
    fn shown(&self) -> String {
        let mut out = Vec::new();
        for (units, what) in [
            (&self.written, "written"),
            (&self.read, "read a second time"),
            (&self.nothing, "said to ask for nothing"),
        ] {
            if units.is_empty() {
                continue;
            }
            let mut texts: Vec<(&String, usize)> =
                units.iter().map(|(text, own)| (text, own.len())).collect();
            texts.sort_by_key(|(text, count)| (std::cmp::Reverse(*count), text.as_str()));
            let named = texts.iter().take(SHOWN).map(|(text, count)| format!("{text} {}", grouped(*count)));
            let named = named.collect::<Vec<_>>().join(", ");
            let more = match texts.len().saturating_sub(SHOWN) {
                0 => String::new(),
                more => format!(" and {more} texts more"),
            };
            out.push(format!("{} {what} ({named}{more})", grouped(count(units))));
        }
        out.join("; ")
    }
}

/// What a lane is told that has something nobody else has.
const NOT_THERE: &str = "MAIN DOESN'T HAVE THIS YET, and nobody but you sees it: hand it over before you begin anything new. What builds and passes its own tests is enough, a piece at a time, on top of main as `ready/<lane>-<what>` (spec 006 FR10):";

fn count(units: &Units) -> usize {
    units.values().map(BTreeSet::len).sum()
}

impl Landed {
    /// Of main's units, those that nothing uses among them, and of all units together, each with the lane and the branch that says so where that is not main.
    pub fn of<'a>(
        main: &str,
        on_main: &[Listed],
        all: impl Iterator<Item = (&'a Listed, Option<(&'a str, &'a str)>)>,
    ) -> Landed {
        let of_main = OnMain::of(on_main);
        let mut only: BTreeMap<String, OnlyThere> = BTreeMap::new();
        for (unit, whose) in all {
            if let Some((lane, branch)) = whose {
                only.entry(branch.to_string())
                    .or_insert_with(|| OnlyThere::of_lane(lane))
                    .add(unit, &of_main);
            }
        }
        only.retain(|_, own| !own.is_empty());
        let count = |is_so: fn(&State) -> bool| on_main.iter().filter(|unit| is_so(&unit.state)).count();
        Landed {
            main: main.to_string(),
            written: count(is_written),
            read: count(|state| is_written(state) && is_read(state)),
            unused: count(|state| matches!(state, State::Unused { .. })),
            not_known: BTreeMap::new(),
            only,
        }
    }

    /// These units are of a text that is not here, and nobody can say whether main has them.
    pub fn not_known(&mut self, units: &[Listed]) {
        for unit in units.iter().filter(|unit| is_written(&unit.state)) {
            *self.not_known.entry(unit.text.clone()).or_default() += 1;
        }
    }

    /// For a lane, before anything else that it does: what its branches have and main doesn't, by what main has now. None when that is nothing.
    pub fn of_lane(self, lane: &str, on_main: &OnMain<'_>) -> Option<String> {
        let own = self.only.into_iter().filter(|(_, own)| own.lane == lane);
        let own = own.map(|(name, own)| (name, own.without(on_main))).filter(|(_, own)| !own.is_empty());
        let own: Vec<String> = own.map(|(name, own)| format!("- {name}: {}\n", own.shown())).collect();
        (!own.is_empty()).then(|| format!("{NOT_THERE}\n{}", own.concat()))
    }

    /// For everybody: how much main has, and for each lane what only its branches have.
    pub fn show(&self) -> String {
        let mut out = format!(
            "WRITTEN ON MAIN: {} units, {} of them read by somebody else and {} that nothing uses yet.\n",
            grouped(self.written),
            grouped(self.read),
            grouped(self.unused)
        );
        let all: usize = self.only.values().map(|own| count(&own.written)).sum();
        if self.only.is_empty() {
            out.push_str("No branch has anything that main doesn't have.\n");
        } else {
            let _ = writeln!(
                out,
                "ONLY ON A BRANCH: {} more are written. Nobody else has them, and no landing check has run on them (spec 006 FR10):",
                grouped(all)
            );
        }
        let mut lanes: BTreeMap<&str, Vec<(&String, &OnlyThere)>> = BTreeMap::new();
        self.only.iter().for_each(|(name, own)| lanes.entry(&own.lane).or_default().push((name, own)));
        let written =
            |own: &[(&String, &OnlyThere)]| own.iter().map(|(_, own)| count(&own.written)).sum::<usize>();
        let mut lanes: Vec<_> = lanes.into_iter().collect();
        lanes.sort_by_key(|(lane, own)| (std::cmp::Reverse(written(own)), *lane));
        for (lane, own) in lanes {
            let _ = writeln!(out, "- {lane}: {} written", grouped(written(&own)));
            own.iter().for_each(|(name, own)| {
                let _ = writeln!(out, "    - {name}: {}", own.shown());
            });
        }
        if !self.not_known.is_empty() {
            let texts = self.not_known.iter().map(|(text, count)| format!("{text} {}", grouped(*count)));
            let _ = writeln!(
                out,
                "Nobody can say here of which of both these are, for their texts are not on this machine: {}.",
                texts.collect::<Vec<_>>().join(", ")
            );
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `av1:1 done`, `av1:2 once`, `av1:3 -`, `av1:4 nothing`, `av1:5 out`, `av1:6 unused`.
    fn units(lines: &[&str]) -> Vec<Listed> {
        let one = |line: &&str| {
            let (place, state) = line.split_once(' ').unwrap();
            let (text, unit) = place.split_once(':').unwrap();
            let state = match state {
                "done" => State::Done,
                "once" => State::ReadOnce,
                "nothing" => State::NothingYet,
                "out" => State::LeftOut("it explains".into()),
                "unused" => State::Unused { lacks: "a caller".into(), is_read: true },
                waits => State::ToWrite([waits.to_string()].into()),
            };
            Listed { text: text.into(), unit: unit.into(), subsystem: "Codecs".into(), state }
        };
        lines.iter().map(one).collect()
    }

    /// spec 006 FR10, FR13: how much is written on main is said for itself, and beside it what each branch has that main doesn't: what is written there, what is read there, and what asks for nothing. What main has as far is told of
    /// nobody, and neither is what a branch has less far.
    #[test]
    fn what_only_a_branch_has_is_named() {
        let main = units(&[
            "av1:1 done",
            "av1:2 once",
            "av1:3 a table",
            "av1:4 nothing",
            "av1:5 -",
            "vp9:1 unused",
            "vp9:2 once",
        ]);
        let media = units(&[
            "av1:1 once",
            "av1:2 done",
            "av1:3 once",
            "av1:4 out",
            "av1:5 nothing",
            "vp9:1 done",
            "vp9:3 done",
        ]);
        let check = units(&["vp9:2 a table", "vp9:4 once"]);
        let all = media.iter().map(|unit| (unit, Some(("media", "state/media"))));
        let all = all
            .chain(check.iter().map(|unit| (unit, Some(("check", "state/check-2")))))
            .chain(main.iter().map(|unit| (unit, None)));
        let mut landed = Landed::of("5e02a2f8a3c", &main, all);
        assert_eq!(
            landed.show(),
            "WRITTEN ON MAIN: 4 units, 2 of them read by somebody else and 1 that nothing uses yet.\n\
             ONLY ON A BRANCH: 3 more are written. Nobody else has them, and no landing check has run on them (spec 006 FR10):\n\
             - media: 2 written\n    \
             - state/media: 2 written (av1 1, vp9 1); 2 read a second time (av1 2); 1 said to ask for nothing (av1 1)\n\
             - check: 1 written\n    \
             - state/check-2: 1 written (vp9 1)\n"
        );
        // A lane hears of its own, without what main has got since.
        let now = units(&[
            "av1:1 done",
            "av1:2 done",
            "av1:3 once",
            "av1:4 out",
            "av1:5 -",
            "vp9:1 unused",
            "vp9:4 done",
        ]);
        let said = landed.clone().of_lane("media", &OnMain::of(&now)).unwrap();
        assert!(
            said.ends_with(":\n- state/media: 1 written (vp9 1); 1 said to ask for nothing (av1 1)\n"),
            "{said}"
        );
        assert_eq!(landed.clone().of_lane("check", &OnMain::of(&now)), None);
        landed.not_known(&units(&["pdf:1 done", "pdf:2 -", "pdf:3 once"]));
        assert!(landed.show().ends_with("not on this machine: pdf 2.\n"));
        // It is kept for the lanes, and read again as it was.
        assert_eq!(serde_json::from_str::<Landed>(&serde_json::to_string(&landed).unwrap()).unwrap(), landed);
        assert!(
            Landed::of("1", &main, main.iter().map(|unit| (unit, None)))
                .show()
                .contains("No branch has anything")
        );
    }
}
