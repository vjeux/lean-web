#![forbid(unsafe_code)]
//! `cargo xtask`: the one command line of lean-web (spec 003 FR6).
//!
//! `COMMANDS` is the table of commands; a command is added by adding a row, with the requirements
//! it serves. Exit status: 0 passed, 1 found something wrong, 2 could not run.

mod answers;
mod axioms;
mod bisect;
mod branches;
mod callers;
mod citations;
mod cli;
mod clock;
mod commits;
mod compare_builds;
mod counts;
mod coverage;
mod cycle;
mod deps;
mod diff;
mod differential;
mod examples;
mod fetch;
mod files;
mod gates;
mod generate;
mod going;
mod hold;
mod keep;
mod kinds;
mod lake;
mod landed;
mod lanes;
mod large;
mod layout;
mod lean;
mod literals;
mod map;
mod marking;
mod measures;
mod modules;
mod moved;
mod mutate;
mod mutate_tests;
mod mutated;
mod on_main;
mod own_comparisons;
mod own_suites;
mod passed;
mod pin;
mod ports;
mod processes;
mod programs;
mod progress;
mod public_check;
mod pushed;
mod queue;
mod reach;
mod readmes;
mod release;
mod remembered;
mod replay;
mod repo;
mod room;
mod rust_tests;
mod same;
mod second_tree;
mod seen;
mod spec_check;
mod specs;
mod starts;
mod steps;
mod stock;
mod stops;
mod suites;
mod test_knowledge;
mod text;
mod texts;
mod tree;
mod units_first;
mod unread;
mod whole;
mod words;
mod written;

use std::process::ExitCode;

use cli::{Arg, Command, Req, Request, Verdict};

/// The version set a command uses (spec 003 FR12).
const VERSIONS: Arg = Arg::Value {
    name: "versions",
    value: "set",
    help: "the version set of versions.toml to use; `latest` without it",
};

/// The commit a branch is compared with.
const BASE: Arg = Arg::Value {
    name: "base",
    value: "rev",
    help: "what the changes are compared with; without it, where the branch left origin/main",
};

/// For a list of exceptions: whoever adds a line to it has not every text, and only one who has them all can say that it is not needed.
const LANDING: Arg = Arg::Flag {
    name: "landing",
    help: "only say which lines of the list nothing needs, and leave it to the cycle to refuse them",
};

/// For the search for what broke something.
const IF_PRESENT: Arg = Arg::Flag {
    name: "if-present",
    help: "leave out what this commit does not have, instead of refusing it",
};

pub const COMMANDS: &[Command] = &[
    Command {
        name: "spec-check",
        summary: "Check specs/ against the rules of specs/README.md, and every citation of a spec.",
        serves: &[Req(3, 6), Req(4, 11), Req(5, 14), Req(6, 3), Req(6, 7)],
        args: &[
            Arg::Flag { name: "coverage", help: "print how each requirement's verification stands" },
            Arg::Flag {
                name: "citations",
                help: "print every citation with the title of what it cites, to see whether it still means that",
            },
            Arg::Flag {
                name: "whole-names",
                help: "write each theorem and test of a verification plan by its whole name, then check",
            },
            Arg::Values {
                name: "lines",
                value: "requirement",
                help: "cut the row of `004 FR10` in the verification plan of its spec into a line for each test, in their order, then check",
            },
            Arg::Flag {
                name: "inputs",
                help: "say which texts the specs are about and external.toml does not have, and where they are",
            },
        ],
        run: spec_check::spec_check,
    },
    Command {
        name: "coverage",
        summary: "Count how much of every subsystem is done, from its texts, and what the rest waits for.",
        serves: &[Req(4, 25), Req(2, 18), Req(6, 13)],
        args: &[
            Arg::Flag {
                name: "check",
                help: "refuse a unit that was transcribed or closed at the base and is not here, unless a commit says which and why",
            },
            Arg::Flag {
                name: "gates",
                help: "only a line for each subsystem: how many of its texts are written, read, measured but for their mutations, and through",
            },
            BASE,
            Arg::Value {
                name: "counts",
                value: "file",
                help: "write which units of every text are done, as the check of a later commit reads it",
            },
            Arg::Flag {
                name: "share",
                help: "put the counts of the newest commit on the branch `counts`, so that nobody else has to make them; with `--by <lane>` those of the texts that nobody can fetch, on `counts-<lane>`, for `progress`",
            },
            Arg::Value {
                name: "show",
                value: "text",
                help: "show units of a text (`<unit>...`) and those below them with what accounts for them: the comments that name them and their rules, or \
                       their marks with the Lean that these name; without one, all whose marks wait for a second reader. Of several texts in one call: `--show x690:8.1.3 x680:8 rfc9110`",
            },
            Arg::Value {
                name: "rules",
                value: "text",
                help: "write the file of the rules of a text whose words may not be here, `spec-data/<text>/<version>/rules.txt`",
            },
            Arg::Value {
                name: "sentences",
                value: "text",
                help: "print every sentence of a text, or of several (`<text>...`), with its name, `5.3/2`, by which a mark calls it",
            },
            Arg::Value {
                name: "left-out",
                value: "text",
                help: "print the sentences of a text that bind and stand in a section that does not count (`spec-data/scope.txt`), each with why, for who holds these lines to it",
            },
            Arg::Value {
                name: "mark",
                value: "text",
                help: "put the marks of a file (`<file>`) into `spec-data/<text>/<version>/marks.txt`: a unit or a sentence with its mark in each line; when \
                       one is wrong, none is taken",
            },
            Arg::Value {
                name: "hold",
                value: "text",
                help: "say which line of the Lean does each sentence, from a file (`<file>`) of who has held them against each other, whose form `xtask/src/hold.rs` says: the numbers of the \
                       sentences go beside these lines. Without a file it shows the sentences that have only a mark, of some sections (`<section>...`) or all, and the Lean that they name with the numbers of its lines",
            },
            Arg::Value {
                name: "sign",
                value: "text",
                help: "say that the lane `--by` has read the marks of these units (`<unit>...`), or of all, and held them to the text",
            },
            Arg::Value {
                name: "by",
                value: "lane",
                help: "with `--sign`: who has read them; with `--share`: whose count it is",
            },
            Arg::Values { name: "but", value: "unit", help: "with `--sign`: those that are not signed" },
            Arg::Positional {
                name: "subsystem",
                help: "a row of spec 006's map, for its texts and all that they wait for; every subsystem without one. What a text is asked for stands here too",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: coverage::coverage,
    },
    Command {
        name: "mark",
        summary: "Mark the sentences of a text by rules, and show the next ones that no rule is about.",
        serves: &[Req(6, 15), Req(4, 25)],
        args: &[
            Arg::Value {
                name: "next",
                value: "number",
                help: "how many sentences to show that no rule is about; 300 without it",
            },
            Arg::Value { name: "from", value: "sentence", help: "show those that stand behind this one" },
            Arg::Value {
                name: "kind",
                value: "kinds",
                help: "show only sentences of these kinds: `prose`, `requirement`, `definition`, …",
            },
            Arg::Positional {
                name: "text",
                help: "texts that `coverage` counts by their sentences, and then the file with the rules, whose form `xtask/src/marking.rs` says. What they made \
                       stands beside it, in `<rules>.made`, or in `<rules>.<text>.made` for several texts",
                min: 2,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: marking::mark,
    },
    Command {
        name: "measure",
        summary: "Compare the Lean of a text with what does the same, for ten minutes each, and write the record that `next` asks for.",
        serves: &[Req(6, 16)],
        args: &[
            Arg::Value {
                name: "only",
                value: "comparison",
                help: "only this comparison, as when the others have their records already",
            },
            Arg::Positional {
                name: "text",
                help: "an entry of xtask/measures.toml",
                min: 1,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: measures::measure,
    },
    Command {
        name: "mutate",
        summary: "Try every single change of a text's Lean on the runs of its suites that come to it, and name what nothing notices.",
        serves: &[Req(4, 13), Req(6, 16)],
        args: &[
            Arg::Value {
                name: "suite",
                value: "suite",
                help: "only this suite, or the library's own `tests`; either writes no record",
            },
            Arg::Value {
                name: "most",
                value: "number",
                help: "how many runs a change is asked at most, 100 without it; with it nothing is recorded",
            },
            Arg::Flag { name: "all", help: "name everything that nothing notices" },
            Arg::Flag {
                name: "show",
                help: "try nothing, and print the lines about what nobody can tell from the original that wait for a second agent, each with its Lean",
            },
            Arg::Value {
                name: "sign",
                value: "lane",
                help: "try nothing, and say that this lane has read these lines",
            },
            Arg::Values { name: "but", value: "change", help: "with `--sign`: those that are not signed" },
            Arg::Positional {
                name: "text",
                help: "an entry of xtask/measures.toml",
                min: 1,
                max: 1,
                one_of: &[],
            },
        ],
        run: mutate::mutate,
    },
    Command {
        name: "next",
        summary: "Print the units of its text that a lane writes next; without a lane, where each of them is.",
        serves: &[Req(6, 14), Req(4, 25)],
        args: &[
            Arg::Value { name: "most", value: "number", help: "how many units to print, instead of 40" },
            Arg::Flag {
                name: "words",
                help: "print what these units say too, where the reader of their text shows it",
            },
            Arg::Flag {
                name: "waiting",
                help: "print the units that the lane has written and nobody else has read, for who reads them; with --words, beside their Lean",
            },
            Arg::Flag {
                name: "marks",
                help: "print the units that have Lean which nobody has held against them, by their texts; with --words, both beside each other",
            },
            Arg::Positional {
                name: "lane",
                help: "one of those in xtask/lanes.toml",
                min: 0,
                max: 1,
                one_of: &[],
            },
        ],
        run: lanes::next,
    },
    Command {
        name: "unread",
        summary: "The commits on main that nobody else has read yet, by lane and by lines, the oldest first; `--sign` signs some as read.",
        serves: &[Req(2, 11)],
        args: &[
            Arg::Value { name: "main", value: "rev", help: "what is main; `origin/main` without it" },
            Arg::Value {
                name: "since",
                value: "seconds",
                help: "the commits from this time on, in seconds since 1970; from Dec 31 2026, 15:00 UTC without it, when commits began to land unread",
            },
            Arg::Value {
                name: "sign",
                value: "lane",
                help: "write into read.txt that this lane has read the commits that are named, all of each",
            },
            Arg::Positional {
                name: "commit",
                help: "with `--sign`: the commits, by their hashes on main",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: unread::unread,
    },
    Command {
        name: "progress",
        summary: "How far the whole project is: every text by what is on main and on the branches of all lanes, unit by unit, and what could not be counted.",
        serves: &[Req(6, 1), Req(6, 13), Req(6, 15)],
        args: &[
            Arg::Value {
                name: "since",
                value: "when",
                help: "also what each lane has written, left out and signed since a time, `2 hours ago`, or a commit, by the counts that were kept",
            },
            Arg::Value {
                name: "refs",
                value: "prefix",
                help: "where the branches of the lanes are, instead of refs/remotes/hub/",
            },
        ],
        run: progress::progress,
    },
    Command {
        name: "units-first",
        summary: "Refuse a hand-off of a lane that writes no unit of its text while one is to be written, and brings, repairs and reads nothing; and units of a text whose lane has something to finish first, whoever lands them.",
        serves: &[Req(6, 1), Req(6, 14)],
        args: &[BASE],
        run: units_first::units_first,
    },
    Command {
        name: "files",
        summary: "Check the rules on what is committed: no scripts, no unsafe code, no generated files, no version named in code.",
        serves: &[Req(2, 2), Req(3, 5), Req(3, 8), Req(3, 13), Req(3, 14), Req(4, 5)],
        args: &[Arg::Flag {
            name: "links",
            help: "only what is open of the modules that follow a program's source, with each file that has no link",
        }],
        run: files::files,
    },
    Command {
        name: "commits",
        summary: "Hold the messages of the commits since a base to everything that a landing wants of them, in seconds.",
        serves: &[Req(2, 11), Req(6, 10), Req(6, 14)],
        args: &[BASE],
        run: gates::commits,
    },
    Command {
        name: "deps",
        summary: "Check which Lean library imports which; with --external, that only Lean's own library is used.",
        serves: &[Req(3, 2), Req(3, 4)],
        args: &[Arg::Flag {
            name: "external",
            help: "also check that there are no packages and that `Lean` is imported only under Meta/ or Tactic/",
        }],
        run: deps::deps,
    },
    Command {
        name: "test-knowledge",
        summary: "Refuse a library module that has a test's name, input or answer in it, unless xtask/literals.toml says from where.",
        serves: &[Req(2, 17)],
        args: &[
            VERSIONS,
            BASE,
            Arg::Flag {
                name: "here",
                help: "go without the suites and texts that are not here, and name them, and refuse only what the change brings: for a machine that has those of one lane",
            },
            LANDING,
        ],
        run: test_knowledge::test_knowledge,
    },
    Command {
        name: "words",
        summary: "Refuse words of a text that is cited by its numbers only, in the files of the repository and in the branch's messages.",
        serves: &[Req(3, 14)],
        args: &[
            BASE,
            Arg::Flag {
                name: "here",
                help: "go without the texts that are not here, and name them, and look only at what the change touches: for a machine that has those of one lane",
            },
            LANDING,
        ],
        run: words::words,
    },
    Command {
        name: "public-check",
        summary: "Refuse additions that contain a word of the private list, which LEAN_WEB_PRIVATE_WORDS names.",
        serves: &[Req(3, 9), Req(2, 9)],
        args: &[
            BASE,
            Arg::Flag {
                name: "history",
                help: "read every commit there is instead of the branch's: for when the list grows",
            },
        ],
        run: public_check::public_check,
    },
    Command {
        name: "queue",
        summary: "The hand-offs that can land and that main does not have, and how long each has waited.",
        serves: &[Req(7, 1)],
        args: &[
            Arg::Value {
                name: "refs",
                value: "prefix",
                help: "where the branches of all lanes are; `refs/remotes/hub/` without it",
            },
            Arg::Flag {
                name: "take",
                help: "put them onto the newest main in this checkout, as one batch, and say what does not fit",
            },
            Arg::Positional {
                name: "branch",
                help: "with `--take`: only these",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: queue::queue,
    },
    Command {
        name: "examples",
        summary: "Say which sentences of a text have examples, and with `--ask` have the program that does the same give their answers.",
        serves: &[Req(6, 17)],
        args: &[
            Arg::Flag {
                name: "ask",
                help: "ask the program that the text's part of the project names, for every input of the file, and write what it says",
            },
            Arg::Positional {
                name: "text",
                help: "a text with `spec-data/<text>/<version>/examples.txt`",
                min: 1,
                max: 1,
                one_of: &[],
            },
        ],
        run: examples::examples,
    },
    Command {
        name: "fetch",
        summary: "Bring the pinned upstream inputs into external/, each checked against its hash.",
        serves: &[Req(3, 7), Req(3, 12)],
        args: &[
            VERSIONS,
            Arg::Flag { name: "verify", help: "check what is there against the pins, without the network" },
            Arg::Flag { name: "latest", help: "compare every default with its latest published version" },
            Arg::Flag {
                name: "pin",
                help: "write entries for texts that external.toml does not have, at their newest versions, by their \
                       addresses or by the numbers of the specs that name them",
            },
            Arg::Value {
                name: "sub-project",
                value: "name",
                help: "only what the suites of one folder of subprojects/ read, and what Lean is generated from",
            },
            Arg::Value {
                name: "from",
                value: "path",
                help: "take a text that nobody can fetch from the copy that you have got, a file or a directory with it",
            },
            Arg::Flag {
                name: "to-build",
                help: "the names are libraries: only what they, and what they import, are generated from",
            },
            Arg::Positional {
                name: "input",
                help: "inputs of external.toml; without one, those that some command reads",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: fetch::fetch,
    },
    Command {
        name: "gen",
        summary: "Write the generated Lean again, from spec-data/ and external/, where a generator, its data or its inputs are other ones than at the commit that this one comes from.",
        serves: &[Req(3, 8), Req(10, 2), Req(10, 3), Req(10, 4), Req(12, 6)],
        args: &[
            Arg::Flag {
                name: "check",
                help: "then check that writing it again gives the same bytes, and that every transcribed clause prints as the standard has it",
            },
            Arg::Flag {
                name: "coverage",
                help: "then list the clauses of every transcribed standard, and which are not transcribed yet",
            },
            Arg::Flag { name: "all", help: "have every generator write and check, whatever it reads" },
            Arg::Positional {
                name: "name",
                help: "only these generators, whatever they read, by their crates or by the libraries that they write for",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: generate::generate,
    },
    Command {
        name: "build",
        summary: "Write the generated Lean and build the libraries; a warning (such as `sorry`) fails the build.",
        serves: &[Req(3, 6), Req(2, 16)],
        args: &[
            Arg::Flag { name: "allow-warnings", help: "build even with warnings, while working" },
            Arg::Flag {
                name: "stock",
                help: "build with stock Lean, in a place of its own: what judges the theorems looks at that",
            },
            Arg::Flag { name: "from-nothing", help: "with `--stock`: build everything again" },
            Arg::Value {
                name: "changed",
                value: "rev",
                help: "with `--stock`: only have it take the modules that differ from a commit, each on what slean has built of the others: what it refuses there no landing takes",
            },
            Arg::Flag {
                name: "times-later",
                help: "with `--stock`: leave it to `--times` to measure by themselves the modules that took too long beside others",
            },
            Arg::Flag {
                name: "times",
                help: "build nothing that stays: measure by themselves the modules that took stock Lean too long beside others, and refuse those that do then",
            },
            Arg::Value {
                name: "also",
                value: "target",
                help: "what slean builds too, a program or `+` with a module; it can be there more than once",
            },
            Arg::Flag { name: "no-library", help: "with `--also`: only that" },
            Arg::Flag {
                name: "programs",
                help: "no Lean: what cargo builds for other commands to start, the generators and the readers of the texts, and the crates that are named",
            },
            Arg::Positional {
                name: "target",
                help: "Lake targets, such as `Ecma` or `Ecma.Machine.Step`; all libraries without one; with `--programs`, crates",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: lake::build,
    },
    Command {
        name: "readmes",
        summary: "Compile the examples of the READMEs, and compare what they print with what stands below them.",
        serves: &[Req(3, 19)],
        args: &[
            Arg::Flag { name: "update", help: "write what the commands of the examples print" },
            Arg::Positional {
                name: "system",
                help: "a library, a sub-project, or `lean-web` for the README of the whole project; every README without one",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: readmes::readmes,
    },
    Command {
        name: "callers",
        summary: "Say which units have Lean that no program and no algorithm of a text asks for: with names of texts each of them, without one how many.",
        serves: &[Req(6, 17)],
        args: &[
            Arg::Value {
                name: "base",
                value: "rev",
                help: "refuse those that are written since this commit, and those that something asked for there",
            },
            Arg::Value {
                name: "rule-of",
                value: "rev",
                help: "say what the rule here for what is asked for changes against that of another commit, on the Lean that is here",
            },
            Arg::Flag {
                name: "apart",
                help: "build what no build of everything has too, and hold the lists of the functions of Node's C++ that its program doesn't come to, and of what stops with a name, to what Lean says",
            },
            Arg::Flag { name: "write", help: "with --apart: write the lists of what stops with a name" },
            Arg::Positional {
                name: "text",
                help: "texts whose units are named, each with its Lean that nothing asks for",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: callers::callers,
    },
    Command {
        name: "axioms",
        summary: "Print the axioms of every theorem; refuse any but the three allowed, and what no theorem may reach.",
        serves: &[Req(5, 2), Req(5, 5), Req(5, 6), Req(2, 16), Req(4, 9)],
        args: &[
            Arg::Flag { name: "summary", help: "count the theorems instead of naming them" },
            Arg::Flag {
                name: "no-stock",
                help: "look at what slean builds, as before a hand-off: what lands is judged by stock Lean's build",
            },
            Arg::Positional {
                name: "library",
                help: "libraries to look at; all without one",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: axioms::axioms,
    },
    Command {
        name: "replay",
        summary: "Have stock Lean's kernel check every module that stock Lean has built again, with its `leanchecker`.",
        serves: &[Req(5, 3), Req(5, 11), Req(4, 9)],
        args: &[
            Arg::Flag {
                name: "text",
                help: "have the declarations written as text and checked from that by `con-leche` instead; of what is \
                       named, the theorems and all that they use",
            },
            Arg::Value {
                name: "while",
                value: "file",
                help: "replay modules beside a build of theirs that somebody else runs, until this file says `passed`: how a landing calls it",
            },
            Arg::Flag {
                name: "times-later",
                help: "leave it to `--times` to replay by themselves those that took too long beside others",
            },
            Arg::Flag {
                name: "times",
                help: "replay by themselves those that took too long in the last `--while` or `--times-later`, and refuse the ones that do then",
            },
            IF_PRESENT,
            Arg::Positional {
                name: "module",
                help: "modules or whole libraries to replay; all without one",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: replay::replay,
    },
    Command {
        name: "compare-builds",
        summary: "Compare what slean builds with what stock Lean builds, and refuse a declaration that is not the same.",
        serves: &[Req(5, 11)],
        args: &[Arg::Positional {
            name: "library",
            help: "libraries to compare; all without one",
            min: 0,
            max: usize::MAX,
            one_of: &[],
        }],
        run: compare_builds::compare_builds,
    },
    Command {
        name: "conformance",
        summary: "Run a conformance suite on the semantics and compare with what is expected.",
        serves: &[
            Req(4, 1),
            Req(4, 4),
            Req(4, 5),
            Req(4, 14),
            Req(4, 15),
            Req(4, 16),
            Req(4, 17),
            Req(4, 18),
            Req(60, 3),
        ],
        args: &[
            VERSIONS,
            Arg::Flag {
                name: "update",
                help: "write the expectations of the slices from this run, which has the cycle's budget; with `--budget release` of what is cut short there, and `tests/long-runs.toml`",
            },
            Arg::Flag {
                name: "last",
                help: "take the results of the last run instead of running, for example to --update from them",
            },
            Arg::Flag {
                name: "resume",
                help: "go on with the last run, which was cut off: what it has left is not run again",
            },
            Arg::Flag {
                name: "report",
                help: "print the scoreboard of every suite from its last run, and run nothing",
            },
            Arg::Value {
                name: "jobs",
                value: "n",
                help: "how many runners at once; one per processor without it",
            },
            IF_PRESENT,
            Arg::Flag {
                name: "landing",
                help: "as a landing runs it: these slices, or those that its crate names for a landing; a line of the expectations that is not true any more fails it",
            },
            Arg::Value {
                name: "budget",
                value: "occasion",
                help: "how far a run goes, by budgets.toml beside the expectations: `landing` without it, `cycle`, or `release`, which runs only what the cycle cuts short",
            },
            Arg::Value {
                name: "why",
                value: "text",
                help: "with `--budget release --update`: why the tests take so long that need more than that budget and have no line yet",
            },
            Arg::Value { name: "steps", value: "n", help: "the step budget of a run" },
            Arg::Value {
                name: "seconds",
                value: "n",
                help: "the time limit of a run, behind the step budget",
            },
            Arg::Value {
                name: "runner",
                value: "program",
                help: "ask this program instead of the Lean runner, to test the suite runner itself",
            },
            Arg::Positional {
                name: "suite",
                help: "`test262`, `crypto/cavp` for a suite of a sub-project, or one word for a suite that a crate of `crates/` has; then slices of it such as `language/statements/if`, and without one what the expectations list",
                min: 0,
                max: usize::MAX,
                one_of: suites::SUITES,
            },
        ],
        run: suites::conformance,
    },
    Command {
        name: "differential",
        summary: "Compare the semantics with a real engine on programs that nobody wrote.",
        serves: &[Req(4, 6), Req(4, 7), Req(12, 10), Req(15, 7), Req(60, 3)],
        args: &[
            VERSIONS,
            Arg::Flag { name: "numbers", help: "Numbers instead, one operation at a time" },
            Arg::Flag {
                name: "parse",
                help: "whether texts are programs, for all engines: test262's, changed ones, and new ones",
            },
            Arg::Value {
                name: "seed",
                value: "n",
                help: "where the random cases start; the time without it, and it is printed",
            },
            Arg::Value {
                name: "seconds",
                value: "n",
                help: "how long to go on with the next seeds: 30 without it, one seed for --numbers",
            },
            Arg::Value {
                name: "case",
                value: "file",
                help: "run only this program, or this case of a sub-project's comparison; for --numbers a calculation, as a difference is shown: `add 3ff0000000000000 4000000000000000`",
            },
            Arg::Positional {
                name: "what",
                help: "`node`, `spidermonkey` or `javascriptcore`, at the version set's version; `temporal`, `calendars`, `zones`, `json` or `locales` for these in all three; or `compression/node` for a comparison of a sub-project, and one word for that of a crate of `crates/`",
                min: 1,
                max: 1,
                one_of: differential::NAMED,
            },
        ],
        run: differential::differential,
    },
    Command {
        name: "profiles",
        summary: "Hold each profile, and its engine, to what the programs of tests/profiles say it prints.",
        serves: &[Req(2, 1), Req(12, 8)],
        args: &[
            VERSIONS,
            Arg::Flag {
                name: "update",
                help: "write what the engines print; what the text asks for, for the profile of test262, is there before",
            },
            Arg::Positional {
                name: "file",
                help: "programs to look at; all without one",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: differential::profiles,
    },
    Command {
        name: "spec-data",
        summary: "Check that every version of a standard in spec-data/ has its license beside it.",
        serves: &[Req(3, 14)],
        args: &[Arg::Flag { name: "check", help: "check it; there is nothing else to do" }],
        run: files::spec_data,
    },
    Command {
        name: "pre-push",
        summary: "Everything fast, before a branch is handed over: files, commits, specs, imports, types.",
        serves: &[Req(3, 6), Req(2, 2), Req(2, 7), Req(2, 9), Req(2, 15), Req(3, 5), Req(3, 13), Req(4, 5)],
        args: &[
            BASE,
            Arg::Flag {
                name: "no-public-check",
                help: "leave public-check to whoever pushes the branch; it says so",
            },
        ],
        run: gates::pre_push,
    },
    Command {
        name: "push",
        summary: "Push what is checked out, with what is in no commit, over the input and output of this command, which somebody has joined to `git receive-pack`.",
        serves: &[Req(6, 10)],
        args: &[
            Arg::Value {
                name: "to",
                value: "remote",
                help: "where it is recorded that it is there, below refs/remotes/; without it, where the branches of all lanes are",
            },
            Arg::Flag {
                name: "over",
                help: "take the place of commits that the branch has there and nothing else has",
            },
            Arg::Positional {
                name: "branch",
                help: "`state/<lane>-<what>` for what does not build yet, `ready/<lane>-<what>` for what is handed over",
                min: 1,
                max: 1,
                one_of: &[],
            },
        ],
        run: pushed::push,
    },
    Command {
        name: "full-check",
        summary: "Everything that has to hold: for a landing, what the change can affect, by xtask/landing.toml; in the cycle, all.",
        serves: &[Req(4, 10), Req(2, 10), Req(3, 6), Req(3, 11), Req(5, 3), Req(60, 3)],
        args: &[
            Arg::Flag { name: "landing", help: "the check before landing, in under five minutes" },
            Arg::Flag {
                name: "ready",
                help: "check nothing, and make what --landing needs of the commit that is checked out, which the next change starts from",
            },
            Arg::Flag {
                name: "cycle",
                help: "every check and every suite on this commit; for what fails, the commit that broke it",
            },
            Arg::Flag {
                name: "release",
                help: "the cycle for every version set with the release's budget, and its report in target/check/release.json",
            },
            Arg::Value {
                name: "good",
                value: "commit",
                help: "for --cycle: where a search starts; without it, at the last commit that passed the check here",
            },
            Arg::Value {
                name: "sub-project",
                value: "name",
                help: "for --cycle: only what one folder of subprojects/ needs, without the rest of the repository",
            },
            BASE,
            VERSIONS,
        ],
        run: gates::full_check,
    },
    Command {
        name: "tests",
        summary: "Run the tests of the crates, the programs of all of them at the same time.",
        serves: &[Req(3, 5), Req(2, 10)],
        args: &[
            Arg::Value {
                name: "on",
                value: "day",
                help: "as on another day, `2028-02-29`: a test says the same on each; it can be there more than once",
            },
            Arg::Positional {
                name: "crate",
                help: "crates of the workspace; all without one",
                min: 0,
                max: usize::MAX,
                one_of: &[],
            },
        ],
        run: rust_tests::tests,
    },
    Command {
        name: "versions",
        summary: "Build and test every version set of versions.toml.",
        serves: &[Req(3, 13), Req(1, 12), Req(4, 15)],
        args: &[Arg::Flag { name: "check", help: "do it; there is nothing else to do" }],
        run: gates::versions_check,
    },
];

fn main() -> ExitCode {
    // A step of a landing starts in a place of its own, which this program makes for it.
    if let Some(done) = places::inside() {
        return done.unwrap_or_else(|error| {
            eprintln!("cargo xtask, making the place of a step: {error:#}");
            ExitCode::from(2)
        });
    }
    // `mutate` puts this program in the place of a runner.
    if let Some(done) = keep::in_its_place() {
        return done.unwrap_or_else(|error| {
            eprintln!("cargo xtask, in the place of a runner: {error:#}");
            ExitCode::from(2)
        });
    }
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let (command, args) = match cli::parse(COMMANDS, &argv) {
        Ok(Request::Help) => {
            print!("{}", cli::help(COMMANDS));
            return ExitCode::SUCCESS;
        }
        Ok(Request::HelpFor(command)) => {
            print!("{}", cli::help_for(command));
            return ExitCode::SUCCESS;
        }
        Ok(Request::Run(command, args)) => (command, args),
        Err(message) => {
            eprintln!("cargo xtask: {message}");
            return ExitCode::from(2);
        }
    };
    let run = || {
        let repo = repo::Repo::find()?;
        // One that another checkout keeps was built from the sources of this tree, and takes from there what else it needs.
        if !programs::is_kept() && moved::forget_others(&repo, moved::BUILT_IN)? {
            return moved::again(&repo, &argv);
        }
        Ok(match (command.run)(&repo, &args)? {
            Verdict::Pass => ExitCode::SUCCESS,
            Verdict::Fail => ExitCode::from(1),
        })
    };
    match run() {
        Ok(status) => status,
        Err(error) => {
            eprintln!("cargo xtask {}: {error:#}", command.name);
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR6: every command's `--help` names the requirement it serves.
    #[test]
    fn xtask_help_names_specs() {
        for command in COMMANDS {
            assert!(!command.serves.is_empty(), "{} serves no requirement", command.name);
            let help = cli::help_for(command);
            for req in command.serves {
                assert!(help.contains(&req.to_string()), "{}: no {req} in its help", command.name);
            }
        }
    }

    /// spec 003 FR6: Annex A of that spec has every command as its help shows it, and those that are still to be built
    /// are not there.
    #[test]
    fn the_commands_are_those_of_the_spec() {
        let repo = repo::Repo::find().unwrap();
        let spec = std::fs::read_to_string(repo.path("specs/003-repository-and-tooling/spec.md")).unwrap();
        let rows = |title: &str| -> Vec<String> {
            let (_, section) = spec.split_once(&format!("### {title}\n")).unwrap();
            let lines = section.lines().take_while(|line| !line.starts_with('#'));
            let first = |line: &str| Some(line.strip_prefix("| `")?.split_once('`')?.0.to_string());
            lines.filter_map(first).collect()
        };
        let usage = |command: &Command| -> String {
            let help = cli::help_for(command);
            help.lines().next().unwrap().trim_start_matches("cargo xtask ").to_string()
        };
        let mut listed = rows("The commands that there are");
        let mut there: Vec<String> = COMMANDS.iter().map(usage).collect();
        listed.sort();
        there.sort();
        assert_eq!(listed, there);
        for planned in rows("The commands to be built") {
            let name = planned.split(' ').next().unwrap();
            assert!(COMMANDS.iter().all(|command| command.name != name), "`{name}` is built");
        }
    }

    /// spec 003 FR12: a command that reads a version set takes `--versions <set>`.
    #[test]
    fn cli_takes_versions_flag() {
        let readers = ["fetch", "conformance", "differential", "full-check", "bench"];
        for command in COMMANDS.iter().filter(|c| readers.contains(&c.name)) {
            let mut argv = [command.name, "--versions", "old"].map(str::to_string).to_vec();
            for arg in command.args {
                if let Arg::Positional { name, min, one_of, .. } = arg {
                    let value = one_of.first().unwrap_or(name);
                    argv.extend(std::iter::repeat_n(value.to_string(), *min));
                }
            }
            let Ok(Request::Run(_, args)) = cli::parse(COMMANDS, &argv) else {
                panic!("`{}` does not take --versions", command.name)
            };
            assert_eq!(args.value("versions"), Some("old"));
        }
    }

    /// spec 003 FR6: one command per name, listed by `cargo xtask --help`.
    #[test]
    fn command_names_are_unique_and_listed() {
        let help = cli::help(COMMANDS);
        for (i, command) in COMMANDS.iter().enumerate() {
            assert!(help.contains(command.name), "{} is not listed", command.name);
            assert!(COMMANDS[..i].iter().all(|c| c.name != command.name), "{} twice", command.name);
        }
    }
}
