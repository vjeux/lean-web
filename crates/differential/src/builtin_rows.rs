//! Which differences in the lines of `builtins.txt` (`builtins.rs`) the rows of `docs/disagreements.md` explain. A rule says for an engine which operations it does more or fewer of, or in another order, and what of a run
//! can come out otherwise by that. Everything else in the run has to be the same, so that what is new there is found; and each run of a line that is not the same needs a rule.

use std::collections::{BTreeMap, BTreeSet};

/// Whether what comes of a run has to be the same.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
    Same,
    /// But in the runs in which an operation goes another way.
    SameOfWhole,
    /// Where the comparator of a sort is one. Most of those in `builtins.txt` are; one says of every two that they are in the wrong order, and some have to compare NaN.
    SameOfOrders,
    /// But for how many jobs came before it.
    SameButForJobs,
    /// But for which error there is, where the order decides which of two that is.
    SameError,
    Any,
}

struct Rule {
    engine: &'static str,
    /// The row, by the name of its case.
    row: &'static str,
    /// What the line has: one of these, and this.
    of: &'static [&'static str],
    with: &'static str,
    /// The operations that are not compared, nor what follows when one of them goes another way: each by its kind and how it begins, `i.get:return` for `i3.get:return@2`.
    not: &'static [&'static str],
    /// Whether the others come in the same order, and after as many jobs.
    in_order: bool,
    end: End,
    /// Whether only the run in which nothing goes another way is compared: where the order is another one, so is what is behind a change.
    is_about_whole: bool,
    /// The runs that it is about, each by its way and its operation's kind, `false o.set:length`; all of them where there is none.
    only: &'static [&'static str],
}

const SAME: Rule = Rule {
    engine: "",
    row: "",
    of: &[],
    with: "",
    not: &[],
    in_order: true,
    end: End::Same,
    is_about_whole: false,
    only: &[],
};
const V8: Rule = Rule { engine: "v8", ..SAME };
const SPIDERMONKEY: Rule = Rule { engine: "spidermonkey", ..SAME };
const JAVASCRIPTCORE: Rule = Rule { engine: "javascriptcore", ..SAME };

/// How an iterator is closed.
const CLOSING: &[&str] = &["i.get:return", "i.return"];

const RULES: &[Rule] = &[
    Rule {
        row: "no-sum-precise",
        of: &["'Math.sumPrecise'"],
        not: &["v", "i", "p", "o"],
        end: End::Any,
        ..V8
    },
    Rule { row: "concat-closes-what-failed", of: &["'Iterator.concat'"], not: CLOSING, ..V8 },
    Rule { row: "from-entries-closes-what-failed", of: &["'Object.fromEntries'"], not: CLOSING, ..V8 },
    Rule {
        row: "sync-iterator-that-fails-is-closed",
        of: &["for await (", "async function* ()"],
        not: CLOSING,
        in_order: false,
        end: End::SameButForJobs,
        ..V8
    },
    Rule {
        row: "rejected-return-in-an-inner-iterator",
        // What is sent the second time has a `then` that throws, as the one of a promise does for another object.
        of: &["await own.return(Promise.reject(6))", "await own.return(traced(Promise.resolve(7)))"],
        with: "yield* ",
        end: End::Any,
        not: &["i."],
        ..V8
    },
    Rule {
        row: "from-async-asks-twice-for-next",
        of: &["iterates(", "over(", "awaits("],
        with: "'Array.fromAsync'",
        not: &["i.", "t."],
        in_order: false,
        end: End::Any,
        ..V8
    },
    Rule {
        row: "from-async-rejects-later",
        of: &["'Array.fromAsync'"],
        in_order: false,
        end: End::SameButForJobs,
        ..V8
    },
    Rule {
        row: "length-that-from-async-cannot-set",
        of: &["'Array.fromAsync'"],
        not: &["o.get:then"],
        end: End::Any,
        only: &["false o.set:length", "false o.define:length"],
        ..V8
    },
    Rule {
        row: "flags-in-another-order",
        of: &["'get RegExp.prototype.flags'"],
        in_order: false,
        end: End::SameOfWhole,
        is_about_whole: true,
        ..V8
    },
    Rule {
        row: "options-before-a-length-that-is-too-large",
        of: &["Buffer', 2 ** 53,", "Buffer', Infinity,"],
        not: &["o.get:maxByteLength"],
        end: End::SameError,
        ..V8
    },
    Rule { row: "size-of-a-lock-with-a-fraction", of: &["'Atomics.isLockFree'"], end: End::Any, ..V8 },
    Rule {
        row: "base64-into-a-full-array",
        of: &["'Uint8Array.prototype.setFromBase64'"],
        end: End::Any,
        ..V8
    },
    Rule { row: "map-into-another-content-type", of: &["'TypedArray.prototype.map'"], not: &["f("], ..V8 },
    // Here what the function gives can be written.
    Rule {
        row: "map-into-another-content-type",
        of: &["'TypedArray.prototype.map'"],
        with: "return new BigInt64Array(3);",
        not: &["f("],
        end: End::Any,
        ..V8
    },
    Rule {
        row: "subarray-of-another-content-type",
        of: &["'TypedArray.prototype.subarray'"],
        end: End::Any,
        ..V8
    },
    Rule { row: "map-into-another-content-type", of: &["'TypedArray.prototype.slice'"], end: End::Any, ..V8 },
    Rule {
        row: "function-over-a-constant-of-the-global-object",
        of: &["`function undefined() {}`"],
        end: End::Any,
        ..V8
    },
    Rule { row: "folding-in-a-class-of-strings", of: &["`, 'vi').test(c)"], end: End::Any, ..V8 },
    Rule { row: "key-converted-twice", of: &["++, --"], not: &["p"], end: End::SameOfWhole, ..V8 },
    // What is written goes to another key when the key is another one the second time.
    Rule {
        row: "key-converted-twice",
        of: &["[made('", "[made(1)]", "[older("],
        with: "((o) => [o[",
        not: &["p", "o.set:", "o.own:", "o.define:"],
        end: End::SameOfWhole,
        ..V8
    },
    Rule {
        row: "class-keys-before-heritage",
        of: &["class A extends ("],
        not: &["p", "o.get:prototype"],
        in_order: false,
        end: End::SameError,
        ..V8
    },
    Rule {
        row: "to-sorted-asks-otherwise-than-sort",
        of: &["'Array.prototype.toSorted'"],
        not: &["f(", "p.number"],
        end: End::SameOfOrders,
        ..V8
    },
    Rule {
        row: "with-initializer-first",
        of: &["with (a)"],
        in_order: false,
        end: End::SameOfWhole,
        is_about_whole: true,
        ..V8
    },
    Rule {
        row: "calls-of-a-sort",
        of: &[".prototype.sort'", ".prototype.toSorted'", ".sort("],
        not: &["f(", "p.number"],
        end: End::SameOfOrders,
        ..SPIDERMONKEY
    },
    Rule {
        row: "drop-reads-what-it-drops",
        of: &["'Iterator.prototype.drop'"],
        not: &["i.value"],
        end: End::SameOfWhole,
        ..SPIDERMONKEY
    },
    Rule {
        row: "value-of-an-elision",
        of: &["const [, "],
        not: &["i.value"],
        end: End::SameOfWhole,
        ..SPIDERMONKEY
    },
    Rule {
        row: "function-properties-as-asked-for",
        of: &["traced(calls())", "traced(function", "Object.getOwnPropertyNames(f)"],
        in_order: false,
        end: End::Any,
        is_about_whole: true,
        ..SPIDERMONKEY
    },
    Rule {
        row: "error-of-a-close-wins",
        of: &["for await (", "'Array.fromAsync'"],
        not: CLOSING,
        in_order: false,
        end: End::SameOfWhole,
        ..SPIDERMONKEY
    },
    Rule { row: "iterator-after-a-failed-disposal", of: &["for (using a"], not: CLOSING, ..SPIDERMONKEY },
    Rule {
        row: "result-of-the-setter-of-stack",
        of: &["'set Error.prototype.stack'"],
        end: End::Any,
        ..SPIDERMONKEY
    },
    Rule {
        row: "map-into-another-content-type",
        of: &["'TypedArray.prototype.map'"],
        not: &["f("],
        ..SPIDERMONKEY
    },
    Rule {
        row: "map-into-another-content-type",
        of: &["'TypedArray.prototype.map'"],
        with: "return new BigInt64Array(3);",
        not: &["f("],
        end: End::Any,
        ..SPIDERMONKEY
    },
    Rule {
        row: "normalize-replaces-lone-surrogates",
        of: &["'String.prototype.normalize'"],
        end: End::Any,
        ..SPIDERMONKEY
    },
    Rule {
        row: "to-source-for-a-message",
        of: &["trapped('get'"],
        not: &[
            "f(Object{get:f1},{0:1 1:2 length:2-e-c},'toSource'",
            "f(Object{get:f2},{0:1 1:2 length:2-e-c},'toSource'",
        ],
        ..SPIDERMONKEY
    },
    Rule {
        row: "from-async-makes-the-array-first",
        of: &["'Array.fromAsync'"],
        not: &["i.", "v", "new ", "o.get:prototype"],
        in_order: false,
        end: End::SameOfWhole,
        ..SPIDERMONKEY
    },
    Rule {
        row: "calls-of-a-sort",
        of: &[".prototype.sort'", ".prototype.toSorted'", ".sort("],
        not: &["f(", "p.number"],
        end: End::SameOfOrders,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "bind-asks-for-the-prototype-last",
        of: &["'Function.prototype.bind'"],
        not: &["o.prototype"],
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "includes-steps-over-what-it-skips",
        of: &["'Iterator.prototype.includes'"],
        not: &["i.value"],
        end: End::SameOfWhole,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "inner-pattern-closes-what-failed",
        of: &[
            "[a] = ",
            "[a]] = ",
            "a }] = ",
            "[b] = [7]",
            "[...[b, a]]",
            "catch ([",
            "(([",
            "for ([o.y]",
            "(o.x of",
            "const [[",
            "const [{",
            "a = made(1)",
        ],
        not: CLOSING,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "value-of-an-elision",
        of: &["const [, "],
        not: &["i.value"],
        end: End::SameOfWhole,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "results-of-an-inner-iterator",
        of: &["(function* () { return yield* iterates", "(function* () { yield* {"],
        not: &["i.value", "i.return.value", "i.throw.value"],
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "properties-of-with-resolvers",
        of: &["'Promise.withResolvers'"],
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "prototype-of-a-regexp-behind-its-texts",
        of: &["'RegExp'"],
        not: &["o.get:prototype"],
        in_order: false,
        end: End::SameError,
        ..JAVASCRIPTCORE
    },
    // Nothing can be asked of a revoked Proxy, so here the texts are never converted.
    Rule {
        row: "prototype-of-a-regexp-behind-its-texts",
        of: &["makeFor(revoked("],
        with: "'RegExp'",
        not: &["o.", "p"],
        end: End::SameError,
        ..JAVASCRIPTCORE
    },
    Rule { row: "cause-of-an-aggregate-error", of: &["'Promise.any'"], end: End::Any, ..JAVASCRIPTCORE },
    Rule {
        row: "finally-takes-other-jobs",
        of: &["'Promise.prototype.finally'"],
        in_order: false,
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "finally-asks-for-the-species-once",
        of: &["'Promise.prototype.finally'"],
        not: &["o.get:constructor", "o.get:@species"],
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "empty-string-in-a-class-comes-first",
        of: &["[\\q{abc|a|}x]"],
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "variable-of-an-eval-over-a-parameter",
        of: &["'b = a', '{ c }', 'eval(\"var a = 5;"],
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "temporal-years-before-one",
        of: &["'hebrew'"],
        end: End::Any,
        only: &["false o.get:year"],
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "arguments-read-before-the-function-is-looked-at",
        of: &["'Function.prototype.apply', 5"],
        not: &["o.get", "p.number"],
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "base64-into-a-full-array",
        of: &["'Uint8Array.prototype.setFromBase64'"],
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "negated-class-that-has-no-strings",
        of: &["`, 'v').test(c)", "`, 'vi').test(c)"],
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule {
        row: "variable-over-a-name-of-another-script",
        of: &["[`let a = ", "[`class a {}`, ", "`var a = 1;`, `let a = 2;`"],
        end: End::Any,
        ..JAVASCRIPTCORE
    },
    Rule { row: "date-that-a-month-has-not", of: &["'2024-02-30T"], end: End::Any, ..JAVASCRIPTCORE },
];

/// An operation without the number of its object and without how many jobs came before it: `i.get:return` for `i3.get:return@2`.
fn kind(operation: &str) -> String {
    let operation = operation.strip_prefix('!').unwrap_or(operation);
    let (before, rest) = operation.strip_prefix("new ").map_or(("", operation), |rest| ("new ", rest));
    let rest = rest
        .rsplit_once('@')
        .filter(|(_, round)| round.bytes().all(|b| b.is_ascii_digit()))
        .map_or(rest, |(rest, _)| rest);
    let letter = rest.chars().next().unwrap_or(' ');
    let rest =
        rest.get(letter.len_utf8()..).unwrap_or_default().trim_start_matches(|c: char| c.is_ascii_digit());
    format!("{before}{letter}{rest}")
}

/// How a promise was settled, without how many jobs that took: `rejected@3 1`.
fn without_jobs(end: &str) -> String {
    match end.split_once('@') {
        Some((how @ ("fulfilled" | "rejected"), rest)) => {
            format!("{how} {}", rest.trim_start_matches(|c: char| c.is_ascii_digit()))
        }
        _ => end.to_string(),
    }
}

/// What came of a run, and what was done in it.
#[derive(PartialEq, Eq)]
struct Run<'a> {
    end: &'a str,
    operations: Vec<&'a str>,
}

/// A line's runs, each by what goes another way in it.
fn runs(said: &str) -> BTreeMap<&str, Run<'_>> {
    fn run(line: &str) -> Option<(&str, Run<'_>)> {
        let mut parts = line.splitn(3, " ¦ ");
        let (name, end, operations) = (parts.next()?, parts.next()?, parts.next()?);
        Some((name, Run { end, operations: operations.split(" · ").filter(|own| !own.is_empty()).collect() }))
    }
    said.lines().filter_map(run).collect()
}

impl Rule {
    fn is_left_out(&self, operation: &str) -> bool {
        let kind = kind(operation);
        self.not.iter().any(|begin| kind.starts_with(begin))
    }

    /// Whether a run says the same on both sides, but for what the row is about.
    fn is_about(&self, name: &str, is_ordered: bool, ours: &Run<'_>, theirs: &Run<'_>) -> bool {
        let counted = |run: &Run<'_>| -> Vec<String> {
            let own = run.operations.iter().filter(|own| !self.is_left_out(own));
            let mut own: Vec<String> =
                own.map(|own| if self.in_order { own.to_string() } else { kind(own) }).collect();
            if !self.in_order {
                own.sort();
            }
            own
        };
        let is_same_end = match self.end {
            End::Same => ours.end == theirs.end,
            End::SameOfWhole => name != "whole" || ours.end == theirs.end,
            End::SameOfOrders => name != "whole" || !is_ordered || ours.end == theirs.end,
            End::SameButForJobs => without_jobs(ours.end) == without_jobs(theirs.end),
            End::SameError => {
                let throws = |run: &Run<'_>| run.end.starts_with("throws ");
                ours.end == theirs.end || throws(ours) && throws(theirs)
            }
            End::Any => true,
        };
        // What is written back is another thing where the order is.
        let is_free = self.end == End::SameOfOrders && !(name == "whole" && is_ordered);
        is_same_end && (is_free || counted(ours) == counted(theirs))
    }

    /// Whether the row says why a run is another one there, or is on one side only.
    fn explains(&self, line: &str, name: &str, ours: Option<&Run<'_>>, theirs: Option<&Run<'_>>) -> bool {
        let is_ordered = !line.contains("made(1)") && !line.contains("new Float64Array");
        // The first word is the way, and behind a `#` stands which of several it is.
        let (way, operation) = name.split_once(' ').unwrap_or(("", name));
        if !self.only.is_empty() {
            let own = format!("{way} {}", kind(operation));
            if !self.only.iter().any(|only| own.starts_with(only)) {
                return false;
            }
        }
        if self.is_left_out(operation) || self.is_about_whole && name != "whole" {
            return true;
        }
        match (ours, theirs) {
            (Some(ours), Some(theirs)) => self.is_about(name, is_ordered, ours, theirs),
            // What is written back is another thing where the order is.
            _ if self.end == End::SameOfOrders && !is_ordered => true,
            // Where more is done behind an error, there is a run more in which all of that throws: one that ends with the same error.
            (None, Some(one)) | (Some(one), None) => {
                way == "all" && one.operations.iter().all(|own| self.is_left_out(own))
            }
            (None, None) => false,
        }
    }
}

/// The rows that say why an engine says something else of a line: one for all of its runs that are others there, or else the first one for each of them.
pub fn known(engine: &str, line: &str, ours: &str, theirs: &str) -> Option<Vec<&'static str>> {
    let is_about = |rule: &&Rule| {
        rule.engine == engine && line.contains(rule.with) && rule.of.iter().any(|own| line.contains(own))
    };
    let rules: Vec<&Rule> = RULES.iter().filter(is_about).collect();
    let (ours, theirs) = (runs(ours), runs(theirs));
    let names: BTreeSet<&str> = ours.keys().chain(theirs.keys()).copied().collect();
    let others: Vec<&str> = names.into_iter().filter(|name| ours.get(name) != theirs.get(name)).collect();
    let explains = |rule: &Rule, name: &str| rule.explains(line, name, ours.get(name), theirs.get(name));
    if others.is_empty() {
        return None;
    }
    if let Some(rule) = rules.iter().find(|rule| others.iter().all(|name| explains(rule, name))) {
        return Some(vec![rule.row]);
    }
    let row = |name: &&str| rules.iter().find(|rule| explains(rule, name)).map(|rule| rule.row);
    let rows: BTreeSet<&'static str> = others.iter().map(row).collect::<Option<_>>()?;
    Some(rows.into_iter().collect())
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    /// spec 004 FR6, FR26: a rule explains a line where an engine does what its row says, and nothing else otherwise: another result, another operation, one in another place or one that is missing is new.
    #[test]
    fn a_rule_needs_all_else_to_be_the_same() {
        let line = "asked(on('Iterator.concat', undefined, iterates(1), iterates(2)))";
        let ours = "whole ¦ 1 ¦ i1.get:next · i1.next() · i1.value\nthrow i1.next() ¦ throws '!i1.next()' ¦ ";
        let of = |theirs: &str| known("v8", line, ours, theirs);
        let one = |row: &'static str| Some(vec![row]);
        let closes = "whole ¦ 1 ¦ i1.get:next · i1.next() · i1.value\nthrow i1.next() ¦ throws '!i1.next()' ¦ i1.get:return · i1.return()\nall i1.next() ¦ throws '!i1.next()' ¦ i1.get:return";
        assert_eq!(of(closes), one("concat-closes-what-failed"));
        assert_eq!(known("spidermonkey", line, ours, closes), None);
        assert_eq!(known("v8", "on('Map', 5)", ours, closes), None);
        for (own, other) in [
            ("¦ 1 ¦", "¦ 2 ¦"),
            ("i1.value", "i1.done"),
            ("i1.next() · i1.value", "i1.value · i1.next()"),
            (" · i1.value", ""),
            ("throws '!i1.next()'", "1"),
        ] {
            assert_eq!(of(&closes.replacen(own, other, 1)), None, "{other}");
        }
        let sorts = "line.sort(calls((a, b) => a - b))";
        let (ours, theirs) = ("whole ¦ {1 2} ¦ f2(undefined,2,1)", "whole ¦ {1 2} ¦ f2(undefined,1,2)");
        assert_eq!(known("spidermonkey", sorts, ours, theirs), one("calls-of-a-sort"));
        assert_eq!(known("spidermonkey", sorts, ours, &theirs.replace("{1 2}", "{2 1}")), None);
    }

    /// spec 004 FR6, FR26: a line in which an engine does two things otherwise has the rows of both, and none when one of them has no row. A rule about some runs says nothing of the others.
    #[test]
    fn a_line_can_have_two_rows() {
        let line = "on('Array.fromAsync', calls(function () { return traced({}); }), traced([1]))";
        let of = |ours: &str, theirs: &str| known("v8", line, ours, theirs);
        let (throws, later) =
            ("throw o2.get:0 ¦ rejected@2 '!o2.get:0' ¦ ", "throw o2.get:0 ¦ rejected@3 '!o2.get:0' ¦ ");
        let refused = "false o4.set:length=1@5 ¦ rejected@6 TypeError{} ¦ ";
        let goes_on = "false o4.set:length=1@5 ¦ fulfilled@6 o4 ¦ o4.get:then@5";
        let (length, jobs) = ("length-that-from-async-cannot-set", "from-async-rejects-later");
        assert_eq!(of(refused, goes_on), Some(vec![length]));
        assert_eq!(of(throws, later), Some(vec![jobs]));
        let (ours, theirs) = (format!("{throws}\n{refused}"), format!("{later}\n{goes_on}"));
        assert_eq!(of(&ours, &theirs), Some(vec![jobs, length]));
        assert_eq!(of(&ours, &theirs.replace("rejected@3 '!o2.get:0'", "fulfilled@3 1")), None);
        assert_eq!(of(&refused.replace("length", "0"), &goes_on.replace("length", "0")), None);
        assert_eq!(of(throws, throws), None);
    }

    /// spec 004 FR6, FR26: each rule is about a row whose program shows this engine doing something else, and no row has two rules for the same lines.
    #[test]
    fn rules_are_about_rows() {
        for (at, rule) in RULES.iter().enumerate() {
            let file =
                Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../tests/profiles/{}.js", rule.row));
            let program =
                std::fs::read_to_string(&file).unwrap_or_else(|_| panic!("no program {}", rule.row));
            let engines =
                program.lines().find_map(|line| line.strip_prefix("// not yet: ")).unwrap_or_default();
            assert!(engines.split(", ").any(|own| own == rule.engine), "{}: {engines}", rule.row);
            let is_same = |other: &Rule| {
                (other.engine, other.row, other.of, other.with) == (rule.engine, rule.row, rule.of, rule.with)
            };
            assert!(!RULES[..at].iter().any(is_same), "{} twice", rule.row);
        }
    }

    /// spec 004 FR6: an operation is known by its object's letter and what is done, not by which object and when.
    #[test]
    fn operations_have_kinds() {
        for (operation, own) in [
            ("i12.get:return@3", "i.get:return"),
            ("new f3(f3,1)", "new f(f3,1)"),
            ("o1.get:@iterator", "o.get:@iterator"),
            ("!p2.number", "p.number"),
            ("", " "),
        ] {
            assert_eq!(kind(operation), own, "{operation}");
        }
    }
}
