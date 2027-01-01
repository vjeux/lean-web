//! What a landing runs of the suites with more cases than it can wait for: a few of each kind. The cycle runs all of them (spec 002 FR10, spec 004 FR10).

use conformance::{Case, some_of_each};
use serde_json::Value;

use crate::judge::no_result;

/// How many cases of a kind a landing runs.
const MOST: usize = 3;

/// The operations that make primes, and take seconds for each case: a landing has one of each kind, the shortest.
const LONG: [&str; 3] = ["dsa primes", "dsa primes check", "rsa primes"];

/// A few cases of each kind, from the shortest to the longest.
pub fn some(cases: Vec<&Case>) -> Vec<&Case> {
    let is_long = |case: &&Case| case.request["op"].as_str().is_some_and(|op| LONG.contains(&op));
    let (long, others): (Vec<_>, Vec<_>) = cases.into_iter().partition(is_long);
    [some_of_each(others, MOST, kind), some_of_each(long, 1, kind)].concat()
}

/// Cases are of a kind when their names are the same but for the numbers at the ends of their parts, and they ask the same operation with the same choices: the names of algorithms, modes and curves, whether a field is there, and how long a key is. What
/// is expected of them is the same too: an answer, another one than a wrong one, or none.
fn kind(case: &Case) -> String {
    let is_of_a_number = |letter: char| letter.is_ascii_digit() || "._".contains(letter);
    let place: Vec<&str> = case.id.split('/').map(|part| part.trim_end_matches(is_of_a_number)).collect();
    let mut kind = place.join("/");
    for (name, value) in case.request.as_object().into_iter().flatten() {
        kind.push_str(&format!(" {name}"));
        match value {
            Value::String(own) if name == "key" && own.len() <= 128 => {
                kind.push_str(&format!("={}", own.len()))
            }
            Value::String(own) if is_name(own) => kind.push_str(&format!("={own}")),
            Value::Bool(own) => kind.push_str(&format!("={own}")),
            _ => {}
        }
    }
    let wrong = case.expected.get("other than").is_some();
    kind + if case.expected == no_result() {
        " gives nothing"
    } else if wrong {
        " gives another"
    } else {
        ""
    }
}

/// Whether a string names something, and is no data: data are digits of base 16, and longer than names are.
fn is_name(own: &str) -> bool {
    (1..=24).contains(&own.len()) && !own.bytes().all(|byte| byte.is_ascii_hexdigit())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;
    use crate::judge::another;

    /// spec 063 FR6, spec 002 FR10: cases that ask the same of an algorithm are of one kind, whatever their data are, and another mode, another length of the key, another field or another kind of answer is
    /// another kind. So a landing has some of every choice that the vectors have.
    #[test]
    fn a_kind_has_every_choice() {
        let case = |id: &str, request: Value, expected: Value| Case { id: id.to_string(), request, expected };
        let one = case(
            "gcm/a/1",
            json!({ "op": "gcm", "key": "00ff", "text": "00", "n": 7 }),
            json!({ "text": "00" }),
        );
        let same = case(
            "gcm/a/22",
            json!({ "op": "gcm", "key": "abcd", "text": "0123456789", "n": 8 }),
            json!({ "text": "11" }),
        );
        assert_eq!(kind(&one), kind(&same));
        let others = [
            case("gcm/b/1", one.request.clone(), one.expected.clone()),
            case(
                "gcm/a/1",
                json!({ "op": "ccm", "key": "00ff", "text": "00", "n": 7 }),
                one.expected.clone(),
            ),
            case(
                "gcm/a/1",
                json!({ "op": "gcm", "key": "00ff00", "text": "00", "n": 7 }),
                one.expected.clone(),
            ),
            case(
                "gcm/a/1",
                json!({ "op": "gcm", "key": "00ff", "text": "00", "n": 7, "decrypt": true }),
                one.expected.clone(),
            ),
            case("gcm/a/1", one.request.clone(), no_result()),
            case("gcm/a/1", one.request.clone(), another(json!({ "text": "00" }))),
        ];
        let kinds: std::collections::BTreeSet<String> = others.iter().chain([&one]).map(kind).collect();
        assert_eq!(kinds.len(), 7, "{kinds:?}");
    }

    /// spec 063 FR6, spec 002 FR10: a landing runs three cases of a kind, and one of a kind that takes long.
    #[test]
    fn a_kind_that_takes_long_has_one_case() {
        let cases = |op: &str| -> Vec<Case> {
            let of = |i: usize| Case {
                id: format!("{}/{i}", op.replace(' ', "-")),
                request: json!({ "op": op, "seed": "00".repeat(i) }),
                expected: json!({}),
            };
            (1..=5).map(of).collect()
        };
        let all = [cases("rsa primes"), cases("gcm")].concat();
        let some: Vec<&str> = some(all.iter().collect()).iter().map(|case| case.id.as_str()).collect();
        assert_eq!(some, ["gcm/1", "gcm/3", "gcm/5", "rsa-primes/1"]);
    }
}
