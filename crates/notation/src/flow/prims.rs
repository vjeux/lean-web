//! The primitives, the conditions and the steps that the machine has: what each takes and what it gives. What it takes the machine says itself: `lean/Web/Takes.lean` has its answers, and
//! `TakesTest.lean` there holds them to it. They are those for an algorithm in which a Number counts by its value beside a mathematical value (`Notation.Alg.quantities`), and every algorithm of the web's
//! texts is one.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail};

use super::value::*;
use crate::term::head;

/// Where the machine's answers are.
pub const TABLE: &str = "lean/Web/Takes.lean";

/// What takes arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Of {
    Prim,
    Pred,
    Act,
    /// A comparison of numbers.
    Compare,
}

/// The kinds that each takes at each place. One that isn't here takes anything.
#[derive(Default, Debug)]
pub struct Taken(BTreeMap<(Of, Name), Vec<u32>>);

/// The kind of a letter of the table.
fn kind(letter: char) -> Result<u32> {
    Ok(match letter {
        'u' => UNDEFINED,
        '0' => NULL,
        't' => BOOLEAN,
        's' => STRING,
        'y' => SYMBOL,
        'n' => NUMBER,
        'b' => BIGINT,
        'm' => MATH,
        'x' => TEXT,
        'e' => ENUM,
        'l' => LIST,
        'r' => RECORD,
        'o' => OBJECT,
        'c' => CLOSURE,
        'p' => COMPLETION,
        'k' => OTHER,
        '?' => !0,
        letter => bail!("`{letter}` is no kind"),
    })
}

/// The kinds in a word of the table.
fn kinds(word: &str) -> Result<u32> {
    word.chars().filter(|letter| !"[]()".contains(*letter)).try_fold(0, |all, one| Ok(all | kind(one)?))
}

/// The lines of the table, each as its words.
fn lines(module: &str) -> impl Iterator<Item = Vec<&str>> {
    let is_one = |line: &&str| line.starts_with("  \"") && line.trim_end_matches([',', ']']).ends_with('"');
    let words = |line: &'_ str| line.split('"').nth(1).map(str::len);
    module.lines().filter(is_one).filter(move |line| words(line).is_some()).map(|line| {
        line.split('"').nth(1).unwrap_or_default().split(' ').filter(|word| !word.is_empty()).collect()
    })
}

impl Taken {
    pub fn of(module: &str) -> Result<Taken> {
        let mut all = BTreeMap::new();
        for line in lines(module) {
            let [of, name, places @ ..] = &line[..] else { bail!("a line of {TABLE} has no name") };
            let of = match *of {
                "prim" => Of::Prim,
                "pred" => Of::Pred,
                "act" => Of::Act,
                "compare" => Of::Compare,
                "operands" => continue,
                of => bail!("`{of}` takes no arguments ({TABLE})"),
            };
            let places = places.iter().take_while(|word| **word != "=").map(|word| kinds(word));
            let places = places.collect::<Result<_>>().with_context(|| format!("{name} in {TABLE}"))?;
            all.insert((of, head(name)), places);
        }
        Ok(Taken(all))
    }

    /// What is taken at a place. The machine was asked with three arguments at most, and what takes three can take more.
    pub fn at(&self, of: Of, name: Name, at: usize) -> u32 {
        let all = self.0.get(&(of, name)).map_or(&[][..], Vec::as_slice);
        all.get(at).or(all.get(2)).copied().unwrap_or(!0)
    }
}

/// The kinds of what a primitive gives, when that does not hang on what its arguments have in them.
pub fn gives(name: &str, args: &[Value]) -> Option<Value> {
    let can = |kind: u32| args.iter().any(|arg| arg.can_be(kind));
    let all_can = |kind: u32| args.iter().all(|arg| arg.can_be(kind));
    let bits = match name {
        "add" | "sub" | "mul" | "div" | "pow" | "neg" => {
            (if all_can(NUMBER) { NUMBER } else { 0 })
                | (if all_can(BIGINT) { BIGINT } else { 0 })
                | (if can(MATH) { MATH } else { 0 })
        }
        "abs" | "min" | "max" | "floor" | "truncate" | "clamp" | "modulo" | "toMath" | "toExtendedMath"
        | "bitAnd" | "bitXor" | "bitOr" | "listLength" | "indexOf" | "occurrences" | "byteCount"
        | "stringLength" | "codeUnitAt" | "numericValue" | "toCodeUnit" | "toCodePoint"
        | "integerInRadix" | "unsignedFromBytes" | "signedFromBytes" | "closestInteger" => MATH,
        "toNumber" | "convert" | "floatFromBytes" | "random" | "currentTime" => NUMBER,
        "radixString" | "stringConcat" | "substring" | "substringFrom" | "toString" | "asciiLowercase"
        | "join" | "uppercaseHex" | "lowercaseHex" | "cycle" | "trim" => STRING,
        "newError" | "newObject" => OBJECT,
        "currentRealm" | "runningContext" | "agentRecord" => RECORD,
        "base64" => TEXT,
        _ => return None,
    };
    Some(Value::of(bits))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module() -> String {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Web/Takes.lean");
        std::fs::read_to_string(path).expect("the machine's answers are there")
    }

    /// spec 020 FR1: what a primitive takes is what the machine says, for each of its constructors: a primitive, a condition and a step each by its own name, and a comparison.
    #[test]
    fn what_is_taken_is_what_the_machine_says() {
        let taken = Taken::of(&module()).unwrap();
        let prims = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Ecma/Notation/Prim.lean");
        let prims = std::fs::read_to_string(prims).expect("the primitives are there");
        let mut of = None;
        let mut count = 0;
        for line in prims.lines() {
            of = match line.trim_end() {
                "inductive Prim where" => Some(Of::Prim),
                "inductive Pred where" => Some(Of::Pred),
                "inductive Action where" => Some(Of::Act),
                _ => of,
            };
            if let (Some(of), Some(name)) = (of, line.strip_prefix("  | ")) {
                assert!(
                    taken.0.contains_key(&(of, head(name.trim()))),
                    "{of:?} {name} has no line in {TABLE}"
                );
                count += 1;
            }
        }
        assert_eq!(taken.0.len(), count + 1, "each has one line, and so has a comparison");
        let numbers = NUMBER | BIGINT | MATH;
        for (of, name, at, wanted) in [
            (Of::Prim, "stringLength", 0, STRING),
            (Of::Prim, "listLength", 0, LIST),
            (Of::Prim, "stringConcat", 7, STRING | MATH | LIST),
            (Of::Pred, "isEmpty", 0, STRING | TEXT | LIST),
            (Of::Pred, "hasOwnProperty", 1, STRING | SYMBOL),
            (Of::Act, "append", 0, !0),
            (Of::Act, "append", 1, LIST),
            (Of::Act, "replace", 1, LIST),
            (Of::Compare, "numbers", 1, numbers),
            // The machine never got an answer from it with these values, so nothing is said of it.
            (Of::Prim, "normalize", 0, !0),
        ] {
            assert_eq!(taken.at(of, head(name), at), wanted, "{name} at {at}");
        }
    }

    /// spec 020 FR1: what `gives` says of a primitive has everything in it that the machine gave, and for an operator of arithmetic just that.
    #[test]
    fn what_is_given_is_what_the_machine_gives() {
        let module = module();
        let mut count = 0;
        for line in lines(&module) {
            match &line[..] {
                ["prim", name, rest @ ..] => {
                    let machine = rest.iter().skip_while(|word| **word != "=").nth(1);
                    let machine = machine.map_or(0, |word| kinds(word).unwrap());
                    let anything = Value::of(NUMBER | BIGINT | MATH);
                    let Some(own) = gives(name, &[anything.clone(), anything]) else { continue };
                    assert_eq!(machine & !own.kinds(), 0, "{name} gives something else");
                    count += 1;
                }
                ["operands", name, rest @ ..] => {
                    for one in rest {
                        let (operands, machine) = one.split_once('=').unwrap();
                        let operands: Vec<Value> =
                            operands.chars().map(|one| Value::of(kind(one).unwrap())).collect();
                        let own = gives(name, &operands).unwrap().kinds();
                        assert_eq!(own, kinds(machine).unwrap(), "{name} of {one}");
                    }
                }
                _ => {}
            }
        }
        assert!(count > 30, "{count}");
    }
}
