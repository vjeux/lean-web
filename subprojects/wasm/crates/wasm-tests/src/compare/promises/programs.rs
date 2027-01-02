//! Programs that nobody wrote, in JavaScript, for WebAssembly that waits for promises: instances of the modules of `modules.rs` with imports that answer at once, later, never or with an error, and call back into the module, and calls of
//! what the instances export, several at a time. What happens is written down in the order in which it happens (`prelude.js`), and that order is what is compared.

use crate::binary::{Random, Ty};
use crate::compare::promises::modules::{self, TYPES, X};

/// The script in front of every program.
pub const PRELUDE: &str = include_str!("prelude.js");

/// What a program can have for which an engine is known to do otherwise (`known.rs`). Most have none of it, so that nothing else is hidden there, and each says what it has in its first line.
pub const REFUSED: &str = "values that are refused";
pub const NOTICED: &str = "promises that say when they are asked";
pub const BETWEEN: &str = "imports that call without a promise";
pub const AS_VALUES: &str = "promises as values";
pub const MARKED: &str = "exported functions that are marked";
const FEATURES: &[&str] = &[REFUSED, NOTICED, BETWEEN, AS_VALUES, MARKED];

struct Writer<'a> {
    random: &'a mut Random,
    features: Vec<&'static str>,
    /// The exported functions of each instance, by their types.
    instances: Vec<Vec<usize>>,
}

impl Writer<'_> {
    fn pick(&mut self, of: &[&str]) -> String {
        (*self.random.pick(of)).to_string()
    }

    /// Whether the program has one of these, for so many out of a hundred places.
    fn has(&mut self, feature: &str, times: usize) -> bool {
        self.features.contains(&feature) && self.random.percent(times)
    }

    /// A value for a type, and now and then one that the type does not take.
    fn value(&mut self, t: Ty) -> String {
        let wrong = self.has(REFUSED, 12);
        if t == X && self.has(AS_VALUES, 30) {
            return self.pick(&["Promise.resolve('p')", "thenable('t', 4)"]);
        }
        match t {
            _ if wrong => self.pick(&["1n", "Symbol.iterator", "refuses('v')", "{}"]),
            Ty::I32 => self.pick(&["1", "0", "2", "-1", "7", "'3'", "asked('v', 1)"]),
            Ty::I64 => self.pick(&["1n", "0n", "-1n", "'5'"]),
            Ty::F64 => self.pick(&["1.5", "0", "-0", "NaN", "asked('v', 2)"]),
            _ => self.pick(&["'a'", "null", "undefined", "1", "{}"]),
        }
    }

    fn values(&mut self, types: &[Ty]) -> String {
        let all: Vec<String> = types.iter().map(|t| self.value(*t)).collect();
        match all.len() {
            0 => "undefined".to_string(),
            1 => all[0].clone(),
            _ if self.random.percent(10) => format!("new Set([{}])", all.join(", ")),
            _ => format!("[{}]", all.join(", ")),
        }
    }

    /// A call of an exported function, of one of the instances that are there or of the one that is being made (`own`), which has its exports by then.
    fn call(&mut self, own: Option<(usize, &[usize])>, is_promising: bool) -> String {
        let (at, exports) = match own {
            Some((at, exports)) if self.instances.is_empty() || self.random.percent(70) => {
                (at, exports.to_vec())
            }
            _ => {
                let at = self.random.below(self.instances.len());
                (at, self.instances[at].clone())
            }
        };
        let f = self.random.below(exports.len());
        let params: Vec<String> = TYPES[exports[f]].0.iter().map(|t| self.value(*t)).collect();
        let given = params.join(", ");
        if is_promising { format!("p{at}.g{f}({given})") } else { format!("i{at}.g{f}({given})") }
    }

    /// What an import does when it is called: the steps of a function of JavaScript. One that is not marked (`is_waiting`) hands on a promise as it is.
    fn answer(&mut self, results: &[Ty], own: (usize, &[usize]), is_waiting: bool) -> String {
        let value = self.values(results);
        let own = Some(own);
        if !is_waiting && results.contains(&X) && !self.features.contains(&AS_VALUES) {
            return match self.random.below(8) {
                0 => format!("throw {};", self.pick(&["new RangeError('mine')", "1", "null"])),
                1 => {
                    let call = self.call(own, true);
                    format!("follow('c', () => {call}); return {value};")
                }
                _ => format!("return {value};"),
            };
        }
        match self.random.below(24) {
            0..=4 => format!("return {value};"),
            5..=7 => format!("return Promise.resolve({value});"),
            8..=12 => {
                let turns = 1 + self.random.below(5);
                format!("return later({turns}, () => ({value}));")
            }
            13 => format!("throw {};", self.pick(&["new RangeError('mine')", "1", "null"])),
            14 => {
                let (turns, error) =
                    (self.random.below(4), self.pick(&["new RangeError('mine')", "1", "{}"]));
                format!("return later({turns}, () => {{ throw {error}; }});")
            }
            15 => format!("return thenable('t', {value});"),
            16 if self.features.contains(&NOTICED) => format!("return noticed({value});"),
            17 => "return new Promise(() => {});".to_string(),
            18 => {
                let tag = if self.random.percent(50) {
                    format!("own, [{}]", self.value(Ty::I32))
                } else {
                    "other, []".to_string()
                };
                let throws = format!("throw new WebAssembly.Exception({tag});");
                if self.random.percent(50) {
                    throws
                } else {
                    format!("return later(2, () => {{ {throws} }});")
                }
            }
            // It calls a function that may wait, from JavaScript: with a promise of its own, or without one.
            19 | 20 => {
                let call = self.call(own, true);
                let and =
                    if self.random.percent(40) { format!(".then(() => ({value}))") } else { String::new() };
                format!("return {call}{and};")
            }
            21 if self.features.contains(&BETWEEN) => {
                let call = self.call(own, false);
                format!("return {call};")
            }
            22 => {
                let call = self.call(own, true);
                format!("follow('c', () => {call}); return {value};")
            }
            _ => format!("return async () => {{ await null; return {value}; }};"),
        }
    }

    fn import(&mut self, name: usize, x: usize, own: (usize, &[usize])) -> String {
        let (params, results) = TYPES[x];
        let at = own.0;
        if !self.instances.is_empty() && self.random.percent(6) {
            // A function of another instance, as it is or as one that waits.
            let of = self.random.below(self.instances.len());
            let same: Vec<usize> =
                (0..self.instances[of].len()).filter(|f| self.instances[of][*f] == x).collect();
            if !same.is_empty() {
                let f = *self.random.pick(&same);
                if self.has(MARKED, 50) {
                    return format!("new WebAssembly.Suspending(p{of}.g{f})");
                }
                if self.has(BETWEEN, 50) {
                    return format!("new WebAssembly.Suspending((...given) => i{of}.g{f}(...given))");
                }
                return format!("i{of}.g{f}");
            }
        }
        // The first calls can answer in another way than the others.
        let is_waiting = self.random.percent(85);
        let answers: Vec<String> =
            (0..1 + self.random.below(3)).map(|_| self.answer(results, own, is_waiting)).collect();
        let answers: Vec<String> = answers.iter().map(|steps| format!("() => {{ {steps} }}")).collect();
        let f = format!("calls('i{at}.f{name}', {}, [{}])", params.len(), answers.join(", "));
        if is_waiting { format!("new WebAssembly.Suspending({f})") } else { f }
    }
}

/// A program, in lines.
pub fn program(random: &mut Random) -> Vec<String> {
    let mut features = vec![];
    if random.percent(50) {
        features.push(*random.pick(FEATURES));
        if random.percent(20) {
            features.push(*random.pick(FEATURES));
        }
    }
    let mut lines = vec![format!("start(); // {}", features.join(", "))];
    let mut writer = Writer { random, features, instances: vec![] };
    for at in 0..1 + writer.random.below(5) / 3 {
        let made = modules::module(writer.random);
        let digits: String = made.bytes.iter().map(|byte| format!("{byte:02x}")).collect();
        let imports: Vec<String> = made
            .imports
            .iter()
            .enumerate()
            .map(|(name, x)| format!("f{name}: {}", writer.import(name, *x, (at, &made.exports))))
            .collect();
        lines.push(format!(
            "// i{at}: {}{}",
            made.says(),
            if made.has_start { "; a start function" } else { "" }
        ));
        lines.push(format!("make({at}, '{digits}', () => ({{ {} }}));", imports.join(", ")));
        writer.instances.push(made.exports);
    }
    for number in 0..1 + writer.random.below(4) {
        let call = match writer.random.below(8) {
            0 => writer.call(None, false),
            _ => writer.call(None, true),
        };
        // At once, or when some turns have passed.
        lines.push(match writer.random.below(3) {
            0 => format!("later({}, () => follow('{number}', () => {call}));", 1 + writer.random.below(6)),
            _ => format!("follow('{number}', () => {call});"),
        });
    }
    lines
}
