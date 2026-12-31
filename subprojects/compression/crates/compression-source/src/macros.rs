//! What the preprocessor of C has in force where something stands. A function has names in it that no compiler shows, for the preprocessor puts what they stand for in their place, `MIN_LOOKAHEAD`,
//! `UPDATE_HASH(s, h, c)`, and it has branches that nobody compiles.

use std::collections::{BTreeMap, BTreeSet};

use crate::scan::words;

/// A name that the preprocessor replaces, by the file and the line of its definition.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Macro {
    /// None where a library of the language or the command has it.
    pub file: Option<String>,
    pub line: usize,
    pub name: String,
    /// The whole definition in one line, as the preprocessor prints it.
    pub text: String,
}

impl Macro {
    fn of(file: Option<String>, line: usize, text: &str) -> Macro {
        let name = text["#define ".len()..].split(|c: char| !(c.is_alphanumeric() || c == '_')).next();
        Macro { file, line, name: name.unwrap_or_default().to_string(), text: text.to_string() }
    }

    fn behind(&self) -> &str {
        &self.text["#define ".len() + self.name.len()..]
    }

    pub fn has_parameters(&self) -> bool {
        self.behind().starts_with('(')
    }

    /// What it stands for.
    pub fn body(&self) -> &str {
        let behind = self.behind();
        let from = if self.has_parameters() { behind.find(')').map_or(0, |at| at + 1) } else { 0 };
        behind[from..].trim()
    }

    /// Whether it only gives a name another beginning, as `deflate` is `Cr_z_deflate` for a linker.
    fn is_a_beginning(&self) -> bool {
        let body = self.body();
        body.len() > self.name.len() && body.ends_with(&self.name) && matches!(words(body)[..], [(_, "")])
    }

    /// Whether what it stands for is for the compiler alone, where these others are as they are: how something is kept, or nothing at all.
    pub fn is_for_the_compiler(&self, others: &BTreeSet<Macro>) -> bool {
        let mut rest = self.body();
        while let Some(at) = rest.find(|c: char| !c.is_whitespace()) {
            let own = &rest[at..];
            let Some((word, behind)) =
                words(own).into_iter().next().filter(|(word, _)| own.starts_with(word))
            else {
                return false;
            };
            let is_attribute = ["__attribute__", "_Alignas", "__declspec"].contains(&word);
            let is_kept =
                ["static", "inline", "__inline__", "const", "restrict", "extern", "volatile", "register"]
                    .contains(&word);
            let is_one = |own: &&Macro| own.name == word && *own != self && own.is_for_the_compiler(others);
            let another = others.iter().find(is_one);
            rest = match group(behind) {
                Some((_, behind)) if is_attribute || another.is_some_and(Macro::has_parameters) => behind,
                _ if is_kept || another.is_some() => behind,
                _ => return false,
            };
        }
        true
    }
}

/// What is in the parentheses that a text begins with, and what stands behind them.
fn group(text: &str) -> Option<(&str, &str)> {
    let text = text.trim_start();
    let mut depth = 0;
    for (i, b) in text.bytes().enumerate() {
        depth += i32::from(b == b'(') - i32::from(b == b')');
        if depth == 0 {
            return (i > 0).then(|| (&text[1..i], &text[i + 1..]));
        }
    }
    None
}

enum Event {
    Is(Macro),
    IsNot(String),
    /// These lines of a file, from the first to the last, all of which have something in them.
    Lines(String, usize, usize),
}

/// What the preprocessor goes through for a file that is compiled, in its order.
pub struct Preprocessed(Vec<Event>);

/// A text of a file, with its lines there.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Asked {
    pub file: String,
    pub first: usize,
    pub last: usize,
    pub text: String,
}

/// What a text is for the preprocessor.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct InForce {
    /// The text without the branches that nobody compiles.
    pub text: String,
    /// What it uses, and what that uses in turn.
    pub used: BTreeSet<Macro>,
}

type Now<'a> = BTreeMap<&'a str, &'a Macro>;

impl Preprocessed {
    /// What clang prints with `-E -dD`. `inside` says which file of the source a path is, if it is one.
    pub fn read(text: &str, inside: impl Fn(&str) -> Option<String>) -> Preprocessed {
        let mut events = Vec::new();
        let (mut file, mut line, mut from) = (None::<String>, 1, 1);
        for own in text.lines() {
            let is_change = own.starts_with("#define ") || own.starts_with("#undef ");
            // A line of a branch that nobody compiles is empty.
            let is_empty = own.trim().is_empty();
            let marker = own.strip_prefix("# ").and_then(|rest| rest.split_once(" \""));
            if (is_change || is_empty || marker.is_some())
                && let Some(file) = file.clone().filter(|_| from < line)
            {
                events.push(Event::Lines(file, from, line - 1));
            }
            if let Some((number, rest)) = marker {
                line = number.parse().unwrap_or(1);
                from = line;
                file = inside(rest.rsplit_once('"').map_or(rest, |(path, _)| path));
                continue;
            }
            if own.starts_with("#define ") {
                events.push(Event::Is(Macro::of(file.clone(), line, own)));
            } else if let Some(name) = own.strip_prefix("#undef ") {
                events.push(Event::IsNot(name.trim().to_string()));
            }
            line += 1;
            if is_change || is_empty {
                from = line;
            }
        }
        events.extend(file.filter(|_| from < line).map(|file| Event::Lines(file, from, line - 1)));
        Preprocessed(events)
    }

    /// One file by itself, of which nobody knows what is in force there.
    pub fn alone(file: &str, text: &str) -> Preprocessed {
        Preprocessed(vec![Event::Lines(file.to_string(), 1, text.lines().count())])
    }

    /// The files of the source that it goes through.
    pub fn files(&self) -> BTreeSet<&str> {
        let mut files = BTreeSet::new();
        for event in &self.0 {
            if let Event::Lines(file, ..) = event {
                files.insert(&file[..]);
            }
        }
        files
    }

    /// Whether something of these lines of a file is compiled.
    pub fn has(&self, file: &str, first: usize, last: usize) -> bool {
        let is_one = |event: &Event| matches!(event, Event::Lines(own, from, to) if own == file && first <= *to && *from <= last);
        self.0.iter().any(is_one)
    }

    /// All of its definitions that stand in the source.
    pub fn macros(&self) -> impl Iterator<Item = &Macro> {
        self.0.iter().filter_map(|event| match event {
            Event::Is(own) if own.file.is_some() => Some(own),
            _ => None,
        })
    }

    /// What some texts are for it. One in a file that it goes through several times has several answers, whose macros are put together. What `is_closed` names is used, and nobody asks what it uses itself.
    pub fn in_force(&self, asked: &[Asked], is_closed: impl Fn(&str) -> bool) -> BTreeMap<Asked, InForce> {
        let mut found: BTreeMap<Asked, InForce> = BTreeMap::new();
        let mut now = Now::new();
        // How often each file was begun, with the line that was read last, and which texts have an answer from that time.
        let mut times: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
        let mut seen: BTreeSet<(&Asked, usize)> = BTreeSet::new();
        for event in &self.0 {
            match event {
                Event::Is(own) => drop(now.insert(&own.name, own)),
                Event::IsNot(name) => drop(now.remove(&name[..])),
                Event::Lines(file, from, to) => {
                    let (count, last) = times.entry(file).or_default();
                    *count += usize::from(from < last);
                    *last = *from;
                    let is_here = |own: &&Asked| own.file == *file && own.first <= *to && *from <= own.last;
                    for own in asked.iter().filter(is_here) {
                        if !seen.insert((own, *count)) {
                            continue;
                        }
                        // What is defined inside of it is in force there as well.
                        let is_inside = |other: &&Macro| {
                            other.file.as_ref() == Some(file) && (own.first..=own.last).contains(&other.line)
                        };
                        let mut now = now.clone();
                        now.extend(self.macros().filter(is_inside).map(|own| (&own.name[..], own)));
                        let text = compiled(&own.text, &now);
                        let into = found.entry(own.clone()).or_default();
                        used(&text, &now, &is_closed, &mut into.used);
                        into.text = text;
                    }
                }
            }
        }
        found
    }
}

/// What a text uses of what is in force.
fn used(text: &str, now: &Now<'_>, is_closed: &impl Fn(&str) -> bool, into: &mut BTreeSet<Macro>) {
    let mut left = vec![text];
    while let Some(text) = left.pop() {
        for (name, behind) in words(text) {
            let Some(own) = now.get(name).filter(|own| own.file.is_some() && !own.is_a_beginning()) else {
                continue;
            };
            // With parameters it is one only where they follow.
            if own.has_parameters() && !behind.trim_start().starts_with('(') {
                continue;
            }
            if into.insert((*own).clone()) && !is_closed(name) {
                left.push(own.body());
            }
        }
    }
}

/// A text without its conditions and without the branches that these leave out.
fn compiled(text: &str, now: &Now<'_>) -> String {
    let mut out: Vec<&str> = Vec::new();
    // For each condition around a line whether its branch is taken, and whether one of them was.
    let mut around: Vec<(bool, bool)> = Vec::new();
    for line in text.lines() {
        let is_here = around.iter().all(|(is_taken, _)| *is_taken);
        let directive = line.trim_start().strip_prefix('#').map(str::trim_start);
        let (word, rest) = directive.map_or(("", ""), |own| {
            own.split_at(own.find(|c: char| !c.is_alphabetic()).unwrap_or(own.len()))
        });
        let is_defined = || now.contains_key(rest.trim());
        match word {
            // One inside of a branch that is left out is not looked at.
            "if" | "ifdef" | "ifndef" => {
                let is_true = is_here
                    && match word {
                        "if" => Condition::of(rest, now),
                        "ifdef" => is_defined(),
                        _ => !is_defined(),
                    };
                around.push((is_true, is_true || !is_here));
            }
            "elif" | "else" => {
                if let Some((_, was)) = around.pop() {
                    let is_true = !was && (word == "else" || Condition::of(rest, now));
                    around.push((is_true, was || is_true));
                }
            }
            "endif" => drop(around.pop()),
            _ if is_here => out.push(line),
            _ => {}
        }
    }
    out.join("\n")
}

/// The condition of an `#if`, whose value is a whole number; a name that is not in force is 0.
struct Condition<'a, 'n> {
    rest: &'a str,
    now: &'a Now<'n>,
    depth: usize,
}

type Between = fn(i64, i64) -> i64;

/// What stands between two values, from what binds least to what binds most.
const LEVELS: &[&[(&str, Between)]] = &[
    &[("||", |a, b| i64::from(a != 0 || b != 0))],
    &[("&&", |a, b| i64::from(a != 0 && b != 0))],
    &[("==", |a, b| i64::from(a == b)), ("!=", |a, b| i64::from(a != b))],
    &[
        ("<=", |a, b| i64::from(a <= b)),
        (">=", |a, b| i64::from(a >= b)),
        ("<", |a, b| i64::from(a < b)),
        (">", |a, b| i64::from(a > b)),
    ],
    &[("+", |a, b| a.wrapping_add(b)), ("-", |a, b| a.wrapping_sub(b))],
    &[("*", |a, b| a.wrapping_mul(b)), ("/", |a, b| a.checked_div(b).unwrap_or(0))],
];

impl Condition<'_, '_> {
    fn of(text: &str, now: &Now<'_>) -> bool {
        Condition { rest: text, now, depth: 0 }.level(0) != 0
    }

    fn eat(&mut self, mark: &str) -> bool {
        self.rest = self.rest.trim_start();
        let rest = self.rest.strip_prefix(mark);
        self.rest = rest.unwrap_or(self.rest);
        rest.is_some()
    }

    fn level(&mut self, level: usize) -> i64 {
        let Some(marks) = LEVELS.get(level) else { return self.single() };
        let mut value = self.level(level + 1);
        while let Some((_, does)) = marks.iter().find(|(mark, _)| self.eat(mark)) {
            let other = self.level(level + 1);
            value = does(value, other);
        }
        value
    }

    fn single(&mut self) -> i64 {
        if self.eat("!") {
            return i64::from(self.single() == 0);
        }
        if self.eat("-") {
            return -self.single();
        }
        if self.eat("(") {
            let value = self.level(0);
            self.eat(")");
            return value;
        }
        let end = self.rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(self.rest.len());
        let (word, behind) = self.rest.split_at(end);
        self.rest = behind;
        if word.starts_with(|c: char| c.is_ascii_digit()) {
            let digits = word.trim_end_matches(['u', 'U', 'l', 'L']);
            let hexadecimal = digits.strip_prefix("0x").map(|digits| i64::from_str_radix(digits, 16));
            return hexadecimal.unwrap_or_else(|| digits.parse()).unwrap_or(0);
        }
        let own = self.now.get(word);
        if word == "defined" {
            let (name, behind) = match group(self.rest) {
                Some(own) => own,
                None => words(self.rest).into_iter().next().unwrap_or_default(),
            };
            self.rest = behind;
            return i64::from(self.now.contains_key(name.trim()));
        }
        if own.is_none_or(|own| own.has_parameters()) {
            // `__has_feature(…)` and the like.
            self.rest = group(self.rest).map_or(self.rest, |(_, behind)| behind);
        }
        // One that is defined by itself ends somewhere.
        match own.filter(|own| self.depth < 20 && !own.has_parameters()) {
            Some(own) => Condition { rest: own.body(), now: self.now, depth: self.depth + 1 }.level(0),
            None => 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\
# 1 \"/x/a.c\"
# 1 \"<built-in>\" 1
#define __linux__ 1
# 1 \"/x/a.c\" 2
#define LEAST 3
#define FN(X) X ## One
#define MORE(a) (a + LEAST)
#define NOTHING(x)
#define own Cr_own
# 1 \"/x/inc.h\" 1
int fOne(int a) {
# 5 \"/x/inc.h\"
}
# 7 \"/x/a.c\" 2
#undef FN
#define FN(X) X ## Two
# 1 \"/x/inc.h\" 1
int fTwo(int a) {
";

    /// What is said of a text at the first line of a file.
    fn asked(read: &Preprocessed, file: &str, text: &str, closed: &str) -> Vec<InForce> {
        let own = Asked { file: file.to_string(), first: 1, last: 1, text: text.to_string() };
        read.in_force(&[own], |name| name == closed).into_values().collect()
    }

    fn preprocessed() -> Preprocessed {
        Preprocessed::read(TEXT, |path| path.strip_prefix("/x/").map(str::to_string))
    }

    fn names(used: &BTreeSet<Macro>) -> Vec<&str> {
        used.iter().map(|own| &own.text["#define ".len()..]).collect()
    }

    /// spec 062 FR17, spec 004 FR25: a function has the macros that are in force where it stands, and those that these have, each time that its file is gone through.
    #[test]
    fn macros_are_those_in_force() {
        let read = preprocessed();
        assert_eq!(read.files().into_iter().collect::<Vec<_>>(), ["inc.h"]);
        assert_eq!(read.macros().map(|own| own.line).collect::<Vec<_>>(), [1, 2, 3, 4, 5, 8]);
        let ask = |text: &str, closed: &str| asked(&read, "inc.h", text, closed).remove(0);
        assert_eq!(asked(&read, "other.h", "LEAST", ""), []);
        let own = "int FN(f)(int a) {\n  NOTHING(\"LEAST\");\n  return MORE(a) + MORE + own(__linux__);\n}";
        let found = ask(own, "");
        assert_eq!(found.text, own);
        assert_eq!(
            names(&found.used),
            ["LEAST 3", "FN(X) X ## One", "MORE(a) (a + LEAST)", "NOTHING(x)", "FN(X) X ## Two"]
        );
        assert_eq!(
            found.used.iter().map(Macro::body).collect::<Vec<_>>(),
            ["3", "X ## One", "(a + LEAST)", "", "X ## Two"]
        );
        // What is closed is there itself, and what it alone has is not.
        assert_eq!(names(&ask("MORE(a)", "MORE").used), ["MORE(a) (a + LEAST)"]);
        // What is defined inside of a text is in force in it.
        let own = Asked { file: "inc.h".to_string(), first: 1, last: 9, text: "HERE".to_string() };
        let text = TEXT.replace("# 5 \"/x/inc.h\"\n", "# 5 \"/x/inc.h\"\n#define HERE 1\n");
        let read = Preprocessed::read(&text, |path| path.strip_prefix("/x/").map(str::to_string));
        let found = read.in_force(&[own], |_| false);
        assert_eq!(names(&found.into_values().next().unwrap().used), ["HERE 1"]);
    }

    /// spec 062 FR17: of a function there is what is compiled, by the conditions of C's preprocessor.
    #[test]
    fn branches_that_nobody_compiles_are_left_out() {
        let read = preprocessed();
        let ask = |text: &str| asked(&read, "inc.h", text, "").remove(0).text;
        let own = "a\n#ifdef LEAST\nb\n# if defined(FAR) || LEAST <= 2\nc\n#elif LEAST*2 == 6 && !defined LESS\nd\n#else\ne\n#endif\n#else\nf\n#ifndef FAR\ng\n#endif\n#endif\nh";
        assert_eq!(ask(own), "a\nb\nd\nh");
        for (condition, is_true) in [
            ("1", true),
            ("FAR", false),
            ("!FAR", true),
            ("(LEAST - 1) > 0x1u", true),
            ("-LEAST < 0L && 7 / LEAST == 2", true),
            ("__has_feature(memory_sanitizer) || MORE(1)", false),
            ("defined(__linux__) && (defined(FAR) || LEAST >= 3)", true),
            ("1 + 2 * 3 != 7", false),
        ] {
            assert_eq!(ask(&format!("#if {condition}\na\n#endif")) == "a", is_true, "{condition}");
        }
    }

    /// spec 062 FR17, DEC-8: a macro is for the compiler alone when nothing is left of it but how something is kept.
    #[test]
    fn some_macros_are_for_the_compiler() {
        let of = |text: &str| Macro::of(Some("a.c".into()), 1, text);
        let others: BTreeSet<Macro> =
            ["#define MAYBE inline", "#define F() 1", "#define LOOP LOOP", "#define T(x) __attribute__((x))"]
                .map(of)
                .into();
        for (text, is_one) in [
            ("#define NOTHING(x)", true),
            ("#define local static", true),
            ("#define INLINE MAYBE __attribute__((__always_inline__))", true),
            ("#define ANY T(\"a,b\")", true),
            ("#define ONE 1", false),
            ("#define A F()", false),
            ("#define LOOP LOOP", false),
            ("#define B static int", false),
            ("#define C (x)", false),
        ] {
            assert_eq!(of(text).is_for_the_compiler(&others), is_one, "{text}");
        }
    }
}
