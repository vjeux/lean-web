//! Texts as lists of tokens (spec 015 FR7): taken apart, made smaller, and compared by what is left when names do not matter.

use std::ops::Range;

/// What a token of a program is changed into, or what comes in between two. The words are those that the grammar has a
/// use for, as reserved words or in some places only.
pub const TOKENS: [&str; 89] = [
    "as",
    "async",
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "finally",
    "for",
    "from",
    "function",
    "get",
    "if",
    "import",
    "in",
    "instanceof",
    "let",
    "meta",
    "new",
    "null",
    "of",
    "return",
    "set",
    "static",
    "super",
    "switch",
    "target",
    "this",
    "throw",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
    "eval",
    "arguments",
    "a",
    "b",
    "0",
    "010",
    "08",
    "1n",
    "''",
    "'use strict'",
    "``",
    "#a",
    "{",
    "}",
    "(",
    ")",
    "[",
    "]",
    ".",
    "...",
    ";",
    ",",
    "<",
    "<!--",
    "-->",
    "+",
    "*",
    "/",
    "**",
    "++",
    "--",
    "!",
    "?",
    ":",
    "?.",
    "??",
    "=",
    "=>",
    "**=",
    "??=",
    "/=",
    "&&",
    "/a/",
    "\n",
];

/// The parts of a text: words, runs of white space, string literals, comments, and otherwise the longest of `TOKENS` that
/// is there, or a character. A template or a regular expression comes in pieces.
pub fn tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let run = |is_in: fn(char) -> bool| rest.find(|c| !is_in(c)).unwrap_or(rest.len());
        let length = if is_part_of_a_word(first) {
            word(rest)
        } else if first == '#' && word(&rest[1..]) > 0 {
            1 + word(&rest[1..])
        } else if first.is_whitespace() {
            run(char::is_whitespace)
        } else if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if let Some(comment) = rest.strip_prefix("/*") {
            // The `*` that begins it does not end it: `/*/*/` is one comment.
            comment.find("*/").map_or(rest.len(), |end| end + 4)
        } else if matches!(first, '\'' | '"') {
            quoted(rest, first)
        } else {
            let longest =
                TOKENS.iter().filter(|token| rest.starts_with(**token)).map(|token| token.len()).max();
            longest.unwrap_or(first.len_utf8())
        };
        let (token, after) = rest.split_at(length);
        out.push(token.to_string());
        rest = after;
    }
    out
}

/// Whether a character can stand in a word. Outside of ASCII that is all that is no white space: `℘` is a letter there and none by its general category, and what can't be in a name can be nowhere else either.
fn is_part_of_a_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '$' | '\\') || !c.is_ascii() && !c.is_whitespace()
}

/// How long the word at the start of a text is, `\u{61}` in it included.
fn word(text: &str) -> usize {
    let mut end = 0;
    while let Some(c) = text[end..].chars().next() {
        end += match text[end..].strip_prefix("\\u{").and_then(|escape| escape.find('}')) {
            Some(length) => "\\u{".len() + length + 1,
            None if is_part_of_a_word(c) => c.len_utf8(),
            None => break,
        };
    }
    end
}

/// How long the string literal at the start of a text is; one byte when it does not end in its line.
fn quoted(text: &str, quote: char) -> usize {
    let mut is_escaped = false;
    for (i, c) in text.char_indices().skip(1) {
        match c {
            _ if is_escaped => is_escaped = false,
            '\\' => is_escaped = true,
            '\n' => break,
            _ if c == quote => return i + 1,
            _ => {}
        }
    }
    1
}

/// A word with its escapes undone (§12.7.1).
fn unescaped(word: &str) -> String {
    let mut out = String::new();
    let mut rest = word;
    while let Some((before, escape)) = rest.split_once("\\u") {
        out += before;
        let (digits, after) = match escape.strip_prefix('{').and_then(|escape| escape.split_once('}')) {
            Some(found) => found,
            None => escape.split_at(escape.char_indices().nth(4).map_or(escape.len(), |(end, _)| end)),
        };
        out.extend(u32::from_str_radix(digits, 16).ok().and_then(char::from_u32));
        rest = after;
    }
    out + rest
}

/// Whether the grammar has a use for a word. No such word has one letter.
fn is_of_the_grammar(word: &str) -> bool {
    word.len() > 1 && TOKENS.contains(&word)
}

/// What a token is when it does not matter what it says: a name, a number, a string or a break between lines. `None` for one
/// that says something.
fn plain(token: &str) -> Option<&'static str> {
    let first = token.chars().next()?;
    if first.is_whitespace() || token.starts_with("//") || token.starts_with("/*") {
        return Some(if token.contains(['\n', '\r', '\u{2028}', '\u{2029}']) { "\n" } else { "" });
    }
    match first {
        '#' if token.len() > 1 => Some(if token.contains('\\') { "#\\a" } else { "#a" }),
        '\'' | '"' if token.len() > 1 && !token.contains("use strict") && !token.contains('\\') => Some("''"),
        '1'..='9' if token.bytes().all(|b| b.is_ascii_digit()) => Some("0"),
        _ if is_part_of_a_word(first) && !first.is_ascii_digit() && !is_of_the_grammar(&unescaped(token)) => {
            Some(if token.contains('\\') { "\\a" } else { "a" })
        }
        _ => None,
    }
}

/// A text by its tokens, when it does not matter which names it has. Two programs with one shape differ for one reason. What is all in parentheses is the value of a name, as `reduce` writes it.
pub fn shape(text: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    for token in tokens(text) {
        let token = match plain(&token) {
            Some("") => continue,
            Some("\n") if out.last().is_none_or(|last| last == "\n") => continue,
            Some(plain) => plain.to_string(),
            None if token.contains('\\') && !token.starts_with(['\'', '"']) => {
                format!("\\{}", unescaped(&token))
            }
            None => token,
        };
        out.push(token);
    }
    while out.last().is_some_and(|last| last == "\n" || last == ";") {
        out.pop();
    }
    let text = out.join(" ");
    match text.strip_prefix("( ").and_then(|rest| rest.strip_suffix(" )")) {
        Some(inside) if is_balanced(&tokens(inside)) => format!("a = {inside}"),
        _ => text,
    }
}

/// The bracket that a bracket goes with.
fn other_bracket(open: &str) -> Option<&'static str> {
    match open {
        "(" => Some(")"),
        "[" => Some("]"),
        "{" => Some("}"),
        _ => None,
    }
}

/// How many tokens are a short run.
const SHORT: usize = 6;
/// Of a text with no more tokens than this, every run is tried alone.
const FEW: usize = 24;

/// What a word with an escape can become when it matters that it has one: a word that is reserved in all code, and those that are in some.
const ESCAPED: [&str; 4] = ["\\u0069f", "l\\u0065t", "aw\\u0061it", "yi\\u0065ld"];

/// Make a text as small as it gets while `is_wanted` holds, in at most `tries` tries: without some of its tokens, without a
/// pair of brackets or what is around it, a run of tokens alone or as the value of a name, and with plain tokens for others.
pub fn reduce(text: &str, tries: usize, is_wanted: impl FnMut(&str) -> bool) -> String {
    let mut work = Reduction { tokens: tokens(text), tries, is_wanted };
    loop {
        let before = work.tokens.clone();
        work.leave_out();
        work.unwrap();
        work.name_expressions();
        work.take_alone();
        work.assign();
        work.declare();
        work.simplify();
        if work.tokens == before || work.tries == 0 {
            return work.tokens.concat();
        }
    }
}

struct Reduction<F> {
    tokens: Vec<String>,
    tries: usize,
    is_wanted: F,
}

impl<F: FnMut(&str) -> bool> Reduction<F> {
    /// Go on with these tokens if they do; whether they did.
    fn take(&mut self, other: Vec<String>) -> bool {
        if self.tries == 0 || other == self.tokens {
            return false;
        }
        self.tries -= 1;
        let does = (self.is_wanted)(&other.concat());
        if does {
            self.tokens = other;
        }
        does
    }

    /// Try others in the place of some tokens.
    fn replace(&mut self, range: Range<usize>, by: &[&str]) -> bool {
        self.take(replaced(&self.tokens, range, by))
    }

    /// Leave out runs of tokens, the longest first, and the short ones at every place.
    fn leave_out(&mut self) {
        let mut length = self.tokens.len().div_ceil(2);
        while length > 0 {
            let is_short = length <= SHORT;
            let mut at = 0;
            while at < self.tokens.len() {
                let end = (at + length).min(self.tokens.len());
                if !self.replace(at..end, &[]) {
                    at += if is_short { 1 } else { length };
                }
            }
            length = if is_short { length - 1 } else { (length / 2).max(SHORT) };
        }
    }

    /// Where the bracket at a place is closed, if there is one.
    fn close(&self, at: usize) -> Option<usize> {
        let (open, close) = (&self.tokens[at], other_bracket(&self.tokens[at])?);
        let mut depth = 0;
        (at..self.tokens.len()).find(|i| {
            depth += i32::from(self.tokens[*i] == *open) - i32::from(self.tokens[*i] == close);
            depth == 0
        })
    }

    /// Leave out what is around a pair of brackets, the two with everything in them, what is in them, or only the two; or
    /// put a name in the place of all, or a pair that is in them. What is in parentheses is as good as the value of a name.
    fn unwrap(&mut self) {
        let mut at = 0;
        while at < self.tokens.len() {
            if let Some(close) = self.close(at) {
                if self.take(self.tokens[at..=close].to_vec()) {
                    at = 0;
                    continue;
                }
                let inside = replaced(&replaced(&self.tokens, close..close + 1, &[]), at..at + 1, &[]);
                if self.replace(at..close + 1, &[])
                    || self.replace(at..close + 1, &["a"])
                    || self.take(inside)
                {
                    continue;
                }
                let pairs =
                    (at + 1..close).filter_map(|open| Some(self.tokens[open..=self.close(open)?].to_vec()));
                let mut others: Vec<Vec<String>> = pairs.collect();
                if self.tokens[at] == "(" {
                    others.push(value(&self.tokens[at + 1..close]));
                }
                let is_other = |other: &Vec<String>| {
                    let other: Vec<&str> = other.iter().map(String::as_str).collect();
                    self.replace(at..close + 1, &other)
                };
                if others.iter().any(is_other) {
                    continue;
                }
                self.replace(at + 1..close, &[]);
            }
            at += 1;
        }
    }

    /// Put a name in the place of a regular expression: one that is a single token, or that comes in pieces from a `/` to one behind it, with the flags
    /// that follow.
    fn name_expressions(&mut self) {
        let mut at = 0;
        while at < self.tokens.len() {
            let is_slash = |i: &usize| ["/", "/="].contains(&self.tokens[*i].as_str());
            let is_whole = self.tokens[at].len() > 2
                && self.tokens[at].starts_with('/')
                && self.tokens[at].ends_with('/');
            let is_comment = self.tokens[at].starts_with("//") || self.tokens[at].starts_with("/*");
            if self.tokens[at].starts_with('/') && !is_comment {
                let more = (at + 1..self.tokens.len()).filter(is_slash).take(2);
                let ends: Vec<usize> = if is_whole { vec![at] } else { more.collect() };
                let has_flags = |end: &usize| {
                    self.tokens.get(end + 1).is_some_and(|flags| flags.starts_with(is_part_of_a_word))
                };
                let runs: Vec<usize> = ends
                    .iter()
                    .flat_map(|end| has_flags(end).then_some(end + 2).into_iter().chain([end + 1]))
                    .collect();
                runs.into_iter().any(|end| self.replace(at..end, &["a"]));
            }
            at += 1;
        }
    }

    /// Take the shortest run of tokens that does alone, or as the value of a name.
    fn take_alone(&mut self) {
        let count = self.tokens.len();
        if count > FEW {
            return;
        }
        for (length, at) in (1..count).flat_map(|length| (0..=count - length).map(move |at| (length, at))) {
            let run = self.tokens[at..at + length].to_vec();
            let is_less = length + 2 <= count;
            if is_balanced(&run) && (self.take(run.clone()) || is_less && self.take(value(&run))) {
                return;
            }
        }
    }

    /// Write a class or a function of any kind that is given to a name as a declaration of that name.
    fn declare(&mut self) {
        const KINDS: [&[&str]; 5] = [
            &["class"],
            &["async", " ", "function", "*"],
            &["async", " ", "function"],
            &["function", "*"],
            &["function"],
        ];
        let mut at = 0;
        while at + 2 < self.tokens.len() {
            let (name, equals) = (self.tokens[at].clone(), &self.tokens[at + 1]);
            let is_next = |kind: &&&[&str]| {
                self.tokens[at + 2..].iter().zip(**kind).filter(|(token, word)| token == *word).count()
                    == kind.len()
            };
            if let Some(kind) = KINDS.iter().find(is_next).filter(|_| equals == "=") {
                self.replace(at..at + 2 + kind.len(), &[*kind, &[name.as_str()]].concat());
            }
            at += 1;
        }
    }

    /// Give to a name what a unary operator at the beginning stands in front of: `void{…}` shows no more than `a={…}`, and it is that one which the kept programs have.
    fn assign(&mut self) {
        const UNARY: [&str; 10] = ["void", "typeof", "delete", "new", "!", "~", "+", "-", "++", "--"];
        if self.tokens.first().is_some_and(|first| UNARY.contains(&first.as_str())) {
            let blank = self.tokens.get(1).is_some_and(|next| next.trim().is_empty());
            self.replace(0..1 + usize::from(blank), &["a", "="]);
        }
    }

    /// Put one name in the place of another everywhere, whether it has an escape there or none: a private name has to be declared, so its places can only change together.
    fn rename(&mut self, name: &str, by: &[&str]) -> bool {
        let [by] = by else { return false };
        let is_it = |token: &String| token == name || unescaped(token) == unescaped(name);
        let is_twice = self.tokens.iter().filter(|token| is_it(token)).nth(1).is_some();
        let renamed = |token: &String| if is_it(token) { by.to_string() } else { token.clone() };
        is_twice && self.take(self.tokens.iter().map(renamed).collect())
    }

    /// Put something plain in the place of each token that is not.
    fn simplify(&mut self) {
        let mut at = 0;
        while at < self.tokens.len() {
            let token = self.tokens[at].clone();
            let bare = [unescaped(&token)];
            let bare = bare.each_ref().map(String::as_str);
            let escaped = ESCAPED.map(|word| [word]);
            let words: Vec<&[&str]> =
                [&["a"][..], &bare].into_iter().chain(escaped.iter().map(|word| &word[..])).collect();
            let simpler: &[&[&str]] = match token.chars().next() {
                Some(c) if c.is_whitespace() || token.starts_with("//") || token.starts_with("/*") => {
                    if plain(&token) == Some("\n") { &[&[], &[" "], &["\n"]] } else { &[&[], &[" "]] }
                }
                Some('\'' | '"') => &[&["a"], &["''"]],
                Some('#') => &[&["a"], &["#a"]],
                Some(c) if c.is_ascii_digit() => &[&["a"], &["0"]],
                _ if token == "let" || token == "const" => &[&["a"], &["var"]],
                // One statement that ends in its line stands for all of them.
                _ if ["continue", "return", "throw"].contains(&token.as_str()) => &[&["a"], &["break"]],
                Some(c) if is_part_of_a_word(c) && token.contains('\\') => &words,
                Some(c) if is_part_of_a_word(c) => &[&["a"]],
                Some(';' | '`') => &[&["a"]],
                _ if token.ends_with('=') => &[&["="]],
                _ if token == "--" => &[&["++"]],
                // A comment of HTML's to the end of the line is as good as one with two slashes.
                _ if token == "<!--" => &[&["//"]],
                // Not the start of a comment, it is two tokens.
                _ if token == "-->" => &[&["--", ">"]],
                _ => &[],
            };
            for simple in simpler {
                if [&token] == *simple || self.replace(at..at + 1, simple) || self.rename(&token, simple) {
                    break;
                }
            }
            at += 1;
        }
    }
}

/// Whether every bracket among some tokens is closed.
fn is_balanced(tokens: &[String]) -> bool {
    let mut open: Vec<&str> = Vec::new();
    for token in tokens {
        match other_bracket(token) {
            Some(close) => open.push(close),
            None if matches!(token.as_str(), ")" | "]" | "}") && open.pop() != Some(token) => return false,
            None => {}
        }
    }
    open.is_empty()
}

/// Tokens as the value of a name.
fn value(tokens: &[String]) -> Vec<String> {
    ["a", "="].iter().map(ToString::to_string).chain(tokens.iter().cloned()).collect()
}

/// Tokens with others in the place of some, and with a space where two words would become one.
fn replaced(tokens: &[String], range: Range<usize>, by: &[&str]) -> Vec<String> {
    let mut out = tokens[..range.start].to_vec();
    let next = tokens.get(range.end).map(String::as_str);
    for token in by.iter().copied().chain(next) {
        let is_in_a_word = |c: Option<char>| c.is_some_and(is_part_of_a_word);
        if out.last().is_some_and(|last| is_in_a_word(last.chars().next_back()))
            && is_in_a_word(token.chars().next())
        {
            out.push(" ".to_string());
        }
        out.push(token.to_string());
    }
    out.extend(tokens.iter().skip(range.end + 1).cloned());
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR7: the tokens of a text are the text.
    #[test]
    fn a_text_is_its_tokens() {
        for text in [
            "",
            "a",
            "a  b\n\n c\r\n",
            "\u{2028}'x' ;",
            "'a\\'b' + \"\n 'c",
            "/* x */ a // b\n<!-- c",
            "`${a}`/b/u",
        ] {
            assert_eq!(tokens(text).concat(), text);
        }
        assert_eq!(tokens("a??=b=>'\\''"), ["a", "??=", "b", "=>", "'\\''"]);
        assert_eq!(tokens("\\u{61}wait{"), ["\\u{61}wait", "{"]);
        assert_eq!(tokens("a/*/*/:/**/b/*/c"), ["a", "/*/*/", ":", "/**/", "b", "/*/c"]);
    }

    /// spec 015 FR7: programs that differ in names, numbers and white space have one shape, and a word that the grammar
    /// has a use for is no name, also when it is written with an escape.
    #[test]
    fn shapes_leave_names_out() {
        assert_eq!(shape("foo( 12 , 'x')/* c */ = this ;\n"), shape("b(3,\"yz\")=this"));
        assert_eq!(shape("a/*/*/:b"), shape("a/**/:a"));
        assert_eq!(shape("class C{\n\n g\\u0065t // x\n b }"), "class a { \n \\get \n a }");
        assert_eq!(shape("\\u{61}wait"), "\\await");
        assert_eq!(shape("class ℘{e\u{301}}"), "class a { a }");
        assert_eq!(shape("({ set b(c,) {} });"), shape("a={set a(a,){}}"));
        assert_ne!(shape("(a)=(b)"), shape("a=a)=(a"));
        assert_ne!(shape("await"), shape("a"));
        assert_ne!(shape("a\nb"), shape("a b"));
        assert_ne!(shape("'use strict'"), shape("'x'"));
    }

    /// spec 004 FR6, spec 015 FR7: a text gets as small as it can while something about it stays, brackets go in pairs, and
    /// what a name says goes too.
    #[test]
    fn texts_are_made_small() {
        let balanced = |text: &str| {
            let count = |c: char| text.matches(c).count();
            count('(') == count(')') && count('{') == count('}')
        };
        let text = "{ let x = foo(1, this)(bar) ; /* c */ while (y) { await z; } }\n f();";
        assert_eq!(reduce(text, 1000, |text| balanced(text) && text.contains("await")), "await");
        assert_eq!(reduce(text, 1000, |text| balanced(text) && text.contains("foo(")), "foo()");
        let calls = |text: &str| balanced(text) && text.contains(")(");
        assert_eq!(reduce(text, 1000, calls), "()()");
        assert_eq!(reduce("some + thing", 1000, |text| text.contains('+')), "+");
        assert_eq!(reduce("f ( name\n+ 7 )", 1000, |text| shape(text).ends_with("+ 0 )")), "+0)");
        assert_eq!(reduce(text, 0, |_| true), text);
        // What a unary operator stands in front of is given to a name, as in the kept programs.
        let is_value = |text: &str| {
            ["void{", "+{", "a={"].iter().any(|start| text.starts_with(start)) && text.contains("(a,)")
        };
        for text in ["void{set a(a,){}}", "+{set a(a,){}}"] {
            assert!(reduce(text, 1000, is_value).starts_with("a={"), "{text}");
        }
        // What is in brackets comes out of what is around them.
        let assigns = |text: &str| {
            balanced(text) && !text.contains("){}=") && text.contains("()=") && !text.starts_with("{}")
        };
        assert_eq!(reduce("function*a({}=b()=c){}", 1000, assigns), "()=");
        // A word with an escape goes for one without, if that does, and otherwise for the first of a few.
        let has_an_escape = |text: &str| text.contains("\\u");
        assert_eq!(reduce("x={fin\\u0061lly}", 1000, has_an_escape), "\\u0069f");
        let is_let = |text: &str| unescaped(text) == "let";
        assert_eq!(reduce("l\\u{65}t", 1000, is_let), "let");
        assert_eq!(reduce("l\\u{65}t", 1000, |text| is_let(text) && has_an_escape(text)), "l\\u0065t");
        // A private name is the same in all of its places.
        let is_declared = |text: &str| {
            let names: Vec<String> =
                tokens(text).into_iter().filter(|token| token.starts_with('#')).collect();
            text.starts_with("class a{") && names.len() == 2 && names[0] == names[1] && text.ends_with("=a}}")
        };
        let text = "class a{#ZW_\\u200D_J(){a?.#ZW_\\u200D_J=a}}";
        assert_eq!(
            reduce(text, 1000, |text| is_declared(text) && text.contains("(){a?.")),
            "class a{#a(){a?.#a=a}}"
        );
        // Also when one of them has an escape: that is the same name.
        let names_it = |text: &str| {
            let names: Vec<String> = tokens(text)
                .into_iter()
                .filter(|token| token.starts_with('#'))
                .map(|token| unescaped(&token))
                .collect();
            text.starts_with("class a{") && names.len() == 2 && names[0] == names[1] && text.ends_with("=a}}")
        };
        assert_eq!(
            reduce("class a{#ZW_\\u200D_J(){a?.#ZW_\u{200D}_J=a}}", 1000, |text| names_it(text)
                && text.contains("(){a?.")),
            "class a{#a(){a?.#a=a}}"
        );
        // Two tokens go that neither can go without, and a declaration is plainer. No two words become one.
        let is_sum = |text: &str| ["a+b", "c=a+b"].contains(&text);
        assert_eq!(reduce("c=a+b", 1000, is_sum), "a+b");
        let is_class = |text: &str| ["a=class{}", "class a{}"].contains(&text);
        assert_eq!(reduce("a=class{}", 1000, is_class), "class a{}");
        let is_of = |text: &str| ["for(a()of[]){}", "for(a()of a){}", "for(a()of a)a"].contains(&text);
        assert_eq!(reduce("for(a()of[]){}", 1000, is_of), "for(a()of a)a");
        let is_call = |text: &str| ["--b(function(){})", "--b()", "++b()", "++a()"].contains(&text);
        assert_eq!(reduce("--b(function(){})", 1000, is_call), "++a()");
        let is_function = |text: &str| ["function*b(){}", "function b(){}", "function a(){}"].contains(&text);
        assert_eq!(reduce("function*b(){}", 1000, is_function), "function a(){}");
        // A function without a name is written as one with a name, of whatever kind: without one it is a program only as a value.
        for (text, kind, by) in [
            ("a=async function(){new await a}", "async function", "async function a(){new await a}"),
            ("a=async function*(){new await a}", "async function", "async function a(){new await a}"),
            ("a=function*(){new await a}", "function *", "function*a(){new await a}"),
        ] {
            let is_a_program = |text: &str| {
                let shape = shape(text);
                let has_no_name =
                    ["function (", "function * (", "class {"].iter().any(|head| shape.contains(head));
                let is_there = shape.contains(kind) && text.contains("(){new await a}") && balanced(text);
                is_there && (shape.starts_with("a = ") || !has_no_name)
            };
            assert_eq!(reduce(text, 1000, is_a_program), by, "{text}");
        }
        // A run of tokens that says it alone, also from the middle of a statement, or as the value of a name.
        let is_call = |text: &str| ["switch(b){case b()=b:}", "b()=b", "a()=b", "a()=a"].contains(&text);
        assert_eq!(reduce("switch(b){case b()=b:}", 1000, is_call), "a()=a");
        let is_value = |text: &str| ["while(b)void {if};", "({if})", "a={if}"].contains(&text);
        assert_eq!(reduce("while(b)void {if};", 1000, is_value), "a={if}");
        assert_eq!(reduce("({if})", 1000, is_value), "a={if}");
        // `-->` is two tokens after a call, and one bracket goes for the one around it.
        let steps = |text: &str| ["f()-->g", "f()--", "f()++", "a()-->g", "a()--", "a()++"].contains(&text);
        assert_eq!(reduce("f()-->g", 1000, steps), "a()++");
        let is_pattern = |text: &str| ["({a:{if}}=b)", "({if}=b)", "a={if}=b", "a={if}=a"].contains(&text);
        assert_eq!(reduce("({a:{if}}=b)", 1000, is_pattern), "a={if}=a");
        // A regular expression is as good as a name, and one word that ends its statement at the end of a line as another one.
        let is_target = |text: &str| {
            let called = text.split_once("()=").map(|(called, _)| called).unwrap_or_default();
            let is_whole = called.len() > 2 && called.starts_with('/') && called[1..].contains('/');
            is_whole || !called.is_empty() && called.chars().all(is_part_of_a_word)
        };
        for text in ["/b[c]/u()=d", "/a/()=d", "/a/g()=d", "/b/()=d", "/=b/()=d"] {
            assert_eq!(reduce(text, 1000, is_target), "a()=", "{text}");
        }
        let ends = |text: &str| {
            let before = text.split_once("\n(").map(|(before, _)| before.to_string()).unwrap_or_default();
            let word = before.rsplit_once("//").or(before.rsplit_once("<!--")).map(|(before, _)| before);
            word.is_some_and(|before| {
                ["break", "continue", "return"].iter().any(|word| before.ends_with(word))
            })
        };
        for text in ["a={continue<!--\n(){}}", "a={return<!--\n(){}}", "a={continue//\n(){}}"] {
            assert_eq!(reduce(text, 1000, |text| balanced(text) && ends(text)), "break//\n()", "{text}");
        }
    }
}
