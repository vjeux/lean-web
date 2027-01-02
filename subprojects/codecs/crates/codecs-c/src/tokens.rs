//! The words and signs of C, and its preprocessor: files, macros and conditions, up to the words that a compiler gets.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

/// What a token is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Name,
    Number,
    /// `"text"` or `'c'`, with its quotes.
    Quoted,
    Sign,
}

/// Where something stands: a file, and a line of it from 1.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place {
    pub file: String,
    pub line: usize,
}

impl std::fmt::Display for Place {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "{}:{}", self.file, self.line)
    }
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: Kind,
    pub text: String,
    pub place: Place,
    /// Whether it is the first one of its line, where a `#` begins a directive.
    is_first: bool,
    /// Whether a space stands before it: `#define f (a)` is no macro with a parameter.
    has_space: bool,
    /// The macros that it came out of, which are not expanded in it again.
    hides: BTreeSet<String>,
}

impl Token {
    fn is(&self, text: &str) -> bool {
        self.kind != Kind::Quoted && self.text == text
    }
}

/// The signs, longer ones before those that they begin with.
const SIGNS: [&str; 48] = [
    "...", "<<=", ">>=", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+=", "-=", "*=",
    "/=", "%=", "&=", "|=", "^=", "##", "#", "+", "-", "*", "/", "%", "<", ">", "=", "!", "~", "&", "|", "^",
    "?", ":", ";", ",", ".", "(", ")", "[", "]", "{", "}",
];

/// The tokens of a file. A line that ends with `\` goes on with the next one.
pub fn read(file: &str, source: &str) -> Result<Vec<Token>> {
    let mut found = Vec::new();
    let mut rest = source;
    let (mut line, mut is_first, mut has_space) = (1, true, false);
    while !rest.is_empty() {
        let place = Place { file: file.to_string(), line };
        let skipped = if let Some(after) = rest.strip_prefix("\\\n") {
            line += 1;
            rest.len() - after.len()
        } else if rest.starts_with('\n') {
            (line, is_first) = (line + 1, true);
            1
        } else if rest.starts_with([' ', '\t']) {
            1
        } else if rest.starts_with("/*") {
            let end = rest.find("*/").with_context(|| format!("{place}: a comment without an end"))? + 2;
            line += rest[..end].matches('\n').count();
            end
        } else if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else {
            0
        };
        if skipped > 0 {
            has_space = true;
            rest = &rest[skipped..];
            continue;
        }
        let is_of_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let first = rest.as_bytes()[0] as char;
        let (kind, end) = if first == '"' || first == '\'' {
            let mut end = 1;
            while !rest[end..].starts_with(first) {
                end += if rest[end..].starts_with('\\') { 2 } else { 1 };
                ensure!(
                    end < rest.len() && !rest[end..].starts_with('\n'),
                    "{place}: a quote without an end"
                );
            }
            (Kind::Quoted, end + 1)
        } else if first.is_ascii_digit()
            || first == '.' && rest[1..].starts_with(|c: char| c.is_ascii_digit())
        {
            // A number of the preprocessor: `0x9d`, `1.5`, `10UL`, `.5e-3f`.
            let is_hexadecimal = rest.starts_with("0x") || rest.starts_with("0X");
            let mut end = 0;
            let mut is_behind_e = false;
            for c in rest.chars() {
                if !(is_of_word(c) || c == '.' || is_behind_e && (c == '-' || c == '+')) {
                    break;
                }
                is_behind_e = !is_hexadecimal && (c == 'e' || c == 'E');
                end += c.len_utf8();
            }
            (Kind::Number, end)
        } else if is_of_word(first) {
            (Kind::Name, rest.find(|c| !is_of_word(c)).unwrap_or(rest.len()))
        } else {
            let sign = SIGNS.iter().find(|sign| rest.starts_with(**sign));
            let sign = sign.with_context(|| format!("{place}: `{first}` is not of C"))?;
            (Kind::Sign, sign.len())
        };
        let text = rest[..end].to_string();
        found.push(Token { kind, text, place, is_first, has_space, hides: BTreeSet::new() });
        (is_first, has_space) = (false, false);
        rest = &rest[end..];
    }
    Ok(found)
}

/// `#define name body`, or with parameters.
#[derive(Clone, Debug)]
struct Macro {
    parameters: Option<Vec<String>>,
    body: Vec<Token>,
}

/// The files of a program, by the names that `#include` has for them without its directories.
pub type Files = BTreeMap<String, String>;

/// A preprocessor.
pub struct Preprocessor<'a> {
    files: &'a Files,
    macros: BTreeMap<String, Macro>,
    out: Vec<Token>,
    /// Those that are read, for coverage.
    pub read: BTreeSet<String>,
}

/// What a file is in the middle of: whether an `#if` has had its branch, and whether this is it.
struct Branch {
    is_taken: bool,
    is_now: bool,
}

impl<'a> Preprocessor<'a> {
    /// What a compiler gets of a file, with all that it includes. `before` is a file that is read before it, or none.
    pub fn run(files: &'a Files, before: &str, file: &str) -> Result<(Vec<Token>, BTreeSet<String>)> {
        let mut own = Preprocessor { files, macros: BTreeMap::new(), out: Vec::new(), read: BTreeSet::new() };
        if !before.is_empty() {
            own.include(before, 0)?;
        }
        own.include(file, 0)?;
        Ok((own.out, own.read))
    }

    fn include(&mut self, file: &str, depth: usize) -> Result<()> {
        ensure!(depth < 20, "{file} includes itself");
        let source = self.files.get(file).with_context(|| format!("there is no file {file}"))?;
        self.read.insert(file.to_string());
        let tokens = read(file, source)?;
        let mut branches: Vec<Branch> = Vec::new();
        let (mut at, mut text) = (0, Vec::new());
        while at < tokens.len() {
            let is_here = branches.iter().all(|own| own.is_now);
            if !(tokens[at].is_first && tokens[at].is("#")) {
                if is_here {
                    text.push(tokens[at].clone());
                }
                at += 1;
                continue;
            }
            // A macro counts for what stands behind its line.
            let own = self.expand(std::mem::take(&mut text))?;
            self.out.extend(own);
            let end =
                tokens[at + 1..].iter().position(|own| own.is_first).map_or(tokens.len(), |n| at + 1 + n);
            let line = &tokens[at + 1..end];
            let place = tokens[at].place.clone();
            at = end;
            self.directive(line, is_here, &mut branches, depth).with_context(|| place.to_string())?;
        }
        ensure!(branches.is_empty(), "{file}: an `#if` without an end");
        let own = self.expand(text)?;
        self.out.extend(own);
        Ok(())
    }

    fn directive(
        &mut self,
        line: &[Token],
        is_here: bool,
        branches: &mut Vec<Branch>,
        depth: usize,
    ) -> Result<()> {
        let Some((name, rest)) = line.split_first() else { return Ok(()) };
        let is_defined = |own: &Self| rest.first().is_some_and(|name| own.macros.contains_key(&name.text));
        match &*name.text {
            "ifdef" | "ifndef" | "if" => {
                let is_now = is_here
                    && match &*name.text {
                        "ifdef" => is_defined(self),
                        "ifndef" => !is_defined(self),
                        _ => self.condition(rest)?,
                    };
                // What stands in a branch that is not taken has none that is.
                branches.push(Branch { is_taken: is_now || !is_here, is_now });
            }
            "elif" | "else" => {
                let own = branches.last().context("no `#if` before it")?;
                let is_now = !own.is_taken && (name.is("else") || self.condition(rest)?);
                let own = branches.last_mut().context("no `#if` before it")?;
                own.is_now = is_now;
                own.is_taken |= is_now;
            }
            "endif" => {
                branches.pop().context("no `#if` before it")?;
            }
            _ if !is_here => {}
            "include" => {
                let name: String = rest.iter().map(|own| own.text.as_str()).collect();
                let name = name.trim_matches(['"', '<', '>']);
                self.include(name.rsplit('/').next().unwrap_or(name), depth + 1)?;
            }
            "define" => {
                let (name, body) = rest.split_first().context("a macro without a name")?;
                let is_function = body.first().is_some_and(|own| own.is("(") && !own.has_space);
                let (parameters, body) = if is_function {
                    let end = body.iter().position(|own| own.is(")")).context("parameters without an end")?;
                    let names = body[1..end].iter().filter(|own| !own.is(","));
                    (Some(names.map(|own| own.text.clone()).collect()), &body[end + 1..])
                } else {
                    (None, body)
                };
                self.macros.insert(name.text.clone(), Macro { parameters, body: body.to_vec() });
            }
            "undef" => {
                self.macros.remove(&rest.first().context("no name")?.text);
            }
            // What a compiler says to whoever uses it.
            "warning" | "pragma" => {}
            other => bail!("`#{other}` is not read"),
        }
        Ok(())
    }

    /// The value of the condition of an `#if`: a name that is no macro is 0.
    fn condition(&mut self, line: &[Token]) -> Result<bool> {
        let mut known = Vec::new();
        let mut rest = line;
        while let Some((first, after)) = rest.split_first() {
            rest = after;
            if !first.is("defined") {
                known.push(first.clone());
                continue;
            }
            let has_sign = rest.first().is_some_and(|own| own.is("("));
            let name = rest.get(usize::from(has_sign)).context("`defined` of nothing")?;
            let text = if self.macros.contains_key(&name.text) { "1" } else { "0" };
            known.push(Token { kind: Kind::Number, text: text.to_string(), ..name.clone() });
            rest = &rest[if has_sign { 3 } else { 1 }..];
        }
        let mut own = self.expand(known)?;
        for token in own.iter_mut().filter(|own| own.kind == Kind::Name) {
            (token.kind, token.text) = (Kind::Number, "0".to_string());
        }
        let value = crate::parse::constant(&own)?;
        Ok(value != 0)
    }

    /// Puts what macros stand for in their place.
    fn expand(&self, tokens: Vec<Token>) -> Result<Vec<Token>> {
        let mut out = Vec::new();
        // The next one is the last.
        let mut rest: Vec<Token> = tokens.into_iter().rev().collect();
        while let Some(token) = rest.pop() {
            let own = self.macros.get(&token.text);
            let Some(own) = own.filter(|_| token.kind == Kind::Name && !token.hides.contains(&token.text))
            else {
                out.push(token);
                continue;
            };
            let arguments = match &own.parameters {
                None => Vec::new(),
                Some(_) if !rest.last().is_some_and(|next| next.is("(")) => {
                    out.push(token);
                    continue;
                }
                Some(parameters) => {
                    let arguments = Self::arguments(&mut rest).with_context(|| token.place.to_string())?;
                    let is_none = parameters.is_empty() && arguments.iter().all(Vec::is_empty);
                    ensure!(
                        is_none || arguments.len() == parameters.len(),
                        "{}: {} arguments for `{}`",
                        token.place,
                        arguments.len(),
                        token.text
                    );
                    arguments
                }
            };
            let body = self.body(own, &arguments, &token)?;
            rest.extend(body.into_iter().rev());
        }
        Ok(out)
    }

    /// The arguments of a macro, up to its parenthesis.
    fn arguments(rest: &mut Vec<Token>) -> Result<Vec<Vec<Token>>> {
        rest.pop();
        let (mut all, mut depth) = (vec![Vec::new()], 0);
        loop {
            let token = rest.pop().context("the arguments of a macro have no end")?;
            match &*token.text {
                ")" if depth == 0 => return Ok(all),
                "," if depth == 0 => {
                    all.push(Vec::new());
                    continue;
                }
                "(" => depth += 1,
                ")" => depth -= 1,
                _ => {}
            }
            all.last_mut().context("there is one")?.push(token);
        }
    }

    fn body(&self, own: &Macro, arguments: &[Vec<Token>], of: &Token) -> Result<Vec<Token>> {
        let argument = |token: &Token| {
            let at = own.parameters.as_ref()?.iter().position(|name| *name == token.text)?;
            (token.kind == Kind::Name).then(|| arguments.get(at)).flatten()
        };
        let mut out: Vec<Token> = Vec::new();
        for (at, token) in own.body.iter().enumerate() {
            if token.is("##") {
                continue;
            }
            // Beside a `##` an argument stands as it is given.
            let is_beside = at > 0 && own.body[at - 1].is("##");
            let is_whole = is_beside || own.body.get(at + 1).is_some_and(|next| next.is("##"));
            let mut put = match argument(token) {
                Some(given) if is_whole => given.clone(),
                Some(given) => self.expand(given.clone())?,
                None => vec![token.clone()],
            };
            if is_beside && let (Some(before), Some(first)) = (out.pop(), put.first_mut()) {
                first.text = before.text + &first.text;
            }
            out.append(&mut put);
        }
        for token in &mut out {
            token.hides.insert(of.text.clone());
            token.hides.extend(of.hides.iter().cloned());
            token.place = of.place.clone();
            token.is_first = false;
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(files: &[(&str, &str)]) -> Result<String> {
        let files = files.iter().map(|(name, source)| (name.to_string(), source.to_string())).collect();
        let (all, _) = Preprocessor::run(&files, "", "a.c")?;
        Ok(all.iter().map(|own| own.text.as_str()).collect::<Vec<_>>().join(" "))
    }

    /// spec 068 FR8: macros are put in their place, with their arguments, and not in themselves.
    #[test]
    fn macros_stand_for_their_bodies() {
        for (source, gives) in [
            ("#define N 4\n#define M (N + 1)\nM N", "( 4 + 1 ) 4"),
            (
                "#define max(a, b) ((a) > (b) ? (a) : (b))\nmax(x, f(1, 2))",
                "( ( x ) > ( f ( 1 , 2 ) ) ? ( x ) : ( f ( 1 , 2 ) ) )",
            ),
            ("#define f(x) x + 1\nf f(f(2))", "f 2 + 1 + 1"),
            ("#define p pixels[-1]\n#define static\nstatic p = p;", "pixels [ - 1 ] = pixels [ - 1 ] ;"),
            ("#define a a + b\na", "a + b"),
            ("#define two(n) n##_ = \\\n  n;\ntwo(x) /* no */ y // z", "x_ = x ; y"),
            ("#define X 1\nX\n#undef X\nX", "1 X"),
        ] {
            assert_eq!(run(&[("a.c", source)]).unwrap(), gives, "{source}");
        }
        assert!(run(&[("a.c", "#define f(x) x\nf(1, 2)")]).is_err());
    }

    /// spec 068 FR8: a file has what it includes, and of its conditions the branch that holds.
    #[test]
    fn conditions_choose_branches() {
        let b = "#ifndef B\n#define B\n#if defined(A) && A > 1\nbig\n#elif 0 || defined Z\nz\n#else\n#if 1\nsmall\n#endif\n#endif\n#endif\n";
        assert_eq!(
            run(&[("a.c", "#include \"x/b.h\"\n#include <b.h>\nend"), ("b.h", b)]).unwrap(),
            "small end"
        );
        assert_eq!(run(&[("a.c", "#define A 2\n#include \"b.h\"\nend"), ("b.h", b)]).unwrap(), "big end");
        for wrong in ["#include \"c.h\"", "#if 1", "#endif", "#error no", "\"open", "/* open", "@"] {
            assert!(run(&[("a.c", wrong)]).is_err(), "{wrong}");
        }
    }
}
