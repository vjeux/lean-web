//! Reads the part of LaTeX that the source of C++'s draft is written in: a tree of text, commands and environments. Every command has to be known with the
//! number of its arguments, so that nothing of a text is taken for something else, and one that is not stops the reader with its place.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Debug, PartialEq)]
pub enum Node {
    /// Letters and signs that stand for themselves.
    Text(String),
    /// White space, however much of it.
    Space,
    /// An empty line, which ends a paragraph.
    Break,
    /// `&`, between the cells of a table.
    Tab,
    Group(Vec<Node>),
    /// `$…$`, and `\[…\]`, which stands on lines of its own.
    Math {
        is_apart: bool,
        body: Vec<Node>,
    },
    /// `^` and `_` in a formula.
    Script {
        is_above: bool,
        body: Vec<Node>,
    },
    Command(Command),
    Environment(Environment),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Command {
    pub name: String,
    pub options: Vec<Vec<Node>>,
    pub arguments: Vec<Vec<Node>>,
    /// The line that it is in, from 1.
    pub line: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Environment {
    pub name: String,
    pub options: Vec<Vec<Node>>,
    pub arguments: Vec<Vec<Node>>,
    pub body: Body,
    pub line: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Body {
    Nodes(Vec<Node>),
    /// Code: letter for letter, with the LaTeX that stands in it.
    Code(Vec<Node>),
}

/// The environments whose text is code.
const CODE: [&str; 5] = ["codeblock", "itemdecl", "outputblock", "codeblocktu", "codeblockdigitsep"];

/// Lines with the number of arguments in brackets and in braces, and the names that have as many; and those that the draft defines by itself.
const KNOWN: &str = include_str!("commands.txt");

/// The commands of one sign.
const SIGNS: &str = "&%#{}_ ,-;!:>=~$\\'\"/@";

/// The commands whose arguments are text, also in a formula.
const OF_TEXT: [&str; 14] = [
    "tcode",
    "mbox",
    "text",
    "textrm",
    "textnormal",
    "textit",
    "placeholder",
    "placeholdernc",
    "exposid",
    "exposidnc",
    "grammarterm",
    "range",
    "countedrange",
    "cvqual",
];

/// The language of a source: how many arguments each command and each environment has, in brackets and in braces, and what the source itself says that a command stands for.
#[derive(Debug, Default)]
pub struct Language {
    arities: BTreeMap<(&'static str, &'static str), (usize, usize)>,
    /// How many arguments such a command has, and the text that it stands for, with `#1` for the first one.
    defined: BTreeMap<String, (usize, String)>,
}

impl Language {
    /// The language, with the definitions that are in these files.
    pub fn new(files: &[&str]) -> Result<Language> {
        let mut own = Language::default();
        for line in KNOWN.lines().filter(|line| !line.starts_with("# ") && !line.is_empty()) {
            let words: Vec<&str> = line.split_whitespace().collect();
            if let ["defined", names @ ..] = &words[..] {
                for name in names {
                    let found = files.iter().find_map(|file| definition(file, name));
                    let found = found.with_context(|| format!("no definition of `\\{name}`"))?;
                    own.defined.insert(name.to_string(), found);
                }
                continue;
            }
            let [kind, options, arguments, names @ ..] = &words[..] else {
                bail!("`{line}` in commands.txt")
            };
            for name in names {
                let is_new =
                    own.arities.insert((kind, name), (options.parse()?, arguments.parse()?)).is_none();
                ensure!(is_new, "`{name}` stands twice in commands.txt");
            }
        }
        Ok(own)
    }

    /// The nodes of a file.
    pub fn parse(&self, text: &str) -> Result<Vec<Node>> {
        self.parse_as(text, false)
    }

    fn parse_as(&self, text: &str, is_formula: bool) -> Result<Vec<Node>> {
        let lines = std::iter::once(0).chain(text.match_indices('\n').map(|(at, _)| at + 1)).collect();
        let mut reader = Reader { text, at: 0, language: self, lines, is_formula };
        let nodes = reader.nodes(End::Text);
        nodes.with_context(|| format!("line {}", reader.line()))
    }

    /// Code, with what in it is LaTeX: between two `@`, and behind `//` up to the end of the line.
    pub fn parse_code(&self, text: &str) -> Result<Vec<Node>> {
        let mut found = Vec::new();
        let mut code = String::new();
        let take = |code: &mut String, found: &mut Vec<Node>| {
            if !code.is_empty() {
                found.push(Node::Text(std::mem::take(code)));
            }
        };
        let mut rest = text;
        // Inside of a string or a character `//` begins no comment.
        let mut quote: Option<char> = None;
        while let Some(c) = rest.chars().next() {
            if c == '@' {
                let end = rest[1..].find('@').context("an `@` without another one")?;
                take(&mut code, &mut found);
                found.push(Node::Group(self.parse(&rest[1..1 + end])?));
                rest = &rest[2 + end..];
                continue;
            }
            if quote.is_none() && rest.starts_with("//") {
                let end = rest.find('\n').unwrap_or(rest.len());
                take(&mut code, &mut found);
                let mut comment = vec![Node::Text("//".to_string())];
                // What is between two `@` in a comment is LaTeX as the rest of it is.
                let inside = self.parse(&rest[2..end].replace('@', ""));
                comment.extend(inside.with_context(|| format!("in `{}`", &rest[..end]))?);
                found.push(Node::Command(Command {
                    name: "comment".into(),
                    options: vec![],
                    arguments: vec![comment],
                    line: 0,
                }));
                rest = &rest[end..];
                continue;
            }
            match quote {
                Some(own) if c == '\\' => {
                    // What is escaped ends nothing.
                    let next = rest[1..].chars().next().filter(|next| *next == own || *next == '\\');
                    if let Some(next) = next {
                        code.push(c);
                        code.push(next);
                        rest = &rest[1 + next.len_utf8()..];
                        continue;
                    }
                }
                Some(own) if c == own || c == '\n' => quote = None,
                None if c == '"' => quote = Some('"'),
                // A `'` between digits tells them apart.
                None if c == '\'' && !code.ends_with(|c: char| c.is_ascii_hexdigit()) => quote = Some('\''),
                _ => {}
            }
            code.push(c);
            rest = &rest[c.len_utf8()..];
        }
        take(&mut code, &mut found);
        Ok(found)
    }
}

/// How long the text is up to the brace that closes one that is open already.
fn braced(text: &str) -> Option<usize> {
    let mut depth = 1_i64;
    let mut is_escaped = false;
    for (i, c) in text.char_indices() {
        match c {
            _ if is_escaped => is_escaped = false,
            '\\' => is_escaped = true,
            '{' => depth += 1,
            '}' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some(i);
        }
    }
    None
}

/// `\newcommand{\name}[1]{…}`
fn definition(file: &str, name: &str) -> Option<(usize, String)> {
    let head = format!("\\newcommand{{\\{name}}}");
    let rest = &file[file.find(&head)? + head.len()..];
    let (count, rest) = match rest.strip_prefix('[') {
        Some(rest) => {
            let (count, rest) = rest.split_once(']')?;
            (count.parse().ok()?, rest)
        }
        None => (0, rest),
    };
    let rest = rest.strip_prefix('{')?;
    Some((count, rest[..braced(rest)?].to_string()))
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
    language: &'a Language,
    /// Where each line begins.
    lines: Vec<usize>,
    is_formula: bool,
}

/// What ends a part of the text.
#[derive(Clone, Copy, PartialEq, Debug)]
enum End<'a> {
    Brace,
    Bracket,
    Dollar,
    /// `\]`
    Apart,
    Environment(&'a str),
    Text,
}

/// What a command has in brackets, and what it has in braces.
type Arguments = (Vec<Vec<Node>>, Vec<Vec<Node>>);

impl<'a> Reader<'a> {
    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }

    fn line(&self) -> usize {
        self.lines.partition_point(|start| *start <= self.at)
    }

    fn eat(&mut self, what: &str) -> bool {
        let is_here = self.rest().starts_with(what);
        self.at += if is_here { what.len() } else { 0 };
        is_here
    }

    /// White space and comments; whether an empty line is among them, and whether there was any white space.
    fn space(&mut self) -> (bool, bool) {
        let (mut lines, mut is_break, mut is_space) = (0, false, false);
        loop {
            match self.rest().chars().next() {
                Some('\n') => {
                    lines += 1;
                    is_space = true;
                    self.at += 1;
                }
                Some(c) if c.is_whitespace() => {
                    is_space = true;
                    self.at += c.len_utf8();
                }
                Some('%') => {
                    // It takes the end of its line along, and what is in front of the first letter of the next one. An empty line behind it is one.
                    is_break |= lines > 1;
                    let end = self.rest().find('\n').unwrap_or(self.rest().len());
                    self.at += end;
                    if self.eat("\n") {
                        self.at += self.rest().len() - self.rest().trim_start_matches([' ', '\t']).len();
                    }
                    lines = 1;
                }
                _ => return (is_break || lines > 1, is_space),
            }
        }
    }

    fn nodes(&mut self, end: End) -> Result<Vec<Node>> {
        let mut found: Vec<Node> = Vec::new();
        loop {
            let start = self.at;
            let (is_break, is_space) = self.space();
            if is_break {
                found.push(Node::Break);
            } else if is_space {
                found.push(Node::Space);
            }
            let rest = self.rest();
            let Some(c) = rest.chars().next() else {
                ensure!(end == End::Text, "the file ends before {end:?}");
                return Ok(found);
            };
            let is_end = match end {
                End::Brace => c == '}',
                End::Bracket => c == ']',
                End::Dollar => c == '$',
                End::Apart => rest.starts_with("\\]"),
                End::Environment(name) => rest
                    .strip_prefix("\\end{")
                    .and_then(|rest| rest.strip_prefix(name))
                    .is_some_and(|rest| rest.starts_with('}')),
                End::Text => false,
            };
            if is_end {
                self.at += match end {
                    End::Apart => 2,
                    End::Environment(name) => name.len() + 6,
                    _ => 1,
                };
                return Ok(found);
            }
            match c {
                '{' => {
                    self.at += 1;
                    found.push(Node::Group(self.nodes(End::Brace)?));
                }
                '}' => bail!("a brace that nothing opens"),
                '$' => {
                    self.at += 1;
                    let body = self.formula(End::Dollar)?;
                    found.push(Node::Math { is_apart: false, body });
                }
                '&' => {
                    self.at += 1;
                    found.push(Node::Tab);
                }
                '^' | '_' if self.is_formula => {
                    self.at += 1;
                    found.push(Node::Script { is_above: c == '^', body: self.argument()? });
                }
                '\\' => {
                    if let Some(node) = self.command()? {
                        found.push(node);
                    }
                }
                _ => {
                    let is_formula = self.is_formula;
                    let stop = |c: char| {
                        c.is_whitespace()
                            || "%{}$&\\".contains(c)
                            || is_formula && "^_".contains(c)
                            || end == End::Bracket && c == ']'
                    };
                    let length = rest.find(stop).unwrap_or(rest.len()).max(c.len_utf8());
                    self.at += length;
                    found.push(Node::Text(rest[..length].to_string()));
                }
            }
            ensure!(self.at > start, "nothing is read");
        }
    }

    fn formula(&mut self, end: End) -> Result<Vec<Node>> {
        let before = std::mem::replace(&mut self.is_formula, true);
        let body = self.nodes(end);
        self.is_formula = before;
        body
    }

    /// An argument: what is in braces, or one sign, or one command.
    fn argument(&mut self) -> Result<Vec<Node>> {
        self.space();
        if self.eat("{") {
            return self.nodes(End::Brace);
        }
        let c = self.rest().chars().next().context("an argument is missing")?;
        if c == '\\' {
            return Ok(self.command()?.into_iter().collect());
        }
        self.at += c.len_utf8();
        Ok(vec![Node::Text(c.to_string())])
    }

    fn arguments(&mut self, (options, arguments): (usize, usize)) -> Result<Arguments> {
        let (mut in_brackets, mut in_braces) = (Vec::new(), Vec::new());
        for _ in 0..options {
            let before = self.at;
            self.space();
            if !self.eat("[") {
                self.at = before;
                break;
            }
            in_brackets.push(self.nodes(End::Bracket)?);
        }
        for _ in 0..arguments {
            in_braces.push(self.argument()?);
        }
        Ok((in_brackets, in_braces))
    }

    fn command(&mut self) -> Result<Option<Node>> {
        let line = self.line();
        self.at += 1;
        let rest = self.rest();
        let length = rest.bytes().take_while(u8::is_ascii_alphabetic).count();
        let command = |name: &str, options, arguments| {
            Some(Node::Command(Command { name: name.to_string(), options, arguments, line }))
        };
        if length == 0 {
            let sign = rest.chars().next().context("a backslash at the end")?;
            self.at += sign.len_utf8();
            if sign == '[' {
                let body = self.formula(End::Apart)?;
                return Ok(Some(Node::Math { is_apart: true, body }));
            }
            ensure!(SIGNS.contains(sign) || sign == '\n', "the command `\\{sign}` is not known");
            if sign == '\\' {
                // `\\*` and `\\[2ex]`
                let _ = self.eat("*");
                let is_length = |c: char| c.is_ascii_digit() || c == '-';
                if self.rest().strip_prefix('[').is_some_and(|rest| rest.starts_with(is_length)) {
                    self.at += self.rest().find(']').context("`\\\\[` without an end")? + 1;
                }
            }
            return Ok(command(&if sign == '\n' { ' ' } else { sign }.to_string(), vec![], vec![]));
        }
        let name = &rest[..length];
        self.at += length;
        match name {
            "begin" => return self.environment(line).map(Some),
            "end" => bail!("an end of something else: `{}`", self.rest().lines().next().unwrap_or_default()),
            "verb" => {
                let mark = self.rest().chars().next().context("`\\verb` without a mark")?;
                let inside = &self.rest()[mark.len_utf8()..];
                let length = inside.find(mark).context("`\\verb` without an end")?;
                self.at += 2 * mark.len_utf8() + length;
                return Ok(command(name, vec![], vec![vec![Node::Text(inside[..length].to_string())]]));
            }
            // `\rSec2[label]{title}`
            "rSec" => {
                let depth = self.rest().chars().next().filter(char::is_ascii_digit);
                let depth = depth.context("`\\rSec` without a number")?;
                self.at += 1;
                let (mut options, arguments) = self.arguments((1, 1))?;
                options.insert(0, vec![Node::Text(depth.to_string())]);
                return Ok(command(name, options, arguments));
            }
            // A definition, which is in the table by its name.
            "def" | "newcommand" | "renewcommand" | "let" | "setlength" | "setcounter" => {
                let mut depth = 0_i64;
                let mut end = self.rest().len();
                for (i, c) in self.rest().char_indices() {
                    depth += match c {
                        '{' => 1,
                        '}' => -1,
                        _ => 0,
                    };
                    if depth == 0 && c == '\n' {
                        end = i;
                        break;
                    }
                }
                self.at += end;
                return Ok(None);
            }
            _ => {}
        }
        if let Some((count, body)) = self.language.defined.get(name) {
            let mut body = body.clone();
            for i in 1..=*count {
                self.space();
                ensure!(self.eat("{"), "`\\{name}` without its argument {i}");
                let length = braced(self.rest())
                    .with_context(|| format!("an argument of `\\{name}` without an end"))?;
                body = body.replace(&format!("#{i}"), &self.rest()[..length]);
                self.at += length + 1;
            }
            let nodes = self.language.parse_as(&body, self.is_formula);
            return Ok(Some(Node::Group(nodes.with_context(|| format!("the definition of `\\{name}`"))?)));
        }
        let arity = self.language.arities.get(&("command", name));
        let arity = *arity.with_context(|| format!("the command `\\{name}` is not known"))?;
        if name == "hspace" {
            let _ = self.eat("*");
        }
        if arity == (0, 0) {
            // White space behind a command of letters is none, and an empty line is one.
            let at = self.at;
            if self.space().0 {
                self.at = at;
            }
        }
        let before = self.is_formula;
        if OF_TEXT.contains(&name) {
            self.is_formula = false;
        } else if matches!(name, "ensuremath" | "bigoh" | "leftshift") {
            self.is_formula = true;
        }
        let own = self.arguments(arity).with_context(|| format!("the arguments of `\\{name}`"));
        self.is_formula = before;
        let (options, arguments) = own?;
        Ok(command(name, options, arguments))
    }

    fn environment(&mut self, line: usize) -> Result<Node> {
        ensure!(self.eat("{"), "`\\begin` without a name");
        let length = self.rest().find('}').context("`\\begin` without a name")?;
        let name = &self.rest()[..length];
        self.at += length + 1;
        let arity = self.language.arities.get(&("environment", name));
        let arity = *arity.with_context(|| format!("the environment `{name}` is not known"))?;
        let (options, arguments) = if arity == (0, 0) { Default::default() } else { self.arguments(arity)? };
        let body = if CODE.contains(&name) {
            let end = format!("\\end{{{name}}}");
            let length = self.rest().find(&end).with_context(|| format!("`{name}` without an end"))?;
            let nodes = self.language.parse_code(&self.rest()[..length]);
            self.at += length + end.len();
            Body::Code(nodes.with_context(|| format!("in `{name}` of line {line}"))?)
        } else {
            let before = self.is_formula;
            self.is_formula = before || name == "eqnarray*";
            let body = self.nodes(End::Environment(name));
            self.is_formula = before;
            Body::Nodes(body.with_context(|| format!("in `{name}` of line {line}"))?)
        };
        Ok(Node::Environment(Environment { name: name.to_string(), options, arguments, body, line }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The language with a definition for each command that needs one.
    fn language() -> Language {
        let names =
            KNOWN.lines().filter_map(|line| line.strip_prefix("defined ")).flat_map(str::split_whitespace);
        let file: String =
            names.map(|name| format!("\\newcommand{{\\{name}}}{{\\textit{{{name}}}}}\n")).collect();
        Language::new(&[&(file + "\\newcommand{\\other}[1]{}")]).unwrap()
    }

    fn parse(text: &str) -> Result<Vec<Node>> {
        language().parse(text)
    }

    fn text(words: &str) -> Node {
        Node::Text(words.to_string())
    }

    /// spec 072 FR2: a comment takes the end of its line along, an empty line ends a paragraph, and `_` is a letter outside of a formula.
    #[test]
    fn white_space_is_read() {
        assert_eq!(parse("a%b\n  c").unwrap(), [text("a"), text("c")]);
        assert_eq!(parse("a\n\n b_c ").unwrap(), [text("a"), Node::Break, text("b_c"), Node::Space]);
        assert_eq!(parse("a\n% b\nc").unwrap(), [text("a"), Node::Space, text("c")]);
        assert_eq!(parse("a% b\n\nc").unwrap(), [text("a"), Node::Break, text("c")]);
        let script = Node::Script { is_above: false, body: vec![text("i")] };
        assert_eq!(parse("$x_i$").unwrap(), [Node::Math { is_apart: false, body: vec![text("x"), script] }]);
    }

    /// spec 072 FR2: a command that is not in the table, or whose end is missing, stops the reader.
    #[test]
    fn what_cannot_be_read_stops() {
        for wrong in [
            "\\neverheard{x}",
            "\\tcode{x",
            "\\begin{note}x",
            "x}",
            "\\begin{never}\\end{never}",
            "\\end{note}",
        ] {
            assert!(parse(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 072 FR2: code stands letter for letter, but for what is between two `@` and behind `//`.
    #[test]
    fn code_has_latex_in_it() {
        let found = language().parse_code("int a = @\\seebelow@; // \\tcode{b}\nchar* c = \"//\";").unwrap();
        let [
            Node::Text(first),
            Node::Group(below),
            Node::Text(next),
            Node::Command(comment),
            Node::Text(last),
        ] = &found[..]
        else {
            panic!("{found:?}")
        };
        assert_eq!((first.as_str(), next.as_str(), last.as_str()), ("int a = ", "; ", "\nchar* c = \"//\";"));
        assert!(matches!(&below[..], [Node::Command(own)] if own.name == "seebelow"));
        assert_eq!(comment.name, "comment");
    }
}
