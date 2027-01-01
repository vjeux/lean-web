//! The shaders of Khronos's suite for WebGL that are written down in files: `sdk/tests/deqp/data/gles2/shaders/*.test` and `gles3` (spec 067 FR4, FR15). Each case of a file is a shader, or a pair of them, with what
//! has to become of it: it doesn't compile, it doesn't link, or it draws white wherever its outputs are those that the case has. `glsShaderLibrary.js` and `glsShaderLibraryCase.js` of the suite read the files and make the
//! shaders, and this does what they do.

use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Map, Value, json};

pub struct Glsl;

/// Where the files are in the input `webgl-cts`, each with the version of WebGL that draws them.
const FOLDERS: [(&str, u64); 2] = [("gles2", 1), ("gles3", 2)];

/// A word of a file, as the suite's own reader has them.
#[derive(Clone, Debug, PartialEq)]
enum Token {
    Word(String),
    Number(String),
    /// What stands between two double quotes on each side.
    Source(String),
    Text(String),
    Sign(char),
}

fn is_name_part(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.')
}

/// The text up to a quote, without its backslashes, and what stands behind the quote.
fn quoted<'a>(text: &'a str, quote: &str) -> Result<(String, &'a str)> {
    let mut rest = &text[quote.len()..];
    let mut own = String::new();
    loop {
        if let Some(behind) = rest.strip_prefix(quote) {
            return Ok((own, behind));
        }
        let mut all = rest.chars();
        match all.next().context("a quote has no end")? {
            '\\' => match all.next().context("a quote has no end")? {
                'n' => own.push('\n'),
                't' => own.push('\t'),
                other => own.push(other),
            },
            other => own.push(other),
        }
        rest = all.as_str();
    }
}

/// A shader without the spaces that its first line begins with, where a tab is four of them.
fn outdented(source: &str) -> String {
    let source = match source.split_once('\n') {
        Some((first, rest)) if first.trim().is_empty() => rest,
        _ => source,
    };
    let width = |c: char| if c == '\t' { 4 } else { 1 };
    let first = source.lines().next().unwrap_or("");
    let indent: usize = first.chars().take_while(|c| c.is_ascii_whitespace()).map(width).sum();
    let line = |line: &str| {
        let mut removed = 0;
        let mut rest = line;
        while let Some(c) = rest.chars().next().filter(|c| removed < indent && c.is_ascii_whitespace()) {
            removed += width(c);
            rest = &rest[c.len_utf8()..];
        }
        rest.to_string()
    };
    source.split('\n').map(line).collect::<Vec<_>>().join("\n")
}

fn tokens(text: &str) -> Result<Vec<Token>> {
    let mut all = Vec::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if c.is_ascii_whitespace() {
            rest = &rest[1..];
        } else if c == '#' {
            rest = rest.find('\n').map_or("", |end| &rest[end..]);
        } else if c.is_ascii_alphabetic() {
            let end = rest.find(|c| !is_name_part(c)).unwrap_or(rest.len());
            all.push(Token::Word(rest[..end].to_string()));
            rest = &rest[end..];
        } else if c.is_ascii_digit() {
            let mut end = rest.find(|c: char| !c.is_ascii_digit() && c != '.').unwrap_or(rest.len());
            if rest[..end].contains('.') && rest[end..].starts_with(['e', 'E']) {
                let sign = usize::from(rest[end + 1..].starts_with(['+', '-']));
                let digits = rest[end + 1 + sign..].chars().take_while(char::is_ascii_digit).count();
                end += 1 + sign + digits;
            }
            all.push(Token::Number(rest[..end].to_string()));
            rest = &rest[end..];
        } else if rest.starts_with("\"\"") {
            let (own, behind) = quoted(rest, "\"\"")?;
            all.push(Token::Source(outdented(&own)));
            rest = behind;
        } else if c == '"' || c == '\'' {
            let (own, behind) = quoted(rest, if c == '"' { "\"" } else { "'" })?;
            all.push(Token::Text(own));
            rest = behind;
        } else {
            all.push(Token::Sign(c));
            rest = &rest[c.len_utf8()..];
        }
    }
    Ok(all)
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Storage {
    Uniform,
    Input,
    Output,
}

/// A value of a case: one list of numbers for each draw, or one for all.
#[derive(Clone, Debug)]
struct Variable {
    storage: Storage,
    kind: String,
    name: String,
    elements: Vec<Vec<f64>>,
}

impl Variable {
    /// Whether its type has floating point numbers.
    fn is_float(&self) -> bool {
        matches!(self.kind.as_bytes()[0], b'f' | b'v' | b'm')
    }

    /// The type with floating point numbers that has as many.
    fn float_type(&self) -> String {
        match self.kind.as_str() {
            "int" | "uint" | "bool" => "float".into(),
            kind if self.is_float() => kind.into(),
            kind => format!("vec{}", &kind[kind.len() - 1..]),
        }
    }

    fn of_draw(&self, draw: usize) -> &[f64] {
        &self.elements[if self.elements.len() == 1 { 0 } else { draw }]
    }
}

/// How many numbers a type has.
fn size_of(kind: &str) -> usize {
    let digits: Vec<usize> = kind.chars().filter_map(|c| c.to_digit(10)).map(|d| d as usize).collect();
    match (kind.starts_with("mat"), digits.as_slice()) {
        (true, [n]) => n * n,
        (true, [c, r]) => c * r,
        (false, [n]) => *n,
        _ => 1,
    }
}

/// A case as it stands in a file.
#[derive(Clone, Debug, Default)]
struct Written {
    path: Vec<String>,
    expect: String,
    version: String,
    blocks: Vec<Vec<Variable>>,
    both: Option<String>,
    vertex: Option<String>,
    fragment: Option<String>,
}

struct Reader {
    all: Vec<Token>,
    next: usize,
}

impl Reader {
    fn peek(&self) -> Option<&Token> {
        self.all.get(self.next)
    }

    fn take(&mut self) -> Result<Token> {
        let token = self.peek().cloned().context("the file ends too early")?;
        self.next += 1;
        Ok(token)
    }

    fn word(&mut self) -> Result<String> {
        match self.take()? {
            Token::Word(word) => Ok(word),
            other => bail!("a word is expected, and there is {other:?}"),
        }
    }

    fn is_word(&self, word: &str) -> bool {
        matches!(self.peek(), Some(Token::Word(own)) if own == word)
    }

    fn sign(&mut self, sign: char) -> Result<()> {
        let token = self.take()?;
        ensure!(token == Token::Sign(sign), "`{sign}` is expected, and there is {token:?}");
        Ok(())
    }

    fn is_sign(&self, sign: char) -> bool {
        self.peek() == Some(&Token::Sign(sign))
    }

    fn element(&mut self, kind: &str) -> Result<Vec<f64>> {
        let size = size_of(kind);
        if size > 1 {
            let word = self.word()?;
            ensure!(word == kind, "a {word} is there for a {kind}");
            self.sign('(')?;
        }
        let mut all = Vec::new();
        for i in 0..size {
            if i > 0 {
                self.sign(',')?;
            }
            let is_negative = self.is_sign('-');
            if is_negative {
                self.sign('-')?;
            }
            let value: f64 = match self.take()? {
                Token::Number(text) => text.parse().with_context(|| text.clone())?,
                Token::Word(word) if word == "true" => 1.0,
                Token::Word(word) if word == "false" => 0.0,
                other => bail!("a number is expected, and there is {other:?}"),
            };
            all.push(if is_negative { -value } else { value });
        }
        if size > 1 {
            self.sign(')')?;
        }
        Ok(all)
    }

    fn values(&mut self) -> Result<Vec<Variable>> {
        self.sign('{')?;
        let mut all = Vec::new();
        while !self.is_sign('}') {
            let storage = match self.word()?.as_str() {
                "uniform" => Storage::Uniform,
                "input" => Storage::Input,
                "output" => Storage::Output,
                other => bail!("no value is a {other}"),
            };
            let kind = self.word()?;
            let name = match self.take()? {
                Token::Word(name) | Token::Text(name) => name,
                other => bail!("a name is expected, and there is {other:?}"),
            };
            self.sign('=')?;
            let mut elements = Vec::new();
            if self.is_sign('[') {
                self.sign('[')?;
                elements.push(self.element(&kind)?);
                while self.is_sign('|') {
                    self.sign('|')?;
                    elements.push(self.element(&kind)?);
                }
                self.sign(']')?;
            } else {
                elements.push(self.element(&kind)?);
            }
            self.sign(';')?;
            all.push(Variable { storage, kind, name, elements });
        }
        self.sign('}')?;
        Ok(all)
    }

    fn source(&mut self) -> Result<String> {
        match self.take()? {
            Token::Source(own) => Ok(own),
            other => bail!("a shader is expected, and there is {other:?}"),
        }
    }

    /// A case behind its word.
    fn case(&mut self, path: &[String]) -> Result<Written> {
        let mut own = Written {
            path: path.to_vec(),
            expect: "pass".into(),
            version: "100".into(),
            ..Written::default()
        };
        own.path.push(self.word()?);
        while !self.is_word("end") {
            match self.word()?.as_str() {
                "desc" => drop(self.take()?),
                "expect" => own.expect = self.word()?,
                "version" => {
                    let Token::Number(number) = self.take()? else { bail!("a version is a number") };
                    let is_es = self.is_word("es") && self.take().is_ok();
                    own.version = if is_es && number != "100" { format!("{number} es") } else { number };
                }
                "values" => {
                    let block = self.values()?;
                    own.blocks.push(block);
                }
                "both" => own.both = Some(self.source()?),
                "vertex" => own.vertex = Some(self.source()?),
                "fragment" => own.fragment = Some(self.source()?),
                other => bail!("nothing of a case is called {other}"),
            }
        }
        self.word()?;
        Ok(own)
    }

    /// The groups and cases up to the word `end`, or to the end of the file.
    fn group(&mut self, path: &[String], all: &mut Vec<Written>) -> Result<()> {
        while self.peek().is_some() && !self.is_word("end") {
            match self.word()?.as_str() {
                "group" => {
                    let mut path = path.to_vec();
                    path.push(self.word()?);
                    self.take()?;
                    self.group(&path, all)?;
                    self.word()?;
                }
                "case" => {
                    let case = self.case(path)?;
                    all.push(case);
                }
                other => bail!("{other} is there for a group or a case"),
            }
        }
        Ok(())
    }
}

/// How a version of the language says things.
struct Words {
    version: String,
    is_new: bool,
}

impl Words {
    fn vertex_in(&self) -> &str {
        if self.is_new { "in" } else { "attribute" }
    }

    fn vertex_out(&self) -> &str {
        if self.is_new { "out" } else { "varying" }
    }

    fn fragment_in(&self) -> &str {
        if self.is_new { "in" } else { "varying" }
    }

    fn color(&self) -> &str {
        if self.is_new { "dEQP_FragColor" } else { "gl_FragColor" }
    }

    /// The vertex shader for a case that is about a fragment shader: each input goes through.
    fn plain_vertex(&self, block: &[Variable]) -> String {
        let (vertex_in, vertex_out) = (self.vertex_in(), self.vertex_out());
        let mut out = format!("#version {}\nprecision highp float;\nprecision highp int;\n\n", self.version);
        out += &format!("{vertex_in} highp vec4 dEQP_Position;\n");
        let inputs: Vec<&Variable> = block.iter().filter(|v| v.storage == Storage::Input).collect();
        for v in &inputs {
            let (kind, before) = (v.float_type(), if v.is_float() { "" } else { "v_" });
            out += &format!("{vertex_in} {kind} a_{};\n{vertex_out} {kind} {before}{};\n", v.name, v.name);
        }
        out += "\nvoid main()\n {\n\tgl_Position = dEQP_Position;\n";
        for v in &inputs {
            out += &format!("\t{}{} = a_{};\n", if v.is_float() { "" } else { "v_" }, v.name, v.name);
        }
        out + "}\n"
    }

    /// The fragment shader for a case that is about a vertex shader: white where its outputs are right.
    fn plain_fragment(&self, block: &[Variable]) -> String {
        let precision = if self.is_new { "highp" } else { "mediump" };
        let mut out = format!(
            "#version {}\nprecision {precision} float;\nprecision {precision} int;\n\n",
            self.version
        );
        if self.is_new {
            out += "layout(location = 0) out mediump vec4 dEQP_FragColor;\n\n";
        }
        out += &comparisons(block, true);
        out += "\n";
        for v in block.iter().filter(|v| v.storage == Storage::Output) {
            let before = if v.is_float() { "" } else { "v_" };
            out += &format!(
                "{} {} {before}{};\nuniform {} ref_{};\n",
                self.fragment_in(),
                v.float_type(),
                v.name,
                v.kind,
                v.name
            );
        }
        out + &format!("\nvoid main()\n {{\n\t{}}}\n", self.comparison(block, "v_"))
    }

    fn comparison(&self, block: &[Variable], before: &str) -> String {
        let mut out = String::new();
        for v in block.iter().filter(|v| v.storage == Storage::Output) {
            out += if out.is_empty() { "bool RES = " } else { "RES = RES && " };
            out += &match v.is_float() {
                true => format!("isOk({0}, ref_{0}, 0.05);\n", v.name),
                false => format!("isOk({before}{0}, ref_{0});\n", v.name),
            };
        }
        let color = self.color();
        if out.is_empty() {
            format!("{color} = vec4(1.0);\n")
        } else {
            format!("{out}{color} = vec4(RES, RES, RES, 1.0);\n")
        }
    }

    /// A vertex shader of a case for both kinds.
    fn vertex_of_both(&self, source: &str, block: &[Variable]) -> String {
        let (vertex_in, vertex_out) = (self.vertex_in(), self.vertex_out());
        let (mut declarations, mut setup) =
            (format!("{vertex_in} highp vec4 dEQP_Position;\n"), String::new());
        let mut output = String::from("gl_Position = dEQP_Position;\n");
        for v in block {
            let (kind, name) = (v.float_type(), &v.name);
            match (v.storage, v.is_float()) {
                (Storage::Input, true) => declarations += &format!("{vertex_in} {kind} {name};\n"),
                (Storage::Input, false) => {
                    declarations += &format!("{vertex_in} {kind} a_{name};\n");
                    setup += &format!("{0} {name} = {0}(a_{name});\n", v.kind);
                }
                (Storage::Output, true) => declarations += &format!("{vertex_out} {kind} {name};\n"),
                (Storage::Output, false) => {
                    declarations += &format!("{vertex_out} {kind} v_{name};\n{} {name};\n", v.kind);
                    output += &format!("v_{name} = {kind}({name});\n");
                }
                (Storage::Uniform, _) => {}
            }
        }
        replaced(
            source,
            &[
                ("DECLARATIONS", &declarations),
                ("SETUP", &setup),
                ("OUTPUT", &output),
                ("POSITION_FRAG_COLOR", "gl_Position"),
            ],
        )
    }

    /// A fragment shader of a case for both kinds.
    fn fragment_of_both(&self, source: &str, block: &[Variable]) -> String {
        let (mut declarations, mut setup) = (comparisons(block, false), String::new());
        if self.is_new {
            declarations += "layout(location = 0) out mediump vec4 dEQP_FragColor;\n";
        }
        for v in block {
            let (kind, name) = (v.float_type(), &v.name);
            match (v.storage, v.is_float()) {
                (Storage::Input, true) => declarations += &format!("{} {kind} {name};\n", self.fragment_in()),
                (Storage::Input, false) => {
                    declarations += &format!("{} {kind} v_{name};\n", self.fragment_in());
                    let more = if v.kind.starts_with('i') { " * 1.0025" } else { "" };
                    setup += &format!("{0} {name} = {0}(v_{name}{more});\n", v.kind);
                }
                (Storage::Output, _) => {
                    declarations += &format!("uniform {0} ref_{name};\n{0} {name};\n", v.kind)
                }
                (Storage::Uniform, _) => {}
            }
        }
        let output = self.comparison(block, "");
        replaced(
            source,
            &[
                ("DECLARATIONS", &declarations),
                ("SETUP", &setup),
                ("OUTPUT", &output),
                ("POSITION_FRAG_COLOR", self.color()),
            ],
        )
    }

    /// A vertex shader of a case that has both of its shaders.
    fn vertex_alone(&self, source: &str, block: &[Variable]) -> String {
        let vertex_in = self.vertex_in();
        let (mut declarations, mut setup) =
            (format!("{vertex_in} highp vec4 dEQP_Position;\n"), String::new());
        for v in block {
            let name = &v.name;
            match (v.storage, v.is_float()) {
                (Storage::Input, true) => declarations += &format!("{vertex_in} {} {name};\n", v.kind),
                (Storage::Input, false) => {
                    declarations += &format!("{vertex_in} {} a_{name};\n", v.float_type());
                    setup += &format!("{0} {name} = {0}(a_{name});\n", v.kind);
                }
                (Storage::Uniform, _) if !name.contains('.') => {
                    declarations += &format!("uniform {} {name};\n", v.kind)
                }
                _ => {}
            }
        }
        replaced(
            source,
            &[
                ("VERTEX_DECLARATIONS", &declarations),
                ("VERTEX_SETUP", &setup),
                ("VERTEX_OUTPUT", "gl_Position = dEQP_Position;\n"),
            ],
        )
    }

    fn fragment_alone(&self, source: &str, block: &[Variable]) -> String {
        let mut declarations = comparisons(block, false);
        if self.is_new {
            declarations += "layout(location = 0) out mediump vec4 dEQP_FragColor;\n";
        }
        for v in block {
            match v.storage {
                Storage::Output => {
                    declarations += &format!("uniform {0} ref_{1};\n{0} {1};\n", v.kind, v.name)
                }
                Storage::Uniform if !v.name.contains('.') => {
                    declarations += &format!("uniform {} {};\n", v.kind, v.name)
                }
                _ => {}
            }
        }
        let output = self.comparison(block, "");
        replaced(
            source,
            &[
                ("FRAGMENT_DECLARATIONS", &declarations),
                ("FRAGMENT_OUTPUT", &output),
                ("FRAG_COLOR", self.color()),
            ],
        )
    }
}

/// A shader with text in its places `${NAME}`. Declarations can be asked for on one line.
fn replaced(source: &str, places: &[(&str, &str)]) -> String {
    places.iter().fold(source.to_string(), |source, (name, text)| {
        let on_one_line = text.replace('\n', " ");
        source
            .replace(&format!("${{{name}}}"), text)
            .replace(&format!("${{{name}:single-line}}"), &on_one_line)
    })
}

/// The functions that compare an output with what it has to be: between two floating point numbers the difference can be 0.05, and the same part of the number.
fn comparisons(block: &[Variable], has_floats: bool) -> String {
    let is_there = |kind: &str| block.iter().any(|v| v.storage == Storage::Output && v.kind == kind);
    let mut out = String::new();
    for (base, name) in [("bool", "bvec"), ("int", "ivec"), ("uint", "uvec")] {
        for n in 1..=4 {
            let kind = if n == 1 { base.to_string() } else { format!("{name}{n}") };
            if !is_there(&kind) {
                continue;
            }
            out += &match (has_floats, base, n) {
                (false, ..) => format!("bool isOk ({kind} a, {kind} b) {{ return (a == b); }}\n"),
                (true, "bool", 1) => "bool isOk (float a, bool b) { return ((a > 0.5) == b); }\n".into(),
                (true, "bool", _) => format!(
                    "bool isOk (vec{n} a, {kind} b) {{ return (greaterThan(a, vec{n}(0.5)) == b); }}\n"
                ),
                (true, _, 1) => format!(
                    "bool isOk (float a, {base} b) {{ float atemp = a+0.5; return (float(b) <= atemp && atemp <= float(b+1{})); }}\n",
                    if base == "uint" { "u" } else { "" }
                ),
                (true, ..) => {
                    format!("bool isOk (vec{n} a, {kind} b) {{ return ({kind}(floor(a + 0.5)) == b); }}\n")
                }
            };
        }
    }
    if is_there("float") {
        out += "bool isOk (float a, float b, float eps) { return (abs(a-b) <= (eps*abs(b) + eps)); }\n";
    }
    for n in 2..=4 {
        if is_there(&format!("vec{n}")) {
            out += &format!(
                "bool isOk (vec{n} a, vec{n} b, float eps) {{ return all(lessThanEqual(abs(a-b), (eps*abs(b) + eps))); }}\n"
            );
        }
    }
    for columns in 2..=4 {
        for rows in 2..=4 {
            let kind = if columns == rows { format!("mat{columns}") } else { format!("mat{columns}x{rows}") };
            if !is_there(&kind) {
                continue;
            }
            let part = |i: usize| format!("abs(a[{i}]-b[{i}])");
            let difference = match columns {
                2 => format!("max({}, {})", part(0), part(1)),
                3 => format!("max(max({}, {}), {})", part(0), part(1), part(2)),
                _ => format!("max(max({}, {}), max({}, {}))", part(0), part(1), part(2), part(3)),
            };
            out += &format!(
                "bool isOk ({kind} a, {kind} b, float eps) {{ vec{rows} diff = {difference}; return all(lessThanEqual(diff, vec{rows}(eps))); }}\n"
            );
        }
    }
    out
}

/// Numbers as the Lean program takes them: the bits of a binary64 number.
fn digits(all: &[f64]) -> Value {
    json!(all.iter().map(|x| format!("{:016x}", x.to_bits())).collect::<Vec<_>>())
}

/// What each draw of a case has: the values of its attributes, and those of its uniforms.
fn draws(own: &Written, is_fragment: bool) -> Value {
    let mut all = Vec::new();
    let empty = vec![Vec::new()];
    for block in if own.blocks.is_empty() { &empty } else { &own.blocks } {
        let count = block.iter().map(|v| v.elements.len()).max().unwrap_or(1);
        for draw in 0..count {
            let (mut attributes, mut uniforms) = (Map::new(), Map::new());
            for v in block {
                let own = digits(v.of_draw(draw));
                match v.storage {
                    Storage::Input => attributes.insert(
                        format!("{}{}", if is_fragment || !v.is_float() { "a_" } else { "" }, v.name),
                        own,
                    ),
                    Storage::Output => uniforms.insert(format!("ref_{}", v.name), own),
                    Storage::Uniform => uniforms.insert(v.name.clone(), own),
                };
            }
            all.push(json!({ "attributes": attributes, "uniforms": uniforms }));
        }
    }
    json!(all)
}

/// The cases that a case of a file is: one for each kind of shader if it has one source for both.
fn cases_of(own: &Written, folder: &str, webgl: u64) -> Result<Vec<Case>> {
    let empty = Vec::new();
    let block = own.blocks.first().unwrap_or(&empty);
    let words = Words { is_new: own.version != "100", version: own.version.clone() };
    let case = |ending: &str, vertex: String, fragment: String, is_fragment: bool| Case {
        id: format!("{folder}/{}{ending}", own.path.join("/")),
        request: json!({ "ask": "glsl program", "webgl": webgl, "vertex": vertex, "fragment": fragment, "position": "dEQP_Position", "draws": draws(own, is_fragment) }),
        expected: json!(own.expect),
    };
    match (&own.both, &own.vertex, &own.fragment) {
        (Some(both), None, None) => Ok(vec![
            case("_vertex", words.vertex_of_both(both, block), words.plain_fragment(block), false),
            case("_fragment", words.plain_vertex(block), words.fragment_of_both(both, block), true),
        ]),
        (None, Some(vertex), Some(fragment)) => Ok(vec![case(
            "",
            words.vertex_alone(vertex, block),
            words.fragment_alone(fragment, block),
            false,
        )]),
        _ => bail!("a case has one source for both kinds of shaders, or one for each"),
    }
}

/// The cases of a file.
fn read(text: &str, name: &str, folder: &str, webgl: u64) -> Result<Vec<Case>> {
    let mut reader = Reader { all: tokens(text)?, next: 0 };
    let mut all = Vec::new();
    reader.group(&[name.to_string()], &mut all)?;
    let mut cases = Vec::new();
    for own in &all {
        cases.extend(cases_of(own, folder, webgl).with_context(|| own.path.join("/"))?);
    }
    Ok(cases)
}

/// What a case's page says at the end: white everywhere, or what went wrong.
fn said(answer: &Value, expect: &str) -> Result<(), String> {
    let stage = ["compile", "link"].into_iter().find(|stage| answer.get(stage).is_some());
    let wrong = stage.map(|stage| {
        let why = &answer[stage];
        let (number, message) = (why["number"].as_str().unwrap_or(""), why["message"].as_str().unwrap_or(""));
        (stage, format!("{number}: {message}"))
    });
    match (expect, wrong) {
        ("compile_fail", Some(("compile", _)))
        | ("link_fail", Some(("link", _)))
        | ("compile_or_link_fail", Some(_)) => Ok(()),
        ("compile_fail", Some((_, why))) => Err(format!("only the link fails, with {why}")),
        ("link_fail", Some((_, why))) => Err(format!("a shader doesn't compile: {why}")),
        ("compile_fail" | "link_fail" | "compile_or_link_fail", None) => Err("takes what is wrong".into()),
        ("build_successful", None) => Ok(()),
        (_, Some((stage, why))) => Err(format!("the {stage} fails with {why}")),
        ("pass", None) => {
            for draw in answer["drawn"].as_array().ok_or("no draw")? {
                let own = |component: usize, which: usize| draw["color"][component][which].as_i64();
                if (0..3).any(|i| own(i, 0) != Some(255) || own(i, 1) != Some(255)) {
                    return Err("draws something else than white".into());
                }
            }
            Ok(())
        }
        (other, None) => Err(format!("the suite has no result {other}")),
    }
}

impl Suite for Glsl {
    fn name(&self) -> &str {
        "glsl"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.directory("webgl-cts")?.join("sdk/tests/deqp/data");
        let mut all = Vec::new();
        for (folder, webgl) in FOLDERS {
            let directory = root.join(folder).join("shaders");
            for entry in std::fs::read_dir(&directory).with_context(|| directory.display().to_string())? {
                let path = entry?.path();
                let Some(name) = file_name(&path) else { continue };
                let text = std::fs::read_to_string(&path)?;
                all.extend(read(&text, &name, folder, webgl).with_context(|| path.display().to_string())?);
            }
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        match said(answer, case.expected.as_str().unwrap_or("")) {
            Ok(()) => Verdict::pass(),
            Err(why) => Verdict::fail(why),
        }
    }
}

/// The name of a file of cases without its ending.
fn file_name(path: &Path) -> Option<String> {
    path.extension()
        .is_some_and(|ending| ending == "test")
        .then(|| path.file_stem()?.to_str().map(str::to_string))
        .flatten()
}
