//! Sentences that define a function, a table or the probabilities of a symbol.

use anyhow::{Result, ensure};

use crate::parse;
use crate::signs::Sign;
use crate::tree::Expr;
use crate::words::cursor::Reader;
use crate::words::phrases::{LIKE, Phrases};

/// A function that a paragraph defines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Definition {
    pub name: String,
    /// The names of its parameters, or a number where the paragraph speaks of one case.
    pub parameters: Vec<String>,
    pub body: Body,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// `is defined to be e`, `is specified as e where …`
    Value(Expr),
    /// What stands under the paragraph.
    Items,
    /// What this variable is behind all that stands under the paragraph.
    Variable(String),
    /// The sentences from this sign on.
    Sentences(usize),
}

/// `function f( a ) gives b :`, as `readings.txt` says it in short: what `b` is behind the code below.
fn by_variable(signs: &[Sign]) -> Option<Definition> {
    let mut reader = Reader::new(signs);
    reader.takes("function")?;
    let name = reader.next().filter(|own| parse::is_name(own))?.to_string();
    reader.at += 1;
    let end = reader.closes()?;
    let parameters = reader.up_to(end).into_iter().filter(|own| !matches!(&**own, "(" | ")" | ",")).collect();
    reader.takes("gives")?;
    let variable = reader.next().filter(|own| parse::is_name(own))?.to_string();
    reader.at += 1;
    reader.takes(":")?;
    (reader.at == signs.len()).then_some(Definition { name, parameters, body: Body::Variable(variable) })
}

/// The function that a paragraph defines: `The function f( a, b ) …`, `f( a ) is a function call that …`, `When the function f is invoked, …`
pub fn definition(signs: &[Sign]) -> Option<Definition> {
    if let Some(own) = by_variable(signs) {
        return Some(own);
    }
    let mut reader = Reader::new(signs);
    let is_bold = reader.takes("**").is_some();
    let is_run = !is_bold && reader.takes("When the function").is_some();
    let is_named = !is_bold && !is_run && reader.takes("The function").is_some();
    let name = reader.next().filter(|own| parse::is_name(own))?.to_string();
    reader.at += 1;
    let mut parameters = Vec::new();
    if reader.is("(") {
        let end = reader.closes()?;
        parameters.extend(reader.up_to(end).into_iter().filter(|own| !matches!(&**own, "(" | ")" | ",")));
    }
    parameters.iter().all(|own| parse::is_name(own) || parse::value(own).is_some()).then_some(())?;
    if is_bold {
        reader.takes("**")?;
    }
    let is_head = signs.last().is_some_and(|sign| sign.text == ":");
    let body = if is_run {
        reader.takes("is invoked|called ,")?;
        is_head.then_some(Body::Items)?
    } else if is_named {
        let has_value = reader.one_of(&["is specified as", "is defined to be"]).is_some();
        match reader.expression().filter(|_| has_value) {
            Some(own) if reader.at + 1 >= signs.len() || reader.is("where") => Body::Value(own),
            Some(_) => return None,
            None => is_head.then_some(Body::Items)?,
        }
    } else {
        reader.takes("is a function call that|which")?;
        // What it is for, and then what it does.
        let runs = "When this function is invoked|called ,?";
        reader.at = (reader.at..signs.len()).find(|&at| reader.is_at(at, runs))?;
        reader.takes(runs)?;
        Body::Sentences(reader.at)
    };
    Some(Definition { name, parameters, body })
}

/// The table that a paragraph defines by a formula, with its index and its value.
pub fn made(signs: &[Sign]) -> Option<(String, String, Expr)> {
    let verb = "is defined to? be? equal to";
    let mut reader = Reader::new(signs);
    // `T[ x ]` stands before it, and before that it is said what the table is for.
    reader.at = (0..signs.len()).find(|&at| reader.is_at(at, verb))?.checked_sub(4)?;
    let Expr::At(table, index) = reader.place()? else { return None };
    let (Expr::Name(table), Expr::Name(index)) = (*table, *index) else { return None };
    reader.takes(verb)?;
    let value = reader.expression()?;
    (reader.takes(".").is_some() && reader.at == signs.len()).then_some((table, index, value))
}

/// What a paragraph says about the probabilities of a symbol.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Probabilities {
    /// The array itself.
    pub cdf: Option<Expr>,
    /// A variable that chooses in it, and its value.
    pub context: Option<(String, Expr)>,
    /// The element whose variables it has, too.
    pub like: Option<String>,
    /// Whether the cases under it say what the array is.
    pub is_choice: bool,
}

/// Before steps that compute something.
const BELOW: &str = "is? computed|derived|obtained by|as|from the? following? follows? table? :";

/// Read a paragraph about the probabilities of a symbol, all of it.
pub fn probabilities(signs: &[Sign], phrases: &Phrases) -> Result<Probabilities> {
    let mut own = Probabilities::default();
    let mut reader = Reader { signs, at: 0, phrases };
    let read = reader.probabilities(&mut own);
    ensure!(
        read.is_some() && reader.at == signs.len(),
        "it goes on with `{}`",
        reader.next().unwrap_or("the end")
    );
    Ok(own)
}

impl Reader<'_> {
    fn probabilities(&mut self, own: &mut Probabilities) -> Option<()> {
        if self.takes("**").is_some() {
            self.at += 1;
            self.takes("** :")?;
        }
        // The variables are computed below.
        let is_below = self.attempt(|own| {
            own.one_of(&["The variable", "where the? variable?", "or"])?;
            if !own.is("computed") {
                own.at += 1;
            }
            own.takes(BELOW)
        });
        if is_below.is_some() {
            return Some(());
        }
        // A function that the code below defines, or one that is known: nothing is computed there.
        if self.takes("where|and").is_some() {
            let known = "defined|same|specified|function|functions";
            (self.at..self.signs.len()).find(|&at| self.is_at(at, known))?;
            self.at = self.signs.len();
            return Some(());
        }
        self.takes("The|the cdf")?;
        if self.takes("for").is_some() {
            self.at += 1;
        }
        if self.takes("to return").is_some() {
            // The steps below make an array of this name.
            self.is_at(self.signs.len().checked_sub(3)?, "as follows :").then_some(())?;
            self.at = self.signs.len();
            own.cdf = Some(Expr::Name("cdf".into()));
            return Some(());
        }
        if self.takes("is derived as follows :").is_some() {
            own.is_choice = true;
            return Some(());
        }
        if self.takes("depends on the value of").is_some() {
            // Its cases stand behind what is computed here.
            self.at = self.signs.len();
            return self.is_at(self.at - 1, ":").then_some(());
        }
        if self.takes("depends on the? variable?").is_some() {
            // A table has the array for each value of the variable.
            self.at += 1;
            self.takes(", as follows :")?;
            own.is_choice = true;
            return Some(());
        }
        self.takes("is given by")?;
        own.cdf = Some(self.expression()?);
        if self.takes(".").is_some() {
            return Some(());
        }
        self.takes(",? where the? variable?")?;
        let Expr::Name(name) = self.expression()? else { return None };
        if self.takes(BELOW).is_some() {
            return Some(());
        }
        if self.is("and") {
            // Two that are explained, and computed below.
            self.at = self.signs.len();
            return self.is_at(self.at - 3, "computed as :").then_some(());
        }
        self.takes("is computed as")?;
        if self.takes_named(LIKE).or_else(|| self.takes("for")).is_some() {
            own.like = Some(self.next()?.to_string());
            self.at += 1;
        } else {
            own.context = Some((name, self.expression()?));
        }
        self.takes(".").map(|_| ())
    }
}
