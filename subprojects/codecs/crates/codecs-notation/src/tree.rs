//! What a piece of notation says: expressions, statements, functions and tables. A tree has everything that the text writes but the
//! spaces, parentheses too, so that `signs` gives the signs of the piece again.

/// An expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// A number as the text writes it: `7`, `0x7f`, `0b1101_0010`.
    Number(String),
    Name(String),
    /// `a[ i ]`
    At(Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    /// `( a )`
    Paren(Box<Expr>),
    /// `-a`, `!a`, `~a`
    Before(String, Box<Expr>),
    Between(String, Box<Expr>, Box<Expr>),
    /// `a++`, `a--`
    After(Box<Expr>, String),
    /// `a ? b : c`
    Choice(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `{ a, b }`, and whether a comma is behind the last one
    List(Vec<Expr>, bool),
    /// `a = b` in the middle of another expression
    Set(Box<Expr>, Box<Expr>),
    /// Whether something has been written there: words say it, and no code does.
    There(Box<Expr>),
    /// An array that has this value in all of its places, however many these are. Only words say it.
    Every(Box<Expr>),
    /// What is made of a sentence, with the place of that: `8.3.1/7`. It is only there while a program is put together (`Stmt::placed`), and in no Lean.
    Of(String, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// A syntax element is read here: `@name[ i ]`, and its descriptor `f(1)`. One element of AV1 has none.
    Read(Expr, Option<Expr>),
    /// `a = b`, `a += b`
    Set(Expr, String, Expr),
    /// A call, or `a++`.
    Do(Expr),
    Block(Vec<Stmt>),
    If(Expr, Box<Stmt>, Option<Box<Stmt>>),
    While(Expr, Box<Stmt>),
    DoWhile(Box<Stmt>, Expr),
    For(Option<Box<Stmt>>, Expr, Option<Box<Stmt>>, Box<Stmt>),
    Return(Option<Expr>),
    Break,
    /// Words invoke a process: by its name, with its inputs in their order.
    Invoke(String, Vec<Expr>, Vec<Output>),
    /// What the text requires of a stream.
    Require(Expr),
    /// What was written there is there no longer.
    Forget(Expr),
    /// The first becomes what the second is, and nothing when that is nothing.
    Copy(Expr, Expr),
    /// What another place of the text says is done here: `6.8.2/38`.
    Said(String, Vec<Stmt>),
}

/// Where an output of a process goes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    /// What the process calls it; nothing when it gives back a value.
    pub name: Option<String>,
    pub to: Expr,
    /// Whether only what the process wrote is replaced there.
    pub merged: bool,
}

/// A function with its steps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub parameters: Vec<String>,
    pub body: Vec<Stmt>,
}

/// What stands on its own in a piece.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Function(Function),
    /// `name[ a ][ b ] = { … }`: a table with its sizes.
    Table(String, Vec<Expr>, Expr),
    /// A step of the process that the piece belongs to.
    Step(Stmt),
    /// A value that the words around it speak of.
    Value(Expr),
}

type Signs = Vec<String>;

fn put(out: &mut Signs, sign: &str) {
    out.push(sign.to_string());
}

/// `a, b`
fn listed(out: &mut Signs, all: &[Expr]) {
    for (at, one) in all.iter().enumerate() {
        if at > 0 {
            put(out, ",");
        }
        one.signs(out);
    }
}

impl Expr {
    pub fn signs(&self, out: &mut Signs) {
        match self {
            Expr::Number(own) | Expr::Name(own) => put(out, own),
            Expr::At(array, index) => {
                array.signs(out);
                put(out, "[");
                index.signs(out);
                put(out, "]");
            }
            Expr::Call(name, arguments) => {
                put(out, name);
                put(out, "(");
                listed(out, arguments);
                put(out, ")");
            }
            Expr::Paren(inside) => {
                put(out, "(");
                inside.signs(out);
                put(out, ")");
            }
            Expr::Before(mark, own) => {
                put(out, mark);
                own.signs(out);
            }
            Expr::Between(mark, left, right) => {
                left.signs(out);
                put(out, mark);
                right.signs(out);
            }
            Expr::After(own, mark) => {
                own.signs(out);
                put(out, mark);
            }
            Expr::Choice(condition, yes, no) => {
                condition.signs(out);
                put(out, "?");
                yes.signs(out);
                put(out, ":");
                no.signs(out);
            }
            Expr::List(all, comma) => {
                put(out, "{");
                listed(out, all);
                if *comma {
                    put(out, ",");
                }
                put(out, "}");
            }
            Expr::Set(to, from) => {
                to.signs(out);
                put(out, "=");
                from.signs(out);
            }
            Expr::Of(_, own) => own.signs(out),
            Expr::There(own) => {
                put(out, "there");
                own.signs(out);
            }
            Expr::Every(own) => {
                put(out, "every");
                own.signs(out);
            }
        }
    }

    /// The name that this is, or that it is a part of: `a` of `a[ 1 ][ 2 ]`.
    pub fn base(&self) -> Option<&str> {
        match self {
            Expr::Name(name) => Some(name),
            Expr::At(array, _) => array.base(),
            Expr::Of(_, own) => own.base(),
            _ => None,
        }
    }

    /// `Ceil( a ÷ b )`, a quotient that is rounded up, in whole numbers: `( a + b - 1 ) / b`. That is right for an `a` that is not below 0 and a `b` above 0, and whoever has a text
    /// with such a quotient has to say so: `at_least_1` of its `Spec` has these names.
    pub fn round_up(&mut self, at_least_1: &[&str]) {
        let is_known = |own: &Expr| matches!(own, Expr::Name(name) if at_least_1.contains(&&**name));
        if let Expr::Call(name, all) = self
            && name == "Ceil"
            && let [Expr::Between(mark, a, b)] = &all[..]
            && mark == "÷"
            && is_known(a)
            && is_known(b)
        {
            let more = Expr::Between("+".into(), a.clone(), b.clone());
            let more = Expr::Between("-".into(), Box::new(more), Box::new(Expr::Number("1".into())));
            *self = Expr::Between("/".into(), Box::new(Expr::Paren(Box::new(more))), b.clone());
        }
        match self {
            Expr::Number(_) | Expr::Name(_) => {}
            Expr::Of(_, a) => a.round_up(at_least_1),
            Expr::Paren(a) | Expr::Before(_, a) | Expr::After(a, _) | Expr::There(a) | Expr::Every(a) => {
                a.round_up(at_least_1)
            }
            Expr::At(a, b) | Expr::Between(_, a, b) | Expr::Set(a, b) => {
                [a, b].into_iter().for_each(|one| one.round_up(at_least_1));
            }
            Expr::Choice(a, b, c) => [a, b, c].into_iter().for_each(|one| one.round_up(at_least_1)),
            Expr::Call(_, all) | Expr::List(all, _) => {
                all.iter_mut().for_each(|own| own.round_up(at_least_1))
            }
        }
    }

    /// Put another expression in the place of each name for which there is one. The name of an array stays.
    pub fn rename(&mut self, to: &dyn Fn(&str) -> Option<Expr>) {
        match self {
            Expr::Name(name) => {
                if let Some(other) = to(name) {
                    *self = other;
                }
            }
            Expr::Number(_) => {}
            Expr::At(array, index) => {
                if !matches!(&**array, Expr::Name(_)) {
                    array.rename(to);
                }
                index.rename(to);
            }
            Expr::Of(_, a) => a.rename(to),
            Expr::Paren(a) | Expr::Before(_, a) | Expr::After(a, _) | Expr::There(a) | Expr::Every(a) => {
                a.rename(to)
            }
            Expr::Between(_, a, b) | Expr::Set(a, b) => [a, b].into_iter().for_each(|one| one.rename(to)),
            Expr::Choice(a, b, c) => [a, b, c].into_iter().for_each(|one| one.rename(to)),
            Expr::Call(_, all) | Expr::List(all, _) => all.iter_mut().for_each(|one| one.rename(to)),
        }
    }

    /// Change this expression and those in it, each before what it has then.
    pub fn each(&mut self, how: &mut dyn FnMut(&mut Expr)) {
        how(self);
        match self {
            Expr::Number(_) | Expr::Name(_) => {}
            Expr::Of(_, a) => a.each(how),
            Expr::Paren(a) | Expr::Before(_, a) | Expr::After(a, _) | Expr::There(a) | Expr::Every(a) => {
                a.each(how);
            }
            Expr::At(a, b) | Expr::Between(_, a, b) | Expr::Set(a, b) => {
                [a, b].into_iter().for_each(|one| one.each(how));
            }
            Expr::Choice(a, b, c) => [a, b, c].into_iter().for_each(|one| one.each(how)),
            Expr::Call(_, all) | Expr::List(all, _) => all.iter_mut().for_each(|one| one.each(how)),
        }
    }

    /// Call `look` with this expression and with every one in it.
    pub fn walk<'a>(&'a self, look: &mut dyn FnMut(&'a Expr)) {
        look(self);
        match self {
            Expr::Number(_) | Expr::Name(_) => {}
            Expr::Of(_, a) => a.walk(look),
            Expr::Paren(a) | Expr::Before(_, a) | Expr::After(a, _) | Expr::There(a) | Expr::Every(a) => {
                a.walk(look);
            }
            Expr::At(a, b) | Expr::Between(_, a, b) | Expr::Set(a, b) => {
                [a, b].into_iter().for_each(|one| one.walk(look));
            }
            Expr::Choice(a, b, c) => [a, b, c].into_iter().for_each(|one| one.walk(look)),
            Expr::Call(_, all) | Expr::List(all, _) => all.iter().for_each(|one| one.walk(look)),
        }
    }
}

impl Expr {
    pub fn place(&self) -> Option<&str> {
        match self {
            Expr::Of(place, _) => Some(place.split_once(OTHERS).map_or(place, |(own, _)| own)),
            _ => None,
        }
    }

    /// Say which sentence it is made of, when nothing says so yet.
    fn placed(&mut self, place: &str) {
        if !matches!(self, Expr::Of(..)) {
            let own = std::mem::replace(self, Expr::Number(String::new()));
            *self = Expr::Of(place.to_string(), Box::new(own));
        }
    }

    /// The same in a condition, whose parts can be sentences of their own.
    pub fn condition_placed(mut self, place: &str) -> Expr {
        self.placed(place);
        self
    }

    fn plain(&mut self) {
        while let Expr::Of(_, own) = self {
            *self = std::mem::replace(&mut **own, Expr::Number(String::new()));
        }
    }
}

/// What stands between the name of a process and the place of the sentence that invokes it.
const OF: &str = " of ";

/// What stands between the sentence with the condition of a case and the one with all others.
const OTHERS: &str = " otherwise ";

impl Stmt {
    /// The name of the process that is invoked, and the sentence that does it when that is known.
    pub fn invoked(name: &str) -> (&str, Option<&str>) {
        name.split_once(OF).map_or((name, None), |(name, place)| (name, Some(place)))
    }

    /// Say of each statement in it which sentence it is made of, `8.3.1/7`, where nothing says so yet. Its first expression has the place, and with a process its name. What has
    /// none says nothing of itself: a syntax element that is read, a list of steps.
    pub fn placed(&mut self, place: &str) {
        self.each(&mut |own| match own {
            // What stands for steps that are not there yet, or for a sentence that is not read.
            Stmt::Do(Expr::Call(name, _))
                if ["steps", "items", "behind"].contains(&&**name) || name.starts_with("section ") => {}
            // Two conditions stand in one place: that of the case, and that of all others when these are no case of their own.
            Stmt::If(own, _, no) => {
                own.placed(place);
                if matches!(no.as_deref(), Some(other) if !matches!(other, Stmt::If(..)))
                    && let Expr::Of(is, _) = own
                    && !is.contains(OTHERS)
                {
                    *is = format!("{is}{OTHERS}{place}");
                }
            }
            Stmt::Set(_, _, own)
            | Stmt::Do(own)
            | Stmt::While(own, _)
            | Stmt::DoWhile(_, own)
            | Stmt::For(_, own, ..)
            | Stmt::Return(Some(own))
            | Stmt::Require(own)
            | Stmt::Forget(own)
            | Stmt::Copy(_, own) => own.placed(place),
            Stmt::Read(_, how) => how.iter_mut().for_each(|own| own.placed(place)),
            Stmt::Invoke(name, ..) => {
                if Stmt::invoked(name).1.is_none() {
                    *name = format!("{name}{OF}{place}");
                }
            }
            Stmt::Block(_) | Stmt::Return(None) | Stmt::Break | Stmt::Said(..) => {}
        });
    }

    /// The same without any place, as it is written in Lean.
    pub fn plain(&mut self) {
        self.each(&mut |own| {
            if let Stmt::Invoke(name, ..) = own {
                *name = Stmt::invoked(name).0.to_string();
            }
        });
        self.change(&mut |own| own.each(&mut Expr::plain));
    }

    /// The sentence of all others, where a case has them without a condition.
    pub fn place_of_others(&self) -> Option<&str> {
        let Stmt::If(Expr::Of(own, _), ..) = self else { return None };
        own.split_once(OTHERS).map(|(_, others)| others)
    }

    /// The sentence that this statement is made of, and nothing of those in it.
    pub fn place(&self) -> Option<&str> {
        match self {
            Stmt::Invoke(name, ..) => Stmt::invoked(name).1,
            Stmt::Copy(_, own) => own.place(),
            Stmt::Set(_, _, own) => own.place(),
            Stmt::Read(_, how) => how.as_ref()?.place(),
            other => other.expressions().first().and_then(|own| own.place()),
        }
    }

    /// Change this statement and those in it, each before what it has then.
    pub fn each(&mut self, how: &mut dyn FnMut(&mut Stmt)) {
        how(self);
        match self {
            Stmt::Block(all) | Stmt::Said(_, all) => all.iter_mut().for_each(|own| own.each(how)),
            Stmt::If(_, yes, no) => {
                yes.each(how);
                no.iter_mut().for_each(|own| own.each(how));
            }
            Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(.., body) => body.each(how),
            _ => {}
        }
    }

    /// Change its expressions, and those of the statements in it.
    pub fn change(&mut self, how: &mut dyn FnMut(&mut Expr)) {
        match self {
            Stmt::Read(to, by) => {
                how(to);
                by.iter_mut().for_each(how);
            }
            Stmt::Set(a, _, b) | Stmt::Copy(a, b) => {
                how(a);
                how(b);
            }
            Stmt::Do(own) | Stmt::Require(own) | Stmt::Forget(own) => how(own),
            Stmt::Return(own) => own.iter_mut().for_each(how),
            Stmt::Break => {}
            Stmt::Block(all) | Stmt::Said(_, all) => all.iter_mut().for_each(|own| own.change(how)),
            Stmt::If(own, yes, no) => {
                how(own);
                yes.change(how);
                no.iter_mut().for_each(|own| own.change(how));
            }
            Stmt::While(own, body) | Stmt::DoWhile(body, own) => {
                how(own);
                body.change(how);
            }
            Stmt::For(first, own, next, body) => {
                first.iter_mut().for_each(|own| own.change(how));
                how(own);
                next.iter_mut().for_each(|own| own.change(how));
                body.change(how);
            }
            Stmt::Invoke(_, inputs, outputs) => {
                inputs.iter_mut().for_each(&mut *how);
                outputs.iter_mut().for_each(|own| how(&mut own.to));
            }
        }
    }

    pub fn signs(&self, out: &mut Signs) {
        match self {
            Stmt::Read(element, how) => {
                // The mark of a syntax element is a part of the sign of its name.
                let start = out.len();
                element.signs(out);
                out[start].insert(0, '@');
                if let Some(how) = how {
                    how.signs(out);
                }
            }
            Stmt::Set(to, mark, from) => {
                to.signs(out);
                put(out, mark);
                from.signs(out);
            }
            Stmt::Do(own) => own.signs(out),
            Stmt::Block(all) => block(out, all),
            Stmt::If(condition, yes, no) => {
                put(out, "if");
                asked(out, condition);
                yes.signs(out);
                if let Some(no) = no {
                    put(out, "else");
                    no.signs(out);
                }
            }
            Stmt::While(condition, body) => {
                put(out, "while");
                asked(out, condition);
                body.signs(out);
            }
            Stmt::DoWhile(body, condition) => {
                put(out, "do");
                body.signs(out);
                put(out, "while");
                asked(out, condition);
            }
            Stmt::For(first, condition, next, body) => {
                put(out, "for");
                put(out, "(");
                if let Some(first) = first {
                    first.signs(out);
                }
                put(out, ";");
                condition.signs(out);
                put(out, ";");
                if let Some(next) = next {
                    next.signs(out);
                }
                put(out, ")");
                body.signs(out);
            }
            Stmt::Return(value) => {
                put(out, "return");
                if let Some(value) = value {
                    value.signs(out);
                }
            }
            Stmt::Break => put(out, "break"),
            Stmt::Invoke(process, inputs, outputs) => {
                put(out, "invoke");
                put(out, process);
                put(out, "(");
                listed(out, inputs);
                put(out, ")");
                for own in outputs {
                    put(out, if own.merged { "+>" } else { "->" });
                    own.name.iter().for_each(|name| put(out, name));
                    put(out, ":");
                    own.to.signs(out);
                }
            }
            Stmt::Require(own) => {
                put(out, "require");
                own.signs(out);
            }
            Stmt::Forget(own) => {
                put(out, "forget");
                own.signs(out);
            }
            Stmt::Copy(to, from) => {
                put(out, "copy");
                to.signs(out);
                put(out, "=");
                from.signs(out);
            }
            Stmt::Said(place, all) => {
                put(out, "said");
                put(out, place);
                block(out, all);
            }
        }
    }

    /// Call `look` with this statement and with every one in it.
    pub fn walk<'a>(&'a self, look: &mut dyn FnMut(&'a Stmt)) {
        look(self);
        match self {
            Stmt::Read(..)
            | Stmt::Set(..)
            | Stmt::Do(_)
            | Stmt::Return(_)
            | Stmt::Break
            | Stmt::Invoke(..)
            | Stmt::Require(_)
            | Stmt::Forget(_)
            | Stmt::Copy(..) => {}
            Stmt::Block(all) | Stmt::Said(_, all) => all.iter().for_each(|one| one.walk(look)),
            Stmt::If(_, yes, no) => {
                yes.walk(look);
                no.iter().for_each(|one| one.walk(look));
            }
            Stmt::While(_, body) | Stmt::DoWhile(body, _) => body.walk(look),
            Stmt::For(first, _, next, body) => {
                first.iter().chain(next).for_each(|one| one.walk(look));
                body.walk(look);
            }
        }
    }

    /// The expressions of this statement itself, and none of a statement in it.
    pub fn expressions(&self) -> Vec<&Expr> {
        match self {
            Stmt::Read(element, how) => std::iter::once(element).chain(how).collect(),
            Stmt::Set(to, _, from) => vec![to, from],
            Stmt::Do(own) | Stmt::If(own, ..) | Stmt::While(own, _) | Stmt::DoWhile(_, own) => vec![own],
            Stmt::For(_, own, ..) => vec![own],
            Stmt::Return(value) => value.iter().collect(),
            Stmt::Invoke(_, inputs, outputs) => {
                inputs.iter().chain(outputs.iter().map(|own| &own.to)).collect()
            }
            Stmt::Require(own) | Stmt::Forget(own) => vec![own],
            Stmt::Copy(to, from) => vec![to, from],
            Stmt::Block(_) | Stmt::Said(..) | Stmt::Break => vec![],
        }
    }
}

/// `( condition )`
fn asked(out: &mut Signs, condition: &Expr) {
    put(out, "(");
    condition.signs(out);
    put(out, ")");
}

fn block(out: &mut Signs, all: &[Stmt]) {
    put(out, "{");
    all.iter().for_each(|one| one.signs(out));
    put(out, "}");
}

impl Function {
    pub fn signs(&self, out: &mut Signs) {
        put(out, &self.name);
        put(out, "(");
        for (at, parameter) in self.parameters.iter().enumerate() {
            if at > 0 {
                put(out, ",");
            }
            put(out, parameter);
        }
        put(out, ")");
        block(out, &self.body);
    }
}

impl Item {
    /// What it defines, if it does.
    pub fn name(&self) -> Option<&str> {
        match self {
            Item::Function(function) => Some(&function.name),
            Item::Table(name, ..) => Some(name),
            Item::Step(_) | Item::Value(_) => None,
        }
    }

    pub fn signs(&self, out: &mut Signs) {
        match self {
            Item::Function(function) => function.signs(out),
            Item::Table(name, sizes, values) => {
                put(out, name);
                for size in sizes {
                    put(out, "[");
                    size.signs(out);
                    put(out, "]");
                }
                put(out, "=");
                values.signs(out);
            }
            Item::Step(step) => step.signs(out),
            Item::Value(own) => own.signs(out),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::columns::expression;

    fn says(own: &Expr) -> String {
        let mut signs = Vec::new();
        own.signs(&mut signs);
        signs.concat()
    }

    /// spec 068 FR9, FR21: a quotient that is rounded up is made of whole numbers only where both of its numbers are known to be at least 1: below 0 the same signs give another number.
    #[test]
    fn quotients_are_rounded_up_where_that_is_right() {
        let of = |source: &str| {
            let mut own = expression(source, 1).unwrap();
            own.round_up(&["sheep", "barns"]);
            says(&own)
        };
        assert_eq!(of("Ceil( sheep ÷ barns ) + 1"), "(sheep+barns-1)/barns+1");
        assert_eq!(of("Wool[ Ceil( sheep ÷ barns ) ]"), "Wool[(sheep+barns-1)/barns]");
        for other in [
            "Ceil(sheep÷hay)",
            "Ceil(hay÷barns)",
            "Ceil((sheep-9)÷barns)",
            "Ceil(sheep)",
            "Floor(sheep÷barns)",
        ] {
            assert_eq!(of(other), other);
        }
    }

    /// spec 068 FR21: another expression takes the place of a name, but for the name of an array.
    #[test]
    fn names_are_other_expressions() {
        let mut own = expression("wool[ wool ] + ( wet ? wool : shear( hay, -wool ) )", 1).unwrap();
        own.rename(&|name| (name == "wool").then(|| Expr::Number("7".into())));
        assert_eq!(says(&own), "wool[7]+(wet?7:shear(hay,-7))");
    }
}
