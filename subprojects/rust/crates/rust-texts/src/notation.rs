//! What both grammars of Rust are made of (spec 073 FR7): productions, each with what it says. The Reference writes them in one way (`grammar`) and the
//! FLS in another (`syntax`), and both are read into this.

/// A production, with what stands in front of it in its block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Production {
    /// Empty lines and comments in front of it.
    pub before: String,
    /// `@root`: nothing refers to it.
    pub is_root: bool,
    pub name: String,
    pub body: Choice,
}

/// `A | B`: what one of several ways says, the first that matches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Choice(pub Vec<Way>);

/// One way: what comes one behind the other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Way {
    pub items: Vec<Item>,
    /// The spaces behind the last one.
    pub after: String,
}

/// A part of a way, with the spaces in front of it, which can have a line break.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub before: String,
    pub is: Is,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Is {
    /// `^`: what comes behind it has to match, and no other way is tried any more.
    Cut,
    /// `// …` up to the end of the line.
    Comment(String),
    Piece(Piece),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    /// `!A`: that A doesn't come next, which takes nothing.
    pub is_not_next: bool,
    pub what: What,
    pub times: Times,
    /// ` _except [StructExpression]_`: words that say more about it.
    pub suffix: Option<String>,
    /// `[^extern-safe]`
    pub note: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum What {
    /// `U+0060`
    Code(u32, String),
    /// Another production.
    Name(String),
    /// Signs between backticks.
    Text(String),
    Set(Vec<Member>),
    /// `<any character>`: words that say what matches.
    Words(String),
    Group(Choice),
    /// `~[…]`, `~A`: one character that this is not.
    Except(Box<What>),
}

/// What is between the brackets of a set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Member {
    Range(End, End),
    One(String),
    Name(String),
    Spaces(String),
}

/// An end of a range.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Sign(char),
    /// The number of a character.
    Code(u32, String),
    /// A number in decimal digits, which only the FLS has, for registers.
    Number(u32, String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Times {
    Once,
    Optional,
    Any,
    Some,
    /// `{n:1..=255}`: how often, by the name that is given to it.
    Range {
        name: Option<String>,
        from: Option<u32>,
        to: Option<u32>,
        has_last: bool,
    },
    /// `{n}`: as often as what has this name.
    As(String),
}

impl Production {
    /// The productions that it refers to, in their order.
    pub fn names(&self) -> Vec<&str> {
        let mut found = Vec::new();
        self.body.names(&mut found);
        found
    }
}

impl Choice {
    fn names<'a>(&'a self, found: &mut Vec<&'a str>) {
        for item in self.0.iter().flat_map(|way| &way.items) {
            if let Is::Piece(piece) = &item.is {
                piece.what.names(found);
            }
        }
    }
}

impl What {
    fn names<'a>(&'a self, found: &mut Vec<&'a str>) {
        let members = match self {
            What::Name(name) => return found.push(name),
            What::Group(inside) => return inside.names(found),
            What::Except(inside) => return inside.names(found),
            What::Set(members) => members,
            What::Code(..) | What::Text(_) | What::Words(_) => return,
        };
        found.extend(members.iter().filter_map(|member| match member {
            Member::Name(name) => Some(name.as_str()),
            _ => None,
        }));
    }
}
