//! What the words in the Reference's productions mean (spec 073 FR7). There are few of them, and one that is not here stops the generator.

/// The meaning of words behind a part of a production.
pub struct Phrase {
    /// The condition, a constructor of `Rust.Grammar.Condition`; none where the words say what follows.
    pub that: Option<&'static str>,
    /// What it is about: productions by their names, and signs between backticks.
    pub these: &'static [&'static str],
}

/// The signs that the table of `lex.token.delim` calls delimiters.
macro_rules! delimiters {
    ($($more:literal),*) => { &["`{`", "`}`", "`[`", "`]`", "`(`", "`)`" $(, $more)*] };
}

/// The words as they stand in the text, and what they mean.
const SUFFIXES: [(&str, Phrase); 14] = [
    ("immediately followed by LF", Phrase { that: None, these: &["LF"] }),
    // "… see lex.token.literal.char-escape.unicode", says its footnote.
    ("valid hex char value", Phrase { that: Some(".scalarValue"), these: &[] }),
    (
        "except a [strict][lex.keywords.strict] or [reserved][lex.keywords.reserved] keyword",
        Phrase { that: Some(".noKeyword"), these: &["STRICT_KEYWORDS", "RESERVED_KEYWORDS"] },
    ),
    (
        "except `b` or `c` or `r` or `br` or `cr`",
        Phrase { that: EXCEPT, these: &["`b`", "`c`", "`r`", "`br`", "`cr`"] },
    ),
    ("except `b`", Phrase { that: EXCEPT, these: &["`b`"] }),
    ("except `r` or `br` or `cr`", Phrase { that: EXCEPT, these: &["`r`", "`br`", "`cr`"] }),
    ("except `r`", Phrase { that: EXCEPT, these: &["`r`"] }),
    ("except `crate`", Phrase { that: EXCEPT, these: &["`crate`"] }),
    ("except `$` and [delimiters][lex.token.delim]", Phrase { that: EXCEPT, these: delimiters!("`$`") }),
    ("except [delimiters][lex.token.delim]", Phrase { that: EXCEPT, these: delimiters!() }),
    (
        "except [delimiters][lex.token.delim] and [MacroRepOp]",
        Phrase { that: EXCEPT, these: delimiters!("MacroRepOp") },
    ),
    ("except [StructExpression]", Phrase { that: EXCEPT, these: &["StructExpression"] }),
    ("except [ExcludedConditions]", Phrase { that: EXCEPT, these: &["ExcludedConditions"] }),
    ("except [ExcludedMatchConditions]", Phrase { that: EXCEPT, these: &["ExcludedMatchConditions"] }),
];

/// Two conditions in one: what was matched is no such expression, and its last sign is none of these.
const OR_ENDS: (&str, Phrase) = (
    "except [LazyBooleanExpression] or end with a `}`",
    Phrase { that: Some(".exceptOrEndsInBrace"), these: &["LazyBooleanExpression"] },
);

const EXCEPT: Option<&str> = Some(".except");

pub fn suffix(words: &str) -> Option<&'static Phrase> {
    SUFFIXES.iter().chain([&OR_ENDS]).find(|(own, _)| *own == words).map(|(_, phrase)| phrase)
}

/// `<…>`: words that say what matches.
pub fn words(words: &str) -> Option<&'static str> {
    let name = words.strip_prefix('`')?.strip_suffix("` defined by Unicode")?;
    property(name)
}

/// A property of characters by Unicode's name for it, which the FLS has in its productions as it stands.
pub fn property(name: &str) -> Option<&'static str> {
    match name {
        "XID_Start" => Some(".xidStart"),
        "XID_Continue" => Some(".xidContinue"),
        _ => None,
    }
}

/// The names that the FLS gives to what it says in words: how the words begin up to where nothing more is said, and their term. What is no list of signs here comes from
/// the tables that the words name.
const IN_WORDS: [(&str, &str, &str); 18] = [
    (
        "AsciiCharacter",
        "An `AsciiCharacter` is any Unicode character in the range 0x00 - 0x7F, both inclusive.",
        "range '\\x00' '\\x7f'",
    ),
    (
        "ByteCharacter",
        "A `ByteCharacter` is any character in category `AsciiCharacter` except characters 0x09 (horizontal tabulation), 0x0A (new line), 0x0D (carriage return), 0x27 (apostrophe), and 0x5C (reverse solidus).",
        "such (name .AsciiCharacter) .except [range '\\t' '\\t', range '\\n' '\\n', range '\\r' '\\r', range '\\'' '\\'', range '\\\\' '\\\\']",
    ),
    (
        "CharacterLiteralCharacter",
        "A `CharacterLiteralCharacter` is any Unicode character except characters 0x09 (horizontal tabulation), 0x0A (new line), 0x0D (carriage return), 0x27 (apostrophe), and 0x5c (reverse solidus).",
        "except (choice [range '\\t' '\\t', range '\\n' '\\n', range '\\r' '\\r', range '\\'' '\\'', range '\\\\' '\\\\'])",
    ),
    (
        "Feature",
        "A `Feature` is any of the strings listed in Feature column in any of the tables in the sub-sections below.",
        FEATURES,
    ),
    (
        "MacroMatchToken",
        "A `MacroMatchToken` is any lexical element in category `LexicalElement`, except punctuation `$` and category `Delimiter`.",
        "such (name .LexicalElement) .except [text \"$\", name .Delimiter]",
    ),
    (
        "MacroRepetitionSeparator",
        "A `MacroRepetitionSeparator` is any lexical element in category `LexicalElement`, except punctuation `+`, `*`, `?`, and category `Delimiter`.",
        "such (name .LexicalElement) .except [text \"+\", text \"*\", text \"?\", name .Delimiter]",
    ),
    (
        "MatchArmGuardConditionOperand",
        "A `MatchArmGuardConditionOperand` is any expression in category `Expression`, except expressions in categories `AssignmentExpression`, `CompoundAssignmentExpression`, `LazyBooleanExpression`, `RangeFromExpression`, `RangeFromToExpression`, and `RangeInclusiveExpression`.",
        NO_CHAIN,
    ),
    (
        "MatchArmGuardScrutinee",
        "A `MatchArmGuardScrutinee` is any expression in category `Expression`, except expressions in categories `AssignmentExpression`, `CompoundAssignmentExpression`, `LazyBooleanExpression`, `RangeFromExpression`, `RangeFromToExpression`, and `RangeInclusiveExpression`.",
        NO_CHAIN,
    ),
    (
        "NonDelimitedToken",
        "A `NonDelimitedToken` is any lexical element in category `LexicalElement`, except category `Delimiter`.",
        "such (name .LexicalElement) .except [name .Delimiter]",
    ),
    (
        "RawIdentifierKeyword",
        "A `RawIdentifierKeyword` is any keyword in category `Keyword`, except `crate`, `self`, `Self`, and `super`.",
        "such (name .Keyword) .except [text \"crate\", text \"self\", text \"Self\", text \"super\"]",
    ),
    (
        "SimpleByteStringCharacter",
        "A `SimpleByteStringCharacter` is any character in category `AsciiCharacter` except characters 0x0D (carriage return), 0x22 (quotation mark), and 0x5C (reverse solidus).",
        "such (name .AsciiCharacter) .except [range '\\r' '\\r', range '\"' '\"', range '\\\\' '\\\\']",
    ),
    (
        "SimpleStringCharacter",
        "A `SimpleStringCharacter` is any Unicode character except characters 0x0D (carriage return), 0x22 (quotation mark), and 0x5C (reverse solidus).",
        "except (choice [range '\\r' '\\r', range '\"' '\"', range '\\\\' '\\\\'])",
    ),
    (
        "StringContinuation",
        "`StringContinuation` is the character sequence 0x5C 0x0A (reverse solidus, new line), followed by the maximal sequence consisting of any of the following characters: 0x09 (horizontal tabulation), 0x0A (new line), 0x0D (carriage return), or 0x20 (space).",
        "seq [text \"\\\\\\n\", any (choice [range '\\t' '\\t', range '\\n' '\\n', range '\\r' '\\r', range ' ' ' '])]",
    ),
    (
        "SubjectExpression",
        "A `SubjectExpression` is any expression in category `Expression`, except `StructExpression`.",
        "such (name .Expression) .except [name .StructExpression]",
    ),
    (
        "SubjectLetExpression",
        "A `SubjectLetExpression` is any expression in category `SubjectExpression`, except `LazyBooleanExpression`.",
        "such (name .SubjectExpression) .except [name .LazyBooleanExpression]",
    ),
    (
        "UnicodeEscape",
        "A `UnicodeEscape` starts with a `\\u{` literal, followed by 1 to 6 instances of a `HexadecimalDigit`, inclusive, each of which may be followed by any number of characters 0x5F (low line), followed by a `}` character. It can represent any Unicode codepoint between U+00000 and U+10FFFF, inclusive, except Unicode surrogate codepoints, which exist between the range of U+D800 and U+DFFF, inclusive.",
        "seq [text \"\\\\u{\", such (times (seq [name .HexadecimalDigit, any (text \"_\")]) 1 (some 6)) .scalarValue [], text \"}\"]",
    ),
    ("XID_Continue", XID, "property .xidContinue"),
    ("XID_Start", XID, "property .xidStart"),
];

/// Stands for a term that the tables give.
pub const FEATURES: &str = "";

const XID: &str = "`XID_Start` and `XID_Continue` are defined in Unicode Standard Annex #31.";

const NO_CHAIN: &str = "such (name .Expression) .except [name .AssignmentExpression, name .CompoundAssignmentExpression, name .LazyBooleanExpression, name .RangeFromExpression, name .RangeFromToExpression, name .RangeInclusiveExpression]";

/// The term of a name that these words of the FLS define.
pub fn in_words(name: &str, words: &str) -> Option<&'static str> {
    IN_WORDS.iter().find(|(own, says, _)| *own == name && *says == words).map(|(_, _, term)| *term)
}
