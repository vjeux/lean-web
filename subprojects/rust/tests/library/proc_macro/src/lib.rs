//! What the crates of procedural macros in `tests/macros` use of `proc_macro`.

pub struct TokenStream(());
pub struct LexError(());
pub struct Span(());
pub enum Delimiter {
    Parenthesis,
    Brace,
    Bracket,
    None,
}
pub enum Spacing {
    Joint,
    Alone,
}
pub struct Group(());
pub struct Ident(());
pub struct Punct(());
pub struct Literal(());
pub enum TokenTree {
    Group(Group),
    Ident(Ident),
    Punct(Punct),
    Literal(Literal),
}
impl TokenStream {
    pub fn new() -> TokenStream {
        loop {}
    }
}
