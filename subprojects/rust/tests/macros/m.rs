//! The procedural macros that the examples of the Reference and the FLS use (macro.proc): `"with":["m"]` in an example gives it this crate. Each says by the name of a struct what it got, so that a program can ask for
//! that by a type: `m::count!(a b c)` writes `struct N3;`.

extern crate proc_macro;
use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

/// Names of structs for what there is to say of tokens, so that a program can ask for them by their types.
fn named(name: String) -> TokenStream {
    format!("struct {name};").parse().unwrap()
}

/// Writes what it got.
#[proc_macro]
pub fn same(x: TokenStream) -> TokenStream {
    x
}

/// Writes nothing.
#[proc_macro]
pub fn none(_: TokenStream) -> TokenStream {
    TokenStream::new()
}

/// Writes `struct N<how many trees it got>;`.
#[proc_macro]
pub fn count(x: TokenStream) -> TokenStream {
    named(format!("N{}", x.into_iter().count()))
}

/// Writes `struct K…;` with a sign for each tree: `g` a group, `o` one without delimiters, `i` an identifier, `l` a literal, `a` a sign that stands alone and `j` one that is joined with the next.
#[proc_macro]
pub fn kinds(x: TokenStream) -> TokenStream {
    let of = |one: TokenTree| match one {
        TokenTree::Group(own) if own.delimiter() == Delimiter::None => 'o',
        TokenTree::Group(_) => 'g',
        TokenTree::Ident(_) => 'i',
        TokenTree::Literal(_) => 'l',
        TokenTree::Punct(own) if own.spacing() == Spacing::Joint => 'j',
        TokenTree::Punct(_) => 'a',
    };
    named(format!("K{}", x.into_iter().map(of).collect::<String>()))
}

#[proc_macro]
pub fn panics(_: TokenStream) -> TokenStream {
    panic!("no")
}

#[proc_macro]
pub fn reports(_: TokenStream) -> TokenStream {
    "::core::compile_error!(\"no\");".parse().unwrap()
}

/// Writes the characters `+` and `=`, joined: `same` gets them from a program only as one.
#[proc_macro]
pub fn joined(_: TokenStream) -> TokenStream {
    let of = |sign, spacing| TokenTree::from(Punct::new(sign, spacing));
    let mut all = "fn plus(mut x: u8) -> u8".parse::<TokenStream>().unwrap();
    let inside = [TokenTree::from(Ident::new("x", Span::call_site())), of('+', Spacing::Joint), of('=', Spacing::Alone), Literal::u8_unsuffixed(1).into(), of(';', Spacing::Alone), Ident::new("x", Span::call_site()).into()];
    all.extend([TokenTree::from(Group::new(Delimiter::Brace, inside.into_iter().collect()))]);
    all
}

/// Writes `static L: &'static str = "";`, with the lifetime as a quote and a name.
#[proc_macro]
pub fn lifetime(_: TokenStream) -> TokenStream {
    let mut all = "static L: &".parse::<TokenStream>().unwrap();
    all.extend([TokenTree::from(Punct::new('\'', Spacing::Joint)), Ident::new("static", Span::call_site()).into(), Ident::new("str", Span::call_site()).into()]);
    all.extend("= \"\";".parse::<TokenStream>().unwrap());
    all
}

/// Writes `const M: i8 = -1;`, with `-1` as one literal.
#[proc_macro]
pub fn minus(_: TokenStream) -> TokenStream {
    let mut all = "const M: i8 =".parse::<TokenStream>().unwrap();
    all.extend([TokenTree::from(Literal::i8_unsuffixed(-1)), Punct::new(';', Spacing::Alone).into()]);
    all
}

/// Derives `struct Derived;`, and has the attributes `help` and `allow`.
#[proc_macro_derive(Adds, attributes(help, non_exhaustive))]
pub fn adds(_: TokenStream) -> TokenStream {
    named("Derived".into())
}

/// Derives `struct D<how many trees the item has>;`.
#[proc_macro_derive(Counts)]
pub fn counts(x: TokenStream) -> TokenStream {
    named(format!("D{}", x.into_iter().count()))
}

#[proc_macro_derive(Nothing)]
pub fn nothing(_: TokenStream) -> TokenStream {
    TokenStream::new()
}

#[proc_macro_derive(Writes1)]
pub fn writes_1(_: TokenStream) -> TokenStream {
    "1".parse().unwrap()
}

/// Leaves the item as it is.
#[proc_macro_attribute]
pub fn keep(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// Takes the item away.
#[proc_macro_attribute]
pub fn drop(_: TokenStream, _: TokenStream) -> TokenStream {
    TokenStream::new()
}

/// Writes `struct A<how many trees its input has>;` and `struct I<how many trees the item has>;` in the place of the item.
#[proc_macro_attribute]
pub fn sizes(own: TokenStream, item: TokenStream) -> TokenStream {
    let mut all = named(format!("A{}", own.into_iter().count()));
    all.extend(named(format!("I{}", item.into_iter().count())));
    all
}

/// Derives nothing, and has the same helper attributes as `Adds`.
#[proc_macro_derive(Helps, attributes(help, non_exhaustive))]
pub fn helps(_: TokenStream) -> TokenStream {
    TokenStream::new()
}
