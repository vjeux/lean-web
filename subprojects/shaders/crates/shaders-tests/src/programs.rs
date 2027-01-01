//! Modules of WGSL that nobody wrote (spec 067 FR11, FR15): each is a compute shader whose expressions have the types that they need, whose loops end, and that writes what it works out into three
//! buffers. Its functions and operators are those of `CALLS`, which a test holds to the declarations of the text.
//!
//! There are three families. `constants` are const-expressions, which can be errors: whoever compiles them has to find that out. `programs` have statements, functions, pointers and structures, and
//! read three buffers. `changed` are both with some of their tokens taken out, written twice, exchanged or replaced, so that most are no modules.

use numbers::Random;

/// How many numbers each of the six buffers has.
pub const COUNT: usize = 64;

/// The declarations of the buffers, before every module: three to read and three to write, for `f32`, `i32` and `u32`.
pub const BUFFERS: &str = "@group(0) @binding(0) var<storage, read> gf: array<f32, 64>;
@group(0) @binding(1) var<storage, read> gi: array<i32, 64>;
@group(0) @binding(2) var<storage, read> gu: array<u32, 64>;
@group(0) @binding(3) var<storage, read_write> rf: array<f32, 64>;
@group(0) @binding(4) var<storage, read_write> ri: array<i32, 64>;
@group(0) @binding(5) var<storage, read_write> ru: array<u32, 64>;
";

/// The functions and operators with their types: the name, what it gives, and what it takes. `T`, `F`, `J`, `K`, `S`, `G` and `A` are scalars or vectors of one kind and one width in a line: of any
/// number, of a floating point number, of `i32` or `u32`, of any integer, of a number with a sign, of `f32`, and of anything. `W` and `V` are the vectors among `T` and `F`, and `s` is a component of them.
/// `B`, `I` and `U` have the width of the others, `b`, `i`, `u` and `f` are scalars, and a digit in front is a width. Behind a point stands the member of the structure that is given.
const CALLS: &str = "abs T T
acos F F
acosh F F
all b B
any b B
asin F F
asinh F F
atan F F
atanh F F
atan2 F F F
ceil F F
clamp T T T T
cos F F
cosh F F
countLeadingZeros J J
countOneBits J J
countTrailingZeros J J
cross 3F 3F 3F
degrees F F
distance s F F
dot s W W
dot4U8Packed u u u
dot4I8Packed i u u
exp F F
exp2 F F
extractBits J J u u
faceForward V V V V
firstLeadingBit J J
firstTrailingBit J J
floor F F
fma F F F F
fract F F
frexp.fract G G
frexp.exp I G
insertBits J J J u u
inverseSqrt F F
ldexp G G I
length s F
log F F
log2 F F
max T T T
min T T T
mix F F F F
mix V V V s
modf.fract G G
modf.whole G G
normalize V V
pow F F F
quantizeToF16 G G
radians F F
reflect V V V
refract V V V s
reverseBits J J
round F F
saturate F F
select A A A b
select A A A B
sign S S
sin F F
sinh F F
smoothstep F F F F
sqrt F F
step F F F
tan F F
tanh F F
trunc F F
pack4x8snorm u 4f
pack4x8unorm u 4f
pack4xI8 u 4i
pack4xU8 u 4u
pack4xI8Clamp u 4i
pack4xU8Clamp u 4u
pack2x16snorm u 2f
pack2x16unorm u 2f
pack2x16float u 2f
unpack4x8snorm 4f u
unpack4x8unorm 4f u
unpack4xI8 4i u
unpack4xU8 4u u
unpack2x16snorm 2f u
unpack2x16unorm 2f u
unpack2x16float 2f u
+ T T T
+ W W s
+ W s W
- T T T
- W W s
- W s W
* T T T
* W W s
* W s W
/ T T T
/ W W s
/ W s W
% T T T
% W W s
% W s W
- S S
~ K K
! B B
& K K K
| K K K
^ K K K
& B B B
| B B B
&& b b b
|| b b b
<< K K U
>> K K U
== B A A
!= B A A
< B T T
<= B T T
> B T T
>= B T T";

/// The kinds of scalars. The last two are those of numbers without a type, which only const-expressions have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Bool,
    Int,
    Uint,
    Float,
    AbstractInt,
    AbstractFloat,
}
use Kind::{AbstractFloat, AbstractInt, Bool, Float, Int, Uint};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Type {
    /// A scalar, or a vector with more than one component.
    Vector(usize, Kind),
    /// Columns and rows, of `f32`.
    Matrix(usize, usize),
    Array(Box<Type>, usize),
    Struct(usize),
}

const fn one(kind: Kind) -> Type {
    Type::Vector(1, kind)
}

/// How something can be used that has a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum How {
    Constant,
    /// A `let`, or a parameter.
    Value,
    Variable,
    /// A pointer to a variable of a function.
    Pointer,
    /// The counter of a loop, which nothing else changes.
    Counter,
}

#[derive(Clone, Debug)]
struct Named {
    name: String,
    of: Type,
    how: How,
}

struct Function {
    name: String,
    /// Each with whether it is a pointer.
    parameters: Vec<(Type, bool)>,
    returns: Type,
}

/// What the letters of a line of `CALLS` stand for.
#[derive(Clone, Copy, Default)]
struct Bound {
    width: Option<usize>,
    kind: Option<Kind>,
}

/// Whether a letter can stand for a kind.
fn has(letter: char, kind: Kind) -> bool {
    match letter {
        'T' | 'W' => kind != Bool,
        'F' | 'V' => matches!(kind, Float | AbstractFloat),
        'J' => matches!(kind, Int | Uint),
        'K' => matches!(kind, Int | Uint | AbstractInt),
        'S' => !matches!(kind, Bool | Uint),
        'G' => kind == Float,
        _ => true,
    }
}

/// The kind of a letter that stands for one alone.
fn fixed(letter: char) -> Option<Kind> {
    Some(match letter {
        'B' | 'b' => Bool,
        'I' | 'i' => Int,
        'U' | 'u' => Uint,
        'f' => Float,
        _ => return None,
    })
}

/// A width in front, and a letter.
fn pattern(text: &str) -> (Option<usize>, char) {
    let letter = text.chars().next_back().unwrap_or('T');
    (text.strip_suffix(letter).and_then(|digits| digits.parse().ok()), letter)
}

/// A module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub family: &'static str,
    /// Without `BUFFERS`.
    pub code: String,
    /// Whether it is run where it is one.
    pub runs: bool,
}

struct Writer<'a> {
    random: &'a mut Random,
    out: String,
    structs: Vec<Vec<(String, Type)>>,
    functions: Vec<Function>,
    /// What has a name, the innermost scope last.
    scopes: Vec<Vec<Named>>,
    names: usize,
    /// Where the next result goes, in each of the three buffers.
    places: [usize; 3],
    /// How many loops are around this place.
    loops: usize,
    is_constant: bool,
    /// Whether a program has constants wherever it can, so that whoever compiles it may have to work out something that is an error.
    is_careless: bool,
    /// The variables in the memory of the workgroup, by their types: each constant that a variable begins with goes through one.
    passages: Vec<(String, Type)>,
    /// Whether it is for Firefox, which has numbers of its own for some shapes that have rows in docs/disagreements.md. They are left out, for nothing else in such a module would be seen.
    is_for_firefox: bool,
}

const LETTERS: [&str; 4] = ["x", "y", "z", "w"];

impl Writer<'_> {
    fn below(&mut self, n: usize) -> usize {
        self.random.below(n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    fn pick<'b, T: ?Sized>(&mut self, all: &[&'b T]) -> &'b T {
        all[self.below(all.len())]
    }

    fn name(&mut self, letter: char) -> String {
        self.names += 1;
        format!("{letter}{}", self.names)
    }

    fn line(&mut self, text: &str) {
        self.out.push_str(&"  ".repeat(self.scopes.len()));
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn declare(&mut self, name: String, of: Type, how: How) {
        self.scopes.last_mut().expect("there is a scope").push(Named { name, of, how });
    }

    // ## Types

    fn written(&self, of: &Type) -> String {
        match of {
            Type::Vector(width, kind) => {
                let scalar = match kind {
                    Bool => "bool",
                    Int | AbstractInt => "i32",
                    Uint => "u32",
                    Float | AbstractFloat => "f32",
                };
                if *width == 1 { scalar.to_string() } else { format!("vec{width}<{scalar}>") }
            }
            Type::Matrix(columns, rows) => format!("mat{columns}x{rows}<f32>"),
            Type::Array(of, count) => format!("array<{}, {count}>", self.written(of)),
            Type::Struct(i) => format!("S{i}"),
        }
    }

    /// The parts of a type, by what stands behind the name of a value.
    fn parts(&self, of: &Type) -> Vec<(String, Type)> {
        match of {
            Type::Vector(1, _) => Vec::new(),
            Type::Vector(width, kind) => {
                LETTERS[..*width].iter().map(|letter| (format!(".{letter}"), one(*kind))).collect()
            }
            Type::Matrix(columns, rows) => {
                (0..*columns).map(|i| (format!("[{i}]"), Type::Vector(*rows, Float))).collect()
            }
            Type::Array(of, count) => (0..*count).map(|i| (format!("[{i}]"), (**of).clone())).collect(),
            Type::Struct(i) => {
                self.structs[*i].iter().map(|(name, of)| (format!(".{name}"), of.clone())).collect()
            }
        }
    }

    fn scalar(&mut self) -> Type {
        let kind = [Bool, Int, Uint, Float, Float][self.below(5)];
        one(kind)
    }

    fn vector(&mut self) -> Type {
        let width = self.below(4) + 1;
        let kind = [Bool, Int, Uint, Float, Float][self.below(5)];
        Type::Vector(width, kind)
    }

    /// A type that a variable can have.
    fn any_type(&mut self) -> Type {
        match self.below(12) {
            0 => Type::Matrix(self.below(3) + 2, self.below(3) + 2),
            1 => Type::Array(Box::new(self.vector()), self.below(3) + 1),
            2 if !self.structs.is_empty() => Type::Struct(self.below(self.structs.len())),
            3..6 => self.scalar(),
            _ => self.vector(),
        }
    }

    // ## Expressions

    fn literal(&mut self, kind: Kind) -> String {
        const FLOATS: [&str; 19] = [
            "0.0",
            "1.0",
            "0.5",
            "2.0",
            "3.25",
            "0.1",
            "1e-3",
            "100.0",
            "7.75",
            "1e10",
            "0.9999999",
            "1.17549435e-38",
            "0x1p-126",
            "0x1.8p1",
            "3.4028234e38",
            "6.2831853",
            "1.5707963",
            "1e-10",
            "16777216.0",
        ];
        const INTS: [&str; 16] = [
            "0",
            "1",
            "2",
            "3",
            "4",
            "5",
            "7",
            "8",
            "16",
            "31",
            "33",
            "255",
            "0x7fff",
            "65536",
            "0x7fffffff",
            "1000000",
        ];
        let minus = if self.chance(25) { "-" } else { "" };
        match kind {
            Bool => self.pick(&["true", "false"]).to_string(),
            Uint => format!("{}u", self.pick(&INTS)),
            Int => format!("{minus}{}i", self.pick(&INTS)),
            AbstractInt => format!("{minus}{}", self.pick(&INTS)),
            Float => {
                let digits = self.pick(&FLOATS);
                format!("{minus}{digits}f")
            }
            AbstractFloat => format!("{minus}{}", self.pick(&FLOATS)),
        }
    }

    /// A number that no operation makes too large, and that nothing can't be divided by.
    fn small(&mut self, kind: Kind) -> String {
        const FLOATS: [&str; 6] = ["0.5", "1.0", "2.0", "3.25", "7.75", "0.1"];
        const INTS: [&str; 6] = ["1", "2", "3", "4", "5", "7"];
        match kind {
            Bool | AbstractInt | AbstractFloat => self.literal(kind),
            Uint => format!("{}u", self.pick(&INTS)),
            Int => format!("{}{}i", self.pick(&["", "", "-"]), self.pick(&INTS)),
            Float => format!("{}{}f", self.pick(&["", "", "-"]), self.pick(&FLOATS)),
        }
    }

    /// A small number, or a vector of them, or a constant that is one.
    fn small_of(&mut self, width: usize, kind: Kind) -> String {
        let of = Type::Vector(width, kind);
        let all: Vec<&Named> =
            self.scopes.iter().flatten().filter(|own| own.how == How::Constant && own.of == of).collect();
        if let Some(own) = all.last() {
            return own.name.clone();
        }
        if width == 1 {
            return self.small(kind);
        }
        let count = if self.chance(50) { 1 } else { width };
        let all: Vec<String> = (0..count).map(|_| self.small(kind)).collect();
        format!("{}({})", self.written(&of), all.join(", "))
    }

    /// A value of a type that only the run knows, so that no compiler has to work out what is made of it.
    fn known_late(&mut self, of: &Type) -> String {
        if self.is_careless && self.chance(60) {
            return self.plain(of);
        }
        let is_by_name = self.chance(60);
        if let Some(own) = if is_by_name { self.named(of, false) } else { None } {
            return own;
        }
        if let Type::Vector(1, kind) = of {
            return self.read(*kind).unwrap_or_else(|| self.literal(*kind));
        }
        let parts: Vec<Type> = self.parts(of).into_iter().map(|(_, of)| of).collect();
        let late = self.below(parts.len());
        let all: Vec<String> = parts
            .iter()
            .enumerate()
            .map(|(i, of)| match of {
                Type::Vector(width, kind) if i != late && self.chance(20) => self.small_of(*width, *kind),
                _ => self.known_late(of),
            })
            .collect();
        format!("{}({})", self.written(of), all.join(", "))
    }

    /// What something is made of or worked out from. In a program at most one of them is a constant.
    fn operands(&mut self, all: &[Type], depth: usize) -> Vec<String> {
        let constant = if all.len() > 1 && self.chance(30) { self.below(all.len()) } else { all.len() };
        all.iter()
            .enumerate()
            .map(|(i, of)| match of {
                Type::Vector(width, kind) if !self.is_constant && i == constant => {
                    self.small_of(*width, *kind)
                }
                _ => self.expression(of, depth),
            })
            .collect()
    }

    /// The simplest value of a type.
    fn plain(&mut self, of: &Type) -> String {
        match of {
            Type::Vector(1, kind) => self.literal(*kind),
            Type::Vector(width, kind) => {
                let all: Vec<String> = (0..*width).map(|_| self.literal(*kind)).collect();
                match kind {
                    AbstractInt | AbstractFloat => format!("vec{width}({})", all.join(", ")),
                    _ => format!("{}({})", self.written(of), all.join(", ")),
                }
            }
            _ if self.chance(20) => format!("{}()", self.written(of)),
            _ => {
                let parts: Vec<Type> = self.parts(of).into_iter().map(|(_, of)| of).collect();
                let all: Vec<String> = parts.iter().map(|of| self.plain(of)).collect();
                format!("{}({})", self.written(of), all.join(", "))
            }
        }
    }

    /// What has a name and this type, or has a part with it; a place in memory if it is to be written.
    fn named(&mut self, of: &Type, is_written: bool) -> Option<String> {
        let mut found: Vec<(String, bool)> = Vec::new();
        let all: Vec<Named> = self.scopes.iter().flatten().cloned().collect();
        for Named { name, of: own, how } in all {
            let is_usable = match how {
                How::Constant => !is_written && (self.is_constant || self.is_careless),
                How::Value | How::Counter => !is_written && !self.is_constant,
                How::Variable | How::Pointer => !self.is_constant,
            };
            if !is_usable {
                continue;
            }
            let name = if how == How::Pointer { format!("(*{name})") } else { name };
            let mut next = vec![(name, own, 0)];
            while let Some((path, own, depth)) = next.pop() {
                if own == *of {
                    found.push((path, true));
                } else if depth < 3 {
                    let index = match &own {
                        Type::Vector(count @ 2.., _) | Type::Matrix(count, _) | Type::Array(_, count)
                            if !self.is_constant && self.chance(15) =>
                        {
                            Some(*count)
                        }
                        _ => None,
                    };
                    let parts = self.parts(&own);
                    match index {
                        // A place that only the run knows, inside of what is there.
                        Some(count) => {
                            let place = self.below(COUNT);
                            next.push((
                                format!("{path}[gu[{place}] % {count}u]"),
                                parts[0].1.clone(),
                                depth + 1,
                            ));
                        }
                        None => next.extend(
                            parts.into_iter().map(|(end, of)| (format!("{path}{end}"), of, depth + 1)),
                        ),
                    }
                }
            }
        }
        if found.is_empty() { None } else { Some(found[self.below(found.len())].0.clone()) }
    }

    /// A number of a buffer that is read.
    fn read(&mut self, kind: Kind) -> Option<String> {
        let place = self.below(COUNT);
        Some(match kind {
            _ if self.is_constant => return None,
            Bool => format!("(gu[{place}] % 2u == 1u)"),
            Int => format!("gi[{place}]"),
            Uint => format!("gu[{place}]"),
            Float => format!("gf[{place}]"),
            AbstractInt | AbstractFloat => return None,
        })
    }

    /// A scalar or a vector whose numbers all come out of the buffers.
    fn read_all(&mut self, of: &Type) -> String {
        let Type::Vector(width, kind) = *of else { return self.plain(of) };
        let parts: Vec<String> = (0..width).filter_map(|_| self.read(kind)).collect();
        match &parts[..] {
            [only] => only.clone(),
            _ => format!("{}({})", self.written(of), parts.join(", ")),
        }
    }

    /// The type that a letter stands for beside others.
    fn of_pattern(&mut self, text: &str, bound: &mut Bound) -> Option<Type> {
        let (width, letter) = pattern(text);
        if let Some(kind) = fixed(letter) {
            let own = if letter.is_lowercase() { 1 } else { self.width(bound, 1) };
            return Some(Type::Vector(width.unwrap_or(own), kind));
        }
        if letter == 's' {
            return Some(one(bound.kind?));
        }
        let kind = match bound.kind {
            Some(kind) => kind,
            None => {
                let kinds: Vec<Kind> = [Bool, Int, Uint, Float, AbstractInt, AbstractFloat]
                    .into_iter()
                    .filter(|kind| has(letter, *kind))
                    .filter(|kind| self.is_constant || !matches!(kind, AbstractInt | AbstractFloat))
                    .collect();
                kinds[self.below(kinds.len())]
            }
        };
        bound.kind = Some(kind);
        let least = if matches!(letter, 'V' | 'W') { 2 } else { 1 };
        let width = width.unwrap_or_else(|| self.width(bound, least));
        (has(letter, kind) && width >= least).then_some(Type::Vector(width, kind))
    }

    fn width(&mut self, bound: &mut Bound, least: usize) -> usize {
        let own = bound.width.unwrap_or_else(|| self.below(5 - least) + least);
        bound.width = Some(own);
        own
    }

    /// Whether a letter can stand for a type, and what the others are then.
    fn fits(text: &str, of: &Type) -> Option<Bound> {
        let Type::Vector(own, kind) = *of else { return None };
        let (width, letter) = pattern(text);
        if width.is_some_and(|width| width != own) || matches!(letter, 'V' | 'W') && own == 1 {
            return None;
        }
        if let Some(only) = fixed(letter) {
            let is_free = letter.is_uppercase();
            let bound = Bound { width: is_free.then_some(own), kind: None };
            return (only == kind && (is_free || width.is_some() || own == 1)).then_some(bound);
        }
        if letter == 's' {
            return (own == 1 && kind != Bool).then_some(Bound { width: None, kind: Some(kind) });
        }
        has(letter, kind)
            .then_some(Bound { width: if width.is_none() { Some(own) } else { None }, kind: Some(kind) })
    }

    /// A function or an operator that gives this type.
    fn call(&mut self, of: &Type, depth: usize) -> Option<String> {
        let lines: Vec<&str> = CALLS.lines().collect();
        for _ in 0..12 {
            let line = lines[self.below(lines.len())];
            let mut words = line.split(' ');
            let (name, gives) = (words.next()?, words.next()?);
            let Some(mut bound) = Writer::fits(gives, of) else { continue };
            let takes: Option<Vec<Type>> = words.map(|text| self.of_pattern(text, &mut bound)).collect();
            let Some(takes) = takes else { continue };
            let is_apart = self.is_for_firefox && !self.is_constant;
            let all = if is_apart && name == "pack4xI8Clamp" {
                // If a component is known, other numbers come out: `wgsl/clamped-signed-bytes`.
                let parts: Vec<String> = (0..4).filter_map(|_| self.read(Int)).collect();
                vec![format!("vec4<i32>({})", parts.join(", "))]
            } else if is_apart && matches!(name, "<<" | ">>") {
                // By 32 and more: `wgsl/shifts-by-32-and-more`.
                let mut all = self.operands(&takes, depth);
                all[1] = format!("({} % 32u)", all[1]);
                all
            } else if self.is_for_firefox && self.is_constant && name == "select" {
                // Of vectors that are made of vectors: `wgsl/vectors-inside-of-a-select`.
                takes.iter().map(|of| self.plain(of)).collect()
            } else if is_apart && name == "select" {
                // And in a function nobody works one out whose condition comes out of a buffer.
                let mut all = self.operands(&takes, depth);
                all[2] = self.read_all(&takes[2]);
                all
            } else if is_apart && name == "%" && matches!(takes[1], Type::Vector(_, Int | Uint)) {
                // The rest by a 1 that is known is a 0 that is known: `wgsl/parts-of-zeros`.
                let mut all = self.operands(&takes, depth);
                all[1] = self.read_all(&takes[1]);
                all
            } else {
                self.operands(&takes, depth)
            };
            return Some(match (name.split_once('.'), &all[..]) {
                (Some((name, member)), _) => format!("{name}({}).{member}", all.join(", ")),
                _ if name.starts_with(char::is_alphabetic) => format!("{name}({})", all.join(", ")),
                // Two of them in a row would be another token.
                (_, [only]) => format!("{name}({only})"),
                (_, [left, right]) => format!("({left} {name} {right})"),
                _ => return None,
            });
        }
        None
    }

    /// Two expressions with an operator between them.
    fn two(&mut self, left: &Type, operator: &str, right: &Type, depth: usize) -> String {
        let all = self.operands(&[left.clone(), right.clone()], depth);
        format!("({} {operator} {})", all[0], all[1])
    }

    /// What is only for matrices, and what is made of them.
    fn with_matrices(&mut self, of: &Type, depth: usize) -> Option<String> {
        let count = self.below(3) + 2;
        let f = one(Float);
        Some(match *of {
            Type::Matrix(columns, rows) => match self.below(6) {
                0 => {
                    let operator = self.pick(&["+", "-"]);
                    self.two(of, operator, of, depth)
                }
                1 => self.two(of, "*", &f, depth),
                2 => self.two(&f, "*", of, depth),
                3 => self.two(&Type::Matrix(count, rows), "*", &Type::Matrix(columns, count), depth),
                4 => format!("transpose({})", self.expression(&Type::Matrix(rows, columns), depth)),
                _ => {
                    let depth = depth.min(1);
                    let all = self.operands(&vec![f; columns * rows], depth);
                    format!("{}({})", self.written(of), all.join(", "))
                }
            },
            Type::Vector(1, Float) => {
                format!("determinant({})", self.expression(&Type::Matrix(count, count), depth))
            }
            Type::Vector(width, Float) if self.chance(50) => {
                self.two(&Type::Matrix(count, width), "*", &Type::Vector(count, Float), depth)
            }
            Type::Vector(width, Float) => {
                self.two(&Type::Vector(count, Float), "*", &Type::Matrix(width, count), depth)
            }
            _ => return None,
        })
    }

    /// A value constructor, a conversion, or some components of a vector.
    fn made(&mut self, of: &Type, depth: usize) -> Option<String> {
        let Type::Vector(width, kind) = *of else {
            let parts: Vec<Type> = self.parts(of).into_iter().map(|(_, of)| of).collect();
            let all = self.operands(&parts, depth);
            return Some(format!("{}({})", self.written(of), all.join(", ")));
        };
        let is_abstract = matches!(kind, AbstractInt | AbstractFloat);
        let name = if is_abstract { format!("vec{width}") } else { self.written(of) };
        match self.below(6) {
            // Components, which can come from vectors that are shorter.
            0..2 if width > 1 => {
                let mut parts = Vec::new();
                let mut left = width;
                while left > 0 {
                    let own = if left == width { self.below(width - 1) + 1 } else { self.below(left) + 1 };
                    parts.push(Type::Vector(own, kind));
                    left -= own;
                }
                Some(format!("{name}({})", self.operands(&parts, depth).join(", ")))
            }
            2 if width > 1 => Some(format!("{name}({})", self.expression(&one(kind), depth))),
            // The letters of a swizzle.
            3 => {
                let own = self.below(3) + 2;
                let of = self.expression(&Type::Vector(own, kind), depth);
                let letters = if self.chance(50) { LETTERS } else { ["r", "g", "b", "a"] };
                let end: String = (0..width).map(|_| letters[self.below(own)]).collect();
                Some(format!("{of}.{end}"))
            }
            _ if is_abstract => None,
            4 if kind != Bool => {
                let other = [Int, Uint, Float][self.below(3)];
                let own = self.expression(&Type::Vector(width, other), depth);
                Some(format!("bitcast<{}>({own})", self.written(of)))
            }
            _ => {
                let other = [Bool, Int, Uint, Float][self.below(4)];
                let own = self.expression(&Type::Vector(width, other), depth);
                Some(format!("{}({own})", self.written(of)))
            }
        }
    }

    /// A call of a function of the module.
    fn own_call(&mut self, of: &Type, depth: usize) -> Option<String> {
        if self.is_constant {
            return None;
        }
        let all: Vec<usize> =
            (0..self.functions.len()).filter(|i| self.functions[*i].returns == *of).collect();
        let i = *all.get(self.below(all.len().max(1)))?;
        let (name, parameters) = (self.functions[i].name.clone(), self.functions[i].parameters.clone());
        let mut given = Vec::new();
        let mut taken: Vec<String> = Vec::new();
        for (of, is_pointer) in &parameters {
            if !is_pointer {
                let own = self.expression(of, depth);
                // As for a `let`: one whose parts somebody may know (`wgsl/zeros-in-a-vector`).
                given.push(if matches!(of, Type::Vector(1, _)) { own } else { self.passed(of, &own) });
                continue;
            }
            // Two pointers to one variable would be an error.
            let own = self.scopes[1..]
                .iter()
                .flatten()
                .find(|own| own.how == How::Variable && own.of == *of && !taken.contains(&own.name))?;
            taken.push(own.name.clone());
            given.push(format!("&{}", own.name));
        }
        Some(format!("{name}({})", given.join(", ")))
    }

    /// An expression of a type, with so many others in each other at most.
    fn expression(&mut self, of: &Type, depth: usize) -> String {
        if depth == 0 || self.chance(10) {
            if !self.is_constant {
                return self.known_late(of);
            }
            let own = if self.chance(50) { self.named(of, false) } else { None };
            return own.unwrap_or_else(|| self.plain(of));
        }
        let depth = depth - 1;
        let own = match self.below(10) {
            0 => self.named(of, false),
            1 => self.own_call(of, depth),
            2 => self.with_matrices(of, depth),
            3 | 4 => self.made(of, depth),
            _ => self.call(of, depth),
        };
        own.or_else(|| self.call(of, depth))
            .or_else(|| self.made(of, depth))
            .unwrap_or_else(|| if self.is_constant { self.plain(of) } else { self.known_late(of) })
    }

    // ## Statements

    /// Write a value where somebody can see it.
    fn show(&mut self, path: &str, of: &Type) {
        if let Type::Vector(1, kind) = of {
            let (buffer, at) = match kind {
                Float | AbstractFloat => ("rf", 0),
                Int | AbstractInt => ("ri", 1),
                Uint | Bool => ("ru", 2),
            };
            let place = self.places[at] % COUNT;
            self.places[at] += 1;
            let own = if *kind == Bool { format!("select(0u, 1u, {path})") } else { path.to_string() };
            self.line(&format!("{buffer}[{place}] = {own};"));
            return;
        }
        for (end, of) in self.parts(of) {
            self.show(&format!("{path}{end}"), &of);
        }
    }

    fn block(&mut self, count: usize, returns: Option<&Type>) {
        self.scopes.push(Vec::new());
        for _ in 0..count {
            self.statement(returns);
        }
        self.scopes.pop();
    }

    fn assignment(&mut self) {
        let of = self.vector();
        let Some(place) = self.named(&of, true) else { return self.declaration() };
        let Type::Vector(width, kind) = of else { return };
        let operators: &[&str] = match kind {
            Bool => &["", "&", "|"],
            Float => &["", "+", "-", "*", "/"],
            _ => &["", "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"],
        };
        let operator = self.pick(operators);
        if width == 1 && matches!(kind, Int | Uint) && self.chance(20) {
            let end = self.pick(&["++", "--"]);
            return self.line(&format!("{place}{end};"));
        }
        let given = if matches!(operator, "<<" | ">>") { Type::Vector(width, Uint) } else { of.clone() };
        let mut own = self.expression(&given, 2);
        if self.is_for_firefox && matches!(operator, "<<" | ">>") {
            own = format!("{own} % 32u");
        }
        self.line(&format!("{place} {operator}= {own};"));
    }

    /// A value that has gone through the memory of the workgroup, where no optimizer looks for what is known. SwiftShader's makes other numbers of a vector or a structure that begins with such a 0
    /// (docs/disagreements.md, `wgsl/zeros-in-a-vector`), and then a run would say nothing of the browser.
    fn passed(&mut self, of: &Type, value: &str) -> String {
        let name = match self.passages.iter().find(|(_, own)| own == of) {
            Some((name, _)) => name.clone(),
            None => {
                let name = self.name('w');
                self.passages.push((name.clone(), of.clone()));
                name
            }
        };
        self.line(&format!("{name} = {value};"));
        name
    }

    fn declaration(&mut self) {
        let of = self.any_type();
        let typed = if self.chance(30) { format!(": {}", self.written(&of)) } else { String::new() };
        let is_simple = matches!(of, Type::Vector(..));
        match self.below(5) {
            0 | 1 => {
                let (mut own, name) = (self.expression(&of, 3), self.name('a'));
                // One whose parts somebody may know: what is made of such a 0 is another number (`wgsl/zeros-in-a-vector`).
                if !matches!(of, Type::Vector(1, _)) {
                    own = self.passed(&of, &own);
                }
                self.line(&format!("let {name}{typed} = {own};"));
                self.declare(name, of, How::Value);
            }
            2 if is_simple => {
                // One that is an error would be the only thing that this module shows.
                let Type::Vector(width, kind) = of else { return };
                let (own, name) = (self.small_of(width, kind), self.name('c'));
                self.line(&format!("const {name}{typed} = {own};"));
                self.declare(name, of, How::Constant);
            }
            which => {
                let own = if which == 3 { self.plain(&of) } else { self.expression(&of, 3) };
                let (own, name) = (self.passed(&of, &own), self.name('v'));
                self.line(&format!("var {name}{typed} = {own};"));
                self.declare(name, of, How::Variable);
            }
        }
    }

    fn statement(&mut self, returns: Option<&Type>) {
        let is_deep = self.scopes.len() > 4;
        match self.below(20) {
            0..6 => self.declaration(),
            6..12 => self.assignment(),
            12 | 13 if !is_deep => {
                let condition = self.expression(&one(Bool), 2);
                self.line(&format!("if {condition} {{"));
                let count = self.below(3) + 1;
                self.block(count, returns);
                if self.chance(50) {
                    self.line("} else {");
                    let count = self.below(3) + 1;
                    self.block(count, returns);
                }
                self.line("}");
            }
            14 if !is_deep => {
                let kind = if self.chance(50) { Int } else { Uint };
                let selector = self.expression(&one(kind), 1);
                let end = if kind == Uint { "u" } else { "" };
                self.line(&format!("switch ({selector}) % 4{end} {{"));
                let first = self.below(3);
                for (i, label) in [format!("case {first}{end}, 3{end}"), "default".into()].iter().enumerate()
                {
                    self.line(&format!("{label}: {{"));
                    self.block(i + 1, returns);
                    self.line("}");
                }
                self.line("}");
            }
            15 | 16 if !is_deep && self.loops < 2 => self.looped(returns),
            17 => {
                let Some(own) = self.scopes[1..].iter().flatten().find(|own| own.how == How::Variable) else {
                    return self.declaration();
                };
                let (to, of) = (own.name.clone(), own.of.clone());
                let name = self.name('p');
                self.line(&format!("let {name} = &{to};"));
                self.declare(name, of, How::Pointer);
            }
            18 if self.loops > 0 && self.chance(40) => {
                let condition = self.expression(&one(Bool), 1);
                let what = self.pick(&["break", "continue"]);
                self.line(&format!("if {condition} {{ {what}; }}"));
            }
            _ => match returns {
                Some(of) if self.chance(40) => {
                    let (condition, own) = (self.expression(&one(Bool), 1), self.expression(of, 2));
                    self.line(&format!("if {condition} {{ return {own}; }}"));
                }
                _ => {
                    let of = self.vector();
                    let own = self.expression(&of, 3);
                    self.line(&format!("_ = {own};"));
                }
            },
        }
    }

    /// A loop that ends: nothing else changes its counter.
    fn looped(&mut self, returns: Option<&Type>) {
        let name = self.name('k');
        // With a number that is known the loop would be written out.
        let count = format!("gu[{}] % 4u + 1u", self.below(COUNT));
        self.loops += 1;
        let inside = self.below(3) + 1;
        match self.below(3) {
            0 => {
                self.line(&format!("for (var {name} = 0; {name} < i32({count}); {name}++) {{"));
                self.scopes.push(vec![Named { name, of: one(Int), how: How::Counter }]);
                self.scopes.push(Vec::new());
                for _ in 0..inside {
                    self.statement(returns);
                }
                self.scopes.truncate(self.scopes.len() - 2);
                self.line("}");
            }
            1 => {
                self.line(&format!("var {name} = {count};"));
                self.declare(name.clone(), one(Uint), How::Counter);
                self.line(&format!("while {name} > 0u {{"));
                self.line(&format!("  {name}--;"));
                self.block(inside, returns);
                self.line("}");
            }
            _ => {
                self.line(&format!("var {name} = i32({count});"));
                self.declare(name.clone(), one(Int), How::Counter);
                self.line("loop {");
                // What is declared behind a `continue` cannot be used in the `continuing` block, so that has only the counter.
                self.block(inside, returns);
                self.line(&format!("  continuing {{ {name} -= 1; break if {name} <= 0; }}"));
                self.line("}");
            }
        }
        self.loops -= 1;
    }

    // ## Modules

    /// A function with what it needs, and all that can be seen of its variables.
    fn function(&mut self) {
        let returns = self.vector();
        let mut parameters = Vec::new();
        let mut written = Vec::new();
        self.scopes.push(Vec::new());
        for _ in 0..self.below(3) + 1 {
            let of = self.any_type();
            let (is_pointer, name) = (self.chance(25), self.name('q'));
            let own = self.written(&of);
            let own = if is_pointer { format!("ptr<function, {own}>") } else { own };
            written.push(format!("{name}: {own}"));
            self.declare(name, of.clone(), if is_pointer { How::Pointer } else { How::Value });
            parameters.push((of, is_pointer));
        }
        let name = self.name('f');
        let (written, gives) = (written.join(", "), self.written(&returns));
        self.scopes.push(Vec::new());
        self.out.push_str(&format!("fn {name}({written}) -> {gives} {{\n"));
        for _ in 0..self.below(5) + 1 {
            self.statement(Some(&returns));
        }
        let own = self.expression(&returns, 2);
        self.line(&format!("return {own};"));
        self.out.push_str("}\n");
        self.scopes.truncate(self.scopes.len() - 2);
        self.functions.push(Function { name, parameters, returns });
    }

    fn program(&mut self) {
        self.is_careless = self.chance(15);
        for i in 0..self.below(3) {
            let count = self.below(3) + 1;
            let members: Vec<(String, Type)> =
                (0..count).map(|k| (format!("m{k}"), self.any_type())).collect();
            let all: Vec<String> =
                members.iter().map(|(name, of)| format!("{name}: {}", self.written(of))).collect();
            self.out.push_str(&format!("struct S{i} {{ {} }}\n", all.join(", ")));
            self.structs.push(members);
        }
        let mut privates = Vec::new();
        for _ in 0..self.below(3) {
            let of = self.any_type();
            let (name, own) = (self.name('g'), self.plain(&of));
            self.out.push_str(&format!("var<private> {name}: {};\n", self.written(&of)));
            self.declare(name.clone(), of.clone(), How::Variable);
            privates.push((name, of, own));
        }
        for _ in 0..self.below(3) {
            self.function();
        }
        self.out.push_str("@compute @workgroup_size(1) fn main() {\n");
        self.scopes.push(Vec::new());
        for (name, of, own) in privates {
            let own = self.passed(&of, &own);
            self.line(&format!("{name} = {own};"));
        }
        for _ in 0..self.below(10) + 3 {
            self.statement(None);
        }
        let all: Vec<Named> = self.scopes.iter().flatten().cloned().collect();
        for Named { name, of, how } in all.into_iter().filter(|own| own.how != How::Pointer) {
            // An abstract number would be shown as what it is converted to.
            if how != How::Constant {
                self.show(&name, &of);
            }
        }
        self.scopes.pop();
        self.out.push_str("}\n");
        for (name, of) in std::mem::take(&mut self.passages) {
            self.out.push_str(&format!("var<workgroup> {name}: {};\n", self.written(&of)));
        }
    }

    fn constants(&mut self) {
        self.is_constant = true;
        let mut all = Vec::new();
        for _ in 0..self.below(2) + 1 {
            let width = if self.chance(60) { 1 } else { self.below(3) + 2 };
            let kind = [Bool, Int, Uint, Float, AbstractInt, AbstractFloat, AbstractFloat][self.below(7)];
            let (of, depth) = (Type::Vector(width, kind), self.below(3) + 1);
            let (own, name) = (self.expression(&of, depth), self.name('c'));
            self.out.push_str(&format!("const {name} = {own};\n"));
            self.declare(name.clone(), of.clone(), How::Constant);
            all.push((name, of));
        }
        self.out.push_str("@compute @workgroup_size(1) fn main() {\n");
        self.scopes.push(Vec::new());
        for (name, of) in all {
            self.show(&name, &of);
        }
        self.scopes.pop();
        self.out.push_str("}\n");
    }
}

/// The tokens of a module, near enough: words and numbers, two characters that are one operator, and every other character.
pub fn tokens(code: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = code;
    while let Some(first) = rest.chars().next() {
        let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
        let length = if first.is_whitespace() {
            rest.find(|c: char| !c.is_whitespace()).unwrap_or(rest.len())
        } else if is_word(first) && first != '.' {
            rest.find(|c: char| !is_word(c)).unwrap_or(rest.len())
        } else {
            let two = ["&&", "||", "<<", ">>", "==", "!=", "<=", ">=", "->", "++", "--"];
            two.iter().find(|two| rest.starts_with(**two)).map_or(first.len_utf8(), |two| two.len())
        };
        let (token, behind) = rest.split_at(length);
        out.push(token);
        rest = behind;
    }
    out
}

/// Words that a token is replaced by.
const WORDS: &str = "( ) [ ] { } < > , ; : . = == + - * / % & | ^ ~ ! && || << >> -> @ ++ -- += _ 0 1 -1 1u 2i 0.5 1f 1e40 4294967296 true false i32 u32 f32 f16 bool vec2 vec3<f32> vec4u mat2x2f \
                     array<i32, 2> ptr<function, i32> atomic<u32> var let const override fn struct alias if else switch case default loop while for continuing break continue return discard \
                     const_assert enable diagnostic private workgroup storage read write x xy rgba main gf ru select max abs vec2f";

/// Some tokens of a module changed.
fn changed(random: &mut Random, code: &str) -> String {
    let mut all: Vec<String> = tokens(code).into_iter().map(str::to_string).collect();
    let words: Vec<&str> = WORDS.split_whitespace().collect();
    for _ in 0..random.below(2) + 1 {
        let places: Vec<usize> = (0..all.len()).filter(|i| !all[*i].trim().is_empty()).collect();
        if places.is_empty() {
            break;
        }
        let mut place = || places[random.below(places.len() as u64) as usize];
        let (at, other) = (place(), place());
        match random.below(5) {
            0 => all[at] = String::new(),
            1 => all[at] = format!("{} {}", all[at], all[at]),
            2 => all.swap(at, other),
            3 => all[at] = all[other].clone(),
            _ => all[at] = words[random.below(words.len() as u64) as usize].to_string(),
        }
    }
    all.concat()
}

impl Module {
    /// A module by chance, for a browser.
    pub fn new(random: &mut Random, browser: &str) -> Module {
        let which = random.below(10);
        let mut writer = Writer {
            random,
            out: String::new(),
            structs: Vec::new(),
            functions: Vec::new(),
            scopes: vec![Vec::new()],
            names: 0,
            places: [0; 3],
            loops: 0,
            is_constant: false,
            is_careless: false,
            passages: Vec::new(),
            is_for_firefox: browser == "firefox",
        };
        if which % 2 == 0 {
            writer.constants()
        } else {
            writer.program()
        }
        let code = writer.out;
        if which < 3 {
            // Its loops need not end any more.
            return Module { family: "changed", code: changed(random, &code), runs: false };
        }
        Module { family: if which % 2 == 0 { "constants" } else { "programs" }, code, runs: true }
    }
}

/// What is in the buffers that are read: numbers of each type, some of them at the ends of what it has.
pub fn numbers(random: &mut Random) -> [Vec<u32>; 3] {
    let mut of = |ends: &[u32], small: &dyn Fn(u64) -> u32| -> Vec<u32> {
        (0..COUNT)
            .map(|_| match random.below(3) {
                0 => ends[random.below(ends.len() as u64) as usize],
                1 => small(random.below(200)),
                _ => random.bits() as u32,
            })
            .collect()
    };
    // Of `f32` neither an infinity nor a NaN: nothing says what a shader makes of those (§15.7.2).
    let floats = [0.0, -0.0, 1.0, -1.0, 0.5, 2.0, f32::MAX, f32::MIN, f32::MIN_POSITIVE, 1e-40, 1e10, 0.1];
    let is_finite = |bits: u32| if f32::from_bits(bits).is_finite() { bits } else { bits & 0x7F7F_FFFF };
    let read = of(&floats.map(f32::to_bits), &|n| ((n as f32 - 100.0) / 8.0).to_bits());
    [
        read.into_iter().map(is_finite).collect(),
        of(&[0, 1, u32::MAX, 0x7FFF_FFFF, 0x8000_0000], &|n| (n as i32 - 100) as u32),
        of(&[0, 1, 31, 32, u32::MAX, 0x8000_0000], &|n| n as u32),
    ]
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    /// spec 067 FR15: a module is the same for its seed, all three families come, and every line of `CALLS` stands in some module.
    #[test]
    fn modules_have_every_call() {
        let (mut families, mut text) = (BTreeSet::new(), String::new());
        for seed in 0..4_000 {
            let browser = ["chromium", "firefox"][seed as usize % 2];
            let module = Module::new(&mut Random(seed), browser);
            assert_eq!(module, Module::new(&mut Random(seed), browser));
            assert_eq!(module.runs, module.family != "changed");
            assert_eq!(tokens(&module.code).concat(), module.code);
            families.insert(module.family);
            text.push_str(&module.code);
        }
        assert_eq!(families.into_iter().collect::<Vec<_>>(), ["changed", "constants", "programs"]);
        for line in CALLS.lines() {
            let name = line.split([' ', '.']).next().unwrap();
            let is_there = match name.starts_with(char::is_alphabetic) {
                true => text.contains(&format!("{name}(")),
                false => text.contains(&format!(" {name} ")) || text.contains(&format!("{name}(")),
            };
            assert!(is_there, "{line}");
        }
    }

    /// spec 067 FR15: every built-in function that the text declares is in `CALLS`, or is one of those that a value alone does not show: what waits for others, reads textures, needs memory or makes a type.
    #[test]
    fn calls_are_those_of_the_text() {
        let generated = include_str!("../../../lean/Shaders/Wgsl/Gen/Functions.lean");
        let declared: BTreeSet<&str> =
            generated.split("name := \"").skip(1).filter_map(|rest| rest.split('"').next()).collect();
        assert!(declared.contains("atan2") && declared.len() > 150);
        let ours: BTreeSet<&str> = CALLS.lines().filter_map(|line| line.split([' ', '.']).next()).collect();
        let elsewhere = [
            "T",
            "S",
            "array",
            "arrayLength",
            "bitcast",
            "bool",
            "bufferArrayView",
            "bufferLength",
            "bufferView",
            "determinant",
            "f16",
            "f32",
            "i32",
            "transpose",
            "u32",
            "workgroupUniformLoad",
        ];
        let is_elsewhere = |name: &&str| {
            elsewhere.contains(name)
                || ["atomic", "dpd", "fwidth", "mat", "quad", "subgroup", "texture", "vec"]
                    .iter()
                    .any(|own| name.starts_with(own))
                || name.ends_with("Barrier")
        };
        let missing: Vec<&&str> =
            declared.iter().filter(|name| !ours.contains(**name) && !is_elsewhere(name)).collect();
        assert!(missing.is_empty(), "{missing:?}");
        let words = |name: &&&str| name.starts_with(char::is_alphabetic) && !declared.contains(**name);
        assert_eq!(ours.iter().filter(words).count(), 0);
    }

    /// spec 067 FR15: the buffers that are read have finite numbers only, and among them the greatest of each type.
    #[test]
    fn inputs_are_numbers() {
        let mut seen = BTreeSet::new();
        for seed in 0..40 {
            let [floats, ints, uints] = numbers(&mut Random(seed));
            assert!(floats.iter().all(|bits| f32::from_bits(*bits).is_finite()));
            assert!([&floats, &ints, &uints].iter().all(|all| all.len() == COUNT));
            seen.extend(floats.iter().filter(|bits| f32::from_bits(**bits).abs() == f32::MAX).copied());
            seen.extend(ints.iter().filter(|n| **n == 0x8000_0000).copied());
        }
        assert_eq!(seen.len(), 3);
    }
}
