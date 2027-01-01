import Ecma.Notation.Name

/-!
# Primitives of the notation

The operations the algorithms use that no algorithm of the standard defines: arithmetic on
mathematical values, Lists, Strings, the storage of properties and bindings, the execution context
stack. Each constructor quotes the sentence it stands for and its clause; `a`, `b`, … are its
arguments in order. The machine gives them their meaning (spec 011 FR2).

There are three kinds: `Prim` gives a value, `Pred` is true or false, `Action` is a step. The lists
grow with the transcription; a phrase of the standard is never free text in an algorithm.
-/

namespace Ecma.Notation

/-- Primitives that give a value. -/
inductive Prim where
  /- ## Numeric values (§5.2.6): the operators apply to mathematical values, Numbers or BigInts, “as
  determined by the type of the operands”. -/
  /-- “`a` + `b`” (§5.2.6) -/
  | add
  /-- “`a` - `b`” (§5.2.6) -/
  | sub
  /-- “`a` × `b`” (§5.2.6) -/
  | mul
  /-- “`a` / `b`” (§5.2.6) -/
  | div
  /-- “`a`<sup>`b`</sup>”, “`a` raised to the power `b`” (§5.2.6) -/
  | pow
  /-- “-`a`” (§5.2.6) -/
  | neg
  /-- “`a` modulo `b`” (§5.2.6) -/
  | modulo
  /-- “abs(`a`)” (§5.2.6) -/
  | abs
  /-- “min(`a`, `b`, …)”, any number of arguments (§5.2.6) -/
  | min
  /-- “max(`a`, `b`, …)”, any number of arguments (§5.2.6) -/
  | max
  /-- “floor(`a`)” (§5.2.6) -/
  | floor
  /-- “truncate(`a`)” (§5.2.6) -/
  | truncate
  /-- “the result of clamping `a` between `b` and `c`” (§5.2.6) -/
  | clamp
  /-- “𝔽(`a`)”, “the Number value for `a`” (§6.1.6.1) -/
  | toNumber
  /-- “ℤ(`a`)”, “the BigInt value for `a`” (§5.2.6) -/
  | toBigInt
  /-- “ℝ(`a`)”, “the mathematical value of `a`” (§5.2.6) -/
  | toMath
  /-- “the extended mathematical value of `a`” (§5.2.6) -/
  | toExtendedMath
  /-- “the bitwise complement of `a`”, a 32-bit integral Number (§6.1.6.1.2) -/
  | complement32
  /-- “the result of left shifting `a` by `b` bits”, as a 32-bit integral Number (§6.1.6.1.9) -/
  | shiftLeft32
  /-- “the result of performing a sign-extending right shift of `a` by `b` bits” (§6.1.6.1.10) -/
  | shiftRightSigned32
  /-- “the result of performing a zero-filling right shift of `a` by `b` bits” (§6.1.6.1.11) -/
  | shiftRightZero32
  /-- “the 32-bit two's complement bit string representing `a`” (§6.1.6.1.16) -/
  | bitString32
  /-- “the result of applying the bitwise AND operation to `a` and `b`”, bit strings (§6.1.6.1.16) -/
  | bitAnd
  /-- “the result of applying the bitwise exclusive OR (XOR) operation to `a` and `b`” (§6.1.6.1.16) -/
  | bitXor
  /-- “the result of applying the bitwise inclusive OR operation to `a` and `b`” (§6.1.6.1.16) -/
  | bitOr
  /-- “the integer represented by the 32-bit two's complement bit string `a`” (§6.1.6.1.16) -/
  | ofBitString32
  /-- “an implementation-approximated Number value representing the result of raising `a` to the `b`
  power”, mathematical values (§6.1.6.1.3) -/
  | approximatePower
  /-- “Let n, k, and s be integers such that k ≥ 1, radix^(k - 1) ≤ s < radix^k, 𝔽(s × radix^(n - k))
  is x, and k is as small as possible”: the List n, k, s for `a` = x and `b` = radix (§6.1.6.1.20) -/
  | shortestDigits
  /-- “the representation of `a` using radix `b`”, a non-negative integer, as the List of its digits'
  code units, most significant first (§6.1.6.1.20) -/
  | digits
  /-- “the String value consisting of the representation of `a` using radix `b`”, a non-negative
  BigInt (§6.1.6.2.21) -/
  | radixString
  /-- “the mathematical value denoted by the result of replacing each significant digit in the decimal
  representation of `a` after the 20th with a 0 digit” (§7.1.4.1.3) -/
  | roundDownDigits
  /-- “the mathematical value denoted by the result of replacing each significant digit in the decimal
  representation of `a` after the 20th with a 0 digit and then incrementing it at the 20th position
  (with carrying as necessary)” (§7.1.4.1.3) -/
  | roundUpDigits

  /-- “Let e and n be integers such that 10^(`b` - 1) ≤ n < 10^`b` and for which n × 10^(e - `b` + 1) - `a`
  is as close to zero as possible. If there are two such sets of e and n, pick the e and n for which
  n × 10^(e - `b` + 1) is larger”: the List e, n for a positive `a` (§21.1.3.2, §21.1.3.5) -/
  | closestDigits
  /-- “Let e, n, and ff be integers such that ff ≥ 0, 10^ff ≤ n < 10^(ff + 1), 𝔽(n × 10^(e - ff)) is
  𝔽(`a`), and ff is as small as possible”: the List e, n, ff (§21.1.3.2). Of several n it is the one that
  the note there recommends, as in `shortestDigits` -/
  | shortestDecimal
  /-- “an integer for which n - `a` is as close to zero as possible. If there are two such n, pick the
  larger n” (§21.1.3.3) -/
  | closestInteger

  /- ## Real numbers and other number formats (§21.3) -/
  /-- π (§21.3.1.6). It is no rational number: what is made of it, of `realFunction` and of numbers with
  the operators is only ever given to `approximate`, or rounded to a Number -/
  | pi
  /-- “the inverse tangent of `b`”: the function named by `a`, an enum, of the mathematical value `b`: the
  inverse cosine, inverse hyperbolic cosine, inverse sine, inverse hyperbolic sine, inverse tangent,
  inverse hyperbolic tangent, cube root, cosine, hyperbolic cosine, exponential, natural logarithm,
  base 10 logarithm, base 2 logarithm, sine, hyperbolic sine, square root, tangent or hyperbolic tangent
  (§21.3.2) -/
  | realFunction
  /-- “the sum of squares of the mathematical values of the elements of `a`”, finite Numbers (§21.3.2.19) -/
  | sumOfSquares
  /-- “an implementation-approximated Number value representing `a`” (§21.3.2) -/
  | approximate
  /-- An integral Number near the Number `b`, by the enum `a`: “the smallest integral Number value that is
  not less than `b`” (`not less`), “the greatest integral Number value that is not greater than `b`” (`not
  greater`), “the integral Number closest to `b`, preferring the Number closer to +∞ in the case of a tie”
  (`closest`), “the integral Number nearest `b` in the direction of +0𝔽” (`toward zero`) (§21.3.2) -/
  | integral
  /-- “the number of leading zero bits in the unsigned 32-bit binary representation of `a`” (§21.3.2.11) -/
  | leadingZeros
  /-- “the result of converting `a` to IEEE 754-2019 binary32 format using roundTiesToEven mode”, for the
  format that the enum `b` names: binary16, binary32 or binary64 (§21.3.2.17) -/
  | convert
  /-- “the ECMAScript Number value corresponding to `a`”, a number in binary64 format (§21.3.2.17) -/
  | numberOf
  /-- “a Number value with positive sign, greater than or equal to +0 but strictly less than 1, chosen
  randomly or pseudo randomly with approximately uniform distribution over that range” (§21.3.2.28) -/
  | random

  /- ## Dates (§21.4) -/
  /-- “the time value (UTC) identifying the current time” (§21.4.2.1) -/
  | currentTime
  /-- the current time as nanoseconds since the epoch, for HostSystemUTCEpochNanoseconds (Temporal,
  `sec-hostsystemutcepochnanoseconds`) -/
  | currentTimeInNanoseconds
  /-- “the largest integral Number y (closest to +∞) such that TimeFromYear(y) ≤ `a`” (§21.4.1.8) -/
  | yearOfTime
  /-- “a finite time value t such that YearFromTime(t) is `a`, MonthFromTime(t) is `b`, and DateFromTime(t)
  is 1𝔽”, or `empty` when there is none (§21.4.1.28) -/
  | monthStart
  /-- “the List of unique available named time zone identifiers, sorted according to lexicographic code
  unit order” (§21.4.1.23) -/
  | timeZoneIdentifiers
  /-- “the primary time zone identifier associated with `a`” (§21.4.1.23) -/
  | primaryTimeZone
  /-- “the String representing the host environment's current time zone, either a primary time zone
  identifier or an offset time zone identifier” (§21.4.1.24) -/
  | systemTimeZone
  /-- What GetNamedTimeZoneEpochNanoseconds gives in the time zone `a` for the fields of tBefore, “the
  largest integral Number < `b` for which” that List “is not empty (i.e., tBefore represents the last local
  time before the transition)” (§21.4.1.26) -/
  | instantsBefore
  /-- “the result of parsing `a` as a date, in exactly the same manner as for the `parse` method” (§21.4.2.1,
  §21.4.3.2) -/
  | parseDate
  /-- “a String representation of `a` in the Date Time String Format on the UTC time scale, including all
  format elements and the UTC offset representation "Z"” (§21.4.4.36) -/
  | dateTimeString
  /-- “an implementation-defined string that is either the empty String or the string-concatenation of the
  code unit 0x0020 (SPACE), the code unit 0x0028 (LEFT PARENTHESIS), an implementation-defined timezone
  name, and the code unit 0x0029 (RIGHT PARENTHESIS)” (§21.4.4.41.3) -/
  | timeZoneName

  /- ## Lists (§6.2.2) -/
  /-- “the number of elements in `a`” (§6.2.2) -/
  | listLength
  /-- “the list-concatenation of `a`, `b`, …” (§6.2.2) -/
  | listConcat
  /-- “a copy of `a`”, a shallow copy of a List or Record (§5.2) -/
  | copy
  /-- “a List whose elements are the elements of `a`, sorted according to lexicographic code unit order”
  (§10.4.6.12) -/
  | sortedStrings
  /-- “the first element of `a`”, “the sole element of `a`” (§6.2.2) -/
  | first
  /-- “the last element of `a`” (§6.2.2) -/
  | last
  /-- The first `b` elements of the List `a` (§6.2.2) -/
  | take
  /-- The elements of the List `a` after the first `b` (§6.2.2) -/
  | drop
  /-- “in reverse List order”: the elements of `a` from the last to the first (§6.2.2) -/
  | reverse
  /-- “a List whose elements are the first `b` elements of `a`” (§25.4.3.10) -/
  | listPrefix
  /-- The elements of the List `a` from index `b` on: what “Remove the first `b` elements of `a`” leaves (§25.4.3.10) -/
  | listFrom
  /-- “`b` occurrences of `a`”, as a List (§6.1.6.1.20) -/
  | replicate
  /-- “the number of bytes in `a`”, a Data Block (§6.2.9.3) -/
  | byteCount
  /-- “each integer i such that `a` ≤ i ≤ `b`, in ascending order” (§6.1.4.1) -/
  | integersFromTo
  /-- How many elements of the List `a` are `b`: “`a` contains more than one occurrence of `b`”
  (§15.7.1) -/
  | occurrences
  /-- The value beside `b` in the table `a` of the standard, by its id: “the code unit whose numeric
  value is determined by the |SingleEscapeCharacter| according to Table 32” (§12.9.4.2) -/
  | tableValue

  /-- “`b`'s index”: how many elements of the List `a` come before `b`, which is one of them (DOM §1.1:
  “The index of an object is its number of preceding siblings”) -/
  | indexOf
  /-- “For each key → value of `a`”: the fields of the Record `a` with their values, as a List of pairs,
  each a List of the field's name and its value (Infra §5.2) -/
  | entries

  /- ## Strings and source text (§6.1.4, §11.1) -/
  /-- “the length of `a`”, a String: its number of code units (§6.1.4) -/
  | stringLength
  /-- “the string-concatenation of `a`, `b`, …”: Strings, code units and Lists of code units
  (§6.1.4) -/
  | stringConcat
  /-- “the substring of `a` from `b` to `c`” (§6.1.4) -/
  | substring
  /-- “the substring of `a` from `b`”, to its end (§6.1.4) -/
  | substringFrom
  /-- “the code unit at index `b` within `a`” (§6.1.4) -/
  | codeUnitAt
  /-- “the numeric value of `a`”, a code unit or code point (§6.1.4) -/
  | numericValue
  /-- “the code unit whose numeric value is `a`” (§11.1.1) -/
  | toCodeUnit
  /-- “the code point whose numeric value is `a`” (§11.1.4) -/
  | toCodePoint
  /-- “the String value formed by concatenating all the element Strings of `a` with each adjacent pair of
  Strings separated with `b`. The separator String is not inserted either before the first String or
  after the last String” (§25.5.4.5) -/
  | join
  /-- “the String representation of `a`, formatted as a lowercase hexadecimal number” (§25.5.4.4) -/
  | lowercaseHex
  /-- “the String value consisting of `a`”: a code unit, or a List of code units (§11.1.1) -/
  | toString
  /-- “the source text matched by `a`”, a Parse Node, as a sequence of code points (§5.2.3) -/
  | sourceText
  /-- “the number of code points in `a`”, a sequence of code points or a Parse Node (§7.1.4.1) -/
  | codePointCount
  /-- “the number of code points in `a`, excluding all occurrences of |`b`|” (§12.9.3.3) -/
  | codePointCountExcluding
  /-- “the code point matched by `a`”, a Parse Node (§12.7.1.2) -/
  | codePoint
  /-- “the longest prefix of `a` that satisfies the syntax of a |`b`|, which might be `a` itself”: `a` a
  sequence of code points; ~empty~ “if there is no such prefix” (§19.2.4) -/
  | longestPrefix
  /-- “the index within `a` of the first code unit that is not a radix-`b` digit”, or the length of the
  String `a` when it has none (§19.2.5) -/
  | radixDigitsEnd
  /-- “the integer value that is represented by `a` in radix-`b` notation, using the letters A through Z
  and a through z for digits with values 10 through 35” (§19.2.5). The text allows an implementation
  to be less exact for a long `a`. -/
  | integerInRadix
  /-- “the List of octets resulting by applying the UTF-8 transformation to `a`”, a code point
  (§19.2.6.5) -/
  | utf8Encode
  /-- “the code point obtained by applying the UTF-8 transformation to `a`, that is, from a List of
  octets into a 21-bit value” (§19.2.6.6) -/
  | utf8Decode
  /-- “the String representation of `a`, formatted as an uppercase hexadecimal number” (§19.2.6.5) -/
  | uppercaseHex
  /-- “a List whose elements are the elements of `a`, sorted by their [[`b`]] field in ascending order”, a
  field that holds integers (§16.2.1.6.1.3.4) -/
  | sortedBy
  /-- “the String value consisting of repeated concatenations of `a` truncated to length `b`”
  (§22.1.3.17.2) -/
  | cycle
  /-- “the String value that is the same as `a` except that each occurrence of the code unit `b` in `a` has
  been replaced with” the String `c` (Annex B.2.2.2.1) -/
  | replaceAll
  /-- “the sequence of code units that are the elements of `a`”, as a List (§22.1.3.23) -/
  | codeUnits
  /-- “the String value that is the result of normalizing `a` into the normalization form named by `b` as
  specified in the latest Unicode Standard” (§22.1.3.15) -/
  | normalize
  /-- “toLowercase(`a`), according to the Unicode Default Case Conversion algorithm”, on code points
  (§22.1.3.28) -/
  | toLowercase
  /-- `a` with a small letter for each of A to Z, and all else as it is: its ASCII-lowercase (Temporal, `sec-ecmascript-language-types-string-type`) -/
  | asciiLowercase
  /-- “toUppercase(`a`), according to the Unicode Default Case Conversion algorithm”, on code points
  (§22.1.3.30, §22.2.2.7.3) -/
  | toUppercase
  /-- “a Number other than *NaN* representing the result of an implementation-defined locale-sensitive String comparison
  of” `a` “with” `b`: negative when `a` is ordered before `b`, positive when it is after `b`, and *+0*𝔽 when they are
  canonically equivalent (§22.1.3.12) -/
  | localeCompare
  /-- “the String value that is a copy of `a` with leading white space removed” when the enum `b` is `start`,
  trailing white space for `end`, both for `start+end` (§22.1.3.32.1) -/
  | trim
  /-- “the number of leading 1 bits in `a`”, an octet (§19.2.6.6) -/
  | leadingOnes
  /-- “the List of code points of `a`”, a sequence of code points: “for each code point _cp_ of
  `a`” (§11.1.2) -/
  | codePoints
  /-- “the sequence of code points resulting from interpreting each of the 16-bit elements of `a` as a
  Unicode BMP code point. UTF-16 decoding is not applied to the elements” (§13.2.7.2) -/
  | codeUnitsAsCodePoints

  /- ## Parse Nodes (§5.1.4) -/
  /-- “the |`a`| that is covered by `b`”: `a` a nonterminal, `b` a Parse Node (§5.1.4) -/
  | covered
  /-- “the |`a`| of `b`”: the child of the Parse Node `b` that is an instance of `a` (§5.1.4) -/
  | childOf
  /-- “the |`a`| items in `b`, in source text order”: `a` a nonterminal, `b` a Parse Node, or
  ~empty~ for an absent one (§14.12.2) -/
  | itemsIn
  /-- “each child node of `a`”, a Parse Node (§8.5.1) -/
  | children
  /-- “the parent of `a`”, a Parse Node; ~empty~ for the root of a tree (§25.5.2.4) -/
  | parent
  /-- “the |`a`| containing `b`”: the closest one around the Parse Node `b` (§14.3.1.1) -/
  | enclosing
  /-- “the |FunctionBody|, |ConciseBody|, or |AsyncConciseBody| that most closely contains `b`”:
  `a` a List of nonterminals, `b` a Parse Node (§15.10.1) -/
  | closest
  /-- “an instance of the production `a` : [empty]”, `a` a nonterminal (§15.7.14) -/
  | emptyNode
  /-- “the goal symbol of the syntactic grammar” (§13.1.1) -/
  | goalSymbol
  /-- “the syntactic production that is being evaluated” (§9.4.2) -/
  | evaluatedNode

  /-- “each |`a`| contained within” the Parse Node `b`, in source text order: `b` itself if it is one, and
  those within another one too, where `itemsIn` gives the outermost (§22.2.1.2) -/
  | nodesIn

  /- ## Regular expressions (§22.2). A character is the number of a code unit or, with the `u` or the `v`
  flag, of a code point. A CharSet is a value without identity; what stands for a CharSetElement in a List
  is a character, or a sequence of characters as a List. -/
  /-- “the CharSet containing” the elements of the List `a` (§22.2.2.7) -/
  | charSet
  /-- “the union of CharSets `a` and `b`” (§22.2.2.9) -/
  | charSetUnion
  /-- “the intersection of CharSets `a` and `b`” (§22.2.2.9) -/
  | charSetIntersection
  /-- “the CharSet containing the CharSetElements of `a` which are not also CharSetElements of `b`”
  (§22.2.2.9) -/
  | charSetDifference
  /-- “the CharSet containing all characters with a character value in the inclusive interval from `a` to
  `b`” (§22.2.2.9.1) -/
  | characterRange
  /-- “all characters corresponding to a code point on the right-hand side of the |`a`| production”
  (§22.2.2.7), a CharSet -/
  | charactersOf
  /-- “the one character in CharSet `a`” (§22.2.2.9.1) -/
  | onlyCharacter
  /-- “the sequence of characters that is the single CharSetElement of `a`” (§22.2.2.10), a List -/
  | onlyElement
  /-- “the CharSet containing every CharSetElement of `a` that consists of a single character” (§22.2.2.7) -/
  | singleCharacters
  /-- “each CharSetElement in `a` containing more than 1 character, iterating in descending order of length”
  (§22.2.2.7), a List of Lists of characters. The order of those with the same length decides nothing: they
  are different texts, so at most one of them matches. -/
  | stringsByLength
  /-- “each CharSetElement of `a`” (§22.2.2.9.5), a List of Lists of characters -/
  | charSetElements
  /-- “the CharSet containing all code point values” (§22.2.2.9.4) -/
  | allCodePoints
  /-- “the CharSet containing all code unit values” (§22.2.2.9.4) -/
  | allCodeUnits
  /-- “the CharSet containing all Unicode code points _c_ that do not have a Simple Case Folding mapping
  (that is, scf(_c_)=_c_)” (§22.2.2.9.4) -/
  | unfoldedCodePoints
  /-- “the CharSet containing all characters _c_ such that _c_ is not in `b` but Canonicalize(`a`, _c_) is in
  `b`”, `a` a RegExp Record (§22.2.2.9.3) -/
  | extraWordCharacters
  /-- “the CharSet containing all Unicode code points whose character database definition includes the property
  `a` with value `b`”, both source texts (§22.2.2.9) -/
  | charactersWithProperty
  /-- “the CharSet containing all CharSetElements whose character database definition includes the property `a`
  with value “True””: a binary property, or one of strings (§22.2.2.9) -/
  | elementsWithProperty
  /-- “the canonical property value of `b`”, a value or an alias of one, for the property `a` (§22.2.2.9.8) -/
  | canonicalPropertyValue
  /-- “scf(`a`)”: what CaseFolding.txt of the Unicode Character Database maps the code point `a` to with its
  simple and common mappings, and `a` itself where it has none (§22.2.2.7.3, §22.2.2.9.5) -/
  | simpleCaseFolding
  /-- “a List of `a` `b` values”, all of them the same (§22.2.2.2) -/
  | listOf
  /-- The elements of the List `a` before its last one, for “iterating backwards from its second-to-last
  element” (§22.2.2.7) -/
  | allButLast
  /-- “the index into `a` of the character that was obtained from element `b`” of the String that `a` is the
  List of characters of: a code point beyond U+FFFF was obtained from two elements. One past the last when the
  String has no element `b` (§22.2.7.2) -/
  | characterIndex
  /-- “a List containing one or more *SyntaxError* objects” (§22.2.3.4) -/
  | syntaxErrors
  /-- “a String in the form of a _patternSymbol_ equivalent to `a` interpreted as UTF-16 encoded Unicode code points …, in
  which certain code points are escaped”: `/` and any |LineTerminator|, as a |RegularExpressionLiteral| with the flags `b`
  needs it (§22.2.6.13.1) -/
  | escapedPattern

  /- ## Objects (§6.1.7, §10.1) -/
  /-- “a newly created object with an internal slot for each name in `a`” (§10.1.12) -/
  | newObject
  /-- “a newly created `a` object”: `a` the intrinsic constructor of an error (§5.2.4.2) -/
  | newError
  /-- “a new built-in function object that, when called, performs the action described by `a` …; the
  new function object has internal slots whose names are the elements of `b`” (§10.3.4) -/
  | newBuiltinFunction
  /-- “`a`'s own property whose key is `b`” (§10.1.5.1) -/
  | ownProperty
  /-- “the value of `a`'s [[`b`]] attribute”: `a` an own property, `b` a field name (§10.1.5.1) -/
  | attribute
  /-- “each own property key P of `a` such that P is an array index, in ascending numeric index
  order” (§10.1.11.1) -/
  | ownArrayIndexKeys
  /-- “each own property key P of `a` such that P is a String and P is not an array index, in
  ascending chronological order of property creation” (§10.1.11.1) -/
  | ownStringKeys
  /-- “each own property key P of `a` such that P is a Symbol, in ascending chronological order of
  property creation” (§10.1.11.1) -/
  | ownSymbolKeys
  /-- “`a`'s intrinsic object named `b`”: a Realm Record and a String such as *"%Array%"*
  (§10.1.14) -/
  | intrinsicNamed
  /-- “a new `a` object whose [[`b`]] internal slot is set to `c`”: `a` is Boolean, Number, String,
  Symbol or BigInt; the object is what that constructor makes of `c`, so a String object is a String
  exotic object with its *"length"* (§7.1.18) -/
  | newWrapper
  /-- “the internal slots listed in” the table of the kind of object `a`, and those §10.3 requires of
  a built-in function object, as a List of field names (§10.2.3, §10.3.4) -/
  | slotsOf
  /-- “the Completion Record that is the result of evaluating `a` in a manner that conforms to the
  specification of `a`. If `b` is ~uninitialized~, the *this* value is uninitialized; else `b`
  provides the *this* value. `c` provides the named parameters. `d` provides the NewTarget value”
  (§10.3.3) -/
  | evaluateBuiltin
  /-- “each property of the Global Object specified in clause 19”, as a List of properties (§9.3.3) -/
  | globalProperties
  /-- “the String value of the property name”: `a` one of `globalProperties` (§9.3.3) -/
  | propertyName
  /-- “the fully populated data Property Descriptor for the property, containing the specified
  attributes for the property. For properties listed in §19.2, §19.3, or §19.4 the value of the
  [[Value]] attribute is the corresponding intrinsic object from `b`”: `a` one of `globalProperties`,
  `b` a Realm Record (§9.3.3) -/
  | propertyDescriptor
  /-- “each |FunctionDeclaration| f that is directly contained in the |StatementList| of any |Block|,
  |CaseClause|, or |DefaultClause| x such that `a` Contains x is *true*”, as a List (§10.2.11), and those that have only
  labels in front of them there (`labelled-function-in-a-block` in DIFFERENCES.md) -/
  | legacyFunctionsAndLabelled

  /- ## Records and environments (§6.2.2, §9.1) -/
  /-- “a new `a`”: a Record of the schema named `a` with no fields, or an Environment Record
  “containing no bindings” (§9.1.2) -/
  | newRecord
  /-- “the value currently bound to `b` in `a`”: an Environment Record and a String (§9.1.1.1.6) -/
  | boundValue
  /-- “the indirection values provided when this binding for `b` was created”: the List of the
  Module Record and the name (§9.1.1.5.1) -/
  | indirection
  /-- “a new Private Name whose [[Description]] is `a`” (§6.2.12) -/
  | newPrivateName
  /-- “a new Symbol whose [[Description]] is `a`” (§20.4.1.1) -/
  | newSymbol
  /-- “the GlobalSymbolRegistry List”: “an append-only List that is globally available. It is shared by
  all realms” (§20.4.2.2) -/
  | symbolRegistry
  /-- “an implementation-defined String source code representation of `a`. The representation must have
  the syntax of a |NativeFunction|. Additionally, if `a` has an [[InitialName]] internal slot and
  `a`.[[InitialName]] is a String, the portion of the returned String that would be matched by
  |NativeFunctionAccessor?| |PropertyName| must be `a`.[[InitialName]]” (§20.2.3.5) -/
  | nativeFunctionSource
  /-- “the implementation-defined list-separator String value appropriate for the host environment's
  current locale (such as *", "*)” (§23.1.3.32) -/
  | listSeparator
  /-- “a new Data Block value consisting of `a` bytes. If it is impossible to create such a Data
  Block, throw a *RangeError* exception” (§6.2.9.1) -/
  | newDataBlock
  /-- “a new Shared Data Block value consisting of `a` bytes. If it is impossible to create such a
  Shared Data Block, throw a *RangeError* exception” (§6.2.9.2) -/
  | newSharedDataBlock

  /- ## Execution contexts and agents (§9.4, §9.6) -/
  /-- “the running execution context” (§9.4) -/
  | runningContext
  /-- “a new execution context” (§9.4) -/
  | newContext
  /-- “a new ECMAScript code execution context” (§9.4). Its PrivateEnvironment is *null* until a step sets
  it: that component is “*null* if there is no containing class”, and ExecuteModule (§16.2.1.7.3.2) never
  sets it. -/
  | newCodeContext
  /-- a field of the Record `a`, or an internal slot of the object `a`, whose name is a value, `b`: a step looks the name up in a table
  (Temporal, `sec-temporal-calendarmergefields`), or it is a String (ECMA-402 §5) -/
  | fieldNamed
  /-- “`a`'s `b`”: the state component `b` of an execution context, such as LexicalEnvironment
  (§9.4) -/
  | component
  /-- “the topmost execution context on the execution context stack whose ScriptOrModule component
  is not *null*”, or ~empty~ “if no such execution context exists” (§9.4.1) -/
  | topScriptContext
  /-- “the second to top element of the execution context stack” (§27.6.3.8) -/
  | secondContext
  /-- the execution contexts on the execution context stack whose resources no call in tail position has discarded, from the running one down
  (DIFFERENCES.md, `caller-of-a-function`) -/
  | executionContexts
  /-- what the *"caller"* of a function is where `a` called it: `a` itself, ~past~ for the one that called `a`, or *null*. `a` is a built-in
  function object, or the name of another kind of code (DIFFERENCES.md, `caller-of-a-function`) -/
  | seenAsCaller
  /-- “the current Realm Record” (§9.4) -/
  | currentRealm
  /-- “the active function object” (§9.4) -/
  | activeFunction
  /-- “the List of arguments that was passed to this function by [[Call]] or [[Construct]]”
  (§15.7.14) -/
  | passedArguments
  /-- “the Agent Record of the surrounding agent” (§9.6) -/
  | agentRecord
  /-- “Resume the suspended evaluation of `a` using `b` as the result of the operation that suspended
  it. Let _result_ be the value returned by the resumed computation”: `a` an execution context, `b` a
  Completion Record, or ~empty~ where nothing waits for it (§27.5.3.3, §27.7.5.2) -/
  | resume
  /-- “Resume `a` passing `b`. If `c` is ever resumed again, let _x_ be the Completion Record with
  which it is resumed”: `a` and `c` execution contexts; the value is _x_ (§27.5.3.7, §27.7.5.3) -/
  | resumeCaller

  /- ## Choices the standard leaves open (§4.2) -/
  /-- “an implementation-defined choice of either `a` or `b`” (§7.1.4.1.3) -/
  | implementationChoice
  /-- “a nondeterministically chosen byte value” (§6.2.9.3) -/
  | anyByte
  /-- “a List of length `a` whose elements are nondeterministically chosen byte values” (§25.1.3.15) -/
  | anyBytes
  /-- “a List whose elements are bytes from” the Data Block `a` “at indices in the interval from `b` (inclusive) to” `b` + `c`
  “(exclusive)” (§25.1.3.16) -/
  | bytesAt
  /-- “the byte elements of `a` concatenated and interpreted as a little-endian bit string encoding of an IEEE 754-2019”
  value of the format that the enum `b` names: binary16, binary32 or binary64. A value of a format is a Number, and every
  encoding of a NaN is *NaN* (§25.1.3.14) -/
  | floatFromBytes
  /-- “a List whose elements are the” bytes “that are the result of converting `a` to IEEE 754-2019” `b` “format using
  roundTiesToEven mode”, in little endian order (§25.1.3.17) -/
  | floatToBytes
  /-- “the byte elements of `a` concatenated and interpreted as a bit string encoding of an unsigned little-endian binary
  number” (§25.1.3.14) -/
  | unsignedFromBytes
  /-- “the byte elements of `a` concatenated and interpreted as a bit string encoding of a binary little-endian two's
  complement number” with as many bits as they have (§25.1.3.14) -/
  | signedFromBytes
  /-- “a List whose elements are the” `b`-byte binary encoding of the integer `a`, or its binary two's complement encoding when
  it is negative, in little endian order (§25.1.3.17) -/
  | integerToBytes
  /-- “the WaiterList Record that is referenced by the pair (`a`, `b`)”, a Shared Data Block and an offset in it: the
  agent cluster has one for each pair, and its List is empty at first (§25.4.3.5) -/
  | waiterList
  /-- “an implementation-defined non-negative mathematical value” that is added to the timeout of a waiting agent
  (§25.4.3.14) -/
  | additionalTimeout
  /-- “the sequence of code points which results from encoding `a` according to the `b` encoding”, `a` a List of bytes and
  `b` "base64" or "base64url" (RFC 4648, sections 4 and 5). “Padding is included if and only if `c` is *false*.” (§23.3.2.3) -/
  | base64
  /-- “the unique sequence of 3 bytes resulting from decoding `a` as base64”, `a` a String of length 4 (§23.3.3.6) -/
  | bytesOfBase64
  /-- “Choose any such _cell_”: a Record of the List `a` whose [[WeakRefTarget]] is ~empty~ (§9.12) -/
  | anyEmptyCell
  /-- The objects and symbols that are held weakly and are “not live” otherwise (§9.9.2), a List; `a` is a List of what the
  environment refers to. No transcription says it: `#collectGarbage` does (`Ecma.Lower.Prose`). -/
  | garbage
  /-- “`a` × 2ℤ<sup>`b`</sup>” (§6.1.6.2.9). No transcription says it: lowering makes it of the product and the power, which has too many
  bits to be written out when `a` is 0 and `b` is large (`Ecma.Lower`). -/
  | shiftLeftBigInt
  /-- “Attempt to parse `a` using `b` as the goal symbol, and analyse the parse result for any early
  error conditions”: the Parse Node, or a List of *SyntaxError* objects (§11.1.6) -/
  | parse
deriving DecidableEq, Repr, Inhabited

/-- Primitives that are true or false. -/
inductive Pred where
  /- ## Numeric values -/
  /-- “`a` is finite” (§6.1.6.1) -/
  | isFinite
  /-- “`a` is even”, an integer (§5.2.6) -/
  | isEven
  /-- “`a` is an odd integral Number” (§6.1.6.1.3) -/
  | isOdd
  /-- “the decimal representation of `a` has `b` or fewer significant digits” (§7.1.4.1.3) -/
  | hasAtMostDigits

  /- ## Lists, Strings and source text -/
  /-- “`a` is empty”, a List or a sequence of code points (§6.2.2) -/
  | isEmpty
  /-- “`a` contains any duplicate entries” (§6.2.2) -/
  | hasDuplicates
  /-- “`a` is an integer index”, a property key (§6.1.7) -/
  | isIntegerIndex
  /-- “`a` and `b` have the same length and the same code units in the same positions” (§7.2.11) -/
  | sameCodeUnits
  /-- “the source text matched by `a` is strict mode code” (§11.2.2.1) -/
  | isStrictModeCode
  /-- “the Directive Prologue of `a` contains a Use Strict Directive”, `a` a Parse Node (§11.2.1) -/
  | hasUseStrictDirective
  /-- “`a` is the same Parse Node as `b`” (§5.1.4) -/
  | sameNode
  /-- “`a` is an instance of `b`”: a Parse Node and a grammar symbol (§5.1.4) -/
  | isInstanceOf
  /-- “any source text is matched by this production”: always, for a Parse Node that exists
  (§13.2.5.1) -/
  | productionMatches
  /-- “this production has a [Yield] parameter” (§13.1.1): whether the Parse Node `a` has the
  grammatical parameter with position `b`, from 0, among those of its nonterminal. The generator gives
  the position. -/
  | hasParameter
  /-- “`a` is some Unicode code point matched by the |`b`| lexical grammar production” (§12.7.1.1) -/
  | isMatchedBy
  /-- “`a` is the StringValue of any |ReservedWord| except for `b`”: `b` a List of the exceptions, as
  source text (§13.1.1) -/
  | isReservedWord
  /-- “`a` contains any code points other than `b`”: `b` a List of code points, as source text
  (§13.2.7.2) -/
  | hasCodePointsOtherThan
  /-- “`a` contains any code point more than once” (§13.2.7.2) -/
  | hasRepeatedCodePoint
  /-- “`a` is the single code point `b`”, for a sequence of code points `a` (§21.4.1.33.2) -/
  | isSingleCodePoint
  /-- “`a` starts with `b`”, Strings (§22.1.3.19.1) -/
  | startsWith
  /-- “`a` starts with `b` followed by `c` or more decimal digits”, for Strings `a` and `b` (§22.1.3.19.1) -/
  | startsWithDigits
  /-- “`a` is a valid JSON text as specified in ECMA-404”, a sequence of code points (§25.5.2.1) -/
  | isJsonText
  /-- “`b` is listed in” the table `a` of the standard, by its id: in the column that `tableValue` looks
  up (§25.5.4.3) -/
  | isInTable
  /-- “This step is reached”: always. An assertion that it is not always fails (§25.5.2.5) -/
  | isReached
  /-- “`a` contains a valid UTF-8 encoding of a Unicode code point”: `a` a List of octets
  (§19.2.6.6) -/
  | isValidUtf8
  /-- “the PropertyNameList of `a` contains any duplicate entries for *"__proto__"* and at least two
  of those entries were obtained from productions of the form PropertyDefinition : PropertyName `:`
  AssignmentExpression” (§13.2.5.1) -/
  | hasDuplicateProto
  /-- “this |ObjectLiteral| is contained within a |Script| that is being parsed for ParseJSON”, or
  “evaluated” for it (§13.2.5.1, §13.2.5.5) -/
  | isForParseJSON
  /-- The implementation does what the correction with the name `a` says, a place where DIFFERENCES.md follows the engines
  instead of the text. -/
  | has
  /-- `a` is an object whose elements are being joined: a call of Array.prototype.join (§23.1.3.18) or
  Array.prototype.toLocaleString (§23.1.3.32) for it has not returned yet. -/
  | isBeingJoined
  /-- The List that is being sorted has the elements of a TypedArray: SortIndexedProperties (§23.1.3.30.1) was called by
  %TypedArray%.prototype.sort (§23.2.3.29) or %TypedArray%.prototype.toSorted (§23.2.3.33) -/
  | isSortingTypedArray
  /-- The List that is being sorted is a copy of an Array's: SortIndexedProperties (§23.1.3.30.1) was called by Array.prototype.toSorted (§23.1.3.34) -/
  | isSortingCopy
  /-- “the source text containing …  is eval code that is being processed by a direct eval”
  (§16.1.1) -/
  | isDirectEval
  /-- “`a` is nested, directly or indirectly (but not crossing function or `static` initialization
  block boundaries), within” one of the nonterminals `b` (§14.8.1, §14.9.1) -/
  | isNestedWithin
  /-- “`a` is contained within” an instance of one of the nonterminals `b` (§15.10.1) -/
  | isContainedWithin
  /-- “`a` is the |FunctionBody| of a |`b`|” (§15.10.1) -/
  | isBodyOf
  /-- “The duplicate entries are only bound by FunctionDeclarations”: of the names `a` declares more
  than once (§14.2.1, §14.12.1) -/
  | duplicatesAreFunctions
  /-- “`a` ultimately derives a phrase that, if used in place of |UnaryExpression|, would produce a
  Syntax Error according to these rules. This rule is recursively applied”: the early errors of
  `delete`, for what is in the parentheses of `a` (§13.5.1.1) -/
  | isDeleteError
  /-- “the PrivateBoundIdentifiers of `a` contains any duplicate entries, unless the name is used once
  for a getter and once for a setter and in no other entries, and the getter and setter are either
  both static or both non-static” (§15.7.1) -/
  | hasPrivateNameConflict

  /- ## Parse Nodes and regular expressions (§22.2) -/
  /-- “`a` is contained within `b`”, both Parse Nodes (§22.2.1.4) -/
  | isWithin
  /-- “`a` occurs before `b`” in the source text, or “contains” it: `a` starts before `b`, both Parse Nodes
  (§22.2.1.3) -/
  | startsBefore
  /-- “every CharSetElement of `a` consists of a single character (including if `a` is empty)” (§22.2.2.7) -/
  | hasOnlyCharacters
  /-- “`a` contains exactly one character” (§22.2.2.9.1) -/
  | hasOnlyOneCharacter
  /-- “there exists a CharSetElement in `a` containing exactly one character _a_ such that Canonicalize(`b`,
  _a_) is `c`”, `b` a RegExp Record (§22.2.2.7.1) -/
  | hasCanonical
  /-- “`b` is a property value or property value alias for the Unicode property `a` listed in
  PropertyValueAliases.txt”, both source texts; false where `a` is no such property (§22.2.1.1) -/
  | isPropertyValue

  /- ## Shared memory (§25.2, §25.4) -/
  /-- “it is not possible to create a Data Block _block_ consisting of `a` bytes”, negated (§25.1.3.1) -/
  | canCreateDataBlock
  /-- “it is impossible to create a new Shared Data Block value consisting of `a` bytes”, negated (§25.2.5.3) -/
  | canCreateSharedDataBlock
  /-- “the surrounding agent is in the critical section for `a`”, a WaiterList Record; without an argument, for any of them
  (§25.4.3.6, §25.4.3.7) -/
  | isInCriticalSection

  /- ## Objects -/
  /-- “`a` has an own property with key `b`” (§10.1.5.1) -/
  | hasOwnProperty
  /-- “`a` is a data property”, an own property (§6.1.7.1) -/
  | isDataProperty
  /-- “`a` is an accessor property”, an own property (§6.1.7.1) -/
  | isAccessorProperty
  /-- “`a` has an `b` internal slot”: `b` is a value that names the slot (§10.1.15) -/
  | hasSlotNamed
  /-- the Record `a` has the field that `b` names, an enum, a String or an integer (ECMA-402 §5) -/
  | hasFieldNamed
  /-- “`a` has all of the internal slots of a `b` instance” (§14.7.5.10.2.1) -/
  | hasSlotsOf
  /-- “`a` is a fully populated Property Descriptor”: “either an accessor descriptor or a data
  descriptor”, with “all of the corresponding fields” (§6.2.6) -/
  | isFullyPopulated
  /-- “`a` does not have any fields”, a Property Descriptor (§10.1.6.3) -/
  | hasNoFields
  /-- “with no own properties”: the object `a` has none (§6.2.6.4) -/
  | hasNoOwnProperties
  /-- “with no non-configurable properties”: every own property of `a` is configurable (§7.3.6) -/
  | allConfigurable
  /-- “`a` is this specification's name of an intrinsic object”, a String such as *"%Array%"*
  (§10.1.13) -/
  | isIntrinsicName
  /-- “replacing the |FunctionDeclaration| `a` with a |VariableStatement| that has `b` as a
  |BindingIdentifier| would not produce any Early Errors for `c`” (§10.2.11), when the other |FunctionDeclaration|s of that
  name in the same block are replaced too (`functions-of-one-name-in-a-block` in DIFFERENCES.md) -/
  | areReplaceable

  /- ## Environments (§9.1.1) -/
  /-- “`a` has a binding for `b`” (§9.1.1.1.1) -/
  | hasBinding
  /-- “the binding for `b` in `a` is an uninitialized binding” (§9.1.1.1.6) -/
  | isUninitialized
  /-- “the binding for `b` in `a` is a mutable binding” (§9.1.1.1.5) -/
  | isMutable
  /-- “the binding for `b` in `a` is a strict binding” (§9.1.1.1.5) -/
  | isStrictBinding
  /-- “the binding for `b` in `a` can be deleted” (§9.1.1.1.7) -/
  | isDeletable
  /-- “the binding for `b` in `a` is an indirect binding” (§9.1.1.5.1) -/
  | isIndirect

  /- ## Dates (§21.4) -/
  /-- “the implementation only supports the UTC time zone”, “does not include local political rules for any
  time zones” (§21.4.1.23, §21.4.1.24) -/
  | hasOnlyUtc
  /-- “`a` is a primary time zone identifier” of this implementation (§21.4.1.23) -/
  | isPrimaryTimeZone
  /-- `a`, a time value, corresponds with a year that can “be represented in the Date Time String Format”
  (§21.4.4.36) -/
  | hasDateTimeString

  /- ## Execution contexts and the host -/
  /-- “the execution context stack is empty” (§9.4.1) -/
  | contextStackEmpty
  /-- “`a` is already suspended”, an execution context (§10.2.1.1) -/
  | isSuspended
  /-- “`a` is the Environment Record for a |Catch| clause”: the one that CatchClauseEvaluation made
  (§19.2.1.3, §14.15.2) -/
  | isForCatchClause
  /-- “the host is a web browser or otherwise supports” the feature of clause `a` of Annex B
  (Annex B.3) -/
  | hostSupports
  /-- “the host is a web browser” (§7.3.28) -/
  | hostIsBrowser
  /-- “an implementation may perform the following steps”: whether it takes a step that the standard leaves to it (§9.12) -/
  | implementationDecides
  /-- “Optionally, set `a`.[[InitialName]] to _name_”: whether the implementation keeps the prefix of `a`, a getter or setter, there (§10.2.9) -/
  | keepsPrefix
deriving DecidableEq, Repr, Inhabited

/-- Primitives that are steps: they change the state and give no value. -/
inductive Action where
  /- ## Lists -/
  /-- “Append `a` to `b`” (§6.2.2) -/
  | append
  /-- “Append to `b` the elements of `a`” (§10.3.4) -/
  | appendAll
  /-- “Insert `a` as the first element of `b`” (§10.2.11) -/
  | prepend
  /-- “Remove `a` from `b`” (§6.2.2) -/
  | remove
  /-- “Remove the first element from `a`” (§6.2.2) -/
  | removeFirst
  /-- “Remove the last element of `a`” (§25.5.4.5) -/
  | removeLast
  /-- “Replace `a` in `b` with `c`” (§15.7.14) -/
  | replace
  /-- “Set all of the bytes of `a` to 0”, a Data Block (§6.2.9.1) -/
  | zeroBytes
  /-- “Append `a` to `b`” when `b` is the [[EventList]] of the running agent's Agent Events Record (§29.2), and `a` a Memory event,
  which takes effect then (§25.1.3.15, §25.1.3.18). No transcription says it: lowering tells such a step from others. -/
  | addEvent
  /-- “Append « `S`, `Sw` » to `b`” when `a` is that List and `b` the [[AgentSynchronizesWith]] of the running agent's Agent Events
  Record: `S` happens before what the agent does next (§25.4.3.5, §29.6.5). Lowering tells such a step from others. -/
  | addSynchronization
  /-- “Store the individual bytes of `a` into” the Data Block `b`, “starting at” `b`[`c`] (§25.1.3.18) -/
  | storeBytes
  /-- “Wait until no agent is in the critical section for `a`, then enter the critical section for `a` (without allowing
  any other agent to enter)”, `a` a WaiterList Record (§25.4.3.6) -/
  | enterCriticalSection
  /-- “Leave the critical section for `a`” (§25.4.3.7) -/
  | leaveCriticalSection
  /-- “suspend the surrounding agent until the time is `a`”: it goes on at that time, or earlier when another agent wakes
  it. The step before it leaves the critical section, and “a notification that arrives after the critical section is
  exited but before the suspension takes effect is not lost” (§25.4.3.11) -/
  | suspendAgent
  /-- “Wake the agent whose signifier is `a` from suspension” (§25.4.3.12) -/
  | wakeAgent
  /-- “Sort `a` according to the lexicographic order of their [[Key]] field, treating the value of each
  such field as a sequence of UTF-16 code unit values” (§13.3.10.2) -/
  | sortByKey

  /-- “Insert `a` into `b` before `c`”: add it “between the given index − 1 and the given index”
  (Infra §5.1) -/
  | insertAt

  /- ## Objects (§10.1) -/
  /-- “Set `a`'s essential internal methods to the default ordinary object definitions specified in
  §10.1” (§10.1.12) -/
  | setOrdinaryMethods
  /-- “Set `a`'s essential internal methods to the definitions specified in” the clause of objects of
  kind `b`, those that `Program.objects` lists. For a Proxy: “except for [[Call]] and [[Construct]]”,
  which are not among the essential ones (§10.4.6.12, §10.5.14) -/
  | setMethodsOf
  /-- “Set `a`.[[`b`]] to the definition specified in” the algorithm `c` (§10.2.3) -/
  | setInternalMethod
  /-- “Create an own data property named `a` of object `b` whose [[Value]], [[Writable]],
  [[Enumerable]], and [[Configurable]] attributes are set to the value of the corresponding field in
  `c` if `c` has that field, or to the attribute's default value otherwise” (§10.1.6.3) -/
  | createDataProperty
  /-- “Create an own accessor property named `a` of object `b` whose [[Get]], [[Set]],
  [[Enumerable]], and [[Configurable]] attributes are set to the value of the corresponding field in
  `c` if `c` has that field, or to the attribute's default value otherwise” (§10.1.6.3) -/
  | createAccessorProperty
  /-- “Replace the property named `a` of object `b` with an accessor property whose [[Configurable]]
  and [[Enumerable]] attributes are set to `c` and `d`, respectively, and whose [[Get]] and [[Set]]
  attributes are set to the value of the corresponding field in `e` if `e` has that field, or to the
  attribute's default value otherwise” (§10.1.6.3) -/
  | replaceWithAccessor
  /-- “Replace the property named `a` of object `b` with a data property whose [[Configurable]] and
  [[Enumerable]] attributes are set to `c` and `d`, respectively, and whose [[Value]] and
  [[Writable]] attributes are set to the value of the corresponding field in `e` if `e` has that
  field, or to the attribute's default value otherwise” (§10.1.6.3) -/
  | replaceWithData
  /-- “For each field name of `c`, set the attribute of that name of the property named `a` of
  object `b` to the value of `c`'s field” (§10.1.6.3) -/
  | setAttributes
  /-- “Remove the own property with name `a` from `b`” (§10.1.10.1) -/
  | removeOwnProperty

  /-- “Initialize the attribute of `a` whose identifier is `b` to `c`”: the field or internal slot that
  the value `b` names (DOM §2.5). A step can also look the name up in a table (Temporal,
  `sec-temporal-preparecalendarfields`), or it is a String (ECMA-402 §5) -/
  | setFieldNamed
  /-- The Record `a` does not have the field with the name `b` any more (ECMA-402 §11.1.2). -/
  | removeField

  /- ## Environments (§9.1.1) -/
  /-- “Create a mutable binding in `a` for `b` and record that it is uninitialized. If `c` is *true*,
  record that the newly created binding may be deleted by a subsequent DeleteBinding call”
  (§9.1.1.1.2) -/
  | createMutable
  /-- “Create an immutable binding in `a` for `b` and record that it is uninitialized. If `c` is
  *true*, record that the newly created binding is a strict binding” (§9.1.1.1.3) -/
  | createImmutable
  /-- “Set the bound value for `b` in `a` to `c`” (§9.1.1.1.4) -/
  | setBoundValue
  /-- “Record that the binding for `b` in `a` has been initialized” (§9.1.1.1.4) -/
  | recordInitialized
  /-- “Remove the binding for `b` from `a`” (§9.1.1.1.7) -/
  | removeBinding
  /-- “Create an immutable indirect binding in `a` for `b` that references `c` and `d` as its target
  binding and record that the binding is initialized” (§9.1.1.5.5) -/
  | createIndirect

  /- ## Execution contexts (§9.4) -/
  /-- “Push `a` onto the execution context stack; `a` is now the running execution context” (§9.4) -/
  | pushContext
  /-- “Remove `a` from the execution context stack and restore `b` as the running execution context”
  (§9.4) -/
  | restoreContext
  /-- “Remove `a` from the execution context stack and restore the execution context that is at the
  top of the execution context stack as the running execution context” (§27.5.3.1) -/
  | removeContext
  /-- “Suspend `a`” (§9.4) -/
  | suspend
  /-- “Resume the context that is now on the top of the execution context stack as the running execution
  context” (§16.1.6) -/
  | resumeTopContext
  /-- “Discard all resources associated with the current execution context” (§15.10.3) -/
  | discardResources
  /-- “Perform any necessary implementation-defined initialization of `a`” (§10.3.3) -/
  | initializeContext
  /-- “Set the code evaluation state of `a` such that when evaluation is resumed for that execution
  context, `b` will be called with no arguments” (§27.5.3.1) -/
  | setResumption
  /-- “When the |FunctionDeclaration| `a` is evaluated, perform the following steps in place of the
  |FunctionDeclaration| Evaluation algorithm”: `b` a closure (§10.2.11) -/
  | replaceEvaluation
  /-- “Set the `b` of `a`”, a state component of an execution context, to `c` (§9.4) -/
  | setComponent

  /- ## Garbage collection (§9.9.3) -/
  /-- “If a set of objects and/or symbols _S_ is not live, an ECMAScript implementation may perform the following steps atomically”:
  those of the List `a` that can be taken together are; `b` is a List of what the environment refers to, and the
  FinalizationRegistries that lost a target are appended to the List `c`. Only `#collectGarbage` says it. -/
  | takeGarbage

  /- ## Realms (§9.3) -/
  /-- “Set fields of `a` with the values listed in Table 6 …”: the well-known intrinsic objects,
  created for the Realm Record `a` (§9.3.2) -/
  | createIntrinsics
deriving DecidableEq, Repr, Inhabited

end Ecma.Notation
