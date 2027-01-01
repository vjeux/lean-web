import Crypto.Pkix.Certificate

/-!
# Name constraints

A CA can say in which part of the space of names "all subject names in subsequent certificates in a certification path MUST be located" (RFC 5280, 4.2.1.10), with what RFC 9549, 2.2
says of addresses for mail and RFC 9598, 6 of those that are not of ASCII. The names of a certificate are held to subtrees that the certificates above it permit, or exclude.
-/

namespace Crypto.Pkix

open Crypto.Asn1

/-! ## Whether a name is in a subtree -/

/-- What is known of whether a name is in a subtree. "[I]f the application […] encounters a critical name constraints extension that specifies other values for minimum or maximum for a name form that
appears in a subsequent certificate, the application MUST either process these fields or reject the certificate", and the same for forms of names that it does not know (RFC 5280, 4.2.1.10): that is
`unknown`. -/
inductive Within where
  | yes | no | unknown
deriving DecidableEq, Repr

/-- "Any DNS name that can be constructed by simply adding zero or more labels to the left-hand side of the name satisfies the name constraint. For example, www.host.example.com would satisfy the
constraint but host1.example.com would not" (RFC 5280, 4.2.1.10), with a "case-insensitive exact match on a label-by-label basis" (RFC 5280, 7.2). No name at all is in every one. -/
def dnsWithin (own constraint : String) : Bool :=
  let (own, constraint) := ((lower own).splitOn ".", (lower constraint).splitOn ".")
  constraint == [""] || constraint.length ≤ own.length && own.drop (own.length - constraint.length) == constraint

/-- A host in what a constraint on URIs and on addresses for mail says: "When the constraint begins with a period, it MAY be expanded with one or more labels. That is, the constraint ".example.com" is
satisfied by both host.example.com and my.host.example.com. However, the constraint ".example.com" is not satisfied by "example.com". When the constraint does not begin with a period, it specifies a
host" (RFC 5280, 4.2.1.10). -/
def hostWithin (own constraint : String) : Bool :=
  let (own, constraint) := ((lower own).toList, (lower constraint).toList)
  match constraint with
  | '.' :: _ => constraint.length < own.length && own.drop (own.length - constraint.length) == constraint
  | _ => own == constraint

/-- An address for mail in a constraint: "the constraint "example.com" is satisfied by any mail address at the host "example.com"", and "To specify any address within a domain, the constraint is
specified with a leading period (as with URIs)" (RFC 9549, 2.2). A constraint that is "the complete mail address" is of RFC 5280, 4.2.1.10; RFC 9549 has taken it out, and who makes certificates may
still have it: it holds for that address alone. What is no address, or no host, nobody can say. -/
def mailWithin (own constraint : String) (isLocal : List Char → Bool := isLocalPart) : Within :=
  let say (is : Bool) : Within := if is then .yes else .no
  match mailbox? own isLocal, mailbox? constraint with
  | some _, some _ => say (GeneralName.matches asciiOnly (.rfc822 own) (.rfc822 constraint))
  | some (_, host), none => if constraint.toList.contains '@' then .unknown else say (hostWithin host constraint)
  | none, _ => .unknown

/-- The host of a URI with "an authority component with a host name specified as a fully qualified domain name" (RFC 5280, 4.2.1.10), without the user's name and the port: `none` for one without an
authority, or whose host is an address. -/
def hostOfUri? (own : String) : Option String := do
  let chars := own.toList
  let scheme := chars.takeWhile (· != ':')
  let '/' :: '/' :: rest := chars.drop (scheme.length + 1) | none
  let authority := rest.takeWhile fun c => !['/', '?', '#'].contains c
  let behindUser := (authority.reverse.takeWhile (· != '@')).reverse
  guard (behindUser.head? != some '[')
  let host := behindUser.takeWhile (· != ':')
  let labels := (String.ofList host).splitOn "."
  -- A name whose last label has nothing but digits is an address (RFC 3986, 3.2.2).
  guard (!host.isEmpty && !((labels.getLast?).any fun last => !last.isEmpty && last.all (·.isDigit)))
  return String.ofList host

/-- An address in a range: "For IPv4 addresses, the iPAddress field of GeneralName MUST contain eight (8) octets, encoded in the style of RFC 4632 (CIDR) to represent an address range […]. For IPv6
addresses, the iPAddress field MUST contain 32 octets similarly encoded. For example, a name constraint for "class C" subnet 192.0.2.0 is represented as the octets C0 00 02 00 FF FF FF 00" (RFC 5280,
4.2.1.10). -/
def addressWithin (own constraint : ByteArray) : Bool :=
  constraint.size = 2 * own.size && (List.range own.size).all fun i => own[i]! &&& constraint[own.size + i]! == constraint[i]! &&& constraint[own.size + i]!

/-- Whether a mask is one of CIDR: ones and behind them zeros. -/
def isRange (own : ByteArray) : Bool :=
  let mask := (List.range (own.size / 2)).flatMap fun i => let b := own[own.size / 2 + i]!; (List.range 8).map fun bit => b.toNat.testBit (7 - bit)
  (own.size = 8 || own.size = 32) && !((mask.dropWhile id).any id)

/-- "[T]he SmtpUTF8Mailbox name form of otherName" (RFC 9598, 3), by its identifier. -/
def smtpUtf8Mailbox : List Nat := [1, 3, 6, 1, 5, 5, 7, 8, 9]

/-- An address for mail that is not of ASCII, from the octets of its UTF8String: "The UTF8String encoding MUST NOT contain a Byte Order Mark (BOM)" (RFC 9598, 3). -/
def smtpUtf8Of (own : ByteArray) : Option String := do
  let (.utf8, characters) ← Attribute.string? { type := [], value := own } | none
  guard (!characters.isEmpty && !characters.contains 0xFEFF)
  return String.ofList (characters.map Char.ofNat)

/-- Whether a name is in a subtree, for a name and a base of the same form. "The constraint MUST be specified as a fully qualified domain name" for URIs, and one whose URI has no such host is one for
which "the application MUST reject the certificate" (RFC 5280, 4.2.1.10). Nobody says here what is in a subtree of addresses of X.400, of parties of EDI and of registered identifiers, and of other
names but RFC 9598's, whose constraints are those of the form `rfc822Name`. -/
def GeneralName.within (prepare : Preparation) (own : GeneralName) (subtree : Subtree) : Within :=
  let say (is : Bool) : Within := if is then .yes else .no
  if subtree.minimum != 0 || subtree.maximum.isSome then .unknown
  else match own, subtree.base with
  | .directory own, .directory base => say (own.isWithin prepare base)
  | .dns own, .dns base => say (dnsWithin own base)
  | .rfc822 own, .rfc822 base => mailWithin own base
  | .other type value, .rfc822 base => if type = smtpUtf8Mailbox then
      match smtpUtf8Of value with
      -- "If the resulting name constraint domain starts with a "." character, then […] a suffix of the resulting subject alternative name domain MUST match the name constraint (including the leading
      -- ".") octet for octet", otherwise the whole domain has to (RFC 9598, 6).
      | some own => if (mailbox? base).isSome then .no else mailWithin own base (fun first => !first.isEmpty)
      | none => .unknown
    else .unknown
  | .uri own, .uri base => match hostOfUri? own with
    | some host => say (hostWithin host base)
    | none => .unknown
  | .ip own, .ip base => if isRange base then say (addressWithin own base) else .unknown
  | _, _ => .unknown

/-- The form of names that a constraint of some form is about: those of RFC 9598 are held to the constraints on `rfc822Name` (RFC 9598, 6). -/
def GeneralName.constrainedAs : GeneralName → Nat
  | .other type _ => if type = smtpUtf8Mailbox then 1 else 0
  | own => own.form

/-! ## Constraints from several certificates -/

/-- The state variables `permitted_subtrees` and `excluded_subtrees` (RFC 5280, 6.1.2 b and c). A certificate with a constraint makes the permitted ones "the intersection of its previous value and
the value indicated in the extension field", for each form of names that it has, and the excluded ones "the union" (RFC 5280, 6.1.4 g). So a name is permitted when it is in one of the subtrees of its
form of each certificate that has some, and the lists stay as they are. -/
structure Subtrees where
  permitted : List (List Subtree) := []
  excluded : List Subtree := []
  /-- The forms of names, by their numbers, whose set of permitted ones is empty: "If the set for a name type is empty, then the certification path will be considered invalid if any certificate in the certification path includes
  a name of that name type" (RFC 5280, 6.1.1 h). No certificate makes one empty, only whoever asks. -/
  forbidden : List Nat := []

/-- How many subtrees there are. -/
def Subtrees.size (own : Subtrees) : Nat := (own.permitted.map List.length).sum + own.excluded.length

/-- With the constraints of one more certificate. -/
def Subtrees.and (own : Subtrees) (more : NameConstraints) : Subtrees :=
  { own with permitted := own.permitted ++ more.permitted.toList, excluded := own.excluded ++ more.excluded.getD [] }

/-- Whether a name with a wildcard stands for one that is in a subtree, though it isn't one itself: `*.example.com` stands for `bar.example.com`. "The semantics of subject alternative names that include wildcard
characters […] are not addressed by this specification. Applications with specific requirements MAY use such names, but they must define the semantics" (RFC 5280, 4.2.1.6), and by RFC 9525, 6.3 a wildcard
"can only match one label". So one that stands for an excluded name is excluded, and one is permitted only as it is written, when all that it stands for is. -/
def GeneralName.reaches : GeneralName → GeneralName → Bool
  | .dns own, .dns base => match (lower own).splitOn ".", (lower base).splitOn "." with
    | "*" :: rest, _ :: others => rest == others
    | _, _ => false
  | _, _ => false

/-- What is wrong with a name by the subtrees: that it isn't permitted (RFC 5280, 6.1.3 b), that it is excluded (6.1.3 c), or that nobody can say it. "Restrictions apply only when the specified name
form is present", and "Any name matching a restriction in the excludedSubtrees field is invalid regardless of information appearing in the permittedSubtrees" (RFC 5280, 4.2.1.10). -/
def Subtrees.wrong? (prepare : Preparation) (own : Subtrees) (name : GeneralName) : Option Fault :=
  let form := name.constrainedAs
  let ofForm (all : List Subtree) : List Subtree := all.filter (·.base.form = form)
  let excluded := (ofForm own.excluded).map fun one => if name.reaches one.base then .yes else name.within prepare one
  if excluded.contains .yes then some ⟨"RFC 5280, 6.1.3 c", "a name is in a subtree that is excluded"⟩
  else if excluded.contains .unknown then some ⟨"RFC 5280, 4.2.1.10", "nobody here can say whether a name is in a subtree that is excluded"⟩
  else if own.forbidden.contains form then some ⟨"RFC 5280, 6.1.3 b", "no name of this form is permitted"⟩
  else (own.permitted.map ofForm).findSome? fun all =>
    let answers := all.map (name.within prepare)
    if all.isEmpty || answers.contains .yes then none
    else if answers.contains .unknown then some ⟨"RFC 5280, 4.2.1.10", "nobody here can say whether a name is in a subtree that is permitted"⟩
    else some ⟨"RFC 5280, 6.1.3 b", "a name is in no subtree that is permitted"⟩

/-- The names of a certificate that constraints are about: "Restrictions of the form directoryName MUST be applied to the subject field in the certificate (when the certificate includes a non-empty
subject field) and to any names of type directoryName in the subjectAltName extension", and "When constraints are imposed on the rfc822Name name form, but the certificate does not include a subject
alternative name, the rfc822Name constraint MUST be applied to the attribute of type emailAddress in the subject distinguished name" (RFC 5280, 4.2.1.10). -/
def Certificate.constrainedNames (own : Certificate) : List GeneralName :=
  let subject := if own.subject.isEmpty then [] else [GeneralName.directory own.subject]
  let addresses := if own.subjectAltName.isSome then [] else own.subject.flatten.filterMap fun one =>
    if one.type = emailAddress then one.string?.map fun (_, characters) => GeneralName.rfc822 (String.ofList (characters.map Char.ofNat)) else none
  subject ++ own.subjectAltName.getD [] ++ addresses

end Crypto.Pkix
