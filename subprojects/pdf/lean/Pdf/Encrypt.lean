import Pdf.Write

/-!
# Writing an encrypted file (ISO 32000-2, 7.6)

An owner's password and a user's lead to the entries of the encryption dictionary, and all strings and streams are encrypted (7.6.4.1:
0xa2f5f7bb, 0xe882b299). Whatever a writer draws by chance (the key of a file, salts and vectors) comes from a function that is given. The
file itself is written by `Pdf.Write`, whose updates keep `Encrypt` in the trailer (7.6.2: 0xdc5c9455).
-/

namespace Pdf.Encrypt

open Crypto (Block)

/-- What a writer draws by chance: 16 bytes for each string and each stream of an object, from 0 on. The object 0, which no file has, stands
for the file, with its key and its salts. An update needs another one than the file before it: an object that it changes keeps its key, and
no two data of one key can have the same vector. -/
abbrev Chance := (object use : Nat) → Block

/-- The passwords; without one for the owner that of the user counts (7.6.4.4.2: 0xfd72352d). -/
structure Passwords where
  owner : Option String := none
  user : String := ""

/-- How a file is to be encrypted. -/
structure Choice where
  /-- 2 to 4, or 6, which is the only one that is not deprecated. -/
  revision : Nat := 6
  /-- How many bytes the key of the file has. -/
  length : Nat := 32
  /-- `P`. Of the bits that nobody uses, 1 and 2 are 0, and 7, 8, 10 and 13 to 32 are 1 (table 22: 0x335dd4fa, 0x39fe8dce, 0x01aad503). -/
  permissions : Int := -4
  encryptsMetadata : Bool := true
  /-- For strings and streams. -/
  method : Method := .aes256
  /-- For embedded files, if they have another one. The standard security handler is said to know one filter (7.6.4.1, 0xec29e5ad), so that
  a file has either these encrypted or all but these, or everything. Two methods in one file are for who tests a reader. -/
  embedded : Option Method := none

namespace Choice

/-- Whether an encryption dictionary can say that (tables 20, 21 and 25): RC4 with 5 bytes in revision 2 and with 5 to 16 in revision 3,
where all data are encrypted, RC4 or AES-128 in revision 4, and AES-256 in revision 6. -/
def isPossible (choice : Choice) : Bool :=
  let methods := choice.method :: choice.embedded.toList
  match choice.revision with
  | 2 => choice.length = 5 && methods = [.rc4] && choice.encryptsMetadata
  | 3 => 5 ≤ choice.length && choice.length ≤ 16 && methods = [.rc4] && choice.encryptsMetadata
  | 4 => choice.length = 16 && !methods.contains .aes256
  | 6 => choice.length = 32 && methods.all fun method => method = .aes256 || method = .identity
  | _ => false

/-- What is no file that an encryption dictionary can describe. -/
def wrong : Stop := .wrong ⟨0, .encryption⟩

/-- The security handler with all of its entries, and the key of the file (algorithms 3 to 5 and 8 to 10). In revision 6 the key is drawn
(7.6.4.4.1: 0x3dd4e90f). -/
def handler (choice : Choice) (passwords : Passwords) (identifier : ByteArray) (chance : Chance) :
    Except Stop (Handler × ByteArray) := do
  if !choice.isPossible then throw wrong
  let bytes (password : String) : Except Stop ByteArray := do
    match ← Handler.bytesOf? choice.revision password with
    | some bytes => return bytes
    | none => throw wrong
  let user ← bytes passwords.user
  let owner := (← passwords.owner.mapM bytes).getD user
  -- With nothing but its embedded files encrypted a file has one password (7.6.4.1, 0x86cc3aca).
  if choice.method = .identity && owner ≠ user then throw wrong
  let handler : Handler := {
    revision := choice.revision, length := choice.length, permissions := choice.permissions
    encryptsMetadata := choice.encryptsMetadata, identifier }
  match if choice.revision ≤ 4 then older handler owner user else sixth handler owner user with
  | some all => return all
  | none => throw wrong
where
  older (handler : Handler) (owner user : ByteArray) : Option (Handler × ByteArray) := do
    let handler := { handler with owner := ← handler.ownerEntry owner user }
    return ({ handler with user := ← handler.userEntry user }, handler.fileKey user)
  sixth (handler : Handler) (owner user : ByteArray) : Option (Handler × ByteArray) := do
    let key := (chance 0 0).bytes ++ (chance 0 1).bytes
    let salts (use : Nat) := ((chance 0 use).bytes.extract 0 8, (chance 0 use).bytes.extract 8 16)
    let (entry, userKey) ← Handler.entries6 user .empty key (salts 2).1 (salts 2).2
    let (own, ownerKey) ← Handler.entries6 owner entry key (salts 3).1 (salts 3).2
    let sealed ← handler.sealPermissions key ((chance 0 4).bytes.extract 0 4)
    return ({ handler with user := entry, userKey, owner := own, ownerKey, sealed }, key)

/-- The crypt filters of a file by their names: the one that the standard security handler knows (7.6.4.1: 0xec29e5ad), and another one if
embedded files have another method. What stays as it is has the filter `Identity`, which is always there (table 26, 0xc4aeffff). -/
def filters (choice : Choice) : List (String × Method) :=
  let methods := ((choice.method :: choice.embedded.toList).filter (· ≠ .identity)).eraseDups
  ["StdCF", "Files"].zip methods

/-- The name of the filter for a method. -/
def nameFor (choice : Choice) (method : Method) : Object :=
  .name (((choice.filters.find? (·.2 = method)).map (·.1)).getD "Identity")

/-- The encryption dictionary (tables 20, 21 and 25). Its strings and numbers are there themselves (7.6.2: 0x3cff627a). In the versions 4
and 5 it names a filter for strings and streams, and `EFF` another one for embedded files (table 20, 0xcd8e6d30). A filter says that the
password is needed when the file opens (0xec29e5ad), or when an embedded file does, if nothing else is encrypted (0xe6c510e0). Its `Length`
is in bytes (table 25: 0x69f85f5b, 0x0a7ae6c0, 0x4a6d527f, 0x8bef62ae). -/
def dictionary (choice : Choice) (handler : Handler) : Dictionary :=
  let version : Int := match choice.revision with
    | 2 => 1
    | 3 => 2
    | 4 => 4
    | _ => 5
  let sixth : Dictionary := if choice.revision = 6 then
    [("OE", .string handler.ownerKey), ("UE", .string handler.userKey), ("Perms", .string handler.sealed)] else []
  let filter (method : Method) : Object :=
    .dictionary [("Type", .name "CryptFilter"), ("CFM", .name (nameOf method)), ("Length", .integer choice.length),
      ("AuthEvent", .name (if choice.method = .identity then "EFOpen" else "DocOpen"))]
  let filters : Dictionary := if version < 4 then [("Length", .integer (8 * choice.length))] else
    [("CF", .dictionary (choice.filters.map fun (name, method) => (name, filter method))), ("StmF", choice.nameFor choice.method),
      ("StrF", choice.nameFor choice.method), ("EncryptMetadata", .boolean choice.encryptsMetadata)]
      ++ choice.embedded.toList.map fun method => ("EFF", choice.nameFor method)
  [("Filter", .name "Standard"), ("V", .integer version), ("R", .integer choice.revision), ("O", .string handler.owner),
    ("U", .string handler.user), ("P", .integer choice.permissions)] ++ sixth ++ filters
where
  nameOf : Method → String
    | .identity => "None"
    | .rc4 => "V2"
    | .aes128 => "AESV2"
    | .aes256 => "AESV3"

end Choice

/-- What encrypts the objects of a file for `Pdf.Write`, with their strings and their data (7.6.2: 0x4b619b2f; 7.6.3.3: 0xf2250ab3), for a
new file as well as for an update of one that is open. `place` has all of its objects. What a reader finds unencrypted stays as it is, and a
stream that asks for a filter that the file does not have can't be written. `embedded` are the files in it, `File.embeddedFiles place`: whoever asks
for all objects collects them once. -/
def encrypted (security : Security) (place : Place) (embedded : Std.TreeSet Nat) (chance : Chance) : Write.Seal := fun number generation object => do
  if security.dictionary = some (number, generation) then return object
  let (_, key) ← security.opened
  let sealed (method : Method) (isObjectKey : Bool) (use : Nat) (data : ByteArray) : Option ByteArray :=
    method.encrypt (if isObjectKey then method.objectKey key number generation else key) (chance number use) data
  let one (bytes : ByteArray) : StateT Nat Option ByteArray := fun use =>
    (sealed security.strings true use bytes).map (·, use + 1)
  let (value, use) ← (object.eachString one).run 0
  match value with
  | .stream entries data =>
    let (method, isObjectKey) ← security.streamMethod? place (embedded.contains number) number generation entries
    return .stream entries (← sealed method isObjectKey use data)
  | value => return value

/-- A new encrypted file. The encryption dictionary is one more object, which `Encrypt` in the trailer leads to (table 15). `ID` has to be
there itself, with two strings of 16 bytes or more (0x9b71178a, 0x6f1e1f4a), of which the first one is a part of what the key is made of. -/
def file (version : Version) (objects : List (Nat × Object)) (trailer : Dictionary) (choice : Choice) (passwords : Passwords)
    (chance : Chance) (isCompressed : Bool := false) : Except Stop ByteArray := do
  let identifier ← match trailer.lookup "ID" with
    | some (.array [.string first, .string second]) => if 16 ≤ min first.size second.size then pure first else throw Choice.wrong
    | _ => throw Choice.wrong
  let (handler, key) ← choice.handler passwords identifier chance
  let own := Write.size (objects.map (·.1))
  let all := objects ++ [(own, .dictionary (choice.dictionary handler))]
  let trailer := Write.set trailer [("Encrypt", .reference own 0)]
  let place : Place := { version, objects := Objects.of all }
  let security : Security := {
    handler, opened := some (.owner, key), strings := choice.method, streams := choice.method
    embedded := choice.embedded.getD choice.method, named := choice.filters, dictionary := some (own, 0) }
  let encrypt := encrypted (security.withMetadata place trailer) place (File.embeddedFiles place) chance
  match if isCompressed then Write.compressedFile? version all trailer [own] (encrypt := encrypt)
    else Write.file? version all trailer (encrypt := encrypt) with
  | some bytes => return bytes
  | none => throw Choice.wrong

end Pdf.Encrypt
