import NodeHost.Openssl.Basic

/-!
# What our OpenSSL says of itself, line by line

`crates/node-source/tests/openssl/names.cc` asks the pinned release for its objects, its algorithms, its errors and its curves, and prints a line for each. These are the lines that the same questions have here, where all of it is from
OpenSSL's own files (`NodeHost.Openssl.Names`). `NodeHost.Calls.NamesTest` holds the one to the other.
-/

namespace NodeHost.Openssl.Lines

def line (what : String) (cells : List String) : String := "\t".intercalate (what :: cells)
def listed (all : List String) : String := "|".intercalate all
def settings (all : List Gen.Setting) : String := listed (all.map fun (name, kind, size) => s!"{name}:{kind}:{size}")

/-- The names that are there when a script begins, by their numbers. -/
def known : List String := Names.first.all.toList.zipIdx.map fun (all, i) => line "known" [toString (i + 1), listed all]

def objects : List String := Gen.objects.map fun own => line "object" [toString own.nid, own.short, own.long, dotted own.arcs]

def ofDigest (own : Digest) : List String := [own.nid, own.size, own.blockSize].map toString ++ [hexadecimal own.flags, own.name]
def ofCipher (own : Cipher) : List String := [own.nid, own.blockSize, own.keySize, own.ivSize].map toString ++ [hexadecimal own.flags, own.name]

/-- The names of the older methods in the order of `EVP_MD_do_all_sorted` and its like, and behind them the method that has none. -/
def older {α : Type} (what : String) (kind : OlderKind) (places : Std.HashMap String (Nat ⊕ String)) (methodAt : Nat → Option α) (nid : α → Nat) (cells : α → List String) (none_ : α) : List String :=
  (olderInOrder kind).map (fun own => match own.leads with
    | .inl i => line what (own.name :: ((methodAt i).map cells).getD [])
    | .inr to_ => line s!"{what}-alias" [own.name, to_, toString (((placeBy places own.name).bind methodAt).map nid |>.getD 0)]) ++ [line what ("" :: cells none_)]

def olderDigests : List String := older "digest" .digest olderDigestPlaces (fun i => match Gen.addedDigests[i]? with | some (.method own) => some (ofOlderDigest own) | _ => none) (·.nid) ofDigest (ofOlderDigest Gen.nullDigest)
def olderCiphers : List String := older "cipher" .cipher olderCipherPlaces (fun i => match Gen.addedCiphers[i]? with | some (.method own) => some (ofOlderCipher own) | _ => none) (·.nid) ofCipher (ofOlderCipher Gen.nullCipher)

/-- The algorithms of a kind in a library that nobody has asked for another one: each with all its names, and with what is said of the one at a place. -/
def provided (what : String) (kind : Kind) (cells : Nat → List String) : List String :=
  let names := Names.stored.bring kind
  (names.inOrder kind).map fun i => line s!"provided-{what}" (listed (names.named (names.number (((namesOf kind)[i]?.bind (·.head?)).getD ""))) :: cells i)

def ofAlgorithm (all : List Gen.Algorithm) (i : Nat) : List String := match all[i]? with
  | some own => [own.names.headD "", settings own.settings]
  | none => []
def ofCoder (all : List Gen.Algorithm) (i : Nat) : List String := match all[i]? with
  | some own => [own.properties, settings own.settings]
  | none => []

def allProvided : List String :=
  provided "digest" .digest (fun i => ((digests[i]?).map ofDigest).getD [] ++ [settings (((Gen.digests[i]?).map (·.settings)).getD [])])
  ++ provided "cipher" .cipher (fun i => ((ciphers[i]?).map ofCipher).getD [] ++ [settings (((Gen.ciphers[i]?).map (·.settings)).getD [])])
  ++ provided "mac" .code (ofAlgorithm Gen.macs) ++ provided "kdf" .derivation (ofAlgorithm Gen.derivations) ++ provided "random" .generator (ofAlgorithm Gen.generators)
  ++ provided "key" .key (fun i => match Gen.keys[i]? with | some own => [own.names.headD "", settings own.settings, settings own.forNew] | none => [])
  ++ provided "exchange" .exchange (ofAlgorithm Gen.exchanges) ++ provided "signature" .signature (ofAlgorithm Gen.signatures) ++ provided "encryption" .encryption (ofAlgorithm Gen.encryptions)
  ++ provided "encapsulation" .encapsulation (ofAlgorithm Gen.encapsulations) ++ provided "decoder" .decoder (ofCoder Gen.decoders) ++ provided "encoder" .encoder (ofCoder Gen.encoders)
  -- No function asks a store for its parameters.
  ++ provided "store" .store (fun i => (ofCoder Gen.stores i).take 1)

def errors : List String :=
  (Gen.parts.mergeSort fun a b => a.1 ≤ b.1).map (fun (n, text) => line "part" [toString n, text])
  ++ (Gen.reasons.toArray.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1).toList.map (fun (part, n, text) => line "reason" [toString part, toString n, text])
  ++ Gen.verifications.map fun (n, text) => line "verification" [toString n, text]

/-- The ends of lines and the tabs in a comment stand there in words. -/
def curves : List String := Gen.curves.map fun own => line "curve" [toString own.nid, (own.comment.replace "\n" "\\n").replace "\t" "\\t", own.nist.getD ""]

def all : List String := known ++ objects ++ olderDigests ++ olderCiphers ++ allProvided ++ errors ++ curves

/-- A line with what it says and no more: the program has the names with a number in the order in which it has asked for them, and each as it has written it. -/
def meant (own : String) : String := match own.splitOn "\t" with
  | ["known", n, names] => line "known" [n, listed ((names.splitOn "|").map key).mergeSort]
  | _ => own

/-- The lines that are only in the release, or only here, and those that stand elsewhere. -/
def differ (wanted : List String) : List String :=
  let (wanted, ours) := (wanted.map meant, all.map meant)
  let pairs := (wanted.zip ours).filterMap fun (w, o) => if w == o then none else some s!"the release: {w}\nhere: {o}"
  pairs ++ (if wanted.length = ours.length then [] else [s!"{wanted.length} lines in the release, {ours.length} here"])

end NodeHost.Openssl.Lines
