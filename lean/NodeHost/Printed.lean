import NodeHost.Others

/-!
# Calls of a library, in the release and here

The files of `crates/node-source/tests/openssl` are in C++ and say with `printf` what OpenSSL gives for some calls. They run in the pinned Node as addons, and `NodeHost.Calls.…Test` has the same files in Lean, made by the reader that
Node's own C++ goes through (`node_source::said`). Here they get C's library and OpenSSL as Node's C++ does, and what they print is taken together.
-/

namespace NodeHost.Calls

export NodeHost (Asked)

open Node.Cpp (M Ptr Store)
open NodeProgram.Gen (OutsideC OutsideOpenssl)

/-- Nobody is called back. -/
def nobody : Asked := .all (Node.Cpp.missing "a function that nobody calls back here")

/-- The two libraries for a file whose functions `back` calls back, one call in the other at most so many times. -/
def libraries (back : OutsideC → OutsideOpenssl → Asked) : Nat → Thunk (OutsideC × OutsideOpenssl)
  | 0 => Thunk.pure (cApi nobody, opensslApi nobody)
  | n + 1 => Thunk.mk fun _ =>
    let asked := Asked.later (Thunk.mk fun _ => let below := (libraries back n).get; back below.1 below.2)
    (cApi asked, opensslApi asked)

/-- What a file prints that begins with these variables: its lines, or behind them why it stops. -/
def printed (variables : Store) (back : OutsideC → OutsideOpenssl → Asked) (calls : OutsideC → OutsideOpenssl → M Unit) : List String :=
  let there := (libraries back 1000000).get
  -- There is a directory with nothing in it.
  let files : Disk.Files :=
    { inodes := #[{ content := .link "", mode := 0 }, { content := .directory 1 [] true, mode := 0o755 }]
      open_ := #[{ what := .input .empty true }, { what := .output .stdout, flags := 1 }, { what := .output .stderr, flags := 1 }], descriptors := [(0, 0, false), (1, 1, false), (2, 2, false)] }
  let program : M Unit := do
    let (one, two) := (← C.fileOf 1, ← C.fileOf 2)
    let (out, err) := (← Node.Cpp.alloc 8, ← Node.Cpp.alloc 8)
    Node.Cpp.store out one
    Node.Cpp.store err two
    modifyKernel fun k => { k with stdout := out, stderr := err }
    calls there.1 there.2
  -- Some numbers for who asks for random ones: a file prints nothing that depends on them, for the release has others. The hash of a number is that number, and its bytes are nearly all 0.
  let random := (List.range 600000).map fun n => hash (toString n)
  let world : World := { inner := { store := Js.empty, agent := 0, contexts := [], handles := #[], blocks := [], weak := [], kernel := { files, random } } }
  let text (w : World) : String :=
    let bytes := w.inner.kernel.effects.reverse.foldl (init := ByteArray.empty) fun all effect => match effect with
      | .write .stdout bytes => all ++ bytes
      | _ => all
    (String.fromUTF8? bytes).getD "no UTF-8\n"
  match program ⟨variables, world⟩ with
  | .ok _ s => lines (text s.world)
  | .error why s => lines (text s.world) ++ [s!"{repr why}"]
where
  /-- The lines of a text, whose last one ends as the others do. -/
  lines (text : String) : List String := (text.splitOn "\n").dropLast

end NodeHost.Calls
