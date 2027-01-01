import Ecma.Gen.Es2026.AnnexB.Next.Later.Program
import Ecma.Lower.Program
import EcmaParse.Es2026.AnnexB.Next.Later.Parser
import NodeHost.Gen.V8
import NodeHost.Memory
import Web.Gen.Encoding.R202612.Program
import Web.Gen.Infra.R202607.Program
import Web.Gen.Url.R202608.Program

/-!
# The algorithms of V8 among those of the standards

V8's algorithms call those of ECMA-262, and ada's those of the URL Standard, by their names. Linked with these they are one program, and the machine runs it.
-/

namespace NodeHost

open Ecma Ecma.Machine

/-- ES2026 with Annex B and with the texts that came after it and that V8 ships (`EcmaEngine.Profile.v8` says what of them it lacks), the standards of the web that Node's C++ asks for, and V8. -/
def linked : Except Notation.LinkError Notation.Program := Notation.Program.link
  [Ecma.Gen.Es2026.AnnexB.Next.Later.program, Web.Gen.Infra.R202607.program, Web.Gen.Encoding.R202612.program, Web.Gen.Url.R202608.program, NodeHost.Gen.v8]

def program? : Except String Machine.Program :=
  match linked with
  | .ok p => .ok (lower p EcmaParse.Es2026.AnnexB.Next.Later.edition.ops)
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"

/-- The algorithms that C++ always asks for: they compile a text, or make a realm, and no part of C++ that begins anew should do that again. -/
def asksAlways (alg : AlgId) : Bool :=
  [n%"v8::ScriptCompiler::CompileFunction", n%"v8::ScriptCompiler::CompileUnboundScript", n%"v8::Context::New", n%"v8::Script::Compile",
    n%"v8::ScriptCompiler::CompileModule(v8::Isolate*, v8::ScriptCompiler::Source*, v8::ScriptCompiler::CompileOptions, v8::ScriptCompiler::NoCacheReason)"].any (Nat.beq alg ·)

/-- V8 for C++, with the machine's program. -/
@[instance_reducible] def runner (P : Machine.Program) : Runner := ⟨P, small, asksAlways⟩

end NodeHost
