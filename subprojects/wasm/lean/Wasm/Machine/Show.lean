import Wasm.Machine.Config

/-!
# How values are shown

For whoever reads results: a number with its type, and a floating-point number as the rational number that it is, or as what else it is.
-/

namespace Wasm.Machine

/-- A floating-point number: its value, an infinity, or a NaN with its payload. -/
def floatText {N : Nat} : fN N → String
  | .POS m => magnitude m
  | .NEG m => "-" ++ magnitude m
where
  magnitude : FNMag N → String
    | .INF => "inf"
    | .NAN m _ => s!"nan:0x{String.ofList (Nat.toDigits 16 m)}"
    | m => ((Spec.fmag_ N m).map toString).getD "?"

def valueText : Val → String
  | .CONST .I32 c => s!"i32 {c.toNat}"
  | .CONST .I64 c => s!"i64 {c.toNat}"
  | .CONST .F32 c => s!"f32 {floatText c}"
  | .CONST .F64 c => s!"f64 {floatText c}"
  | .VCONST _ c => s!"v128 0x{String.ofList (Nat.toDigits 16 c.toNat)}"
  | .REF_I31_NUM i => s!"i31 {i.toNat}"
  | .REF_NULL_ADDR => "null"
  | .REF_STRUCT_ADDR a => s!"structure {a}"
  | .REF_ARRAY_ADDR a => s!"array {a}"
  | .REF_FUNC_ADDR a => s!"function {a}"
  | .REF_EXN_ADDR a => s!"exception {a}"
  | .REF_HOST_ADDR a => s!"host {a}"
  | .REF_EXTERN _ => "extern"

def Outcome.text : Outcome → String
  | .values vs => "[" ++ ", ".intercalate (vs.map valueText) ++ "]"
  | .trap why => s!"trap: {why.text}"
  | .exception a => s!"exception {a}"
  | .exhausted d most => Limit.above d.text most

instance : ToString Outcome := ⟨Outcome.text⟩

end Wasm.Machine
