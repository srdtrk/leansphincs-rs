import Generated
import Scheme.Spec

/-! How to run the upstream specification and compare its values with the Rust translation. -/

open Aeneas Aeneas.Std leansphincs leanSphincs
namespace Equivalence

open OracleComp OracleSpec leanSphincs.Model

/-- The concrete interpretation from upstream Tests.Spec. -/
def oracle : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

def run {α : Type} (x : Spec.Perm α) : α := Id.run (simulateQ oracle x)

abbrev Buf (n : Usize) := Aeneas.Std.Array U8 n
abbrev Hash := Buf 18#usize
abbrev bytes (xs : List U8) : Spec.Bytes := xs.map fun b => b.val.toUInt8

abbrev Message := Buf 36#usize
abbrev Signature := Buf 5646#usize

/-- The public API must return exactly the indicated Rust result, without panicking. -/
def outcome (valid : Bool) : core.result.Result Unit leansphincs.Error :=
  if valid then .Ok () else .Err .InvalidSignature

def KeccakCorrect : Prop := ∀ (n : Usize) (a b c d e : Slice U8), n.val ≤ 32 →
  keccak.keccak256 n a b c d e ⦃ h =>
    bytes h.val = (run (Spec.keccak256
      (bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val ++ bytes e.val))).take n.val ⦄

end Equivalence
