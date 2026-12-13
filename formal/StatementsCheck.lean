import Equivalence

/-!
Spell out the input sizes, both Rust results and the hash contract independently
of the aliases in the model. A weakened theorem must fail to typecheck here.
-/

open Aeneas Aeneas.Std leansphincs leanSphincs Equivalence

example (xs : List U8) : bytes xs = xs.map (fun b => b.val.toUInt8) := rfl

open OracleComp OracleSpec leanSphincs.Model in
example {α : Type} (x : Spec.Perm α) :
    run x = Id.run (simulateQ (fun q => match q with
      | .inl n => (0 : Fin (n + 1))
      | .inr (.forward s) => Keccak.keccakF1600 s
      | .inr (.inverse s) => s) x) := rfl

example (key msg : Aeneas.Std.Array U8 36#usize) (sig : Aeneas.Std.Array U8 5646#usize) :
    (do
      let vk ← verify.VerifyingKey.from_bytes key
      verify.VerifyingKey.verify vk msg sig) ⦃ result =>
        result = if run (Spec.verify (bytes key.val) (bytes msg.val) (bytes sig.val))
          then .Ok () else .Err .InvalidSignature ⦄ :=
  Equivalence.verifier key msg sig

example (n : Usize) (a b c d e : Slice U8) (hn : n.val ≤ 32) :
    keccak.keccak256 n a b c d e ⦃ h =>
      bytes h.val = (run (Spec.keccak256
        (bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val ++ bytes e.val))).take n.val ⦄ :=
  Equivalence.keccak256 n a b c d e hn
