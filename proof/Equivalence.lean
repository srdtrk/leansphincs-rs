import Equivalence.Digits
import Equivalence.Digest
import Equivalence.Fors
import Equivalence.Permutation
import Equivalence.Sponge
import Equivalence.Squeeze
import Equivalence.Xor

open Aeneas Aeneas.Std leansphincs leanSphincs
namespace Equivalence

theorem keccak256 : KeccakCorrect := hash_sponge xorCorrect permutation squeeze

/-- For all fixed-size inputs, decoding the key and verifying succeeds in the Aeneas
    semantics and returns exactly the Rust result corresponding to upstream verification. -/
theorem verifier
    (key : Buf 36#usize) (msg : Message) (sig : Signature) :
    (do
      let vk ← verify.VerifyingKey.from_bytes key
      verify.VerifyingKey.verify vk msg sig) ⦃ result =>
        result = outcome (run (Spec.verify (bytes key.val) (bytes msg.val) (bytes sig.val))) ⦄ := by
  have hk := keccak256
  exact verifyBytes (digest hk) (fors hk) (layer hk (wots hk (digits hk))) key msg sig

end Equivalence

open Lean in
run_cmd do
  for ax in ← collectAxioms ``Equivalence.verifier do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"Unexpected verifier axiom {ax}"
