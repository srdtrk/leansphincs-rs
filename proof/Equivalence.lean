import Equivalence.Wots
import Equivalence.Fors

open Aeneas Aeneas.Std leansphincs leanSphincs
namespace Equivalence

theorem verifier (hk : KeccakCorrect) (hd : DigestCorrect) (hx : DigitsCorrect)
    (key : Buf 36#usize) (msg : Message) (sig : Signature) :
    (do
      let vk ← verify.VerifyingKey.from_bytes key
      verify.VerifyingKey.verify vk msg sig) ⦃ result =>
        result = outcome (run (Spec.verify (bytes key.val) (bytes msg.val) (bytes sig.val))) ⦄ :=
  verifyBytes hd (fors hk) (layer hk (wots hk hx)) key msg sig

end Equivalence

open Lean in
run_cmd do
  for ax in ← collectAxioms ``Equivalence.verifier do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"Unexpected verifier axiom {ax}"
