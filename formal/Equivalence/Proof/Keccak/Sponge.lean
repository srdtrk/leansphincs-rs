import Equivalence.Proof.Keccak.Absorb
import Equivalence.Proof.Keccak.Finish

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


theorem digest_sponge (hx : XorCorrect) (hp : PermutationCorrect) (hq : SqueezeCorrect)
    (n : Usize) (sp : Sponge) (hn : n.val ≤ 32) (hs : sp.at.val < 136) :
    Sponge.digest n sp ⦃ (a,_) => bytes a.val = (output (process sp [])).take n.val ⦄ := by
  unfold Sponge.digest
  unfold PermutationCorrect at hp
  unfold SqueezeCorrect at hq
  step
  step with finish hx
  step*
  have hl : s.length = n.val := by simp [Slice.length,s_post]
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ (s1_post1.trans hl),s1_post,hl,a_post,self1_post]
  simp only [process, List.append_nil,last _ _ (show (pending sp).length < 136 by simp [pending,bytes,hs])]

theorem hash_sponge (hx : XorCorrect) (hp : PermutationCorrect) (hq : SqueezeCorrect) :
    KeccakCorrect := by
  intro n a b c d e hn
  have ha := absorb hx hp
  have hd := digest_sponge hx hp hq
  unfold keccak.keccak256 Sponge.new
  step*
  have hz : state (Aeneas.Std.Array.repeat 25#usize 0#u64) = Vector.replicate 25 0 := by
    ext i hi
    interval_cases i <;> rfl
  rw [a_post,sponge5_post1,sponge4_post1,sponge3_post1,sponge2_post1,sponge1_post1,hash_run]
  simp [process,pending,hz,bytes]

end Equivalence
