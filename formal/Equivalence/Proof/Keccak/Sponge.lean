import Equivalence.Proof.Keccak.Absorb
import Equivalence.Proof.Keccak.Finish

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

theorem absorb_parts (hx : XorCorrect) (hp : PermutationCorrect)
    (s : Sponge) (parts : Slice (Slice U8)) (hs : s.at.val < 136) :
    Sponge.absorb_parts (Shared0T.Insts.CoreMarkerCopy (Slice U8))
      (core.convert.IntoFrom (core.convert.FromSame (Slice U8))) s parts ⦃ t =>
        t.at.val < 136 ∧ process t [] = process s (parts.val.flatMap fun p => bytes p.val) ⦄ := by
  unfold Sponge.absorb_parts SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  unfold Sponge.absorb_parts_loop
  apply loop.spec_decr_nat (fun (it,_) => it.slice.val.length - it.i)
    (fun (it,t) => t.at.val < 136 ∧
      process t ((it.slice.val.drop it.i).flatMap fun p => bytes p.val) =
        process s (parts.val.flatMap fun p => bytes p.val))
  · rintro ⟨it,t⟩ h
    simp only [Sponge.absorb_parts_loop.body, core.slice.iter.IteratorSliceIter.next] at *
    obtain ⟨ht,he⟩ := h
    split
    · rename_i hi
      have hi' : it.i < it.slice.val.length := hi
      rw [List.drop_eq_getElem_cons hi', List.flatMap_cons] at he
      simp only [core.convert.IntoFrom.into, core.convert.FromSame.from, bind_ok]
      step with absorb hx hp as ⟨u, hu, hu'⟩
      refine ⟨hu, ?_, by omega⟩
      rw [hu']
      exact he
    · rename_i hi
      have hn : it.slice.val.length ≤ it.i := Nat.le_of_not_gt hi
      rw [List.drop_of_length_le hn, List.flatMap_nil] at he
      step*
  · exact ⟨hs,rfl⟩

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
  intro n parts hn
  have ha := absorb_parts hx hp
  have hd := digest_sponge hx hp hq
  unfold keccak.keccak256 Sponge.new
  step*
  have hz : state (Aeneas.Std.Array.repeat 25#usize 0#u64) = Vector.replicate 25 0 := by
    ext i hi
    interval_cases i <;> rfl
  rw [a_post,sponge1_post1,hash_run]
  simp [process,pending,hz,bytes]

end Equivalence
