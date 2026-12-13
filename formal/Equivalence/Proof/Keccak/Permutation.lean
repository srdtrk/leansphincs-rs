import Equivalence.Proof.Keccak.Linear
import Equivalence.Proof.Keccak.Iota

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

set_option maxRecDepth 8000

theorem permutation : PermutationCorrect := by
  intro st
  unfold keccak_f keccak_f_loop0
  apply loop.spec_decr_nat (fun (_,r) => 24 - r.val)
    (fun (s,r) => r.val ≤ 24 ∧
      (keccakRC.drop r.val).foldl round (state s) = keccakF1600 (state st))
  · rintro ⟨s,r⟩ h
    simp only at *
    obtain ⟨hr,he⟩ := h
    by_cases hlt : r.val < 24
    · apply linear_step _ _ hlt
      intro a rc hrc ha
      step with rows
      step*
      refine ⟨by omega,?_,by omega⟩
      have hconst : word rc = keccakRC[r.val]'(by exact hlt) := by
        simp only [← constants,List.getElem_map,hrc]
      have ht : state t = chi (linear (state s)) := by rw [t_post,ha]
      have hz : pick t 0#usize = t.val[0]'(by simp) := by simp [pick]
      rw [List.drop_eq_getElem_cons (show r.val < keccakRC.length from hlt),List.foldl_cons] at he
      rw [hz,iota _ _ _ ht,hconst,r1_post]
      exact he
    · have hdone : r.val = 24 := by omega
      rw [hdone,List.drop_of_length_le (by decide),List.foldl_nil] at he
      unfold keccak_f_loop0.body
      step
      split
      · scalar_tac
      · step*
  · simp [keccakF1600]

end Equivalence
