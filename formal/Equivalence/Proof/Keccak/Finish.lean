import Equivalence.Proof.Keccak.State

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak


theorem clearEnd (b : Block) (n : Usize) (hn : n.val < 136) :
    Sponge.finish_loop b n ⦃ a => bytes a.val =
      bytes (b.val.take n.val) ++ List.replicate (136-n.val) 0 ⦄ := by
  unfold Sponge.finish_loop
  apply loop.spec_decr_nat (fun (_,j) => 136 - j.val)
    (fun (a,j) => n.val ≤ j.val ∧ j.val ≤ 136 ∧
      a.val.take j.val = b.val.take n.val ++ List.replicate (j.val-n.val) 0#u8)
  · rintro ⟨a,j⟩ h
    simp only [Sponge.finish_loop.body, RATE] at *
    obtain ⟨hl,hu,he⟩ := h
    split
    · step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [j1_post,a1_post,Array.set_val_eq, ← List.take_append_getElem (by simp; scalar_tac),
        List.getElem_set_self, List.take_set_of_le (by omega), he,
        show j.val + 1 - n.val = j.val - n.val + 1 by omega, List.replicate_succ',List.append_assoc]
    · step*
      have hj : j.val = 136 := by scalar_tac
      rw [hj,List.take_of_length_le (by simp)] at he
      simp [he,bytes]
  · simp [hn.le]

theorem finish (hx : XorCorrect) (s : Sponge) (hs : s.at.val < 136) :
    s.finish 1#u8 ⦃ t => state t.state = mix (state s.state) (padBlock padFirst (pending s)) ⦄ := by
  unfold XorCorrect at hx
  unfold Sponge.finish RATE
  step with clearEnd
  step*
  have hl : (pending s).length = s.at.val := by simp [pending,bytes,Nat.min_eq_left hs.le]
  have hfirst : bytes a1.val =
      ((pending s ++ List.replicate (136-s.at.val) 0).modify s.at.val (· ^^^ padFirst)) := by
    have hz : (pending s ++ List.replicate (136-s.at.val) 0)[s.at.val]? = some 0 := by
      rw [List.getElem?_append_right hl.le,hl,Nat.sub_self, List.getElem?_replicate]
      simp [hs]
    rw [a1_post, Array.set_val_eq, bytes,List.map_set, ← bytes,a_post,List.modify_eq_set,hz]
    rfl
  rw [a3_post,padBlock,rate,hl,← hfirst,a2_post, Array.set_val_eq, bytes,List.map_set,
    ← bytes, List.modify_eq_set, ← i_post, List.getElem?_eq_getElem (by simp [bytes,i_post])]
  congr 2
  simp [bytes, i2_post, i1_post]
  rfl

end Equivalence
