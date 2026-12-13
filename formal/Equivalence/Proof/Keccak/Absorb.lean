import Equivalence.Proof.Keccak.State

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leanSphincs.Model leanSphincs.Keccak leansphincs.keccak

theorem write (b : Block) (n : Nat) (v : Slice U8) (h : n + v.length ≤ 136) :
    (b.val.setSlice! n v.val).take (n+v.length) = b.val.take n ++ v.val := by
  have hn : (b.val.take n ++ v.val).length = n + v.length := by
    simp [Nat.min_eq_left (show n ≤ 136 by omega)]
  have he : min v.val.length (b.val.length - n) = v.val.length := by
    apply Nat.min_eq_left
    simpa [Slice.length] using (show v.length ≤ 136 - n by omega)
  rw [List.setSlice!, he, List.take_length]
  exact hn ▸ List.take_left (l₁ := b.val.take n ++ v.val) (l₂ := b.val.drop (n+v.length))

theorem absorb (hx : XorCorrect) (hp : PermutationCorrect) (s : Sponge) (part : Slice U8)
    (hs : s.at.val < 136) : s.absorb part ⦃ t =>
      t.at.val < 136 ∧ ∀ ys, process t ys = process s (bytes part.val ++ ys) ⦄ := by
  unfold XorCorrect at hx
  unfold PermutationCorrect at hp
  unfold Sponge.absorb Sponge.absorb_loop
  apply loop.spec_decr_nat (fun (_,p) => p.length)
    (fun (t,p) => t.at.val < 136 ∧ ∀ ys, process t (bytes p.val ++ ys) = process s (bytes part.val ++ ys))
  · rintro ⟨t,p⟩ h
    simp only [Sponge.absorb_loop.body, keccak.RATE] at *
    obtain ⟨ht,he⟩ := h
    step
    split
    · simp_all [bytes]
    · step*
      all_goals try scalar_tac
      all_goals
        have hle : t.at.val + now.length ≤ 136 := by scalar_tac
        have hd : later.length < p.length := by scalar_tac
        have hw : bytes ((index_mut_back s1).val.take i6.val) = pending t ++ bytes now.val := by
          rw [s1_post, s_post2, i6_post, Slice.len_val, write _ _ _ hle]
          simp [pending, bytes]
        have hsplit : bytes p.val = bytes now.val ++ bytes later.val := by
          simp [now_post2, now_post3, bytes]
        refine ⟨by scalar_tac, ?_, hd⟩
        intro ys
        rw [← he, hsplit]
        unfold process
      · have hi : i6.val = 136 := by scalar_tac
        rw [hi, List.take_of_length_le (by simp)] at hw
        have hlen : (pending t ++ bytes now.val).length = 136 := by rw [← hw]; simp [bytes]
        simp only [a2_post,a1_post,hw,List.append_assoc]
        rw [← List.append_assoc (pending t), full _ _ hlen]
        simp [pending,bytes]
      · simp [pending] at hw ⊢
        rw [hw]
        simp
  · exact ⟨hs,fun _ => rfl⟩

end Equivalence
