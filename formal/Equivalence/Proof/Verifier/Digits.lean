import Equivalence.Proof.Verifier.Endian
import Equivalence.Proof.Verifier.Wots

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash
def nibbles (xs : Spec.Bytes) :=
  (List.range 36).map fun i => Spec.toNat xs / 2^(256 - 4*(i+1)) % 16

theorem digitsLoop (h : Hash) (xs : Spec.Bytes) (hl : xs.length = 32)
    (he : bytes h.val = xs.take 18) (init : Digits) :
    verify.digits_from_hash_loop h init 0#usize 0#usize ⦃ ds sum =>
      ds.val.map UScalar.val = nibbles xs ∧ sum.val = (nibbles xs).sum ⦄ := by
  let ns := nibbles xs
  have hn : ns.length = 36 := by simp [ns, nibbles]
  unfold verify.digits_from_hash_loop
  apply loop.spec_decr_nat (fun (_,_,i) => 36-i.val) (fun (ds,s,i) =>
    (ds.val.take i.val).map UScalar.val = ns.take i.val ∧
    s.val = (ns.take i.val).sum ∧ s.val ≤ i.val*15)
  · rintro ⟨ds,s,i⟩ hi
    simp only [verify.digits_from_hash_loop.body, params.V] at *
    obtain ⟨hd, hs, hb⟩ := hi
    split
    · rename_i hlt
      have hi : i.val < 36 := by scalar_tac
      have hn' : i.val < ns.length := by omega
      have j : i.val / 2 < h.val.length := by simp; omega
      have hbyte := congrArg (fun ys => ys[i.val/2]?) he
      have hval : ns[i.val] = h.val[i.val/2].val / 2^(4-4*(i.val%2)) % 16 := by
        simp [ns, nibbles, nibble xs hl i.val hi]
        simp [bytes, show i.val / 2 < 18 by omega, hl] at hbyte
        rw [← hbyte, asByte]
      step*
      have hdig : digit.val = ns[i.val] := by
        rw [hval, digit_post, i7_post, UScalar.val_and, i6_post, Nat.shiftRight_eq_div_pow]
        simp [i5_post, i4_post, i3_post, i2_post, i1_post]
        exact Nat.and_two_pow_sub_one_eq_mod _ 4
      have hsmall : digit.val ≤ 15 := by rw [hdig, hval]; omega
      rw [i8_post, a_post, Array.set_val_eq, store_next _ _ (by scalar_tac), hd,
          ← List.take_append_getElem hn', List.sum_append]
      simp [hdig, ← hs, sum1_post]
      omega
    · have hlo : 36 ≤ i.val := by scalar_tac
      rw [List.take_of_length_le (show ds.val.length ≤ i.val by simpa),
        List.take_of_length_le (by omega)] at hd
      rw [List.take_of_length_le (by omega)] at hs
      exact (WP.spec_ok _).mpr ⟨hd, hs⟩
  · simp

theorem digits (hk : KeccakCorrect) : DigitsCorrect := by
  intro pos m counter
  unfold KeccakCorrect at hk
  unfold verify.digits hash.Position.adrs verify.digits_from_hash params.T
  step
  step with Equivalence.adrs
  step
  step
  step
  step with hk as ⟨h, hh⟩
  have hem : (Aeneas.Std.Array.empty U8).val = [] := rfl
  simp_all [hash.ENCODING, bytes]
  step with digitsLoop h _ (keccak_len _) hh
  split <;> simp_all [Spec.digits, Spec.ENCODING, Spec.T, Spec.V, nibbles]

end Equivalence
