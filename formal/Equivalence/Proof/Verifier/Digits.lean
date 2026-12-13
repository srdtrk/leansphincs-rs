import Equivalence.Proof.Verifier.Endian
import Equivalence.Proof.Verifier.Wots

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash
def nibbles (xs : Spec.Bytes) :=
  (List.range 36).map fun i => Spec.toNat xs / 2^(256 - 4*(i+1)) % 16

theorem digitSum (x : Digits) (xs : Spec.Bytes) (he : x.val.map UScalar.val = nibbles xs) :
    verify.digits_from_hash_loop ⟨x.to_slice, 0⟩ 0#usize ⦃ sum => sum.val = (nibbles xs).sum ⦄ := by
  let ns := nibbles xs
  have hn : ns.length = 36 := by simp [ns,nibbles]
  unfold verify.digits_from_hash_loop
  apply loop.spec_decr_nat (fun (it,_) => 36-it.i)
    (fun (it,s) => it.slice = x.to_slice ∧ s.val = (ns.take it.i).sum ∧ s.val ≤ it.i*15)
  · rintro ⟨⟨v,k⟩,s⟩ h
    simp only [verify.digits_from_hash_loop.body, core.slice.iter.IteratorSliceIter.next] at *
    obtain ⟨rfl,hs,hb⟩ := h
    split
    · rename_i hi
      have hk : k < 36 := by simpa [Slice.length] using hi
      have hkn : k < ns.length := by omega
      have hd : (x.to_slice[k]'hi).val = ns[k] := by
        have h := congrArg (fun l => l[k]?) he
        simpa [ns, List.getElem?_eq_getElem, hk, show k < (nibbles xs).length from hkn,
          Array.to_slice, Slice.getElem_Nat_eq] using h
      have hsmall : ns[k] ≤ 15 := by
        simp [ns,nibbles]
        omega
      simp only [bind_ok]
      step as ⟨t,ht⟩
      rw [← List.take_append_getElem hkn, List.sum_append]
      simp only [List.sum_singleton,ht,← hs]
      omega
    · rename_i hi
      have hk : 36 ≤ k := by simpa [Slice.length] using hi
      rw [List.take_of_length_le (by omega)] at hs
      step*
  · simp

theorem extractDigits (h : Hash) (xs : Spec.Bytes) (hl : xs.length = 32)
    (he : bytes h.val = xs.take 18) :
    core.array.from_fn 36#usize
      verify.digits_from_hash.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize h ⦃ ds =>
      ds.val.map UScalar.val = nibbles xs ⦄ := by
  apply arrayFrom
  · simp [nibbles]
  intro j hj
  have hi : j.val < 36 := by simpa [nibbles] using hj
  have hb : j.val / 2 < h.val.length := by simp; omega
  have hbyte := congrArg (fun ys => ys[j.val/2]?) he
  have hval : (nibbles xs)[j.val] = h.val[j.val/2].val / 2^(4-4*(j.val%2)) % 16 := by
    simp [nibbles, nibble xs hl j.val hi]
    simp [bytes, show j.val / 2 < 18 by omega, hl] at hbyte
    rw [← hbyte, asByte]
  simp only [verify.digits_from_hash.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut]
  step*

theorem digits (hk : KeccakCorrect) : DigitsCorrect := by
  intro pos m counter
  unfold KeccakCorrect at hk
  unfold verify.digits hash.Position.adrs verify.digits_from_hash params.T
  step
  step with Equivalence.adrs
  iterate 4 step
  step with hk as ⟨h, hh⟩
  simp_all [hash.ENCODING, bytes]
  step with extractDigits h _ (keccak_len _) hh as ⟨x,hx⟩
  unfold SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  apply WP.spec_bind (digitSum x _ hx)
  intro sum hsum
  split <;> simp_all [Spec.digits, Spec.ENCODING, Spec.T, Spec.V, nibbles]

end Equivalence
