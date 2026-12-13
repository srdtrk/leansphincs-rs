import Equivalence.Proof.Verifier.Bits
import Equivalence.Proof.Verifier.Composition
import Equivalence.Proof.Verifier.Hash

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open Spec

def fields (xs : Bytes) := (List.range 16).map fun i => field xs (10*i) 10

def parsed (xs : Bytes) := (field xs 161 23 * 32 + field xs 187 5, fields xs)

theorem parse (d : Digest) :
    (do
      let x ← verify.bits d 161#usize 23#usize
      let a ← x <<< 5#i32
      let y ← verify.bits d 187#usize 5#usize
      let idx ← lift (a ||| y)
      let is ← core.array.from_fn 16#usize
        verify.digest.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize d
      ok (idx, is)) ⦃ i a => (i.val, a.val.map UScalar.val) = parsed (bytes d.val) ∧
      ∀ s ∈ a.val, s.val < 1024 ⦄ := by
  step with bits as ⟨x,hx⟩
  step
  · cases System.Platform.numBits_eq <;> simp [*]
  step with bits as ⟨y,hy⟩
  step
  step with arrayFrom UScalar.val (fields (bytes d.val)) as ⟨a,ha⟩
  · simp [fields]
  · intro j hj
    simp [fields] at hj
    simp only [verify.digest.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut, params.A]
    step
    step with bits
    simp_all [fields]
  have hb : y.val < 2^5 := by rw [hy]; exact Nat.mod_lt _ (by decide)
  have hx' : x.val < 2^23 := by rw [hx]; exact Nat.mod_lt _ (by decide)
  have hm : x.val <<< 5 < Usize.size := by rw [Nat.shiftLeft_eq]; scalar_tac
  constructor
  · rw [idx_post, UScalar.val_or, a_post, Nat.mod_eq_of_lt hm, ← Nat.shiftLeft_add_eq_or_of_lt hb,
      Nat.shiftLeft_eq, hx, hy, ha]
    rfl
  · intro s hs
    have hs' : s.val ∈ fields (bytes d.val) := ha ▸ List.mem_map_of_mem hs
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hs'
    rw [← hi]
    exact Nat.mod_lt _ (by decide)

theorem toNat_append (xs ys : Bytes) :
    toNat (xs ++ ys) = 2^(8*ys.length) * toNat xs + toNat ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [toNat]
  | append_singleton ys b ih =>
    rw [← List.append_assoc, append_byte, ih, append_byte, List.length_append,
      List.length_singleton, Nat.mul_add 8, Nat.mul_one, pow_add]
    ring

theorem parsed_eq (xs : Bytes) (hl : xs.length = 32) :
    parsed (xs.take 24) =
      (toNat ((xs.drop 20).take 3) % 2^23 * 2^5 + (xs.getD 23 0).toNat % 2^5,
       (List.range K).map fun c => toNat (xs.take 20) / 2^(160 - A*(c+1)) % 2^A) := by
  have h24 : (xs.take 24).length = 24 := by simp [hl]
  have low (n : Nat) (h : n ≤ 24) :
      toNat (xs.take 24) / 2^(8*(24-n)) = toNat (xs.take n) := by
    have ht := drop_low ((xs.take 24).take n) ((xs.take 24).drop n)
    rwa [List.take_append_drop, List.length_drop, h24, List.take_take, Nat.min_eq_left h] at ht
  have ht : xs.take 23 = xs.take 20 ++ (xs.drop 20).take 3 := by
    simpa [List.take_take, List.drop_take] using (List.take_append_drop 20 (xs.take 23)).symm
  unfold parsed
  apply Prod.ext
  · simp only [field, h24]
    have h23 := low 23 (by decide)
    have hlast := byte_at (xs.take 24) 23 (by omega)
    simp [h24] at hlast
    simp [ht, toNat_append, hl] at h23
    simp [List.getD, hl]
    omega
  · simp only [fields, K]
    apply List.map_congr_left
    intro i hi
    simp at hi
    unfold field
    rw [h24, ← low 20 (by decide), Nat.div_div_eq_div_mul, ← pow_add, A,
      show 8*24-(10*i+10) = 8*(24-20) + (160-10*(i+1)) by omega]

theorem digest (hk : KeccakCorrect) : DigestCorrect := by
  intro r p root m
  unfold KeccakCorrect at hk
  unfold verify.digest
  have hf : bytes params.FRAME.val = Spec.FRAME := by decide +kernel
  iterate 6 step
  step with hk
  apply WP.spec_mono (parse d)
  rintro ⟨idx,is⟩ ⟨he,hbound⟩
  simp_all [Spec.digest, bytes, parsed_eq _ (keccak_len _)]

end Equivalence
