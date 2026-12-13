import Equivalence.Proof.Verifier.Bits
import Equivalence.Proof.Verifier.Composition
import Equivalence.Proof.Verifier.Hash

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open Spec

def fields (xs : Bytes) := (List.range 16).map fun i => field xs (10*i) 10

theorem indices (d : Digest) (init : Indices) :
    verify.parse_digest_loop d init 0#usize ⦃ a =>
      a.val.map UScalar.val = fields (bytes d.val) ⦄ := by
  let rs := fields (bytes d.val)
  have hr : rs.length = 16 := by simp [rs, fields]
  unfold verify.parse_digest_loop
  apply loop.spec_decr_nat (fun (_,i) => 16-i.val)
    (fun (a,i) => (a.val.take i.val).map UScalar.val = rs.take i.val)
  · rintro ⟨a,i⟩ h
    simp only [verify.parse_digest_loop.body, params.A, params.K] at *
    split
    · have hi : i.val < rs.length := by scalar_tac
      step
      step with bits
      step*
      constructor
      · rw [c1_post, a_post, Array.set_val_eq, store_next _ _ (by scalar_tac), h,
          ← List.take_append_getElem hi]
        simp_all [rs, fields]
      · omega
    · rw [List.take_of_length_le (show a.val.length ≤ i.val by scalar_tac),
        List.take_of_length_le (by scalar_tac)] at h
      exact (WP.spec_ok _).mpr h
  · simp

def parsed (xs : Bytes) := (field xs 161 23 * 32 + field xs 187 5, fields xs)

theorem parse (d : Digest) :
    verify.parse_digest d ⦃ i a => (i.val, a.val.map UScalar.val) = parsed (bytes d.val) ∧
      ∀ s ∈ a.val, s.val < 1024 ⦄ := by
  unfold verify.parse_digest
  step with indices as ⟨a, ha⟩
  step with bits as ⟨x,hx⟩
  step
  · cases System.Platform.numBits_eq <;> simp [*]
  step with bits as ⟨y,hy⟩
  step
  have hb : y.val < 2^5 := by rw [hy]; exact Nat.mod_lt _ (by decide)
  have hx' : x.val < 2^23 := by rw [hx]; exact Nat.mod_lt _ (by decide)
  have hm : x.val <<< 5 < Usize.size := by rw [Nat.shiftLeft_eq]; scalar_tac
  constructor
  · rw [i3_post, UScalar.val_or, i1_post, Nat.mod_eq_of_lt hm, ← Nat.shiftLeft_add_eq_or_of_lt hb,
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
  have hp := parse
  step*
  simp_all [Spec.digest, bytes, parsed_eq _ (keccak_len _)]

end Equivalence
