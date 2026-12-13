import Equivalence.Proof.Verifier.Hash
import Proof.Spec.BridgeKeygen

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

abbrev Node := Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes
abbrev RustNode (T : Type) := core.ops.function.Fn T (Usize × Usize × Slice U8) Hash

def tailClimb (f : Node) (v : Spec.Bytes) (index : Nat) (path : Spec.Bytes) (z : Nat) :=
  run (((Spec.chunks (path.drop (z * 18)) 18).zipIdx z).foldlM (fun value (sibling, j) =>
    f (j + 1) (index / 2 ^ (j + 1))
      (if index / 2 ^ j % 2 = 0 then value ++ sibling else sibling ++ value)) v)

theorem climb {T : Type} (inst : RustNode T) (node : T) (f : Node)
    (v : Hash) (index : Usize) (path : Slice U8)
    (hlen : path.length % 18 = 0) (hmax : path.length ≤ 324)
    (hn : ∀ (z i : Usize) (x : Slice U8), z.val ≤ path.length / 18 → i.val ≤ index.val →
       inst.call node (z,i,x) ⦃ y => bytes y.val = run (f z.val i.val (bytes x.val)) ⦄) :
    verify.climb inst node v index path ⦃ y =>
      bytes y.val = run (Spec.climb f (bytes v.val) index.val (Spec.chunks (bytes path.val) Spec.N)) ⦄ := by
  let finish (x : Hash) (z : Nat) := tailClimb f (bytes x.val) index.val (bytes path.val) z
  unfold verify.climb verify.climb_loop
  apply loop.spec_decr_nat (fun (_, z) => path.length / 18 - z.val)
    (fun (x,z) => finish x z.val = finish v 0)
  · rintro ⟨x,z⟩ h
    simp only [verify.climb_loop.body, params.N] at *
    have hw : 18 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step as ⟨height, hh⟩
    split
    · rename_i hz
      have hz' : z.val < path.length / 18 := by scalar_tac
      step*
      have hsib : sibling.length = 18 := by omega
      have hbit : i5 = 0#usize ↔ index.val / 2^z.val % 2 = 0 := by
        rw [show i5 = 0#usize ↔ i5.val = (0#usize).val from ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩]
        simp [i5_post, i4_post, Nat.shiftRight_eq_div_pow]
      have hpath : (bytes path.val).drop (z.val * 18) ≠ [] := by
        simp [bytes]
        change z.val * 18 < path.length
        omega
      unfold finish tailClimb Spec.chunks at h
      rw [Spec.toChunks_eq_cons _ (by decide) _ hpath, List.zipIdx_cons, List.foldlM_cons, run_bind] at h
      refine WP.spec_bind (Pₘ := fun a : Buf 36#usize =>
        a.val = if i5 = 0#usize then x.val ++ sibling.val else sibling.val ++ x.val) ?_ ?_
      · split <;> step* <;> simp_all [List.setSlice!, List.slice, List.take_take,
          show x.val.take 18 = x.val by apply List.take_of_length_le; simp]
      · intro children hc
        step*
        · rw [i6_post, Nat.shiftRight_eq_div_pow]
          exact Nat.div_le_self ..
        · constructor
          · apply Eq.trans _ h
            simp only [finish, tailClimb, value1_post, s_post, Array.val_to_slice, hc,
              hbit, z1_post, i6_post, Nat.shiftRight_eq_div_pow, sibling_post, i3_post, i2_post,
              List.slice, Nat.add_sub_cancel_left, Spec.chunks, List.drop_drop, Nat.add_mul, one_mul]
            split <;> simp [bytes]
          · omega
    · rename_i hz
      have hz' : path.length ≤ z.val * 18 := by scalar_tac
      have he : (bytes path.val).drop (z.val * 18) = [] := List.drop_eq_nil_of_le (by simpa [bytes] using hz')
      simp [finish, tailClimb, he, Spec.chunks, show ([] : Spec.Bytes).toChunks 18 = [] by rfl] at h
      simpa [Spec.climb, Spec.chunks, Spec.N] using h
  · simp [finish]

end Equivalence
