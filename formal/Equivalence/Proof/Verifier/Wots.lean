import Equivalence.Proof.Verifier.Layer
import Equivalence.Proof.Verifier.Collect

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash
abbrev Digits := Aeneas.Std.Array Usize 36#usize

def DigitsCorrect : Prop := ∀ (pos : Position) (m : Hash) (counter : Buf 4#usize),
  verify.digits pos m counter ⦃ o =>
    let ds := run (Spec.digits (bytes pos.p.val) pos.layer.val pos.tree.val pos.leaf.val
      (bytes m.val) (bytes counter.val))
    o.map (fun d => d.val.map UScalar.val) = if ds.sum ≠ Spec.T then none else some ds ⦄

def ends (pos : Position) (xs : List Nat) (values : Spec.Bytes) : List Spec.Bytes :=
  (Spec.chunks values Spec.N).zipIdx.map fun (v,i) =>
    run (Spec.chain (bytes pos.p.val) pos.layer.val pos.tree.val pos.leaf.val i v (xs.getD i 0) (Spec.W-1))

theorem wots_loop (hk : KeccakCorrect) (pos : Position) (values : Slice U8) (xs : Digits)
    (init : Buf 648#usize) (hlen : values.length = 648) :
    verify.wots_pk_from_sig_loop pos.p pos.layer pos.tree pos.leaf values xs init 0#usize ⦃ out =>
      bytes out.val = (ends pos (xs.val.map UScalar.val) (bytes values.val)).flatten ⦄ := by
  let rs := ends pos (xs.val.map UScalar.val) (bytes values.val)
  have hc := Spec.toChunks_mul 18 (by decide) 36 (bytes values.val) (by simpa [bytes] using hlen)
  have hr : rs.length = 36 := by simp [rs, ends, Spec.chunks, Spec.N, hc]
  unfold verify.wots_pk_from_sig_loop
  apply loop.spec_decr_nat (fun (_,i) => 36-i.val) (fun (buf,i) => Collected rs buf.val i.val)
  · rintro ⟨buf,i⟩ h
    simp only [verify.wots_pk_from_sig_loop.body, params.V, params.W, params.N] at *
    split
    · rename_i hi
      have hir : i.val < rs.length := by scalar_tac
      have hchain := chain hk
      step*
      constructor
      · rw [s1_post2, s3_post, s2_post, Array.val_to_slice, from_post, i7_post]
        refine collect_next rs buf.val i.val «end» hir (by scalar_tac) h ?_
        rw [end_post]
        have hi' : i.val < 36 := by omega
        simp [rs, ends, Spec.chunks, Spec.N, hc, hi', Spec.W, i5_post, i6_post,
          a1_post, s_post, List.slice, i4_post, from_post, List.getD]
      · omega
    · exact WP.spec_ok _ |>.mpr (collect_done rs buf.val i.val h (by scalar_tac) (by scalar_tac))
  · simp [Collected, bytes]

theorem wots (hk : KeccakCorrect) (hd : DigitsCorrect) : WotsCorrect := by
  intro pos m sig hs
  unfold DigitsCorrect at hd
  unfold verify.wots_pk_from_sig
  have he := wots_loop hk
  have ht := posTh hk
  step*
  all_goals simp_all [Spec.wotsPkFromSig, bytes, optBytes, run_mapM, ends, hash.WOTS_PK, Spec.WOTS_PK]

end Equivalence
