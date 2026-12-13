import Equivalence.Proof.Verifier.Climb
import Equivalence.Proof.Verifier.Composition

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open leansphincs.hash

def WotsCorrect : Prop := ∀ (pos : Position) (m : Hash) (sig : Slice U8), sig.length = 652 →
  verify.wots_pk_from_sig pos m sig ⦃ out =>
    optBytes out = run (Spec.wotsPkFromSig (bytes pos.p.val) pos.layer.val pos.tree.val pos.leaf.val
      (bytes m.val) (bytes sig.val)) ⦄

theorem tree (hk : KeccakCorrect) (p : Hash) (layer tree : Usize) (v : Hash)
    (idx : Usize) (path : Slice U8) (hlen : path.length % 18 = 0) (hmax : path.length ≤ 324) :
    verify.climb verify.tree_node.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2SliceU8ArrayU818
      (p,layer,tree) v idx path ⦃ y =>
      bytes y.val = run (Spec.climb (Spec.treeNode (bytes p.val) layer.val tree.val)
        (bytes v.val) idx.val (Spec.chunks (bytes path.val) Spec.N)) ⦄ := by
  apply climb _ _ _ _ _ _ hlen hmax
  intro z i x _ _
  unfold verify.tree_node.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2SliceU8ArrayU818
  dsimp only
  simp only [verify.tree_node.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeShared2SliceU8ArrayU818.call]
  step with Equivalence.adrs
  step with th_spec hk
  simp_all [Spec.treeNode, hash.TREE, Spec.TREE, bytes]

set_option backward.isDefEq.respectTransparency false in
theorem layer (hk : KeccakCorrect) (hw : WotsCorrect) : LayerCorrect := by
  intro p idx l m sig h hl
  unfold WotsCorrect at hw
  unfold verify.verify_layer verify.tree_node
  step with position as ⟨pos,hp,hL,hpos⟩
  · simpa [Spec.LAYERS] using h
  have hs : sig.length = 742 ∨ sig.length = 976 := by
    rcases show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 by omega with he|he|he <;>
      simp_all [Spec.LAYERS]
  step*
  · simp_all [Spec.verifyLayer, ← hpos, Spec.V, Spec.N, bytes, optBytes]
    rw [← o_post]
    simp
  · step with tree hk
    all_goals try omega
    simp_all [Spec.verifyLayer, ← hpos, Spec.V, Spec.N, bytes, optBytes]
    rw [← o_post]
    simp

end Equivalence
