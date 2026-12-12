import Equivalence.Bridge

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

abbrev Indices := Aeneas.Std.Array Usize 16#usize
abbrev Message := Buf 36#usize
abbrev Signature := Buf 5646#usize

def DigestCorrect : Prop := ∀ (r p root : Hash) (m : Message),
  verify.digest r p root m ⦃ idx indices =>
    (idx.val, indices.val.map UScalar.val) =
      run (Spec.digest (bytes r.val) (bytes p.val) (bytes root.val) (bytes m.val)) ∧
    ∀ s ∈ indices.val, s.val < 1024 ⦄

def ForsCorrect : Prop := ∀ (pos : leansphincs.hash.Position) (is : Indices) (sig : Slice U8),
  pos.layer.val = 0 → sig.length = 3168 → (∀ s ∈ is.val, s.val < 1024) →
  verify.fors_pk_from_sig pos is sig ⦃ m =>
    bytes m.val = run (Spec.forsPkFromSig (bytes pos.p.val) pos.tree.val pos.leaf.val
      (is.val.map UScalar.val) (bytes sig.val)) ⦄

abbrev optBytes (o : Option Hash) := o.map fun m => bytes m.val

def LayerCorrect : Prop := ∀ (p : Hash) (idx layer : Usize) (m : Hash) (sig : Slice U8),
  layer.val < 3 → sig.length = 652 + Spec.LAYERS.getD layer.val 0 * 18 →
  verify.verify_layer p idx layer m sig ⦃ out =>
    optBytes out = run (Spec.verifyLayer (bytes p.val) idx.val layer.val (bytes m.val) (bytes sig.val)) ⦄

@[step] theorem forsLen : params.FORS_LEN ⦃ n => n.val = 3168 ⦄ := by
  unfold params.FORS_LEN params.K params.OPENING_LEN params.A params.N
  step*

@[step] theorem wotsLen : params.WOTS_LEN ⦃ n => n.val = 652 ⦄ := by
  unfold params.WOTS_LEN params.V params.N
  step*

def accepts (vk : verify.VerifyingKey) (r : Option Hash) : Bool :=
  match r with
  | none => false
  | some root => bytes root.val == bytes vk.root.val

def encode (vk : verify.VerifyingKey) := bytes vk.p.val ++ bytes vk.root.val

theorem root (hd : DigestCorrect) (hf : ForsCorrect) (hl : LayerCorrect)
    (vk : verify.VerifyingKey) (msg : Message) (sig : Signature) :
    verify.VerifyingKey.root_from_sig vk msg sig ⦃ r =>
      accepts vk r = run (Spec.verify (encode vk) (bytes msg.val) (bytes sig.val)) ⦄ := by
  unfold DigestCorrect at hd
  unfold ForsCorrect at hf
  unfold LayerCorrect at hl
  unfold verify.VerifyingKey.root_from_sig params.N params.LAYERS
  step
  step
  step
  step
  step
  step with hd as ⟨idx, indices, hidx, hbound⟩
  step with position as ⟨pos, hp, h0, hpos⟩
  · simp [Spec.LAYERS]
  step with hf as ⟨m, hm⟩
  step*
  all_goals
    simp_all [Spec.LAYERS, optBytes, bytes]
  all_goals try scalar_tac
  all_goals
    simp [Spec.verify, encode, bytes, Spec.N, Spec.V, Spec.K, Spec.A, Spec.MSG_LEN,
      show Spec.SIG = 5646 by decide, ← hidx, ← hpos, ← o_post, accepts]
  all_goals simp only [← o1_post, run_bind, run_pure]
  rw [← r_post]
  cases r <;> simp

/-- The public API must return exactly the indicated Rust result, without panicking. -/
def outcome (valid : Bool) : core.result.Result Unit leansphincs.Error :=
  if valid then .Ok () else .Err .InvalidSignature

theorem verifyBytes (hd : DigestCorrect) (hf : ForsCorrect) (hl : LayerCorrect)
    (key : Buf 36#usize) (msg : Message) (sig : Signature) :
    (do
      let vk ← verify.VerifyingKey.from_bytes key
      verify.VerifyingKey.verify vk msg sig) ⦃ result =>
        result = outcome (run (Spec.verify (bytes key.val) (bytes msg.val) (bytes sig.val))) ⦄ := by
  step as ⟨vk, hp, hr⟩
  have hk : encode vk = bytes key.val := by rw [encode, hp, hr, List.take_append_drop]
  unfold verify.VerifyingKey.verify
  step with root hd hf hl as ⟨r, h⟩
  rw [hk] at h
  rw [← h]
  cases r with
  | none => simp [accepts, outcome]
  | some v =>
    step as ⟨b, hb⟩
    simp only [accepts, ← hb, outcome]
    split <;> simp

end Equivalence
