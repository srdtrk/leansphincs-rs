import Equivalence.Basic

open Aeneas Aeneas.Std Result
open leansphincs leanSphincs
namespace Equivalence

set_option maxHeartbeats 3000000

open OracleComp OracleSpec leanSphincs.Model

/-- The concrete interpretation from upstream Tests.Spec. -/
def oracle : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

def run {α : Type} (x : Spec.Perm α) : α := Id.run (simulateQ oracle x)

@[simp] theorem run_bind {α β : Type} (x : Spec.Perm α) (f : α → Spec.Perm β) :
    run (x >>= f) = run (f (run x)) := by
  unfold run
  rw [simulateQ_bind]
  rfl

@[simp] theorem run_pure {α : Type} (x : α) : run (pure x) = x := by
  unfold run
  rw [simulateQ_pure]
  rfl

@[simp] theorem run_map {α β : Type} (f : α → β) (x : Spec.Perm α) :
    run (f <$> x) = f (run x) := by
  unfold run
  rw [simulateQ_map]
  rfl

abbrev Buf (n : Usize) := Aeneas.Std.Array U8 n
abbrev Hash := Buf 18#usize
abbrev bytes (xs : List U8) : Spec.Bytes := xs.map fun b => b.val.toUInt8

@[step] theorem read (n : Usize) (s : Slice U8) (hs : s.length = n.val) :
    verify.read n s ⦃ a => a.val = s.val ⦄ := by
  unfold verify.read
  step*
  simp_all

@[step] theorem decode (k : Buf 36#usize) :
    verify.VerifyingKey.from_bytes k ⦃ vk =>
      bytes vk.p.val = (bytes k.val).take Spec.N ∧
      bytes vk.root.val = (bytes k.val).drop Spec.N ⦄ := by
  unfold verify.VerifyingKey.from_bytes params.N
  step*
  simp_all [bytes, Spec.N]

private theorem byte_inj (a b : U8) : a.val.toUInt8 = b.val.toUInt8 ↔ a = b := by
  rw [← UInt8.toNat_inj]
  simp [Nat.toUInt8]
  scalar_tac

private theorem eqList (a b : List U8) (h : a.length = b.length) :
    List.allM (fun x => ok (decide (x.1.val = x.2.val))) (a.zip b) = ok (bytes a == bytes b) := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp_all [bytes]
    rfl
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp at h
      have he : (x.val.toUInt8 == y.val.toUInt8) = decide (x.val = y.val) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, byte_inj]
        simp
        exact ⟨fun h => h ▸ rfl, UScalar.val_eq_imp x y⟩
      simp only [List.zip_cons_cons, List.allM_cons, bind_tc_ok, ih b h, bytes, List.map_cons,
        List.cons_beq_cons, he]
      split <;> simp_all
      rfl

@[step] theorem eqHash (a b : Hash) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      ⦃ z => z = (bytes a.val == bytes b.val) ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  simp [eqList a.val b.val (by simp)]

end Equivalence
