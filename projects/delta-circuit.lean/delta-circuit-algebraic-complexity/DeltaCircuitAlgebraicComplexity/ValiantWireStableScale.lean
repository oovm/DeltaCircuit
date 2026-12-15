import DeltaCircuitAlgebraicComplexity.ValiantWireStableWitness

/-! The number of cut types is fixed before choosing the alphabet.
One extra power of the final alphabet covers every restriction loss. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K J D : Type} [Field K] [Fintype J] [Fintype D] {m k w : ℕ}

theorem inner_scale (C z p w : ℕ) (pos : 0 < C) (large : ((2*C)^z+1)*C ≤ w) :
    ∃ v : ℕ, 0 < v ∧ v*C ≤ w ∧ w^z * v^p < v^(z+p+1) := by
  let v := w / C
  have lo : (2*C)^z + 1 ≤ v := (Nat.le_div_iff_mul_le pos).mpr large
  have hv : 0 < v := by omega
  have hi : w < (v+1)*C := by
    by_contra! h
    have : v+1 ≤ v := (Nat.le_div_iff_mul_le pos).mpr h
    omega
  have bound : w ≤ (2*C)*v := by
    calc
      w ≤ (v+1)*C := hi.le
      _ ≤ (2*v)*C := Nat.mul_le_mul_right C (by omega)
      _ = _ := by ring
  refine ⟨v,hv,Nat.div_mul_le_self w C,?_⟩
  calc
    w^z * v^p ≤ ((2*C)*v)^z * v^p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound z)
    _ = (2*C)^z * v^(z+p) := by rw [mul_pow,pow_add,mul_assoc]
    _ < v * v^(z+p) := Nat.mul_lt_mul_of_pos_right (show (2*C)^z < v by omega) (pow_pos hv _)
    _ = _ := by rw [pow_succ,mul_comm]

def reserve (J D : Type) [Fintype J] [Fintype D] (m L : ℕ) :=
  L ^ cutTypes (J × D) m

theorem cheap_stable (cheap : Cheap K k m w) (L p : ℕ) (grow : 0 < L)
    (embed : Fin (wireCount m) ↪ J × D)
    (width : 8*k+1+p+1 ≤ Fintype.card D)
    (large : ((2*reserve J D m L)^(8*k+1)+1)*reserve J D m L ≤ w)
    (time : J → ℕ) :
    ∃ v > 0, w^(8*k+1) * v^p < v^Fintype.card D ∧
      Stable K J D time m (w^(8*k+1)) v L p := by
  obtain ⟨b,small,sum⟩ := cheap
  have pos : 0 < reserve J D m L := pow_pos grow _
  obtain ⟨v,hv,room,gap⟩ := inner_scale _ _ p _ pos large
  have more : WireSum K (J × D) m w (w^(8*k+1)) := by
    obtain ⟨I,fi,c,G,r,wide,low,eq,cost⟩ := sum.pad embed
    exact ⟨I,fi,c,G,r,wide,low,eq,cost.trans small.le⟩
  have bound := gap.trans_le (Nat.pow_le_pow_right hv width)
  exact ⟨v,hv,bound,more.stable time hv grow bound room⟩

/-- All tests, including the loss factor, may be fixed before the width
of the alphabet is chosen. The same obstruction suffices for both models. -/
theorem stable_first_two (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m ≥ 8*k+1,
    ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D) (time : J → ℕ)
      (_ : Fin (wireCount m) ↪ J × D) (p L W : ℕ),
      0 < L ∧ 8*k+1+p+1 ≤ Fintype.card D ∧
      ∀ w > W, ∀ v > 0, w^(8*k+1) * v^p < v^Fintype.card D →
        ¬ Stable K J D time m (w^(8*k+1)) v L p) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,hm,T,U,ft,fu,time,e,p,L,W,grow,width,no⟩ := hard N
  let C := reserve T U m L
  obtain ⟨w,hw,t,fit⟩ := common_scale hm (W + ((2*C)^(8*k+1)+1)*C)
  refine ⟨k,hk,m,w,t,fit,fun h => ?_⟩
  have large : ((2*C)^(8*k+1)+1)*C ≤ w := by omega
  obtain ⟨v,hv,bound,good⟩ := cheap_stable h L p grow e width large time
  exact no w (by omega) v hv bound good

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
