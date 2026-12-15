import DeltaCircuitAlgebraicComplexity.ValiantWireDualCore
import DeltaCircuitAlgebraicComplexity.ValiantWireStableScale

/-! The last alphabet alone controls the rank budget. No test depends on
the initial width at which a hypothetical polynomial implementation runs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset
open scoped Classical

variable {K J D : Type} [Field K] [Fintype J] [Fintype D] {m k w : ℕ}

theorem cheap_core (cheap : Cheap K k m w) (L p V : ℕ) (grow : 0 < L)
    (embed : Fin (wireCount m) ↪ J × D) (width : 8*k+1+p+1 ≤ Fintype.card D)
    (large : ((2*reserve J D m L)^(8*k+1)+1)*reserve J D m L ≤ w)
    (start : V^(8*k+2) ≤ w) (time : J → ℕ) :
    ∃ v > V, ∃ b < v^(8*k+2), Core K J D time m b v L p := by
  have pos : 0 < reserve J D m L := pow_pos grow _
  obtain ⟨v,hv,room,gap⟩ := inner_scale _ _ 0 _ pos large
  have bound : w^(8*k+1) < v^(8*k+2) := by simpa using gap
  have more : V < v := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h _).trans
      (start.trans (Nat.le_self_pow (by omega) w)))) bound
  obtain ⟨b,small,sum⟩ := cheap
  have low := small.trans bound
  have total : b * v ^ p < v ^ Fintype.card D := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right low (pow_pos hv p))
    rw [← pow_add]
    exact Nat.pow_le_pow_right hv (by omega)
  exact ⟨v,more,b,low,core (sum.pad embed) time hv grow total room⟩

/-- Ruling out joint survivors on all sufficiently large final alphabets
for unbounded exponents suffices for both separations. -/
theorem first_two (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m ≥ 8*k+1,
    ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D) (time : J → ℕ)
      (_ : Fin (wireCount m) ↪ J × D) (p L V : ℕ),
      0 < L ∧ 8*k+1+p+1 ≤ Fintype.card D ∧
      ∀ v > V, ∀ b < v^(8*k+2), ¬ Core K J D time m b v L p) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,hm,T,U,ft,fu,time,e,p,L,V,grow,width,no⟩ := hard N
  let C := reserve T U m L
  obtain ⟨w,hw,t,fit⟩ := common_scale hm (V^(8*k+2) + ((2*C)^(8*k+1)+1)*C)
  refine ⟨k,hk,m,w,t,fit,fun h => ?_⟩
  have large : ((2*C)^(8*k+1)+1)*C ≤ w := by omega
  obtain ⟨v,hv,b,hb,good⟩ := cheap_core h L p V grow e width large (by omega) time
  exact no v hv b hb good

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
