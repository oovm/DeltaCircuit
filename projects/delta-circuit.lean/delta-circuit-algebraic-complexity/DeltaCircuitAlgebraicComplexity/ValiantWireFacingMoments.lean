import Mathlib.LinearAlgebra.Vandermonde
import DeltaCircuitAlgebraicComplexity.ValiantWireFacingRadius

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {L : Type} [Field L] {r : ℕ}

/-- The checksum alphabet L and the coefficient field K are independent. -/
def moments (r : ℕ) (a : E → L) (b : Fin w → L) (x : Word E w) : Fin r → L :=
  fun i => ∑ e, b (x e) * a e ^ i.val

theorem moments_detect {a : E → L} {b : Fin w → L}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (z : Input E w) (few : (mismatch z).card ≤ r)
    (eq : moments r a b z.1 = moments r a b z.2) : z.1 = z.2 := by
  let S := mismatch z
  let idx : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v := fun e => b (z.1 e) - b (z.2 e)
  have zero : (fun j => v (idx j).val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j => a (idx j).val) (ha.comp (Subtype.val_injective.comp idx.injective))
    intro i
    have full : ∑ e, v e * a e ^ i.val = 0 := by
      have h := congrFun eq (Fin.castLE few i)
      simpa only [moments,Fin.coe_castLE,v,sub_mul,sum_sub_distrib,sub_eq_zero] using h
    have sub : ∑ e ∈ S, v e * a e ^ i.val = ∑ e, v e * a e ^ i.val := by
      refine sum_subset (subset_univ _) fun e _ he => ?_
      have same : z.1 e = z.2 e := by simpa [S,mismatch] using he
      simp [v,same]
    rw [← sub,← sum_finset_coe] at full
    exact (Equiv.sum_comp idx (fun e : ↥S => v e.val * a e.val ^ i.val)).trans full
  funext e
  by_contra bad
  let p : ↥S := ⟨e,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have val := congrFun zero (idx.symm p)
  rw [idx.apply_symm_apply] at val
  exact bad (hb (sub_eq_zero.mp val))

theorem moments_near {a : E → L} {b : Fin w → L}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (z : Input E w) (few : (mismatch z).card ≤ r) :
    compareLabels K (moments r a b) z = agree K z := by
  have iff : moments r a b z.1 = moments r a b z.2 ↔ z.1 = z.2 :=
    ⟨moments_detect ha hb z few,congrArg _⟩
  by_cases eq : z.1 = z.2 <;> simp [compareLabels,agree,iff,eq]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
