import DeltaCircuitAlgebraicComplexity.ValiantWireSignedCapacity

/-! Give each physical wire its own weight. Maximizing a single
integer quadratic form orients the whole family of cuts at once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w q : ℕ}
  {a : I → Ends E Bool} {o : Ends E (Fin w)}

namespace Digits

def loadAt (c : I → Ends E Bool) (e : E) :=
  (univ.filter fun i => (c i).1 e ≠ (c i).2 e).card

def budgetAt (b : E → ℕ) (c : Ends E Bool) :=
  ∑ e, if c.1 e ≠ c.2 e then b e else 0

def net (c : I → Ends E Bool) (s : I → Bool) (e : E) :=
  ∑ i, signAt (c i) (s i) e

omit [Fintype E] in
theorem net_bound (c : I → Ends E Bool) (s : I → Bool) (e : E) :
    (net c s e).natAbs ≤ loadAt c e := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs,loadAt,← sum_boole]
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => abs_at (c i) (s i) e)

omit [Fintype E] in
theorem net_flip (c : I → Ends E Bool) (s : I → Bool) (j : I) (e : E) :
    net c (Function.update s j (!(s j))) e = net c s e - 2 * signAt (c j) (s j) e := by
  have step (i : I) : signAt (c i) (Function.update s j (!(s j)) i) e =
      signAt (c i) (s i) e - if i = j then 2 * signAt (c j) (s j) e else 0 := by
    by_cases eq : i = j
    · subst i
      rw [Function.update_self,reverse_at,ite_eq_left rfl]
      ring
    · simp [eq]
  simp only [net,step,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

theorem weighted_signs (c : I → Ends E Bool) (b : E → ℕ) :
    ∃ s : I → Bool, ∀ j, (budgetAt b (c j) : ℤ) ≤
      ∑ e, (b e : ℤ) * net c s e * signAt (c j) (s j) e := by
  let energy (s : I → Bool) := ∑ e, (b e : ℤ) * (net c s e)^2
  obtain ⟨s,_,best⟩ := exists_max_image univ energy univ_nonempty
  refine ⟨s,fun j => ?_⟩
  let t := Function.update s j (!(s j))
  have width : (budgetAt b (c j) : ℤ) =
      ∑ e, (b e : ℤ) * (signAt (c j) (s j) e)^2 := by
    rw [budgetAt,Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    rw [square_at]
    split <;> simp
  have change : energy t - energy s = 4 * ((budgetAt b (c j) : ℤ) -
      ∑ e, (b e : ℤ) * net c s e * signAt (c j) (s j) e) := by
    unfold energy t
    rw [width,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro e _
    rw [net_flip]
    ring
  have hi := best t (mem_univ _)
  omega

end Digits
end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
