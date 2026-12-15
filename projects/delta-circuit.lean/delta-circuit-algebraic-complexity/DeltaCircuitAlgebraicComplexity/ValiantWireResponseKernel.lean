import DeltaCircuitAlgebraicComplexity.ValiantWireResponseBudget

/-! With exactly one repeated test the outside response is the sum of
the independent pivots. The peer kernel can be read over any field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

omit [Fintype E] in
theorem same_total (S : Finset I) (e : E) (M : Fin w → Fin w → K)
    (total : ∀ z, agree K z = ∑ j, piece (a j) o (u j) (v j) z) :
    drift e M (externalSum S a o u v) = ∑ i : ↥S, rivals a o u v i e M := by
  let F := fun j => piece (a j) o (u j) (v j)
  have eq (i : I) : rivals a o u v i e M = -drift e M (F i) := by
    have h := recover i e M total
    rw [move] at h
    apply add_left_cancel (a := F i)
    exact h.trans (by unfold F drift; abel)
  have bal : ∑ i, drift e M (F i) = 0 := by
    have same := slide e M
    rw [show (agree K : Table E K w) = fun z => ∑ j, F j z from funext total] at same
    funext z
    have hit := congrFun same z
    rw [shift_sum,shift_sum] at hit
    simp only [Finset.sum_apply,drift,Pi.sub_apply,sum_sub_distrib,hit,sub_self,Pi.zero_apply]
  rw [← sum_sdiff (subset_univ S)] at bal
  have apply_sum (s : Bool) (A : Fin w → Fin w → K) :
      shift s e A (externalSum S a o u v) = ∑ j ∈ univ \ S, shift s e A (F j) := by
    have ex : externalSum S a o u v = fun z => ∑ j : ↥(univ \ S), F j z := by
      funext z
      simp only [externalSum,Finset.sum_apply]
      exact (sum_finset_coe (fun j => F j z) (univ \ S)).symm
    rw [ex,← sum_finset_coe]
    funext z
    rw [Finset.sum_apply]
    exact shift_sum s e A (fun j : ↥(univ \ S) => F j) z
  simp only [eq,sum_neg_distrib]
  rw [drift,apply_sum,apply_sum,← sum_sub_distrib]
  have neg := eq_neg_of_add_eq_zero_left bal
  rw [← sum_finset_coe (fun i => drift e M (F i)) S] at neg
  exact neg

omit [Fintype I] in
theorem peer_kernel {V : Type} [AddCommGroup V] [Module K V]
    {T : Type} [Fintype T] {R : T → V} (li : LinearIndependent K R) (P : T → V)
    (eq : ∀ i, R i = (∑ k, R k) + P i) (x : T → K) :
    (∑ i, x i • P i) = 0 ↔ ∀ i, x i = ∑ k, x k := by
  have pe (i : T) : P i = R i - ∑ k, R k := by
    rw [eq_sub_iff_add_eq',← eq]
  have id : (∑ i, x i • P i) = ∑ i, (x i - ∑ k, x k) • R i := by
    simp only [pe,smul_sub,sub_smul,sum_sub_distrib]
    rw [← sum_smul,← smul_sum]
  rw [id]
  constructor
  · intro zero i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ zero i)
  · intro fixed
    exact sum_eq_zero fun i _ => by rw [sub_eq_zero.mpr (fixed i),zero_smul]

end Motion
open Motion

theorem Preferred.same_kernel (h : Preferred penalty m o a u v)
    (S : Finset I) (side : I → Bool) (e : E) (b d : Fin w → K)
    (back : ∀ i ∈ S, e ∈ backwards (a i))
    (line : ∀ i ∈ S, along e b (piece (a i) o (u i) (v i)))
    (norm : ∑ t, d t * b t = 1) (x : ↥S → K) :
    let Q := (outside S o a u v side).mkQ
    (∑ i : ↥S, x i • Q (peers S a o u v i e (dyad b d))) = 0 ↔ ∀ i, x i = ∑ k, x k := by
  intro Q
  have li := h.joint_rivals S side (fun _ => e) (fun _ => b) (fun _ => d)
    (fun i => back i i.property) (fun i => line i i.property) (fun _ => norm)
  refine peer_kernel li _ (fun i => ?_) x
  change Q (rivals a o u v i e (dyad b d)) =
    (∑ j : ↥S, Q (rivals a o u v j e (dyad b d))) + Q _
  rw [Motion.partition S i,map_add,same_total S _ _ h.total,map_sum]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
