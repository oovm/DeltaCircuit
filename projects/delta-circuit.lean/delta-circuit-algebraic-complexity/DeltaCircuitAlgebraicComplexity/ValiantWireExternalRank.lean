import DeltaCircuitAlgebraicComplexity.ValiantWireJointRivals

/-! When the selected products have no cross response, the same
complementary subtotal must supply all the independent directions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

def externalSum (S : Finset I) (a : I → Ends E Bool) (o : Input E w)
    (u v : I → Table E K w) :=
  ∑ j ∈ univ \ S, piece (a j) o (u j) (v j)

omit [Fintype E] in
theorem isolated (S : Finset I) (i : ↥S) (e : E) (M : Fin w → Fin w → K)
    (zero : ∀ j ∈ S, j ≠ i.val → drift e M (piece (a j) o (u j) (v j)) = 0) :
    drift e M (externalSum S a o u v) = rivals a o u v i e M := by
  let T := univ \ S
  let F := fun j => piece (a j) o (u j) (v j)
  have eq : externalSum S a o u v = fun z => ∑ j : ↥T, F j z := by
    funext z
    change (∑ j ∈ T, F j) z = _
    rw [Finset.sum_apply]
    exact (sum_finset_coe (fun j => F j z) T).symm
  rw [eq]
  have linear (s : Bool) (A : Fin w → Fin w → K) :
      shift s e A (fun z => ∑ j : ↥T, F j z) = ∑ j : ↥T, shift s e A (F j) := by
    funext z
    rw [Finset.sum_apply]
    exact shift_sum s e A (fun j : ↥T => F j) z
  unfold drift
  rw [linear,linear,← sum_sub_distrib]
  change (∑ j : ↥T, drift e M (F j)) = _
  refine (sum_finset_coe (fun j => drift e M (F j)) T).trans ?_
  unfold rivals
  apply sum_subset
  · exact fun j hj => mem_erase.mpr ⟨fun h => (mem_sdiff.mp hj).2 (h.symm ▸ i.property),mem_univ _⟩
  · intro j hj out
    exact zero j (by simpa [T] using out) (mem_erase.mp hj).1

omit [Fintype I] in
/-- The new contribution from each test is measured modulo the same
space of allowed corrections, so shared responses are counted once. -/
theorem space_bound {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {S : Finset I} {R : ↥S → V} (free : LinearIndependent K R)
    (W : Submodule K V) (support : ∀ i, R i ∈ W) :
    S.card ≤ Module.finrank K W := by
  have sub : Submodule.span K (Set.range R) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact support i
  simpa only [finrank_span_eq_card free,Fintype.card_coe] using Submodule.finrank_mono sub

end Motion
open Motion

theorem Preferred.external_rank (h : Preferred penalty m o a u v)
    (S : Finset I) (side : I → Bool)
    (e : ↥S → E) (b d : ↥S → Fin w → K)
    (back : ∀ i : ↥S, e i ∈ backwards (a i))
    (line : ∀ i : ↥S, along (e i) (b i) (piece (a i) o (u i) (v i)))
    (norm : ∀ i, ∑ t, d i t * b i t = 1)
    (zero : ∀ i : ↥S, ∀ j ∈ S, j ≠ i.val →
      drift (e i) (dyad (b i) (d i)) (piece (a j) o (u j) (v j)) = 0) :
    LinearIndependent K (fun i : ↥S => (outside S o a u v side).mkQ
      (drift (e i) (dyad (b i) (d i)) (externalSum S a o u v))) := by
  have eq (i : ↥S) := isolated S i _ _ (zero i)
  simp_rw [eq]
  exact h.joint_rivals S side e b d back line norm

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
