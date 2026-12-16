import DeltaCircuitAlgebraicComplexity.ValiantWireFacingDigits

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

/-- Keep a mask only when its binary diagonal fits the actual rank
budget at every monitored cut. The family need not contain a full face. -/
def FitsMask (cuts : Set (Ends E Bool)) (budget : Ends E Bool → ℕ) (J : Finset E) : Prop :=
  ∀ c ∈ cuts, 2 ^ (J.filter fun e => c.1 e ≠ c.2 e).card ≤ budget c

variable {cuts : Set (Ends E Bool)} {budget : Ends E Bool → ℕ} {G : Table E K w}

theorem detect_mask (rank : ∀ c ∈ cuts, cutRank c G ≤ budget c) (nz : G ≠ 0) :
    ∃ z J, First G z J ∧ FitsMask cuts budget J ∧
      ∀ y, (mismatch y).card < (mismatch z).card → G y = 0 := by
  let pool := univ.filter fun z => G z ≠ 0
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  have mem : x ∈ pool := mem_filter.mpr ⟨mem_univ _,hx⟩
  obtain ⟨z,hz,minimal⟩ := exists_min_image pool (fun y => (mismatch y).card) ⟨x,mem⟩
  obtain ⟨J,h⟩ := first_exists (F := G) (z := z) (mem_filter.mp hz).2
  have short (y) (less : (mismatch y).card < (mismatch z).card) : G y = 0 := by
    by_contra hit
    exact (not_lt_of_ge (minimal y (mem_filter.mpr ⟨mem_univ _,hit⟩))) less
  refine ⟨z,J,h,fun c hc => ?_,short⟩
  exact (h.minor short c _ (filter_subset _ _) (fun _ he => (mem_filter.mp he).2)).trans
    (rank c hc)

/-- Equality of tables is forced by tests with affordable masks only.
Ranks are charged to the discrepancy, not to either tested table. -/
theorem affordable_iff {F : Table E K w}
    (rank : ∀ c ∈ cuts, cutRank c (F - G) ≤ budget c) :
    (∀ z J, J ⊆ mismatch z → FitsMask cuts budget J → score F z J = score G z J) ↔
      F = G := by
  refine ⟨fun test => ?_,fun eq _ _ _ _ => by rw [eq]⟩
  by_contra bad
  obtain ⟨z,J,h,fit,_⟩ := detect_mask rank (sub_ne_zero.mpr bad)
  apply h.hit
  simpa only [score,pairing,tilt,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero]
    using test z J h.inside fit

/-- One cut already limits the number of crossed positions that a
test must retain. It imposes no restriction on the other positions. -/
theorem single_cut_iff {F : Table E K w} {r : ℕ} (c : Ends E Bool)
    (small : cutRank c (F - G) < 2^(r+1)) :
    (∀ z J, J ⊆ mismatch z → (J.filter fun e => c.1 e ≠ c.2 e).card ≤ r →
      score F z J = score G z J) ↔ F = G := by
  refine ⟨fun test => ?_,fun eq _ _ _ _ => by rw [eq]⟩
  apply (affordable_iff (cuts := {c}) (budget := fun d => cutRank d (F-G))
    (fun _ _ => le_rfl)).mp
  intro z J sub fit
  apply test z J sub
  by_contra! many
  exact not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) many)
    ((fit c (Set.mem_singleton _)).trans_lt small)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
