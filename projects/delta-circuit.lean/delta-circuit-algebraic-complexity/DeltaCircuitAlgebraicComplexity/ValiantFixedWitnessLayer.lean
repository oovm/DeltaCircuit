import DeltaCircuitAlgebraicComplexity.ValiantForkFamily
import DeltaCircuitAlgebraicComplexity.ValiantSquareGrid
import DeltaCircuitAlgebraicComplexity.ValiantRobustLayer

/-! Fix the tested degree by the number of vertices, before the candidate
or the error allowance is chosen. No assumption about the other degrees
of the candidate is made. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial LowDegree

variable {K : Type} [Field K] {m : Mode} {p : Family K} {i : ℕ → ℕ}

theorem homogeneous_far_iff (bi : Bounded i) (hom : ∀ n, (p.poly n).IsHomogeneous (i n)) :
    FarLayer (Computes m) p i ↔ ¬ Small (Computes m) p := by
  constructor
  · intro far
    rintro ⟨a,d,h⟩
    obtain ⟨n,fail⟩ := far _ _ (show Bounded (fun n => a*(n+1)^d) from ⟨a,d,fun _ => le_rfl⟩)
      (constant 0)
    have empty : Repair.errors (p.poly n) (p.poly n) (i n) = ∅ := by
      ext z
      simp [Repair.mem_errors]
    have bad := fail _ (h n)
    simp [empty] at bad
  · intro hard u v hu hv
    by_contra! fits
    apply hard
    have c := bounded_add bi (constant 1)
    have fixed := bounded_add (bounded_add hu
      (bounded_add (bounded_mul (constant 2) (bounded_mul hv c)) (constant 1))) (constant 1)
    obtain ⟨a,d,cap⟩ := bounded_mul fixed (bounded_mul c (bounded_mul c (constant 2)))
    refine ⟨a,d,fun n => ?_⟩
    obtain ⟨q,hq,few⟩ := fits n
    have get := (Repair.program hq few).extract (le_refl (i n))
    rw [homogeneousComponent_of_mem (hom n),ite_eq_left rfl] at get
    exact get.weaken (cap n)

theorem Fork.balanced_far_iff (K : Type) [Field K] :
    FarLayer (Computes .branch) (Fork.family K Fork.balanced) (fun n => Fork.size (Fork.balanced n))
      ↔ Fork.family K Fork.balanced ∉ VBP K := by
  have bound : Bounded (fun n => Fork.size (Fork.balanced n)) := by
    refine ⟨2,1,fun n => ?_⟩
    rw [pow_one]
    exact (Nat.le_succ _).trans (Fork.balanced_bound n)
  rw [homogeneous_far_iff bound (fun n => Fork.homogeneous (Fork.balanced n) X
    (fun i => isHomogeneous_X K i) (0 : Fin (n+1)))]
  exact not_congr (and_iff_right (Fork.balanced_in_vp K).1).symm

theorem SquareGrid.far_iff (K : Type) [Field K] :
    FarLayer (Computes .circuit) (SquareGrid.family K) (fun n => (n+1)^2) ↔
      SquareGrid.family K ∉ VP K := by
  have bound : Bounded (fun n => (n+1)^2) := ⟨1,2,fun n => by simp⟩
  rw [homogeneous_far_iff bound (SquareGrid.grid_homogeneous K)]
  exact not_congr (and_iff_right (SquareGrid.in_vnp K).1).symm

end DeltaCircuit.AlgebraicComplexity.Valiant
