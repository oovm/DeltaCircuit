import DeltaCircuitAlgebraicComplexity.ValiantCrossProbeRanks

/-! Price a detected coefficient using only the left action and a single unused test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

/-- For a fixed test the first summand has a common right factor
and the second has a common left factor, regardless of the alphabet. -/
theorem weighted_err (X : Residue K I Q R S) (w : Z → K) (a : Z → I) (t : I) :
    (∑ z, w z • X.err (a z) t).rank ≤ X.slack := by
  have l := bundle_right w (fun _ => ()) (fun z => X.P (a z)) (fun _ => X.T t)
  have r := bundle w (fun _ => ()) (fun _ => X.U t) (fun z => X.V (a z))
  simp only [Fintype.card_unit,one_mul] at l r
  simp only [err,smul_add,Finset.sum_add_distrib]
  exact (rank_plus _ _).trans (Nat.add_le_add l r)

theorem probe_size (X : Residue K I Q R S) (t : I) :
    Fintype.card Q ≤ 2 * (X.Y t).rank + X.slack := by
  have h := X.diag_bound (1 : EndMat Q K) t
  rw [rank_one,Matrix.one_mul,Matrix.one_mul] at h
  have b := rank_mul_le_right (X.L t) (X.Y t)
  omega

/-- A zero at one external address controls the opposite action. -/
theorem silent_letter (X : Residue K I Q R S) (w : Z → K) (a : Z → I) (t : I)
    (out : ∀ z, a z ≠ t) :
    (X.Y t * (∑ z, w z • X.N (a z))).rank ≤
      (∑ z, w z • X.L (a z)).rank + X.slack := by
  have eq : X.Y t * (∑ z, w z • X.N (a z)) =
      (∑ z, w z • X.L (a z)) * X.Y t + ∑ z, w z • X.err (a z) t := by
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
      ← Finset.sum_add_distrib,← smul_add]
    refine Finset.sum_congr rfl fun z _ => congrArg (w z • ·) ?_
    have h := X.atom (a z) t
    simp [hit,out z] at h
    rw [sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left h.symm)]
    abel
  rw [eq]
  exact (rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (X.weighted_err w a t))

/-- A single nonzero coefficient forces the left weighted action to
have positive relative rank, even with an unrestricted number of terms. -/
theorem left_floor (X : Residue K I Q R S) (w : Z → K) (a : Z → I) (t u : I)
    (out : ∀ z, a z ≠ u)
    (large : Fintype.card Q ≤ (∑ z, w z • hit K Q (a z) t).rank) :
    Fintype.card Q ≤ 4 * (∑ z, w z • X.L (a z)).rank + 5 * X.slack := by
  have high := X.probe_size u
  have low := X.silent_letter w a u out
  have link := rank_mul_ge (X.Y u) (∑ z, w z • X.N (a z))
  have full := large.trans ((read_cap w (fun z => X.L (a z)) (fun z => X.N (a z))
    (fun z => hit K Q (a z) t) (fun z => X.err (a z) t) (X.Y t)
    (fun z => X.atom _ t)).trans (Nat.add_le_add_left (X.weighted_err w a t) _))
  omega

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
