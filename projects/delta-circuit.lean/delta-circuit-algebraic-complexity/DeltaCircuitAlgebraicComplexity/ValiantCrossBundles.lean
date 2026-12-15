import DeltaCircuitAlgebraicComplexity.ValiantCrossResidue

/-! Collect equal outer factors before charging ranks in arbitrary weighted sums. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

omit [DecidableEq Q] in
theorem sum_cap (M : J → EndMat Q K) (b : ℕ) (h : ∀ j, (M j).rank ≤ b) :
    (∑ j, M j).rank ≤ Fintype.card J * b := by
  classical
  suffices ∀ s : Finset J, (∑ j ∈ s, M j).rank ≤ s.card * b by exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact (rank_plus _ _).trans (by have := h i; omega)

omit [DecidableEq Q] in
/-- Repeated use of a left factor costs its width only once per label. -/
theorem bundle (c : Z → K) (f : Z → J) (A : J → Matrix Q R K) (B : Z → Matrix R Q K) :
    (∑ z, c z • (A (f z) * B z)).rank ≤ Fintype.card J * Fintype.card R := by
  classical
  let V (j : J) := ∑ z, if f z = j then c z • B z else 0
  have e : ∑ j, A j * V j = ∑ z, c z • (A (f z) * B z) := by
    simp only [V,Matrix.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single (f z)]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  rw [← e]
  exact sum_cap _ _ fun j => (rank_mul_le_left _ _).trans (rank_le_card_width _)

omit [DecidableEq Q] in
theorem bundle_right (c : Z → K) (f : Z → J) (A : Z → Matrix Q R K)
    (B : J → Matrix R Q K) :
    (∑ z, c z • (A z * B (f z))).rank ≤ Fintype.card J * Fintype.card R := by
  simpa only [← transpose_mul,← transpose_smul,← transpose_sum,rank_transpose] using
    bundle c f (fun j => (B j)ᵀ) (fun z => (A z)ᵀ)

omit [DecidableEq Q] in
theorem price_pair (c : Z → K) (f g : Z → J)
    (A : J → Matrix Q R K) (B : Z → Matrix R Q K)
    (C : Z → Matrix Q S K) (D : J → Matrix S Q K) :
    (∑ z, c z • (A (f z) * B z + C z * D (g z))).rank ≤
      Fintype.card J * (Fintype.card R + Fintype.card S) := by
  simp only [smul_add,Finset.sum_add_distrib,Nat.mul_add]
  exact (rank_plus _ _).trans (Nat.add_le_add (bundle c f A B) (bundle_right c g C D))

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
