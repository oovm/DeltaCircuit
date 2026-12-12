import DeltaCircuitAlgebraicComplexity.ValiantSeparated

/-! A whole family of columns can be annihilated at once. The nonzero
coordinate of the witness can be selected before probing other slots. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Separated
open Matrix

variable {Q X K : Type} [Field K] [Fintype Q] {n : ℕ}

theorem common_kernel {A : Type} [Fintype A] (u : A → Q → K)
    (small : Fintype.card A < Fintype.card Q) :
    ∃ (w : Q → K) (j : Q), w j ≠ 0 ∧ ∀ a, ∑ i, u a i * w i = 0 := by
  classical
  let L := (Matrix.of u).mulVecLin
  have nonzero : LinearMap.ker L ≠ ⊥ := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [Module.finrank_pi, Module.finrank_pi] at le
    exact small.not_ge le
  obtain ⟨w, hw, ne⟩ := (Submodule.ne_bot_iff _).mp nonzero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  exact ⟨w, j, hj, fun a => congrFun (LinearMap.mem_ker.mp hw) a⟩

theorem annihilate {f : Q → X → K} (hf : Separated f n)
    (small : n < Fintype.card Q) :
    ∃ (w : Q → K) (j : Q), w j ≠ 0 ∧ ∀ x, ∑ i, f i x * w i = 0 := by
  obtain ⟨A, iA, u, v, rfl, eq⟩ := hf
  obtain ⟨w, j, hj, all⟩ := common_kernel u small
  refine ⟨w, j, hj, ?_⟩
  intro x
  simp only [eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  simp_rw [mul_right_comm (u a _) (v a x)]
  rw [← Finset.sum_mul, all, zero_mul]

end DeltaCircuit.AlgebraicComplexity.Valiant.Separated
