import DeltaCircuitAlgebraicComplexity.ValiantCutOriginObstruction

/-! Add prices, keeping the same terminal partition. The two extensions
place all internal sites together, first on the left and then on the right. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

def Cost.plus {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (P Q : Cost I K) : Cost I K where
  val f := P.val f + Q.val f
  nonneg f := add_nonneg (P.nonneg f) (Q.nonneg f)
  zero A := by
    intro _
    rw [P.zero, Q.zero, add_zero]
  unit := by rw [P.unit, Q.unit, add_zero]
  mono h := add_le_add (P.mono h) (Q.mono h)
  pair_add x y h := by rw [P.pair_add x y h, Q.pair_add x y h]; ring
  bundle_add x h := by rw [P.bundle_add x h, Q.bundle_add x h, Finset.sum_add_distrib]

namespace Cut
variable {d : ℕ} {L R : Type} (e : L ⊕ R ≃ Port d)

def allLeft (d : ℕ) : Fin (d+1) ⊕ Empty ≃ Fin (d+1) where
  toFun := Sum.elim id Empty.elim
  invFun := Sum.inl
  left_inv := by
    rintro (i | i)
    · rfl
    · exact i.elim
  right_inv _ := rfl

def allRight (d : ℕ) : Empty ⊕ Fin (d+1) ≃ Fin (d+1) :=
  (Equiv.sumComm _ _).trans (allLeft d)

theorem extend_slot {X Y : Type} (s : X ⊕ Y ≃ Fin (d+1)) (i : Fin (d+1)) :
    side (extend s e) (.inl i) = side s i := by
  obtain ⟨x | y, rfl⟩ := s.surjective i <;> simp [side, extend, Equiv.sumSumSumComm]

theorem extend_port {X Y : Type} (s : X ⊕ Y ≃ Fin (d+1)) (p : Port d) :
    side (extend s e) (.inr p) = side e p := by
  obtain ⟨l | r, rfl⟩ := e.surjective p <;> simp [side, extend, Equiv.sumSumSumComm]

theorem left_slot (i : Fin (d+1)) : side (extend (allLeft d) e) (.inl i) = false := by
  rw [extend_slot]
  rfl

theorem right_slot (i : Fin (d+1)) : side (extend (allRight d) e) (.inl i) = true := by
  rw [extend_slot]
  rfl

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def both (K : Type) [Field K] (α : ℝ) (hα : 0 ≤ α) : Cost (Site d) K :=
  (cost (extend (allLeft d) e) K α hα).plus (cost (extend (allRight d) e) K α hα)

theorem both_common [Nonempty L] [Nonempty R] {K A : Type} [Field K] [Fintype A]
    (a : A) (f : Table d A K) (α : ℝ) (hα : 0 ≤ α) :
    (both e K α hα).val (pad a f) = (2 * α) * Real.log ((weights e K).val f) := by
  simp only [both, Cost.plus, common]
  ring

end Cut
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
