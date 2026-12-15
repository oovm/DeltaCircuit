import DeltaCircuitAlgebraicComplexity.ValiantCrossRecover

/-! Compare the dimension of three independent address choices with that of eight matrix observations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

/-- Pack the two actions for each of four orders into eight matrices. -/
theorem capacity (X : Residue K I Q R S) (a b c : J ↪ I)
    (ab : ∀ x y, b y ≠ a x) (ac : ∀ x z, c z ≠ a x) (bc : ∀ y z, c z ≠ b y)
    (small : 17 * (Fintype.card J * X.slack) < Fintype.card Q) :
    Fintype.card J ^ 3 ≤ 8 * Fintype.card Q ^ 2 := by
  classical
  let code (z : J × J × J) : Fin 8 → EndMat Q K :=
    ![word X.L (b z.2.1) (c z.2.2) (a z.1),word X.N (b z.2.1) (c z.2.2) (a z.1),
      word X.L (a z.1) (b z.2.1) (c z.2.2),word X.N (a z.1) (b z.2.1) (c z.2.2),
      word X.L (c z.2.2) (b z.2.1) (a z.1),word X.N (c z.2.2) (b z.2.1) (a z.1),
      word X.L (a z.1) (c z.2.2) (b z.2.1),word X.N (a z.1) (c z.2.2) (b z.2.1)]
  have ind : LinearIndependent K code := by
    rw [Fintype.linearIndependent_iff]
    intro w h
    have rows (i : Fin 8) : ∑ z, w z • code z i = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun h i
    exact X.recover w a b c ab ac bc ⟨rows 0,rows 1⟩ ⟨rows 2,rows 3⟩
      ⟨rows 4,rows 5⟩ ⟨rows 6,rows 7⟩ small
  have lim := ind.fintype_card_le_finrank
  simpa only [Fintype.card_prod,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,EndMat,Module.finrank_matrix,
    Module.finrank_self,mul_one,pow_succ,pow_zero,one_mul,mul_assoc] using lim

theorem charge [Fintype I] (X : Residue K I Q R S) {n : ℕ} (room : 3*n ≤ Fintype.card I)
    (large : 8 * Fintype.card Q ^ 2 < n ^ 3) :
    Fintype.card Q ≤ 17 * (n * X.slack) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3 × Fin n) ≤ Fintype.card I by simpa)
  let e (i : Fin 3) : Fin n ↪ I := ⟨fun j => f (i,j), fun x y h =>
    (Prod.mk.inj (f.injective h)).2⟩
  have diff (i j : Fin 3) (ne : i ≠ j) (x y : Fin n) : e j y ≠ e i x :=
    fun h => ne (Prod.mk.inj (f.injective h)).1.symm
  by_contra! small
  have h := X.capacity (e 0) (e 1) (e 2) (diff 0 1 (by decide)) (diff 0 2 (by decide))
    (diff 1 2 (by decide)) (by simpa only [Fintype.card_fin] using small)
  rw [Fintype.card_fin] at h
  exact (not_le_of_gt large) h

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
