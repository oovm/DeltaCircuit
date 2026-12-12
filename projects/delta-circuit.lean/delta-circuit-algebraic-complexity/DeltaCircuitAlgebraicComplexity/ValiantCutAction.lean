import DeltaCircuitAlgebraicComplexity.ValiantRankOperations
import DeltaCircuitAlgebraicComplexity.ValiantCompatiblePricing

/-! A partition is a numbering of the sites by two disjoint index
sets. Each side contributes one matrix to the action on a flattening. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Matrix
open scoped Kronecker

variable {L R I A B K : Type} [Field K] (e : L ⊕ R ≃ I)

def join (x : L → A) (y : R → A) (i : I) : A := Sum.elim x y (e.symm i)

def split (A : Type) : (I → A) ≃ (L → A) × (R → A) :=
  (e.symm.arrowCongr (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow L R A)

def flat (f : Tensor I A K) : Matrix (L → A) (R → A) K :=
  Matrix.of fun x y => f (join e x y)

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Fintype A]

def value (f : Tensor I A K) : ℕ := (flat e f).rank

theorem flat_action [Fintype I] [DecidableEq I] (f : Tensor I A K) (U : I → A → B → K) :
    flat e (action f U) =
      (Matrix.of fun (b : L → B) (a : L → A) =>
        ∏ i, U (e (.inl i)) (a i) (b i)) * flat e f *
      (Matrix.of fun (a : R → A) (b : R → B) =>
        ∏ i, U (e (.inr i)) (a i) (b i)) := by
  ext x y
  simp only [flat, Matrix.mul_apply, Matrix.of_apply, action]
  rw [← Equiv.sum_comp (split e A).symm, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  change f (join e a b) * (∏ i, U i (join e a b i) (join e x y i)) = _
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  simp only [join, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  ring

theorem monotone [Fintype I] [DecidableEq I] [Fintype B]
    {f : Tensor I A K} {g : Tensor I B K} (h : Restricts f g) :
    value e g ≤ value e f := by
  obtain ⟨U, rfl⟩ := h
  unfold value
  rw [flat_action]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem product [Fintype B] (f : Tensor I A K) (g : Tensor I B K) :
    value e (tensor f g) = value e f * value e g := by
  let l := Equiv.arrowProdEquivProdArrow L (fun _ => A) (fun _ => B)
  let r := Equiv.arrowProdEquivProdArrow R (fun _ => A) (fun _ => B)
  have eq : flat e (tensor f g) = (flat e f ⊗ₖ flat e g).submatrix l r := by
    ext x y
    have left : (fun i => (join e x y i).1) = join e (l x).1 (r y).1 := by
      funext i
      unfold join
      cases e.symm i <;> rfl
    have right : (fun i => (join e x y i).2) = join e (l x).2 (r y).2 := by
      funext i
      unfold join
      cases e.symm i <;> rfl
    change f (fun i => (join e x y i).1) * g (fun i => (join e x y i).2) = _
    rw [left, right]
    rfl
  unfold value
  rw [eq, Matrix.rank_submatrix, rank_product]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
