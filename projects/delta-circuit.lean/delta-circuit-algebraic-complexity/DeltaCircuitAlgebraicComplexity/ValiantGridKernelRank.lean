import DeltaCircuitAlgebraicComplexity.ValiantGridSplitSequence

/-! Contract matching indices by restricting a Kronecker product and then
summing rows and columns. The kernel flattening pays only its actual rank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
open scoped Kronecker
variable {K A U V X Y : Type} [Field K] [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
  {d : ℕ} {b : Finset (Fin d)} [Fintype A]

theorem joint_trace (M : Matrix U V K) (F : Matrix (U × X) (V × Y) K) :
    (Matrix.of fun x y => ∑ i, ∑ j, M i j * F (i,x) (j,y)).rank ≤ M.rank * F.rank := by
  let l (p : U × X) := (p.1,p)
  let r (p : V × Y) := (p.1,p)
  let T := (M ⊗ₖ F).submatrix l r
  let W : Matrix (U × X) Y K := Matrix.of fun a y => ∑ j, (1 : K) * T a (j,y)
  have bound := (joint_rows W (fun _ => 1)).trans ((joint_cols T (fun _ => 1)).trans
    (rank_submatrix_le _ l r))
  rw [rank_product] at bound
  simpa only [W,T,submatrix_apply,of_apply,l,r,kroneckerMap_apply,kronecker,one_mul] using bound

def kernelRank (b : Finset (Fin d)) (σ : Fin d → Bool)
    (v : (b → A) → K) (h : Arena d → ℝ) (u : ℝ) : ℕ :=
  Cut.value (Equiv.sumCompl fun e : b => h (tipAt e (σ e)) < u) v

theorem kernelRank_le (σ : Fin d → Bool) (v : (b → A) → K) (h : Arena d → ℝ) (u : ℝ) :
    kernelRank b σ v h u ≤ (Fintype.card A)^(splitLoss b σ h u) := by
  let e := Equiv.sumCompl fun i : b => h (tipAt i (σ i)) < u
  have l := rank_le_card_height (Cut.flat e v)
  have r := rank_le_card_width (Cut.flat e v)
  rw [Fintype.card_fun,Fintype.card_subtype] at l r
  unfold splitLoss
  rcases le_total (Finset.univ.filter fun i : b => h (tipAt i (σ i)) < u).card
      (Finset.univ.filter fun i : b => ¬h (tipAt i (σ i)) < u).card with le | le
  · rw [min_eq_left le]; exact l
  · rw [min_eq_right le]; exact r

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
