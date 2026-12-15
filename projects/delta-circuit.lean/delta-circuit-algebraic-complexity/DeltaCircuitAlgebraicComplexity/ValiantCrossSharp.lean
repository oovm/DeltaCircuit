import DeltaCircuitAlgebraicComplexity.ValiantCrossJoint

/-! The three-address bound is sharp over every field, in arbitrarily large rectangular formats. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

open scoped Kronecker
variable {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]

abbrev Three := Fin 3

def unitColumn (K : Type) [Field K] : Matrix (Three × Three) Unit K :=
  Matrix.of fun a _ => (1 : EndMat Three K) a.1 a.2

/-- The signed coordinate of the exterior product of two basis vectors. -/
def wedge (K : Type) [Field K] : Matrix (Three × Three) Three K :=
  Matrix.of fun a t =>
    if a.1 = a.2 ∨ a.1 = t ∨ a.2 = t then 0
    else if a.1 + 1 = a.2 then 1 else -1

set_option maxHeartbeats 800000 in
theorem triple (K : Type) [Field K] :
    Joint (unitColumn K * (unitColumn K)ᵀ) (wedge K * (wedge K)ᵀ) := by
  intro i j x y
  change Fin 3 at i j x y
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    norm_num [Matrix.mul_apply,unitColumn,wedge,Fin.sum_univ_three,Three,one_apply]

/-- Keep the second address block independent while reusing the same three
first addresses. This construction works even in characteristic two. -/
def repeatRows {R : Type} (J : Type) [DecidableEq J]
    (A : Matrix (Three × Three) R K) : Matrix (Three × (Three × J)) (R × J) K :=
  Matrix.of fun a b => A (a.1,a.2.1) b.1 * (1 : EndMat J K) a.2.2 b.2

theorem repeat_product {R : Type} [Fintype R] (A : Matrix (Three × Three) R K)
    (i j x y : Three) (a b : J) :
    (repeatRows J A * (repeatRows J A)ᵀ) (i,x,a) (j,y,b) =
      (A*Aᵀ) (i,x) (j,y) * (1 : EndMat J K) a b := by
  simp only [Matrix.mul_apply,repeatRows,transpose_apply,of_apply,Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp [Matrix.one_apply,ite_mul,mul_ite]

theorem triple_exact (K J : Type) [Field K] [Fintype J] [DecidableEq J] :
    ∃ F G : EndMat (Three × (Three × J)) K, Joint F G ∧
      F.rank = Fintype.card J ∧ G.rank = 3 * Fintype.card J := by
  let U := repeatRows J (unitColumn K)
  let W := repeatRows J (wedge K)
  have eq : Joint (U*Uᵀ) (W*Wᵀ) := by
    rintro i j ⟨x,a⟩ ⟨y,b⟩
    unfold U W
    rw [repeat_product,repeat_product,← add_mul,triple K i j x y]
    by_cases h : a = b <;> simp [Matrix.one_apply,h,mul_ite]
  have lb := eq.floor (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have u := (rank_mul_le_left U Uᵀ).trans (rank_le_card_width U)
  have w := (rank_mul_le_left W Wᵀ).trans (rank_le_card_width W)
  simp only [Three,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin] at lb u w
  exact ⟨_,_,eq,by omega,by omega⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
