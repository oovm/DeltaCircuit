import DeltaCircuitAlgebraicComplexity.ValiantWireDualCounting

/-! A single high-order matrix resists all independent full-row-rank
compressions of its coordinates, over each finite field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] {u n w : ℕ}

abbrev Words (D : Type) (n : ℕ) := D → Fin n

def tensor (A : D → Matrix (Fin n) (Fin w) K) :
    Matrix (Words D n) (Words D w) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem tensor_mul (A : D → Matrix (Fin n) (Fin w) K)
    (B : D → Matrix (Fin w) (Fin u) K) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x y
  simp only [tensor,Matrix.mul_apply,of_apply,← prod_mul_distrib]
  rw [prod_univ_sum (fun _ : D => (univ : Finset (Fin w)))
    (fun i j => A i (x i) j * B i j (y i))]
  simp

theorem tensor_one : tensor (fun _ : D => (1 : Matrix (Fin w) (Fin w) K)) = 1 := by
  ext x y
  simp only [tensor,of_apply,Matrix.one_apply,prod_boole,mem_univ,forall_const]
  simp [funext_iff]

def Onto (A : D → Matrix (Fin n) (Fin w) K) : Prop :=
  ∃ B : D → Matrix (Fin w) (Fin n) K, ∀ i, A i * B i = 1

theorem tensor_onto {A : D → Matrix (Fin n) (Fin w) K} (a : Onto A) :
    ∃ U : Matrix (Words D w) (Words D n) K, tensor A * U = 1 := by
  obtain ⟨B,h⟩ := a
  exact ⟨tensor B,by rw [tensor_mul]; simp only [h,tensor_one]⟩

def sample (A B : D → Matrix (Fin n) (Fin w) K) :
    Matrix (Words D w) (Words D w) K →+ Matrix (Words D n) (Words D n) K where
  toFun M := tensor A * M * (tensor B)ᵀ
  map_zero' := by simp
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]

theorem sample_onto {A B : D → Matrix (Fin n) (Fin w) K} (a : Onto A) (b : Onto B) :
    Function.Surjective (sample A B) := by
  obtain ⟨U,h⟩ := tensor_onto a
  obtain ⟨V,g⟩ := tensor_onto b
  intro M
  refine ⟨U * M * Vᵀ,?_⟩
  change tensor A * (U * M * Vᵀ) * (tensor B)ᵀ = M
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,
    ← Matrix.transpose_mul,g,transpose_one,Matrix.mul_one]

theorem hard_matrix (K D : Type) [Field K] [Fintype K] [Fintype D] (n w t : ℕ)
    (gap : 2 * (w*n*Fintype.card D) + (n^Fintype.card D + n^Fintype.card D)*t <
      n^Fintype.card D * n^Fintype.card D) :
    ∃ M : Matrix (Words D w) (Words D w) K,
      ∀ A B : D → Matrix (Fin n) (Fin w) K, Onto A → Onto B → t < (sample A B M).rank := by
  let Y := D → Matrix (Fin n) (Fin w) K
  let S := {A : Y // Onto A}
  let read := fun p : S × S => sample p.1.val p.2.val
  have cnt : Fintype.card S ≤ Fintype.card K ^ (w*n*Fintype.card D) := by
    apply (Fintype.card_subtype_le (α := Y) Onto).trans
    have eq : Fintype.card (Matrix (Fin n) (Fin w) K) =
        Fintype.card (Fin n → Fin w → K) := Fintype.card_congr Matrix.of.symm
    simp only [Y,Fintype.card_fun,eq,Fintype.card_fin,← pow_mul,le_refl]
  have bound : Fintype.card (S × S) ≤ Fintype.card K ^ (2*(w*n*Fintype.card D)) := by
    rw [Fintype.card_prod,two_mul,pow_add]
    exact Nat.mul_le_mul cnt cnt
  have size : Fintype.card (Words D n) = n^Fintype.card D := by simp [Words]
  obtain ⟨M,high⟩ := high_rank read (fun p => sample_onto p.1.property p.2.property) t (by
    rw [size]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ bound)
    rw [← pow_add]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card gap)
  exact ⟨M,fun A B a b => high (⟨A,a⟩,⟨B,b⟩)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
