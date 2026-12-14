import DeltaCircuitAlgebraicComplexity.ValiantCrossRead

/-! A different output cut is permitted for each input batch. A single
opposite read is charged across all batches, including singular ones. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Kronecker

variable {K Q I : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype I]

omit [DecidableEq Q] in
theorem sum_cap (f : I → EndMat Q K) :
    (∑ i, f i).rank ≤ ∑ i, (f i).rank := by
  classical
  suffices h : ∀ s : Finset I, (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (rank_plus _ _).trans (Nat.add_le_add le_rfl ih)

theorem input_cover (P B : I → EndMat Q K) (C D : EndMat Q K)
    (G E : Op Q K) (eq : G + E = 1) (a b : ℕ)
    (cover : ∑ i, B i = 1)
    (keep : ∀ i, a + (1-D).rank ≤ (P i).rank)
    (cap : ∀ i, (read (P i) (B i) E).rank ≤ b)
    (erase : ((1 : EndMat Q K) ⊗ₖ C) * G * (D ⊗ₖ (1 : EndMat Q K)) = 0) :
    a*C.rank ≤ Fintype.card I*b := by
  have lo := sum_cap (fun i => C*B i)
  rw [← Finset.mul_sum,cover,Matrix.mul_one] at lo
  refine (Nat.mul_le_mul_left a lo).trans ?_
  rw [Finset.mul_sum]
  have step (i : I) : a*(C*B i).rank ≤ b :=
    (Nat.mul_le_mul_right _ (retain (P i) D le_rfl (keep i))).trans
      ((crossed (P i) (B i) C D G E eq erase).trans (cap i))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)

theorem three_reads (P B : I → EndMat Q K) (G E : Op Q K) (eq : G + E = 1)
    (a b : ℕ) (cover : ∑ i, B i = 1)
    (keep : ∀ i, 3*a ≤ (P i).rank) (cap : ∀ i, (read (P i) (B i) E).rank ≤ b)
    (C₀ C₁ C D₀ D₁ : EndMat Q K)
    (h₀ : ((1 : EndMat Q K) ⊗ₖ C₀) * G * (D₀ ⊗ₖ (1 : EndMat Q K)) = 0)
    (h₁ : ((1 : EndMat Q K) ⊗ₖ C₁) * G * (D₁ ⊗ₖ (1 : EndMat Q K)) = 0)
    (h : ((1 : EndMat Q K) ⊗ₖ C) * G * ((1 : EndMat Q K) ⊗ₖ (1 : EndMat Q K)) = 0)
    (d₀ : (1-D₀).rank ≤ 2*a) (d₁ : (1-D₁).rank ≤ 2*a)
    (spread : Fintype.card Q ≤ C₀.rank + C₁.rank + C.rank) :
    3*a*Fintype.card Q ≤ 7*(Fintype.card I*b) := by
  have u := input_cover P B C₀ D₀ G E eq a b cover (fun i => by have := keep i; omega) cap h₀
  have v := input_cover P B C₁ D₁ G E eq a b cover (fun i => by have := keep i; omega) cap h₁
  have w := input_cover P B C 1 G E eq (3*a) b cover
    (fun i => by simpa using keep i) cap h
  have l := Nat.mul_le_mul_left (3*a) spread
  rw [Nat.mul_add,Nat.mul_add, Nat.mul_assoc 3 a C₀.rank, Nat.mul_assoc 3 a C₁.rank] at l
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
