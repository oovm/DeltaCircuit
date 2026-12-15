import DeltaCircuitAlgebraicComplexity.ValiantCrossThreeAddresses

/-! Read the same three mismatches backwards to cancel the defects of the first address. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K Q I R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

theorem paired_walk (A : I → Matrix Q R K) (B : I → Matrix R Q K)
    (C : I → Matrix Q S K) (D : I → Matrix S Q K)
    (diag : ∀ i, A i * B i + C i * D i = 1)
    (off : ∀ i j, i ≠ j → A i * B j + C j * D i = 0)
    {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    4 * Fintype.card Q + (B i).rank + (D i).rank ≤
      (A i).rank + (C i).rank + 3 * (Fintype.card R + Fintype.card S) := by
  have l := cross_walk A B C D (diag i) (off i j ij) (off k j jk.symm) (off k i ki)
  have r := cross_walk C D A B ((add_comm _ _).trans (diag i))
    ((add_comm _ _).trans (off j i ij.symm)) ((add_comm _ _).trans (off j k jk))
    ((add_comm _ _).trans (off i k ki.symm))
  have ib := input_bill _ _ _ _ (diag j)
  have ic := input_bill _ _ _ _ (diag k)
  omega

/-- Keep the first address unestimated. Its input and output defects cancel
when the very same comparison is read in reverse. -/
theorem four_thirds (A : I → Matrix Q R K) (B : I → Matrix R Q K)
    (C : I → Matrix Q S K) (D : I → Matrix S Q K)
    (diag : ∀ i, A i * B i + C i * D i = 1)
    (off : ∀ i j, i ≠ j → A i * B j + C j * D i = 0)
    {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    4 * Fintype.card Q ≤ 3 * (Fintype.card R + Fintype.card S) := by
  have forward := paired_walk A B C D diag off ij jk ki
  have back := paired_walk (fun a => (B a)ᵀ) (fun a => (A a)ᵀ)
    (fun a => (D a)ᵀ) (fun a => (C a)ᵀ)
    (fun a => by rw [← transpose_mul,← transpose_mul,← transpose_add,diag,transpose_one])
    (fun a b h => by
      rw [← transpose_mul,← transpose_mul,← transpose_add,off b a h.symm,transpose_zero])
    ij jk ki
  simp only [rank_transpose] at back
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
