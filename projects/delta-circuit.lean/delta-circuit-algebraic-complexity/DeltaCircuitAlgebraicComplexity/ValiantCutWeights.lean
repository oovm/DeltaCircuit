import DeltaCircuitAlgebraicComplexity.ValiantCutTag

/-! Each nontrivial cut defines terminal weights over any field.
The same rank will also be used on networks with internal sites. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Matrix Terminal

variable {I L R K : Type} [Field K] [Fintype L] [Fintype R] [DecidableEq R]
    (e : L ⊕ R ≃ I)

omit [Fintype L] in
theorem unit_value (K : Type) [Field K] :
    value e (fun _ : I → Unit => (1 : K)) = 1 := by
  let M := flat e (fun _ : I → Unit => (1 : K))
  have h : M.submatrix (fun _ : Unit => fun _ => ()) (fun _ : Unit => fun _ => ()) = 1 := by
    ext i j
    simp [M, flat, Subsingleton.elim i j]
  change M.rank = 1
  refine le_antisymm ((rank_le_card_width M).trans (by simp)) ?_
  have le := rank_submatrix_le M (fun _ : Unit => fun _ => ()) (fun _ : Unit => fun _ => ())
  rw [h, rank_one, Fintype.card_unit] at le
  exact le

omit [Fintype L] in
theorem zero_value (K A : Type) [Field K] [Fintype A] :
    value e (0 : Tensor I A K) = 0 := by
  exact Matrix.rank_zero

variable [DecidableEq L] [Fintype I] [DecidableEq I]

theorem positive [Nonempty I] {A : Type} [Fintype A] {x : Tensor I A K} (hx : x ≠ 0) :
    0 < value e x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (unit_value e K).symm.le.trans (monotone e (extract_unit i x hx))

def weights {d : ℕ} [Nonempty L] [Nonempty R] (parts : L ⊕ R ≃ Port d)
    (K : Type) [Field K] : TerminalWeights d K where
  val f := value parts f
  unit := by exact_mod_cast unit_value parts K
  mono h := by exact_mod_cast monotone parts h
  add f g := by exact_mod_cast tagged_rank parts f g

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
