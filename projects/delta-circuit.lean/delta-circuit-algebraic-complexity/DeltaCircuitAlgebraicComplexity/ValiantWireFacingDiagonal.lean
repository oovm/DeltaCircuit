import DeltaCircuitAlgebraicComplexity.ValiantWireFacingSurvivors

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w m : ℕ}
  {F G : Table E K w} {p q : Press E K w} {z y : Input E w}

/-- A nonempty bottom layer forces vanishing on the whole original diagonal. -/
theorem BottomHit.diagonal_zero (h : BottomHit F p z) (ne : (mismatch z).Nonempty)
    (x : Word E w) : F (x,x) = 0 := by
  exact h.below .start (x,x) (by simpa [mismatch] using card_pos.mpr ne)

/-- Opposite sides of the same partition cannot both have a positive bottom layer. -/
theorem BottomHit.split (h : BottomHit F p z) (k : BottomHit G q y)
    (total : F + G = agree K) : mismatch z = ∅ ∨ mismatch y = ∅ := by
  by_contra! bad
  have eq := congrFun total (z.1,z.1)
  rw [Pi.add_apply,h.diagonal_zero bad.1,
    k.diagonal_zero bad.2] at eq
  simp [agree] at eq

/-- Every diagonal address forces at least one actual summand to be
invisible to every proper-subset test, regardless of the chosen contraction. -/
theorem diagonal_witness {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
    (h : Least m o a u v) (x : Word E w) :
    ∃ i, piece (a i) o (u i) (v i) (x,x) ≠ 0 ∧
      ∀ (t : Press E K w) (b : Input E w),
        BottomHit (piece (a i) o (u i) (v i)) t b → mismatch b = ∅ := by
  have nz : (∑ i, piece (a i) o (u i) (v i) (x,x)) ≠ 0 := by
    rw [← h.total]
    simp [agree]
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero nz
  refine ⟨i,hi,fun t b hb => ?_⟩
  by_contra ne
  exact hi (hb.diagonal_zero (nonempty_iff_ne_empty.mpr ne) x)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
