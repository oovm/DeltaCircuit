import DeltaCircuitAlgebraicComplexity.ValiantCrossBilinearZero

/-! A linear additional rank lower bound with unrestricted cancellation over every field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {e : ℕ}

namespace Scheme

/-- No zero pairs in every scalar extension forces enough coordinates
to separate the two independently varying inputs. -/
theorem output_floor (X : Scheme K I Q R S)
    (size : Fintype.card Q ≤ Fintype.card I)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e)
    (big : 75*e+106 < Fintype.card Q) :
    Fintype.card I + Fintype.card Q - 1 ≤ Fintype.card S := by
  by_contra! few
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  obtain ⟨E,inst,f,w,x,hw,hx,zero⟩ := Bilinear.zero_pair X.D a b few
  exact (X.extend f).no_zero_pair size cap big w x hw hx zero

theorem linear_gap (X : Scheme K I Q R S)
    (size : Fintype.card Q ≤ Fintype.card I)
    (big : 75*e+106 < Fintype.card Q) :
    2 * Fintype.card Q + e < Fintype.card R + Fintype.card S := by
  by_contra! cap
  have u := X.output_floor size cap big
  have v := X.swap.output_floor (e := e) size (by omega) big
  omega

end Scheme

/-- A constant relative improvement over twice the smaller side.
All ranks refer to the matrices before any extension of scalars. -/
theorem Joint.linear_gap {F G : EndMat (I × Q) K} (h : Joint F G)
    (big : 75*e+106 < min (Fintype.card I) (Fintype.card Q)) :
    2 * min (Fintype.card I) (Fintype.card Q) + e < F.rank + G.rank := by
  rcases le_total (Fintype.card Q) (Fintype.card I) with le|le
  · rw [min_eq_right le] at big ⊢
    obtain ⟨X⟩ := h.scheme
    simpa only [Fintype.card_fin] using X.linear_gap le big
  · rw [min_eq_left le] at big ⊢
    obtain ⟨X⟩ := h.flip.scheme
    have b := X.linear_gap le big
    simp only [Fintype.card_fin] at b
    have f := rank_submatrix_le F (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    have g := rank_submatrix_le Gᵀ (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    rw [rank_transpose] at g
    exact lt_of_lt_of_le b (Nat.add_le_add f g)

theorem Joint.relative_gap {F G : EndMat (I × Q) K} (h : Joint F G)
    (many : 16 ≤ min (Fintype.card I) (Fintype.card Q)) :
    151 * min (Fintype.card I) (Fintype.card Q) ≤ 75 * (F.rank + G.rank) + 106 := by
  have low := h.beyond_twice many
  by_contra! small
  have g := h.linear_gap (e := F.rank + G.rank - 2 * min (Fintype.card I) (Fintype.card Q))
    (by omega)
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
