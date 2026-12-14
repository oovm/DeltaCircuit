import DeltaCircuitAlgebraicComplexity.ValiantGridBoundary

/-! The grid coefficients can also be read by one-hot evaluations.
This agrees with the coefficient test for the target. A competing
polynomial is only required to give the right values on these inputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open LocalWitness MvPolynomial Finset Matrix

variable {n : ℕ} {K R : Type} [Field K]

abbrev Variables (n : ℕ) := Label (Vertex n) Port

def light (K : Type) [Field K] (z : Record n) (a : Variables n) : K :=
  if z a.1 = a.2 then 1 else 0

def test (K : Type) [Field K] (z : Record n) : K :=
  (partition K (wire n)).coeff (addr z)

theorem evaluate (K : Type) [Field K] (z : Record n) :
    eval (light K z) (partition K (wire n)) = test K z := by
  classical
  have read (e : Assignment n) :
      eval (light K z) (∏ v : Vertex n, X (v,value e ∘ wire n v)) =
        if view e = z then 1 else 0 := by
    rw [map_prod]
    split
    · rename_i h
      apply prod_eq_one
      intro v _
      rw [eval_X,light]
      exact ite_eq_left (congrFun h.symm v)
    · rename_i h
      obtain ⟨v,hv⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ v)
      rw [eval_X,light]
      exact ite_eq_right (Ne.symm hv)
  rw [test,record_read,partition,map_sum]
  simp_rw [read]
  split
  · rename_i h
    obtain ⟨e,rfl⟩ := h
    simp [view_injective.eq_iff]
  · rename_i h
    push Not at h
    exact sum_eq_zero fun e _ => ite_eq_right (h e)

theorem cut_factor [Fintype R] (s : Finset (Vertex n))
    (left right : Record n → R → K)
    (hl : ∀ z w, (∀ v ∈ s, z v = w v) → left z = left w)
    (hr : ∀ z w, (∀ v ∉ s, z v = w v) → right z = right w)
    (ok : ∀ z, ∑ j, left z j * right z j = test K z) :
    2 ^ Fintype.card (Boundary (inside s)) ≤ Fintype.card R := by
  let A : Matrix (Assignment n) R K := of fun x j => left (view x) j
  let B : Matrix R (Assignment n) K := of fun j y => right (view y) j
  have eq : table K (inside s) = A * B := by
    ext x y
    have l := hl (paste (inside s) x y) (view x) (by intro v hv; simp [paste,inside,hv])
    have r := hr (paste (inside s) x y) (view y) (by intro v hv; simp [paste,inside,hv])
    change test K (paste (inside s) x y) = _
    rw [← ok,l,r,Matrix.mul_apply]
    rfl
  rw [← cut_rank K,eq]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
