import DeltaCircuitAlgebraicComplexity.ValiantCrossProductCoordinates

/-! An explicit prime chain of length M plus q minus one inside the ring of product coordinates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

namespace Bilinear

open MvPolynomial

variable {K I Q : Type} [Field K]

/-- As long as a row and a column survive, every additional erased
variable kills a coordinate that was still nonzero. -/
theorem cut_height (a : I) (b : Q) (s : Finset (I ⊕ Q))
    (ha : Sum.inl a ∉ s) (hb : Sum.inr b ∉ s) :
    (s.card : ℕ∞) ≤ (cut K s).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have na : Sum.inl a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
    have nb : Sum.inr b ∉ s := fun h => hb (Finset.mem_insert_of_mem h)
    have h : cut K s < cut K (insert x s) := by
      refine lt_of_le_not_ge (cut_mono (Finset.subset_insert _ _)) ?_
      intro rev
      cases x with
      | inl i =>
        have u := rev ((entry_cut _ i b).mpr (Or.inl (Finset.mem_insert_self _ _)))
        exact ((entry_cut _ _ _).mp u).elim hx nb
      | inr j =>
        have u := rev ((entry_cut _ a j).mpr (Or.inr (Finset.mem_insert_self _ _)))
        exact ((entry_cut _ _ _).mp u).elim na hx
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (ih na nb) _).trans (Ideal.height_add_one_le_of_lt_of_isPrime h)

variable [Fintype I] [Fintype Q]

/-- The final step kills the last product, not its two factors separately. -/
theorem vertex_height (a : I) (b : Q) :
    ((Fintype.card I + Fintype.card Q - 1 : ℕ) : ℕ∞) ≤
      (cut K (Finset.univ : Finset (I ⊕ Q))).height := by
  let s := (Finset.univ : Finset (I ⊕ Q)) \ {Sum.inl a,Sum.inr b}
  have ha : Sum.inl a ∉ s := by simp [s]
  have hb : Sum.inr b ∉ s := by simp [s]
  have h : cut K s < cut K Finset.univ := by
    refine lt_of_le_not_ge (cut_mono (Finset.subset_univ _)) ?_
    intro rev
    have v := rev ((entry_cut _ a b).mpr (Or.inl (Finset.mem_univ _)))
    exact ((entry_cut _ _ _).mp v).elim ha hb
  have hp := Fintype.card_pos_iff.mpr (Nonempty.intro a)
  have hq := Fintype.card_pos_iff.mpr (Nonempty.intro b)
  have count : Fintype.card I + Fintype.card Q - 1 = s.card + 1 := by
    simp only [s,Finset.card_univ_sdiff,Fintype.card_sum]
    rw [Finset.card_pair (by simp)]
    omega
  rw [count,Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left (cut_height (K := K) a b s ha hb) _).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime h)

end Bilinear

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
