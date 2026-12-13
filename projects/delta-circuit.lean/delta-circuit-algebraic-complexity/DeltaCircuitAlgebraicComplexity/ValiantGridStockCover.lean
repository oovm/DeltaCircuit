import DeltaCircuitAlgebraicComplexity.ValiantGridStockLists

/-! Take the maximum multiplicity separately for each receiver set.
Bounding the cost of these maxima needs no positive minimum price. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K I : Type} [Field K] {L τ : ℝ}

def spent (l : List (Kind d K)) (a : Kind d K) := (l.count a : ℝ) * a.weight

theorem spent_bounds (l : List (Kind d K)) (a : Kind d K) :
    0 ≤ spent l a ∧ spent l a ≤ mass l := by
  have pos (b : Kind d K) : 0 ≤ spent l b := mul_nonneg (Nat.cast_nonneg _) b.nonneg
  rw [mass_eq]
  exact ⟨pos a,Finset.single_le_sum (f := spent l) (fun i _ => pos i) (Finset.mem_univ a)⟩

def pool (s : Finset I) (l : I → List (Kind d K)) :=
  batch (fun a => s.sup (fun i => (l i).count a))

theorem pool_covers (s : Finset I) (l : I → List (Kind d K)) {i : I} (hi : i ∈ s) :
    Locally (assemble (pool s l)) (assemble (l i)) := by
  apply cover_list
  intro a
  rw [pool,count_batch]
  exact Finset.le_sup (f := fun j => (l j).count a) hi

theorem pool_bound (s : Finset I) (l : I → List (Kind d K)) (hL : 0 ≤ L) (ht : 0 ≤ τ)
    (cap : ∀ i ∈ s, mass (l i) ≤ L)
    (close : ∀ i ∈ s, ∀ j ∈ s, ∀ a, spent (l i) a ≤ spent (l j) a + τ) :
    mass (pool s l) ≤ L + Fintype.card (Kind d K) * τ := by
  rcases s.eq_empty_or_nonempty with e | ne
  · subst s
    rw [mass_eq]
    simp only [pool,count_batch,Finset.sup_empty,Nat.bot_eq_zero,Nat.cast_zero,zero_mul,
      Finset.sum_const_zero]
    positivity
  obtain ⟨j,hj⟩ := ne
  have coordinate (a : Kind d K) : spent (pool s l) a ≤ spent (l j) a + τ := by
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup s ⟨j,hj⟩ (fun i => (l i).count a)
    unfold spent
    rw [pool,count_batch,eq]
    exact close i hi j hj a
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => coordinate a)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  simp only [spent,← mass_eq] at sum
  exact sum.trans (add_le_add_left (cap j hj) _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
