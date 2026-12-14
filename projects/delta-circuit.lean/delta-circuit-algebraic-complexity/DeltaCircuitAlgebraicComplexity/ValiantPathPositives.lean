import DeltaCircuitAlgebraicComplexity.ValiantChainLeaves

/-!
Positive path tests admit a formula with exactly one leaf per live edge.
The same construction answers every combination of live edges with one,
even when successive endpoints disagree.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open MvPolynomial Finset

variable {K I Q : Type} [Field K]

def rectangle (K : Type) [Field K] (A : I → Finset (Q × Q)) :
    List I → MvPolynomial (Var I Q) K
  | [] => 1
  | i :: l => (∑ z ∈ A i, X (i,z)) * rectangle K A l

private theorem sum_tree (K : Type) [Field K] (i : I) (B : Finset (Q × Q)) (ne : B.Nonempty) :
    ∃ s, Tree (∑ z ∈ B, (X (i,z) : MvPolynomial (Var I Q) K)) s ∧ s+1 = B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at ne
  | @insert z B hz ih =>
    rw [sum_insert hz, card_insert_of_notMem hz]
    rcases B.eq_empty_or_nonempty with rfl | h
    · rw [sum_empty, add_zero]
      exact ⟨_, .leaf (.inr ⟨_, rfl⟩), rfl⟩
    obtain ⟨s, tr, eq⟩ := ih h
    exact ⟨_, Tree.add (.leaf (.inr ⟨_, rfl⟩)) tr, by omega⟩

theorem rectangle_tree (K : Type) [Field K] (A : I → Finset (Q × Q))
    (nonempty : ∀ i, (A i).Nonempty) (l : List I) (ne : l ≠ []) :
    ∃ s, Tree (rectangle K A l) s ∧ s+1 = (l.map fun i => (A i).card).sum := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨s, head, hs⟩ := sum_tree K i _ (nonempty i)
    rw [rectangle, List.map_cons, List.sum_cons]
    by_cases hl : l = []
    · subst l
      simpa [rectangle] using (show ∃ s,
        Tree (∑ z ∈ A i, (X (i,z) : MvPolynomial (Var I Q) K)) s ∧ s+1 = (A i).card
          from ⟨s,head,hs⟩)
    obtain ⟨t, tail, ht⟩ := ih hl
    exact ⟨_, head.mul tail, by omega⟩

private theorem absent_rectangle (K : Type) [Field K] (A : I → Finset (Q × Q))
    (l : List I) (i : I) (z : Q × Q) (fresh : i ∉ l) :
    pderiv (i,z) (rectangle K A l) = 0 := by
  induction l with
  | nil => simp [rectangle]
  | cons j l ih =>
    rw [List.mem_cons, not_or] at fresh
    rw [rectangle, pderiv_mul, map_sum, ih fresh.2]
    rw [Finset.sum_eq_zero (fun y _ => pderiv_X_of_ne
      (show (j,y) ≠ (i,z) from fun eq => fresh.1 (congrArg Prod.fst eq.symm)))]
    simp

theorem rectangle_coeff (K : Type) [Field K] (A : I → Finset (Q × Q))
    (l : List I) (nd : l.Nodup) (e : I → Q × Q) (ok : ∀ i ∈ l, e i ∈ A i) :
    (rectangle K A l).coeff (Mixed.powers (l.map (pick e))) = 1 := by
  classical
  rw [← Mixed.read_coeff (pick e) l (pick_nodup l nd e)]
  induction l with
  | nil => simp [Mixed.read, rectangle]
  | cons i l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [Mixed.read, rectangle, pick, pderiv_mul, map_sum, absent_rectangle K A l i (e i) fresh,
      Finset.sum_eq_single_of_mem (e i) (ok i (by simp))]
    · rw [pderiv_X_self, one_mul, mul_zero, add_zero]
      exact ih rest (fun j hj => ok j (by simp [hj]))
    · intro z _ ne
      exact pderiv_X_of_ne (fun eq => ne (congrArg Prod.snd eq))

variable {n : ℕ}

def liveSet (n : ℕ) : Option (Fin (n+1)) → Finset (Fin (n+1) × Fin (n+1))
  | none => {0} ×ˢ univ
  | some i => if i = 0 then univ ×ˢ {0} else univ

private theorem live_nonempty (i : Option (Fin (n+1))) : (liveSet n i).Nonempty := by
  refine ⟨(0,0), ?_⟩
  cases i with
  | none => simp [liveSet]
  | some j => simp [liveSet]; split <;> simp

private theorem last_source (e : I → Q × Q) (l : List I) (t : I) (a b : Q)
    (ok : wires e (l ++ [t]) a b) : (e t).1 = a := by
  induction l generalizing b with
  | nil => exact ok.2.symm
  | cons i l ih => exact ih _ ok.2

theorem live_of_wires (e : Option (Fin (n+1)) → Fin (n+1) × Fin (n+1))
    (ok : wires e (slots n) 0 0) (i) : e i ∈ liveSet n i := by
  cases i with
  | none =>
    exact mem_product.mpr ⟨mem_singleton.mpr (last_source _ _ _ _ _ ok), mem_univ _⟩
  | some i =>
    by_cases hi : i = 0
    · subst i
      rw [slots, List.ofFn_succ, List.cons_append, wires] at ok
      rw [liveSet, ite_eq_left rfl]
      exact mem_product.mpr ⟨mem_univ _, mem_singleton.mpr ok.1⟩
    · simp [liveSet, hi]

theorem live_count (n : ℕ) :
    ((slots n).map fun i => (liveSet n i).card).sum =
      n*((n+1)*(n+1)) + ((n+1)+(n+1)) := by
  rw [slots, List.ofFn_succ, List.cons_append, List.map_cons, List.map_append,
    List.map_ofFn, List.sum_cons, List.sum_append]
  simp [Function.comp_def, liveSet, List.ofFn_const]
  omega

theorem positive_optimum (K : Type) [Field K] (n : ℕ) :
    ∃ (q : MvPolynomial (Vars n) K) (s : ℕ), Tree q s ∧
      s+1 = n*((n+1)*(n+1)) + ((n+1)+(n+1)) ∧
      ∀ e, wires e (slots n) 0 0 →
        q.coeff (Mixed.powers ((slots n).map (pick e))) = 1 := by
  obtain ⟨s, tr, count⟩ := rectangle_tree K (liveSet n) live_nonempty (slots n) (by simp [slots])
  exact ⟨_, s, tr, count.trans (live_count n), fun e h =>
    rectangle_coeff K _ _ (slots_nodup n) e (fun i _ => live_of_wires e h i)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
