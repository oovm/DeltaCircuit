import DeltaCircuitAlgebraicComplexity.ValiantBranchTreeVote

/-! Every vertex order encounters a wide cut after at least two reads. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Fork Finset
open scoped Classical

variable {t : Shape} {m : ℕ}

def outside (U : Finset (Vertex t)) (i : Vertex t) : Bool := decide (i ∉ U)

def wideCuts (t : Shape) (m : ℕ) :=
  univ.filter fun U : Finset (Vertex t) => 2 ≤ U.card ∧ m ≤ count t (outside U)

theorem outside_empty (t : Shape) : @outside t ∅ = fun _ => true := by
  funext i
  simp [outside]

theorem outside_all (t : Shape) : @outside t univ = fun _ => false := by
  funext i
  simp [outside]

theorem empty_count (t : Shape) : count t (outside ∅) = 0 := by
  have aux (s : Shape) : count s (fun _ => true) = 0 := by
    induction s with
    | tip => simp [count,crossings,paint]
    | node l r ih jh => simp [count_node,Function.comp_def,ih,jh,gap]
  rw [outside_empty,aux]

theorem erase_same (U : Finset (Vertex t)) (i j : Vertex t) (ne : j ≠ i) :
    outside (U.erase i) j = outside U j := by
  simp [outside,ne]

theorem Signal.large (s : Signal t m) (pos : 0 < m) {U : Finset (Vertex t)}
    (h : s.vote (outside U) = false) : 2 ≤ U.card := by
  have start : s.vote (outside ∅) = true := by rw [outside_empty,s.constant]
  by_contra bad
  by_cases zero : U.card = 0
  · rw [card_eq_zero.mp zero,start] at h
    contradiction
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have e : U.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hi]; omega)
  have same := erase_same U i
  rw [e] at same
  have cost := s.change _ _ i same (by rw [start,h]; decide)
  rw [empty_count] at cost
  omega

theorem Signal.passed (s : Signal t m) (pos : 0 < m) (U : Finset (Vertex t))
    (h : s.vote (outside U) = false) : Passed (wideCuts t m) U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have large := s.large pos h
    by_cases wide : m ≤ count t (outside U)
    · exact .atCut (mem_filter.mpr ⟨mem_univ _,large,wide⟩)
    refine .later large fun i hi => ih _ (erase_ssubset hi) ?_
    refine Eq.trans ?_ h
    by_contra changed
    exact wide (s.change _ _ i (fun j hj => (erase_same U i j hj).symm) (Ne.symm changed))

theorem Signal.all_orders (s : Signal t m) (pos : 0 < m) : Passed (wideCuts t m) univ :=
  s.passed pos _ (by rw [outside_all,s.constant])

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
