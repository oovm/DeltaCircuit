import DeltaCircuitAlgebraicComplexity.ValiantTargetCompletion

/-! The full target contains one antipodal demand for every coordinate.
Completing any one of its factors costs precisely the missing product. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c p q r : ℝ}
  {x y z : Format (Arena d) K}

theorem Completion.prepend (h : Completion c x p y q) (a : Single c z r) :
    Completion c x p (z.pair y) (r*q) := by
  obtain ⟨v,t,s,m,rfl⟩ := h
  have f : Locally ((z.pair v).pair x) (z.pair (v.pair x)) :=
    .rename (Equiv.prodAssoc z.alphabet v.alphabet x.alphabet).symm
      (fun _ => (mul_assoc _ _ _).symm)
  exact ⟨_,_,a.pair s,f.comp ((Locally.id z).product m),mul_assoc _ _ _⟩

theorem Completion.append (h : Completion c x p y q) (a : Single c z r) :
    Completion c x p (y.pair z) (q*r) :=
  (h.prepend a).transport
    (.rename (Equiv.prodComm y.alphabet z.alphabet) (fun _ => mul_comm _ _)) (mul_comm _ _)

def block (K : Type) [Field K] : List (Fin d) → Format (Arena d) K
  | [] => oneBox _ _
  | i :: l => (demand K i).pair (block K l)

theorem block_targets (K : Type) [Field K] (c : ℝ) (l : List (Fin d)) :
    Targets d K c (block K l) (Real.exp (2/c)^l.length) := by
  induction l with
  | nil => rw [List.length_nil,pow_zero]; exact .empty
  | cons i l ih => rw [List.length_cons,pow_succ']; exact .pair (.single i) ih

theorem complete_member (K : Type) [Field K] (c : ℝ) {i : Fin d} {l : List (Fin d)}
    (h : i ∈ l) :
    Completion c (demand K i) (Real.exp (2/c)) (block K l) (Real.exp (2/c)^l.length) := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [List.length_cons,pow_succ']
    rcases List.mem_cons.mp h with rfl | m
    · exact (Completion.refl _ _ _).append (block_targets K c l).single_term
    · exact (ih m).prepend (Targets.single (K := K) (c := c) j).single_term

def fullBlock (d : ℕ) (K : Type) [Field K] := block K (List.finRange d)

theorem full_targets (d : ℕ) (K : Type) [Field K] (c : ℝ) :
    Targets d K c (fullBlock d K) (Real.exp (2/c)^d) := by
  simpa only [List.length_finRange,fullBlock] using block_targets K c (List.finRange d)

theorem complete_one (K : Type) [Field K] (c : ℝ) (i : Fin d) :
    Completion c (demand K i) (Real.exp (2/c)) (fullBlock d K) (Real.exp (2/c)^d) := by
  simpa only [List.length_finRange,fullBlock] using
    complete_member K c (show i ∈ List.finRange d from List.mem_finRange i)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
