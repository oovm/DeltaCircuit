import DeltaCircuitInteractive.PCPViewEndpoints

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

variable (G : Regular P d q) (j : Equiv.Perm (Fin d))

/-- Position i of a path with t+1 edges. The two offsets add to t. -/
noncomputable def atEdge (p : Check P d t) (i : Fin (t+1)) : Edge P (AlphabetSize d q t) :=
  probe G i i.rev ((slide G j t ^ i.val) p)

theorem shared (rev : Reversible G j) (p : Check P d t) (i : Fin (t+1)) :
    (atEdge G j p i).left = (atEdge G j p 0).left ∧
    (atEdge G j p i).right = (atEdge G j p 0).right := by
  induction i using Fin.induction with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have step := probe_step G rev ((slide G j t ^ i.val) p)
      i.castSucc i.castSucc.rev i.succ i.succ.rev rfl (by simp [Fin.rev]; omega)
    unfold atEdge
    rw [Fin.val_succ, pow_succ', Equiv.Perm.mul_apply]
    exact ⟨step.1.trans ih.1, step.2.trans ih.2⟩

/-- Only the two labels stored at the outer endpoints are accessed. -/
noncomputable def power (t : ℕ) : Instance P (Check P d t) (AlphabetSize d q t) :=
  fun p => ⟨(atEdge G j p 0).left, (atEdge G j p 0).right,
    fun L R => decide (∀ i, (atEdge G j p i).allow L R = true)⟩

theorem power_passes (rev : Reversible G j) (p : Check P d t)
    (a : P → Fin (AlphabetSize d q t)) :
    (power G j t p).passes a = true ↔ ∀ i, (atEdge G j p i).passes a = true := by
  simp only [power, Edge.passes, decide_eq_true_eq]
  apply forall_congr'
  intro i
  rw [(shared G j rev p i).1, (shared G j rev p i).2]

theorem power_sat (rev : Reversible G j) (sat : Sat G.graph) (t : ℕ) :
    Sat (power G j t) := by
  obtain ⟨a, ok⟩ := sat
  refine ⟨fun x => Fintype.equivFin (Report d q t) (honest G a x), fun p =>
    (power_passes G j rev p _).mpr fun i => ?_⟩
  have h := probe_exact G i i.rev (honest G a) ((slide G j t ^ i.val) p)
  rw [honest_rejects, failed, ok] at h
  simpa only [Bool.not_true, Bool.not_eq_false', atEdge] using h

theorem power_iff [Fintype P] [NeZero q] (rev : Reversible G j) (hd : 0 < d) (ht : 0 < t) :
    Sat (power G j t) ↔ Sat G.graph := by
  refine ⟨?_, fun h => power_sat G j rev h t⟩
  rintro ⟨a, ok⟩
  apply (probe_iff G hd ht 0 (0 : Fin (t+1)).rev).mp
  refine ⟨a, fun p => ?_⟩
  simpa [atEdge] using (power_passes G j rev p a).mp (ok p) 0

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
