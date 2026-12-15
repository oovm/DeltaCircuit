import DeltaCircuitAlgebraicComplexity.ValiantWireDualProbe

/-! Stabilize a whole subspace of coefficient vectors. Each strict
increase costs one dimension, even over an infinite ground field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Module Submodule
open scoped Classical

variable {K E I : Type} [Field K] [Fintype I] {v w L : ℕ}

/-- At one common stage, every further probe in the next interval
preserves the entire subspace, not merely a list of chosen vectors. -/
theorem plateau (S : ∀ n, Probe E K n w → Submodule K (I → K))
    (down : ∀ n m (e : Probe E K n w) (g : Probe E K m n), S n e ≤ S m (.seq e g))
    (proper : ∀ e : Probe E K v w, S v e ≠ ⊤)
    (room : v * L ^ Fintype.card I ≤ w) :
    ∃ k < Fintype.card I, ∃ e : Probe E K (v * L ^ (k+1)) w,
      ∀ g : Probe E K (v * L ^ k) (v * L ^ (k+1)), S _ (.seq e g) = S _ e := by
  by_contra! step
  have climb (k d : ℕ) (count : k + d = Fintype.card I) :
      ∃ e : Probe E K (v * L ^ k) w, d ≤ finrank K (S _ e) := by
    induction d generalizing k with
    | zero =>
      have le : v * L ^ k ≤ w := by simpa [← count] using room
      exact ⟨.box fun _ => Fin.castLEEmb le,Nat.zero_le _⟩
    | succ d ih =>
      obtain ⟨e,dim⟩ := ih (k+1) (by omega)
      obtain ⟨g,ne⟩ := step k (by omega) e
      have lt : S _ e < S _ (.seq e g) := lt_of_le_of_ne (down _ _ e g) (Ne.symm ne)
      exact ⟨.seq e g,lt_of_le_of_lt dim (Submodule.finrank_lt_finrank_of_lt lt)⟩
  obtain ⟨p,h⟩ := climb 0 (Fintype.card I) (by simp)
  have impossible (n : ℕ) (eq : n = v) (e : Probe E K n w)
      (le : Fintype.card I ≤ finrank K (S n e)) : False := by
    subst n
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (proper e))
    rw [finrank_top,finrank_pi] at lt
    exact (not_lt_of_ge le) lt
  exact impossible _ (by simp) p h

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
