import DeltaCircuitInteractive.PCPWalkHits

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

theorem perfect_visits (G : Regular P d q) (a : P → Fin q)
    (sat : ∀ r, (G.graph r).passes a = true) (t : ℕ) (x : P) (w : Fin t → Fin d) :
    visits G (failed G a) t x w = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [visits, ih]
    simp [failed, sat, bit]

variable [Fintype P]

theorem perfect_hits (G : Regular P d q) (a : P → Fin q)
    (sat : ∀ r, (G.graph r).passes a = true) (t : ℕ) :
    hits G (failed G a) t = 0 := by
  simp [hits, weight, perfect_visits G a sat, bit]

theorem hits_far (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c)
    {u v : ℕ} (far : Far G.graph u v) (a : P → Fin q) (t : ℕ) :
    min (t*u) v * (Fintype.card P * d^t) ≤
      v * (2 + 4 * scale d c) * hits G (failed G a) t := by
  have lower := far a
  rw [Fintype.card_prod, Fintype.card_fin] at lower
  have h := hit_min G hd hc half hold exp (failed G a) t
  rw [failed_weight] at h
  have bound : min (t*u) v * (Fintype.card P*d) ≤
      v * min (t * violated G.graph a) (Fintype.card P*d) := by
    rcases le_total (Fintype.card P*d) (t * violated G.graph a) with high | low
    · rw [min_eq_right high]
      exact Nat.mul_le_mul_right _ (min_le_right _ _)
    rw [min_eq_left low]
    calc
      _ ≤ t*u * (Fintype.card P*d) := Nat.mul_le_mul_right _ (min_le_left _ _)
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left t lower]
  rcases Nat.eq_zero_or_pos (Fintype.card P) with empty | pos
  · simp [empty]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos hd)
  nlinarith only [Nat.mul_le_mul_left (Fintype.card P * d^t) bound, Nat.mul_le_mul_left v h]

/-- Uniformly over global assignments on the prepared graph, including the
linear regime before the rejection probability reaches a constant. -/
theorem prepared_hits {V R : Type} [Fintype V] [Fintype R] [NeZero q] (E : Instance V R q) :
    ∃ H : Regular (Port R) 68 q, Reversible H (flip 17) ∧ Holds H 34 ∧ CutBound H.step 8 ∧
      (Sat H.graph ↔ Sat E) ∧
      (Sat E → ∃ a, ∀ t, hits H (failed H a) t = 0) ∧
      ∀ u v, Far E u v → ∀ a t, min (t*u) (v*1088) * (Fintype.card (Port R) * 68^t) ≤
        v*1088 * 18939906 * hits H (failed H a) t := by
  obtain ⟨G, _, exp, rev, sat, _, gap⟩ := prepared E
  refine ⟨lazyWalk G, rev, lazy_holds G, exp, sat, ?_, ?_⟩
  · intro h
    obtain ⟨a,ha⟩ := sat.mpr h
    exact ⟨a, perfect_hits _ a ha⟩
  · intro u v far a t
    exact hits_far (lazyWalk G) (by decide) (by decide : 0 < 8) rfl (lazy_holds G)
      exp (gap u v far) a t

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
