import DeltaCircuitAlgebraicComplexity.ValiantForcedPrefix

/-! Any strict weighted saving beats every fixed multiplicative loss
on a power of the very same target under a common summand cap. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c r p D : ℝ} {u : Format (Arena d) K}

theorem Expanded.amplify (h : Expanded c u r) (t : Targets d K c u p)
    (small : r < p) (hD : 0 < D) :
    ∃ N : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ k : ℕ,
      UnderCap c (copies u N) b k ∧ D * (k*b) < p^N := by
  let := u.finite
  have hr : 0 ≤ r := Flat.nonneg (A := u.alphabet) (x := u.data) h
  obtain ⟨a,ha,H⟩ := h.branches
  have hp := t.pos
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < a / (D*p) by positivity) ((div_lt_one hp).mpr small)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hp _) (by positivity)] at hm
  obtain ⟨n,b,hb,lo,hi⟩ := choose_tail hp ha hr small m
  obtain ⟨k,capped,le⟩ := H.forced ha t hr small.le n m lo hi
  refine ⟨n+m,b,hb,k,capped,?_⟩
  apply lt_of_mul_lt_mul_left _ ha.le
  calc
    _ = D * (k * (a*b)) := by ring
    _ ≤ D * (r^m * p^(n+1)) := mul_le_mul_of_nonneg_left le hD.le
    _ = r^m * (D*p) * p^n := by rw [pow_succ]; ring
    _ < a * p^m * p^n := mul_lt_mul_of_pos_right hm (pow_pos hp n)
    _ = _ := by rw [pow_add]; ring

theorem uniform_iff_flat : UniformBound d K c ↔ FlatBound d K c := by
  refine ⟨?_,FlatBound.uniform⟩
  intro h x p r t f
  by_contra! small
  obtain ⟨N,b,hb,k,w,lt⟩ := f.amplify t small (show (0:ℝ) < 1 from zero_lt_one)
  rw [one_mul] at lt
  exact lt.not_ge (h (t.copies N) hb w)

def PowerBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∀ ⦃x p⦄, Targets d K c x p → ∃ D : ℝ, 0 < D ∧
    ∀ (N : ℕ) (b : ℝ), 0 < b → ∀ k : ℕ, UnderCap c (copies x N) b k → p^N ≤ D * (k*b)

theorem power_iff_flat : PowerBound d K c ↔ FlatBound d K c := by
  constructor
  · intro h x p r t f
    obtain ⟨D,hD,w⟩ := h t
    by_contra! small
    obtain ⟨N,b,hb,k,u,lt⟩ := f.amplify t small hD
    exact lt.not_ge (w N b hb k u)
  · intro h x p t
    refine ⟨1,zero_lt_one,fun N b hb k w => ?_⟩
    rw [one_mul]
    exact h.uniform (t.copies N) hb w

theorem separation_of_power_bound (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∃ c : ℝ, 0 < c ∧ PowerBound d K c) : VF K ⊂ VBP K := by
  apply separation_of_flat
  intro M
  obtain ⟨d,hd,c,hc,b⟩ := h M
  exact ⟨d,hd,c,hc,power_iff_flat.mp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
