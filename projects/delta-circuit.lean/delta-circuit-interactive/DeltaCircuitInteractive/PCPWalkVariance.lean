import DeltaCircuitInteractive.PCPWalkMedian

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

/-- The variance times the square of the population size. -/
def variance (f : P → ℕ) := Fintype.card P * (∑ x, f x ^ 2) - (∑ x, f x)^2

theorem pair_identity (f : P → ℕ) :
    (∑ x, ∑ y, sqGap (f x) (f y)) + 2*(∑ x, f x)^2 =
      2*Fintype.card P*(∑ x, f x ^ 2) := by
  have h := sum_congr (show (univ : Finset P) = univ from rfl) fun x _ =>
    sum_congr (show (univ : Finset P) = univ from rfl) fun y _ => sqGap_identity (f x) (f y)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h
  nlinarith only [h]

theorem variance_add (f : P → ℕ) :
    variance f + (∑ x, f x)^2 = Fintype.card P * (∑ x, f x ^ 2) := by
  apply Nat.sub_add_cancel
  have h := pair_identity f
  rw [Nat.mul_assoc] at h
  omega

theorem pair_variance (f : P → ℕ) :
    ∑ x, ∑ y, sqGap (f x) (f y) = 2 * variance f := by
  have h := pair_identity f
  rw [Nat.mul_assoc, ← variance_add] at h
  omega

theorem center_identity (f : P → ℕ) (m : ℕ) :
    Fintype.card P * (∑ x, sqGap (f x) m) =
      variance f + sqGap (∑ x, f x) (Fintype.card P * m) := by
  have h := sum_congr (show (univ : Finset P) = univ from rfl) fun x _ => sqGap_identity (f x) m
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h
  nlinarith only [congrArg (fun z => Fintype.card P * z) h, variance_add f,
    sqGap_identity (∑ x, f x) (Fintype.card P * m)]

/-- Discrete Poincaré inequality for counts, with no restriction on the support. -/
theorem variance_energy (G : Regular P d q) (hd : 0 < d) {c : ℕ} (exp : CutBound G.step c)
    (f : P → ℕ) :
    variance f ≤ 4*d*c^2 * (Fintype.card P * edgeEnergy G f) := by
  obtain ⟨m,h⟩ := median_energy G hd exp f
  have k := Nat.mul_le_mul_left (Fintype.card P) h
  rw [center_identity, Nat.mul_left_comm] at k
  exact (Nat.le_add_right _ _).trans k

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
