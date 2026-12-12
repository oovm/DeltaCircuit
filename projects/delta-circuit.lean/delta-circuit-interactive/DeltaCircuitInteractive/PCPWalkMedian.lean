import DeltaCircuitInteractive.PCPWalkEnergy

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

/-- Both strict tails of a median are small, even when the median is repeated. -/
theorem median_sparse (f : P → ℕ) :
    ∃ m : ℕ, Sparse (fun x => f x - m) ∧ Sparse (fun x => m - f x) := by
  let small (k : ℕ) := weight (level f k) ≤ weight (fun x => !level f k x)
  have existsSmall : ∃ k, small k := by
    refine ⟨∑ x, f x, weight_mono ?_⟩
    intro x hx
    have bound : f x ≤ ∑ y, f y := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
    simp [level, not_lt.mpr bound] at hx
  classical
  let m := Nat.find existsSmall
  have hm : small m := Nat.find_spec existsSmall
  refine ⟨m, ?_, ?_⟩
  · have eq : level (fun x => f x - m) 0 = level f m := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [level, decide_eq_true_eq]
      omega
    rw [Sparse, eq]
    exact hm
  · by_cases h : m = 0
    · apply weight_mono
      intro x hx
      simp [level, h] at hx
    have prev : ¬ small (m-1) := Nat.find_min existsSmall (show m-1 < m by omega)
    have eq : level (fun x => m - f x) 0 = fun x => !level f (m-1) x := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [level, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    rw [Sparse, eq]
    simp only [Bool.not_not]
    exact le_of_not_ge prev

/-- A squared distance with no signed subtraction in the counting model. -/
def sqGap (a b : ℕ) := (a-b)^2 + (b-a)^2

theorem sqGap_identity (a b : ℕ) : sqGap a b + 2*a*b = a^2 + b^2 := by
  unfold sqGap
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  · rw [Nat.sub_eq_zero_of_le h]
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring

def edgeEnergy (G : Regular P d q) (f : P → ℕ) :=
  ∑ x, ∑ i, sqGap (f x) (f (G.step i x))

private theorem split_gap (a b m : ℕ) :
    ((a-m)-(b-m))^2 + ((m-a)-(m-b))^2 ≤ sqGap a b := by
  have hi : (a-m)-(b-m) ≤ a-b := by omega
  have lo : (m-a)-(m-b) ≤ b-a := by omega
  exact add_le_add (Nat.pow_le_pow_left hi 2) (Nat.pow_le_pow_left lo 2)

theorem median_energy (G : Regular P d q) (hd : 0 < d) {c : ℕ} (exp : CutBound G.step c)
    (f : P → ℕ) : ∃ m : ℕ, ∑ x, sqGap (f x) m ≤ 4*d*c^2 * edgeEnergy G f := by
  obtain ⟨m, hi, lo⟩ := median_sparse f
  have h := add_le_add (sparse_energy G hd exp _ hi) (sparse_energy G hd exp _ lo)
  rw [← sum_add_distrib, ← Nat.mul_add] at h
  refine ⟨m, h.trans (Nat.mul_le_mul_left _ ?_)⟩
  unfold energy edgeEnergy
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact split_gap (f x) (f (G.step i x)) m

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
