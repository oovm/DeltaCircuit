import DeltaCircuitInteractive.PCPWalkDissipation

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

/-- A denominator for the contraction rate of a half-lazy walk. -/
def scale (d c : ℕ) := 16*d^2*c^2

theorem scale_pos {c : ℕ} (hd : 0 < d) (hc : 0 < c) : 0 < scale d c :=
  Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hd _)) (pow_pos hc _)

theorem contract (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c) (f : P → ℕ) :
    scale d c * variance (advance G f) ≤ (scale d c - 1) * d^2 * variance f := by
  have loss := variance_loss G hold f
  have h : d * (Fintype.card P * edgeEnergy G f) + 4 * variance (advance G f) ≤
      4*d^2 * variance f := by
    nlinarith only [loss, congrArg (fun z => z * (Fintype.card P * edgeEnergy G f)) half]
  have bound := Nat.mul_le_mul_left (4*d^2*c^2) h
  have floor := Nat.mul_le_mul_left (d^2) (variance_energy G hd exp f)
  have eq := congrArg (fun z => z * d^2 * variance f)
    (Nat.sub_add_cancel (show 1 ≤ scale d c from scale_pos hd hc))
  unfold scale at eq ⊢
  nlinarith only [bound, floor, eq]

/-- Each port string is counted once, even when different ports have the same endpoint. -/
def propagate (G : Regular P d q) (f : P → ℕ) : ℕ → P → ℕ
  | 0 => f
  | t+1 => advance G (propagate G f t)

theorem propagate_mass (G : Regular P d q) (f : P → ℕ) (t : ℕ) :
    ∑ x, propagate G f t x = d^t * ∑ x, f x := by
  induction t with
  | zero => simp [propagate]
  | succ t ih => rw [propagate, advance_mass, ih, pow_succ]; ring

theorem mixing_variance (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c) (f : P → ℕ) (t : ℕ) :
    (scale d c)^t * variance (propagate G f t) ≤
      (scale d c - 1)^t * (d^t)^2 * variance f := by
  induction t with
  | zero => simp [propagate]
  | succ t ih =>
    rw [propagate, pow_succ, Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ (contract G hd hc half hold exp _)).trans ?_
    calc
      _ = ((scale d c - 1) * d^2) * (scale d c ^ t * variance (propagate G f t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ, pow_succ]; ring

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
