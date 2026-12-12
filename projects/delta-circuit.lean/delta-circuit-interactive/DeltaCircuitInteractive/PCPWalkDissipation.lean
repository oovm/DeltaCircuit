import DeltaCircuitInteractive.PCPWalkVariance

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

/-- Sum over all outgoing ports, retaining multiplicities. -/
def advance (G : Regular P d q) (f : P → ℕ) (x : P) := ∑ i, f (G.step i x)

def Holds (G : Regular P d q) (k : ℕ) : Prop :=
  ∃ j : Fin k ↪ Fin d, ∀ i, G.step (j i) = Equiv.refl P

theorem lazy_holds (G : Regular P d q) : Holds (lazyWalk G) (d+d) := by
  refine ⟨⟨fun i => finSumFinEquiv (.inr i), ?_⟩, fun i => (stationary G i).1⟩
  intro i j h
  exact Sum.inr.inj (finSumFinEquiv.injective h)

variable [Fintype P]

theorem advance_mass (G : Regular P d q) (f : P → ℕ) :
    ∑ x, advance G f x = d * ∑ x, f x := transport G f

/-- Keep just the rows of the pairwise sum corresponding to holding ports. -/
private theorem held_rows {k : ℕ} (j : Fin k ↪ Fin d) (v : Fin d → ℕ) (a : ℕ)
    (h : ∀ i, v (j i) = a) :
    k * (∑ i, sqGap a (v i)) + 2*(∑ i, v i)^2 ≤ 2*d*(∑ i, v i ^ 2) := by
  have sub : univ.map j ⊆ univ := subset_univ _
  have rows := sum_le_sum_of_subset_of_nonneg (f := fun i => ∑ l, sqGap (v i) (v l))
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_map] at rows
  simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at rows
  have pair := pair_identity v
  rw [Fintype.card_fin] at pair
  exact (Nat.add_le_add_right rows _).trans_eq pair

theorem advance_energy (G : Regular P d q) {k : ℕ} (hold : Holds G k) (f : P → ℕ) :
    k * edgeEnergy G f + 2 * (∑ x, advance G f x ^ 2) ≤
      2*d^2 * (∑ x, f x ^ 2) := by
  obtain ⟨j,hj⟩ := hold
  have h := sum_le_sum (s := univ) fun x _ =>
    held_rows j (fun i => f (G.step i x)) (f x) (fun i => by rw [hj]; rfl)
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [transport G (fun x => f x ^ 2)] at h
  exact h.trans_eq (by ring)

theorem variance_loss (G : Regular P d q) {k : ℕ} (hold : Holds G k) (f : P → ℕ) :
    k * (Fintype.card P * edgeEnergy G f) + 2 * variance (advance G f) ≤
      2*d^2 * variance f := by
  have h := Nat.mul_le_mul_left (Fintype.card P) (advance_energy G hold f)
  have eq := variance_add (advance G f)
  rw [advance_mass] at eq
  nlinarith only [h, eq, congrArg (fun z => d^2 * z) (variance_add f)]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
