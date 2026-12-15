import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedSupport

/-! A sparse collection of wide directions bounds diagonal density
by the sum of the individual budgets. Repeated directions are free. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {R W J K : Type} [Field K] {d n q m : ℕ} {c : Side}
  {F : Ports W d → K} {f : J → Ports W d → K} {r : J → ℕ}

theorem orient_read (b : Bool) (low : Readable c n F) : Readable (turn c b) n F := by
  cases b
  · exact low
  obtain ⟨t,le,rep⟩ := low
  refine ⟨t,le,?_⟩
  convert pull_swap rep id id using 1
  funext x y
  apply congrArg F
  apply Prod.ext <;> funext i
  · cases h : c i.val <;> simp [turn,join,h]
  · cases h : c (i.val+1) <;> simp [turn,join,h]

variable [Fintype R] [Fintype W] [Fintype J]

theorem sparse_density (a : W) (pos : 0 < q) (cuts : R → Cut)
    (room : ∀ i, q ^ (active d cuts i).card ≤ Fintype.card W)
    (wide : ∀ k, m ≤ (boundary (cuts k) d).card)
    (low : ∀ j, ∃ k, Readable (cuts k) (r j) (f j))
    (zero : ∀ z, Off z → ∑ i, f i z = 0) :
    q ^ m * (live line (fun z => ∑ i, f i z)).card ≤ Fintype.card W ^ d * ∑ i, r i := by
  obtain ⟨s,hs⟩ := signs d cuts
  let g := fun k => turn (cuts k) (s k)
  have fit (i : ℕ) : Fintype.card (Fin q) ^ (active d g i).card ≤ Fintype.card W := by
    simpa only [Fintype.card_fin,g,active,turn_boundary] using room i
  obtain ⟨enc,faith⟩ := encode fit
  choose k hk using low
  have cost (j : J) : Readable (g (k j)) (r j) (f j) := orient_read _ (hk j)
  have bound := packed_density a faith (⟨0,pos⟩ : Fin q) cost zero
  rw [Fintype.card_fin] at bound
  have save (j : J) : q ^ m * q ^ expense d g (g (k j)) ≤ q ^ width d g := by
    rw [← pow_add,Nat.add_comm]
    exact Nat.pow_le_pow_right pos ((Nat.add_le_add_left (wide (k j)) _).trans (hs (k j)))
  let D := (live line (fun z => ∑ i, f i z)).card
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (width d g))
  calc
    q ^ width d g * (q ^ m * D) = q ^ m * (q ^ width d g * D) := by ring
    _ ≤ q ^ m * (Fintype.card W ^ d * ∑ j, r j * q ^ expense d g (g (k j))) :=
      Nat.mul_le_mul_left _ bound
    _ = Fintype.card W ^ d * ∑ j, r j * (q ^ m * q ^ expense d g (g (k j))) := by
      rw [mul_left_comm, mul_sum]
      exact congrArg _ (sum_congr rfl fun j _ => mul_left_comm _ _ _)
    _ ≤ Fintype.card W ^ d * ∑ j, r j * q ^ width d g :=
      Nat.mul_le_mul_left _ (sum_le_sum fun j _ => Nat.mul_le_mul_left _ (save j))
    _ = q ^ width d g * (Fintype.card W ^ d * ∑ j, r j) := by rw [← sum_mul]; ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
