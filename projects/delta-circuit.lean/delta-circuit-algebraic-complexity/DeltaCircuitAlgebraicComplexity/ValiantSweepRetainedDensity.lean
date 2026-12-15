import DeltaCircuitAlgebraicComplexity.ValiantSweepSingleEdges
import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedSavings

/-! The probe alphabet only pays for the retained edges. Directions on
the actual tables are unchanged, including at all omitted positions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {R W J K : Type} [Field K] [Fintype W] [Fintype R] [Fintype J]
  {d q m : ℕ} {f : J → Ports W d → K} {r : J → ℕ}

theorem retained_density (a : W) (pos : 0 < q) (cuts : R → Cut) (S : Finset ℕ)
    (room : ∀ i ∈ S, q ^ (active d cuts i).card ≤ Fintype.card W)
    (wide : ∀ k, m ≤ (retained d S (cuts k)).card)
    (low : ∀ j, ∃ k, Readable (cuts k) (r j) (f j))
    (zero : ∀ z, Off z → ∑ i, f i z = 0) :
    q ^ m * (live line (fun z => ∑ i, f i z)).card ≤ Fintype.card W ^ d * ∑ i, r i := by
  obtain ⟨s,hs⟩ := retained_signs d S cuts
  let g := fun k => turn (cuts k) (s k)
  let tests := singles d S g
  have fit (i : ℕ) : Fintype.card (Fin q) ^ (active d tests i).card ≤ Fintype.card W := by
    rw [Fintype.card_fin]
    apply (Nat.pow_le_pow_right pos (singles_active d S g i)).trans
    by_cases hi : i ∈ S
    · simpa only [hi,ite_true,g,active,turn_boundary] using room i hi
    · rw [ite_eq_right hi,pow_zero]
      exact Fintype.card_pos_iff.mpr ⟨a⟩
  obtain ⟨enc,faith⟩ := encode fit
  choose k hk using low
  have cost (j : J) : Readable (g (k j)) (r j) (f j) := orient_read _ (hk j)
  have bound := packed_density a faith (⟨0,pos⟩ : Fin q) cost zero
  rw [Fintype.card_fin] at bound
  have save (j : J) : q ^ m * q ^ expense d tests (g (k j)) ≤ q ^ width d tests := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right pos
    have margin := score d tests (g (k j))
    rw [sum_congr (s₁ := range d) rfl (fun i hi =>
      congrArg (fun v => v * EdgeProbe.step (g (k j)) i) (singles_total S g i (mem_range.mp hi)))] at margin
    have enough : (m : ℤ) ≤ ∑ i ∈ range d,
        (if i ∈ S then EdgeProbe.total g i else 0) * EdgeProbe.step (g (k j)) i :=
      (Int.ofNat_le.mpr (wide (k j))).trans (hs (k j))
    omega
  let D := (live line (fun z => ∑ i, f i z)).card
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (width d tests))
  calc
    q ^ width d tests * (q ^ m * D) = q ^ m * (q ^ width d tests * D) := by ring
    _ ≤ q ^ m * (Fintype.card W ^ d * ∑ j, r j * q ^ expense d tests (g (k j))) :=
      Nat.mul_le_mul_left _ bound
    _ = Fintype.card W ^ d * ∑ j, r j * (q ^ m * q ^ expense d tests (g (k j))) := by
      rw [mul_left_comm, mul_sum]
      exact congrArg _ (sum_congr rfl fun j _ => mul_left_comm _ _ _)
    _ ≤ Fintype.card W ^ d * ∑ j, r j * q ^ width d tests :=
      Nat.mul_le_mul_left _ (sum_le_sum fun j _ => Nat.mul_le_mul_left _ (save j))
    _ = q ^ width d tests * (Fintype.card W ^ d * ∑ j, r j) := by rw [← sum_mul]; ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
