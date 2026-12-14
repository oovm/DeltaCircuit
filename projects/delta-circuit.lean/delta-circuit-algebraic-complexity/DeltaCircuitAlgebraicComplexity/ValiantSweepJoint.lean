import DeltaCircuitAlgebraicComplexity.ValiantSweepSharedWrong

/-! If the full and wrong overlap witnesses cannot coincide, every
labelling constant on both partitions must identify almost all blocks.
This uses the common exchange operation, not the two cuts separately. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] {d m n t : ℕ} {c e : Side}
  {g : Atom d t → Ports Q d → K} {i j : Atom d t}

def JointLabels (i j : Atom d t) (m : ℕ) : Prop :=
  ∀ p : ℕ → ℕ, (∀ b : ℕ → Bool, Fits i (b ∘ p) ∧ Fits j (b ∘ p)) →
    ((range (d+1)).image p).card ≤ m

theorem common_exchange (pure : Pure g) (left : Fits i e) (right : Fits j e)
    (x y : Ports Q d) :
    (g i * g j) (join e x y) * (g i * g j) (join e y x) =
      (g i * g j) x * (g i * g j) y := by
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm,atom_exchange pure left,atom_exchange pure right,mul_mul_mul_comm]

theorem joint_small (few : ∀ e, Fits i e → Fits j e → (boundary e d).card < m) :
    JointLabels i j m := by
  intro p ok
  obtain ⟨b,le⟩ := BlockCut.color p d
  exact le.trans (few _ (ok b).1 (ok b).2)

variable [Fintype Q]

theorem common_or_small (a : Q) (pure : Pure g) (root : c 0 = true)
    (large : m ≤ (boundary c d).card)
    (res : Resists (g i * g j) c n ((readCost n + 1) * Fintype.card Q ^ (d-m))) :
    Expensive (wrongPart (g i * g j)) c n ∨
      ((readCost n + 1) * Fintype.card Q ^ (d-m) < (live line (g i * g j)).card ∧
        (∀ e, Fits i e → Fits j e → (boundary e d).card < m) ∧ JointLabels i j m) := by
  by_cases high : Expensive (wrongPart (g i * g j)) c n
  · exact Or.inl high
  have many := (erase_alternative res).resolve_left high
  have few (e) (left : Fits i e) (right : Fits j e) : (boundary e d).card < m := by
    by_contra! wide
    exact high (wrong_expensive a root large wide (common_exchange pure left right) many)
  exact Or.inr ⟨many,few,joint_small few⟩

theorem local_pair (a : Q) (pure : Pure g) (root : c 0 = true)
    (large : m ≤ (boundary c d).card) (left : Fits i c)
    (res : Resists (g i * g j) c (Fintype.card Q ^ n)
      ((readCost (Fintype.card Q ^ n) + 1) * Fintype.card Q ^ (d-m))) :
    i ≠ j ∧ Expensive (g i * g j) c (Fintype.card Q ^ n) ∧
      (Expensive (wrongPart (g i * g j)) c (Fintype.card Q ^ n) ∨ JointLabels i j m) := by
  have high := unchanged_high res
  exact ⟨(partner_far a pure left high).1,high,
    (common_or_small a pure root large res).imp_right fun h => h.2.2⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
