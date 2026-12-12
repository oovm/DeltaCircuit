import DeltaCircuitAlgebraicComplexity.ValiantTerminalScore

/-! A single score on the common terminal format suffices. It need
only compare individual nonzero tables with their supplies. The
ordinary-sum estimate is derived, not a field of the certificate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
open Placement

theorem equality_ne_zero (d : ℕ) (K : Type) [Field K] {Q : Type} (a : Q) :
    equality d Q K ≠ 0 := by
  intro eq
  have e := congrFun eq (fun _ => a)
  simp [equality] at e

structure Certificate (K : Type) [Field K] (d w B : ℕ) where
  score : Scores d (Fin (2^w)) K
  scale : ℝ
  nonneg : 0 ≤ scale
  bit : scale * Real.log 2 ≤ B
  target_le : 2*(d:ℝ)*w ≤ score.price scale (equality d (Fin (2^w)) K)
  local_le : ∀ (a b : Fin (2^w)) (g : Group ℕ (Fin (2^w)) K) (n : ℕ),
    g.tree.slots.Perm (List.range (d+1)) → expose d a b g ≠ 0 →
    score.price scale (expose d a b g) ≤ supply d w (stepSize d) (site g.tree n) g.tree

variable {K : Type} [Field K]

theorem Certificate.compare {d w B : ℕ} (c : Certificate K d w B)
    (r n : ℕ) (a b : Fin (2^w)) (gs : List (Group ℕ (Fin (2^w)) K))
    (count : gs.length ≤ 2^r)
    (ord : ∀ g ∈ gs, g.tree.slots.Perm (List.range (d+1)))
    (eq : ∀ e, target K (List.range (d+1)) a b e =
      (gs.map fun g => g.table (List.range (d+1)) e).sum) :
    ∃ g ∈ gs, 2*(d:ℝ)*w ≤ supply d w (stepSize d) (site g.tree n) g.tree + B*(r:ℝ) := by
  have total := expose_sum a b gs eq
  have nz : (gs.map (expose d a b)).sum ≠ 0 := total ▸ equality_ne_zero d K a
  obtain ⟨g, hg, gn, bound⟩ :=
    c.score.nonzero_witness (expose d a b) gs count nz c.nonneg
  rw [total] at bound
  exact ⟨g, hg, c.target_le.trans (bound.trans (add_le_add
    (c.local_le a b g n (ord g hg) gn)
    (mul_le_mul_of_nonneg_right c.bit (Nat.cast_nonneg r))))⟩

def Certified (K : Type) [Field K] : Prop :=
  ∀ d : ℕ, 0 < d → ∃ B : ℕ, ∀ w : ℕ, 0 < w → Nonempty (Certificate K d w B)

theorem comparison_of_certified (hc : Certified K) : TerminalComparison K := by
  intro d hd
  obtain ⟨B, cert⟩ := hc d hd
  refine ⟨B, ?_⟩
  intro w r n a b gs hw
  obtain ⟨c⟩ := cert w hw
  exact c.compare r n a b gs

theorem separation_of_certified (hc : Certified K) : VF K ⊂ VBP K :=
  separation_of_comparison K (comparison_of_certified hc)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
