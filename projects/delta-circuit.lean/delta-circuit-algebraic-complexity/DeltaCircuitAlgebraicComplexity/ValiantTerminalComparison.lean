import DeltaCircuitAlgebraicComplexity.ValiantSupplySaving
import DeltaCircuitAlgebraicComplexity.ValiantScaleReduction

/-! The remaining comparison concerns an ordinary sum of tables with
common terminals. Neither a bound on formula size nor any restriction
on decoder coefficients is built into that comparison. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

/-- The required terminal lower bound. The premium per bit of group
index may depend on the path length, but not on the state width. -/
def TerminalComparison (K : Type) [Field K] : Prop :=
  ∀ d : ℕ, 0 < d → ∃ B : ℕ, ∀ (w r n : ℕ) (a b : Fin (2^w))
    (gs : List (Group ℕ (Fin (2^w)) K)), 0 < w →
    gs.length ≤ 2^r →
    (∀ g ∈ gs, g.tree.slots.Perm (List.range (d+1))) →
    (∀ e, target K (List.range (d+1)) a b e =
      (gs.map fun g => g.table (List.range (d+1)) e).sum) →
    ∃ g ∈ gs, 2*(d:ℝ)*w ≤ supply d w (stepSize d) (site g.tree n) g.tree + B*(r:ℝ)

theorem premium_lt (d B w : ℕ) (hw : 0 < w) :
    (B:ℝ) * (↑(w / ((B+1)*(d+1))) : ℝ) < (w:ℝ)/(d+1) := by
  let r := w / ((B+1)*(d+1))
  have strict : B*r*(d+1) < w := by
    by_cases z : r = 0
    · simpa [z] using hw
    have le : r*((B+1)*(d+1)) ≤ w := Nat.div_mul_le_self _ _
    refine lt_of_lt_of_le ?_ le
    rw [← Nat.mul_assoc, Nat.mul_comm r (B+1)]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pos_of_ne_zero z)) (Nat.succ_pos _)
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < d+1)).mpr
  exact_mod_cast strict

private theorem incompatible {x y z v : ℝ} (upper : x+v ≤ y)
    (lower : y ≤ x+z) (strict : z < v) : False := by linarith

theorem separation_of_comparison (K : Type) [Field K] (compare : TerminalComparison K) :
    VF K ⊂ VBP K := by
  apply Scale.separation K
  intro k
  let C := 12*k+5
  let n := 128*C+8
  let d := 4^n
  obtain ⟨B, lower⟩ := compare d (by unfold d; positivity)
  refine ⟨d+1, (B+1)*(d+1), Nat.succ_pos _, by positivity, ?_⟩
  intro u
  let w := Scale.width u
  have hw : 0 < w := by unfold w Scale.width; positivity
  let a : Fin (Scale.states u) := ⟨0, by unfold Scale.states; positivity⟩
  refine ⟨u, a, a, le_rfl, ?_⟩
  rintro ⟨gs, count, ok, eq⟩
  obtain ⟨g, hg, large⟩ := lower w (w / ((B+1)*(d+1))) n a a gs hw count
    (fun g hg => (ok g hg).order) eq
  have small := saving (n := n) (C := C) (w := w) (ok g hg).order
    (Nat.le_succ d) le_rfl (ok g hg).depth
  have lt := premium_lt d B w hw
  exact incompatible small large lt

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
