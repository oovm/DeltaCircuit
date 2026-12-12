import DeltaCircuitAlgebraicComplexity.ValiantDiagonalTag

/-! On the common terminal format, normalization and tagged addition
determine the score of a shared label. Positivity follows from a
restriction to a single nonzero entry; it is not an extra hypothesis. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

variable {I A K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype A]

theorem extract_unit (i₀ : I) (x : Tensor I A K) (hx : x ≠ 0) :
    Restricts x (fun _ : I → Unit => (1 : K)) := by
  classical
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  change x u ≠ 0 at hu
  refine ⟨fun i a _ => if a = u i then (if i = i₀ then (x u)⁻¹ else 1) else 0, ?_⟩
  funext y
  unfold action
  rw [Finset.sum_eq_single u]
  · simp only [ite_true, Fintype.prod_ite_eq', mul_inv_cancel₀ hu]
  · intro v _ hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

structure TerminalWeights (d : ℕ) (K : Type) [Field K] where
  val : {A : Type} → [Fintype A] → Table d A K → ℝ
  unit : val (fun _ : Port d → Unit => (1 : K)) = 1
  mono : ∀ {A B : Type} [Fintype A] [Fintype B] {x : Table d A K} {y : Table d B K},
    Restricts x y → val y ≤ val x
  add : ∀ {A : Type} [Fintype A] (x y : Table d A K), val (tagged x y) = val x + val y

namespace TerminalWeights
variable {d : ℕ} (F : TerminalWeights d K)

theorem one_le (hd : 0 < d) (x : Table d A K) (hx : x ≠ 0) : 1 ≤ F.val x :=
  F.unit.symm.le.trans (F.mono (extract_unit (⟨0,hd⟩,false) x hx))

def scores (hd : 0 < d) (Q : Type) [Fintype Q] : Scores d Q K where
  value := F.val
  marked := F.val
  positive x hx := lt_of_lt_of_le zero_lt_one (F.one_le hd x hx)
  monotone x y h := F.mono ((restricts_iff x y).mpr h)
  direct := F.add

theorem change {B : Type} [Fintype B] (e : A ≃ B) :
    F.val (diagonal K d A) = F.val (diagonal K d B) :=
  le_antisymm (F.mono (diagonal_change K d e.symm)) (F.mono (diagonal_change K d e))

theorem bits (w : ℕ) : F.val (diagonal K d (Fin (2^w))) = (2 : ℝ)^w := by
  induction w with
  | zero =>
    let e : Fin (2^0) ≃ Unit := Fintype.equivOfCardEq (by simp)
    rw [F.change e, diagonal_unit, F.unit, pow_zero]
  | succ w ih =>
    let e : Fin (2^(w+1)) ≃ Bool × Fin (2^w) :=
      Fintype.equivOfCardEq (by simp [pow_succ, Nat.mul_comm])
    rw [F.change e, diagonal_tag, F.add, ih, pow_succ]
    ring

end TerminalWeights
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
