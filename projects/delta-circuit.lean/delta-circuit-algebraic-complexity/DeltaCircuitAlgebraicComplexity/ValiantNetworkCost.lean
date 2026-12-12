import DeltaCircuitAlgebraicComplexity.ValiantNetworkTarget
import DeltaCircuitAlgebraicComplexity.ValiantTerminalCertificate

/-! The logarithmic rules used below are on individual tensors, not
on represented sums of groups. The zero tensor is assigned cost zero;
additivity is required only for a nonzero tensor product. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

structure Cost (I K : Type) [Fintype I] [DecidableEq I] [Field K] where
  val : {A : Type} → [Fintype A] → Tensor I A K → ℝ
  nonneg : ∀ {A : Type} [Fintype A] (x : Tensor I A K), 0 ≤ val x
  zero : ∀ (A : Type) [Fintype A], val (0 : Tensor I A K) = 0
  unit : val (fun _ : I → Unit => (1 : K)) = 0
  mono : ∀ {A B : Type} [Fintype A] [Fintype B] {x : Tensor I A K} {y : Tensor I B K},
    Restricts x y → val y ≤ val x
  pair_add : ∀ {A B : Type} [Fintype A] [Fintype B]
    (x : Tensor I A K) (y : Tensor I B K), tensor x y ≠ 0 →
    val (tensor x y) = val x + val y
  bundle_add : ∀ {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]
    (x : J → Tensor I A K), bundle x ≠ 0 → val (bundle x) = ∑ j, val (x j)

namespace Cost
variable {I K A B J : Type} [Field K] [Fintype I] [DecidableEq I]
variable [Fintype A] [Fintype B] (P : Cost I K)

theorem pair_le (x : Tensor I A K) (y : Tensor I B K) :
    P.val (tensor x y) ≤ P.val x + P.val y := by
  by_cases h : tensor x y = 0
  · rw [h, P.zero]
    exact add_nonneg (P.nonneg _) (P.nonneg _)
  · exact (P.pair_add x y h).le

theorem bundle_le [Fintype J] [DecidableEq J] (x : J → Tensor I A K) :
    P.val (bundle x) ≤ ∑ j, P.val (x j) := by
  by_cases h : bundle x = 0
  · rw [h, P.zero]
    exact Finset.sum_nonneg fun _ _ => P.nonneg _
  · exact (P.bundle_add x h).le

end Cost

variable {d w : ℕ} {K Q : Type} [Field K]

theorem pad_nonzero {f : Table d Q K} (a : Q) (hf : f ≠ 0) : pad a f ≠ 0 := by
  intro zero
  apply hf
  funext x
  have e := congrFun zero (Sum.elim (fun _ => a) x)
  simpa [pad] using e

theorem Cost.target_cost [Fintype Q] (P : Cost (Site d) K) (a : Q) :
    P.val (pad a (equality d Q K)) = ∑ e, P.val (array K (along d a e)) := by
  obtain ⟨go, back⟩ := target_wires K d a
  have nz : bundle (fun e => array K (along d a e)) ≠ 0 := by
    obtain ⟨L, h⟩ := back
    intro bad
    apply pad_nonzero a (equality_ne_zero d K a)
    rw [← h, bad]
    funext y
    simp [action]
  exact (le_antisymm (P.mono back) (P.mono go)).trans (P.bundle_add _ nz)

theorem Cost.target_bits (P : Cost (Site d) K) (a : Fin (2^w))
    (edge : ∀ e, P.val (array K (along d a e)) = 2 * (w : ℝ)) :
    P.val (pad a (equality d (Fin (2^w)) K)) = 2 * (d : ℝ) * w := by
  rw [P.target_cost]
  simp_rw [edge]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
