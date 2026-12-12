import DeltaCircuitAlgebraicComplexity.ValiantNetworkCost
import DeltaCircuitAlgebraicComplexity.ValiantGaussianBudget

/-! A calibrated cost is tested only on individual diagonals and
two-site wires. The upper estimate for a decoder follows by restriction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal Placement Placement.Directions

variable {d w : ℕ} {K : Type} [Field K]

def lengthAt (d : ℕ) (z : ℕ → ℕ → ℤ) (u : ℝ) : Port d → ℝ
  | (e,false) => leg d (z e.val) e.val (-1) u
  | (e,true) => leg d (z (e.val+1)) e.val 1 u

theorem length_sum (d : ℕ) (z : ℕ → ℕ → ℤ) (u : ℝ) :
    ∑ p, lengthAt d z u p = routeLength d z u := by
  rw [Fintype.sum_prod_type, routeLength, Finset.sum_range]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

structure Calibration (P : Cost (Site d) K) (w : ℕ) (z : ℕ → ℕ → ℤ) (u : ℝ) : Prop where
  diagonal : ∀ (j : ℕ) (t : Profile ℕ), (∀ i ∈ t.slots, i ≤ d) →
    P.val (array K (share (0 : Fin (2^j)) (members d t))) ≤ u * (j * width d z t)
  link : ∀ (a : Fin (2^w)) (p : Port d),
    P.val (array K (wire a (.inl (endpoint p)) (.inr p))) ≤ w * lengthAt d z u p

namespace Calibration
variable {P : Cost (Site d) K} {z : ℕ → ℕ → ℤ} {u : ℝ}
variable (C : Calibration P w z u)
include C

theorem addresses_le (s : Profile ℕ) (fits : ∀ i ∈ s.slots, i ≤ d) :
    P.val (array K (addresses d s)) ≤ u * broadcast d z s := by
  induction s with
  | tip i =>
    rw [addresses_tip, broadcast, mul_zero]
    exact P.unit.le
  | node j l r il ir =>
    have left := il (fun i hi => fits i (by simp [Profile.slots, hi]))
    have right := ir (fun i hi => fits i (by simp [Profile.slots, hi]))
    rw [addresses_node, broadcast]
    exact (P.pair_le _ _).trans ((add_le_add (C.diagonal j _ fits)
      ((P.pair_le _ _).trans (add_le_add left right))).trans_eq (by ring))

theorem input_le (a : Fin (2^w)) (s : Profile ℕ) (fits : ∀ i ∈ s.slots, i ≤ d) :
    P.val (input K d a s) ≤ w * routeLength d z u + u * broadcast d z s := by
  rw [← length_sum, Finset.mul_sum, add_comm _ (u * broadcast d z s)]
  unfold input
  exact (P.pair_le _ _).trans (add_le_add (C.addresses_le _ fits)
    ((P.bundle_le _).trans (Finset.sum_le_sum fun p _ => C.link a p)))

end Calibration

theorem decoder_le (P : Cost (Site d) K) (a b : Fin (2^w))
    (g : Group ℕ (Fin (2^w)) K) (n : ℕ) (ord : g.tree.slots.Perm (List.range (d+1)))
    (C : Calibration P w (site g.tree n) (stepSize d)) :
    P.val (pad a (expose d a b g)) ≤ supply d w (stepSize d) (site g.tree n) g.tree := by
  have fits : ∀ i ∈ g.tree.slots, i ≤ d :=
    fun _ hi => Nat.le_of_lt_succ (List.mem_range.mp (ord.mem_iff.mp hi))
  exact (P.mono (expose_restriction a b g ord)).trans ((C.input_le a g.tree fits).trans
    (cost_le_supply _ _ _ _ (ord.nodup_iff.mpr List.nodup_range) (by unfold stepSize; positivity)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
