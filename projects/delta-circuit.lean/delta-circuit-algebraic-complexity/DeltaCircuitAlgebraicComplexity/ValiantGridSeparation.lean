import DeltaCircuitAlgebraicComplexity.ValiantNetworkGrid

/-! Only the finitely many grids at one chain length are needed.
They may charge a common overhead for addition that depends on the
length. No spectral additivity or compatibility outside the grid is used. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal Placement Placement.Directions

namespace Grid

structure System (K : Type) [Field K] (d B : ℕ) where
  cost : Grid d → Cost (Site d) K
  common : ∀ (g : Grid d) (w : ℕ) (f : Table d (Fin (2^w)) K),
    (cost g).val (pad 0 f) = (cost 0).val (pad 0 f)
  add : ∀ w : ℕ, BinaryBound (fun f : Table d (Fin (2^w)) K => (cost 0).val (pad 0 f)) B
  edge : ∀ e : Fin d, 2 ≤ (cost 0).val (array K (along d false e))
  share_le : ∀ (g : Grid d) (s : Profile ℕ), (∀ i ∈ s.slots, i ≤ d) →
    (cost g).val (array K (share false (members d s))) ≤ stepSize d * width d (read g) s
  link : ∀ (g : Grid d) (p : Port d),
    (cost g).distance false (.inl (endpoint p)) (.inr p) ≤ lengthAt d (read g) (stepSize d) p

variable {d w n B : ℕ} {K : Type} [Field K]

namespace System
variable (P : System K d B)

theorem target_le (w : ℕ) :
    2 * (d:ℝ) * w ≤ (P.cost 0).val (pad 0 (equality d (Fin (2^w)) K)) := by
  rw [Cost.target_cost]
  have le (e : Fin d) : (w:ℝ)*2 ≤ (P.cost 0).val (array K (along d (0 : Fin (2^w)) e)) :=
    (mul_le_mul_of_nonneg_left (P.edge e) (Nat.cast_nonneg w)).trans_eq
      ((P.cost 0).wire_bits _ _ _).symm
  refine le_trans ?_ (Finset.sum_le_sum fun e _ => le e)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem tree_le (fits : 4^n ≤ d+1) (g : Group ℕ (Fin (2^w)) K)
    (ord : g.tree.slots.Perm (List.range (d+1))) :
    (P.cost 0).val (pad 0 (expose d 0 0 g)) ≤
      supply d w (stepSize d) (site g.tree n) g.tree := by
  let z := encode g.tree fits
  rw [← P.common z]
  exact decoder_le _ 0 0 g n ord (calibrate g.tree fits
    (calibration_of_bits (P.share_le z) (P.link z) w))

include P in
theorem compare (fits : 4^n ≤ d+1) (r : ℕ) (gs : List (Group ℕ (Fin (2^w)) K))
    (count : gs.length ≤ 2^r)
    (ord : ∀ g ∈ gs, g.tree.slots.Perm (List.range (d+1)))
    (eq : ∀ e, target K (List.range (d+1)) 0 0 e =
      (gs.map fun g => g.table (List.range (d+1)) e).sum) :
    ∃ g ∈ gs, 2*(d:ℝ)*w ≤ supply d w (stepSize d) (site g.tree n) g.tree + B*(r:ℝ) := by
  have total := expose_sum (d := d) 0 0 gs eq
  have nz : (gs.map (expose d 0 0)).sum ≠ 0 := total ▸ equality_ne_zero d K 0
  obtain ⟨g, hg, _, le⟩ := (P.add w).witness (Nat.cast_nonneg B) (expose d 0 0) r gs count nz
  rw [total] at le
  exact ⟨g, hg, (P.target_le w).trans (le.trans
    (add_le_add_left (P.tree_le fits g (ord g hg)) _))⟩

end System

theorem separation (h : ∀ N : ℕ, ∃ d B : ℕ, N ≤ d ∧ Nonempty (System K d B)) :
    VF K ⊂ VBP K := by
  apply Scale.separation K
  intro k
  let C := 12*k+5
  let n := 128*C+8
  obtain ⟨d,B,hd,⟨P⟩⟩ := h (4^n)
  have fits := hd.trans (Nat.le_succ d)
  refine ⟨d+1, (B+1)*(d+1), Nat.succ_pos _, by positivity, ?_⟩
  intro u
  let w := Scale.width u
  have hw : 0 < w := by unfold w Scale.width; positivity
  refine ⟨u, (0 : Fin (2^w)), (0 : Fin (2^w)), le_rfl, ?_⟩
  rintro ⟨gs, count, ok, eq⟩
  obtain ⟨g, hg, large⟩ := P.compare (w := w) fits (w / ((B+1)*(d+1))) gs count
    (fun g hg => (ok g hg).order) eq
  have small := saving (n := n) (C := C) (w := w) (ok g hg).order fits le_rfl (ok g hg).depth
  exact (premium_lt d B w hw).not_ge (le_of_add_le_add_left (small.trans large))

end Grid
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
