import DeltaCircuitAlgebraicComplexity.ValiantGridPriceRules

/-! Splitting a bit into its two basis vectors and then redeeming an
antipodal wire gives an explicit obstruction at every small scale. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions Pricing

variable {d : ℕ} {K : Type} [Field K] {c r : ℝ} {z : Format (Arena d) K}

theorem derive_bit (h : Derives (rules d K c) z r) (g : Grid d) (s : Site d → Prop) :
    Derives (rules d K c) (z.pair (signal K g s)) (r+r) := by
  classical
  let := z.finite
  let w := share false (Idle.image (place g) s)
  let piece (b : Bool) := tensor z.data (atom (w b) (1 : K))
  have hp (b : Bool) : Derives (rules d K c) (box (piece b)) r := by
    have m : Rule.scale z (box (piece b)) 1 zero_lt_one ∈ rules d K c :=
      Allowed.base (.localMap (attach_atom z.data (w b) 1))
    simpa only [one_mul] using Derives.scale m h
  have eq : tensor z.data (array K w) = piece true + piece false := by
    funext x
    simp [piece, tensor, atom, array, mul_add]
  change Derives (rules d K c) (box (tensor z.data (array K w))) _
  rw [eq]
  exact .add (Allowed.base (.sum _ _)) (hp true) (hp false)

theorem redeem_bit (e : Fin d) (h : Derives (rules d K c) z r) :
    Derives (rules d K c) z ((Real.exp (2/c))⁻¹ * (r+r)) :=
  .scale (Allowed.edge e z) (derive_bit h 0 _)

theorem redeem_iterate (e : Fin d) (h : Derives (rules d K c) z r) (n : ℕ) :
    Derives (rules d K c) z ((2 / Real.exp (2/c))^n * r) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    have u := redeem_bit e ih
    convert u using 1
    rw [pow_succ, div_eq_mul_inv]
    ring

theorem scale_necessary (hd : 0 < d) (hc : 0 < c)
    (ok : Safe (rules d K c) (oneBox (Arena d) K)) : 2 ≤ c * Real.log 2 := by
  have h := ok _ (redeem_bit ⟨0,hd⟩ extends_rules.unit)
  have le := (le_inv_mul_iff₀ (Real.exp_pos _)).mp h
  rw [mul_one, one_add_one_eq_two] at le
  rw [mul_comm, ← div_le_iff₀ hc, Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
  exact le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
