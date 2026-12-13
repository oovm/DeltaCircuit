import DeltaCircuitAlgebraicComplexity.ValiantGridSwitchReduction

/-! One height for all layouts. Clip the radius at the largest axial
displacement, retaining the quadratic contribution to the negative leg. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ}

def radialSpan (d : ℕ) := Real.sqrt (1 + (reach d)^2) + 1 - reach d

def radial (d : ℕ) : Arena d → ℝ
  | .inl a => radialSpan d - 1 + min (reach d) ‖location (.inl a)‖
  | .inr (_,b) => if b then radialSpan d else 0

theorem radial_bounds (d : ℕ) : 2 - reach d ≤ radialSpan d ∧ radialSpan d ≤ 2 := by
  have lo : 1 ≤ Real.sqrt (1 + (reach d)^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (reach d)]
  have hi : Real.sqrt (1 + (reach d)^2) ≤ 1 + reach d := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [reach_nonneg d]
  unfold radialSpan
  constructor <;> linarith

theorem radial_strict (hd : 3 ≤ d) : 2 - reach d < radialSpan d := by
  have pos : 0 < reach d := by
    have q : 0 < d/3 := by omega
    unfold reach stepSize
    positivity
  have h : 1 < Real.sqrt (1 + (reach d)^2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_pos_of_pos pos])
  unfold radialSpan
  linarith

theorem radial_slots (a b : Slot d) :
    |radial d (.inl a) - radial d (.inl b)| ≤ ‖location (.inl a) - location (.inl b)‖ := by
  have ab := abs_norm_sub_norm_le (location (Sum.inl a)) (location (Sum.inl b))
  rw [radial,radial,add_sub_add_left_eq_sub]
  obtain ⟨l,r⟩ := abs_le.mp ab
  rw [abs_le]
  constructor <;> simp only [min_def] <;> split_ifs <;> linarith [norm_nonneg
    (location (Sum.inl a) - location (Sum.inl b))]

theorem slot_sq (g : Grid d) (i : Fin (d+1)) :
    ‖location (place g (.inl (.inl i)))‖^2 = (stepSize d)^2 * energy d (read g i.val) := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    energy,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [location_read,Real.norm_eq_abs,sq_abs,mul_pow]

theorem radial_negative (g : Grid d) (e : Fin d) :
    |radial d (place g (.inl (.inl e.castSucc))) - radial d (tipAt e false)| ≤
      lengthAt d (read g) (stepSize d) (e,false) := by
  let x := ‖location (place g (.inl (.inl e.castSucc)))‖
  let v := min (reach d) x
  have vx : 0 ≤ v := le_min (reach_nonneg d) (norm_nonneg _)
  have vr : v ≤ reach d := min_le_left _ _
  have h : 1 + x^2 ≤ (lengthAt d (read g) (stepSize d) (e,false))^2 := by
    unfold x
    rw [slot_sq,lengthAt,leg_sq e.isLt _ (by norm_num : (-1:ℝ)^2 = 1),Fin.val_castSucc]
    nlinarith [(read_range g e.val e.val).1]
  have v2 : v^2 ≤ x^2 := pow_le_pow_left₀ vx (min_le_right _ _) _
  have low : 0 ≤ radialSpan d - 1 := by linarith [(radial_bounds d).1,reach_lt_one d]
  have eq : (radialSpan d - 1 + reach d)^2 = 1 + (reach d)^2 := by
    rw [show radialSpan d - 1 + reach d = Real.sqrt (1 + (reach d)^2) by
      unfold radialSpan; ring,Real.sq_sqrt (by positivity)]
  change |radialSpan d - 1 + v - 0| ≤ _
  rw [sub_zero,abs_of_nonneg (add_nonneg low vx)]
  nlinarith only [eq,mul_nonneg low (sub_nonneg.mpr vr),v2,h,negative_leg g e,
    add_nonneg low vx]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
