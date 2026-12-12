import DeltaCircuitAlgebraicComplexity.ValiantGridThreshold

/-! All layouts use the same ambient coordinates. Averaging the
integrated cut ranks is monotone for restrictions and additive on products. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open MeasureTheory ProbabilityTheory Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K]
  {z y : Format (Arena d) K} {u v : ℝ}

def location : Arena d → Space d
  | .inl a => WithLp.toLp 2 fun i => stepSize d * ((a.2 i).val : ℝ)
  | .inr p => WithLp.toLp 2 fun i => if p.1.val = i.val then (polarity p.2 : ℝ) else 0

def height (x : Space d) (i : Arena d) := inner ℝ (location i) x

def MeanScan (z : Format (Arena d) K) (u : ℝ) : Prop :=
  ∃ f : Space d → ℝ, (∀ x, Scans (height x) z (f x)) ∧
    Integrable f (stdGaussian (Space d)) ∧
    Real.sqrt (2 * Real.pi) / 2 * (∫ x, f x ∂stdGaussian (Space d)) = u

theorem MeanScan.le (a : MeanScan z u) (b : MeanScan y v) (m : Locally z y) : v ≤ u := by
  obtain ⟨f,hf,fi,rfl⟩ := a
  obtain ⟨g,hg,gi,rfl⟩ := b
  exact mul_le_mul_of_nonneg_left
    (integral_mono gi fi (fun x => (hf x).le (hg x) m)) (by positivity)

theorem MeanScan.pair (a : MeanScan z u) (b : MeanScan y v) : MeanScan (z.pair y) (u+v) := by
  obtain ⟨f,hf,fi,rfl⟩ := a
  obtain ⟨g,hg,gi,rfl⟩ := b
  refine ⟨fun x => f x + g x, fun x => (hf x).pair (hg x),fi.add gi,?_⟩
  rw [integral_add fi gi,mul_add]

theorem mean_unit (d : ℕ) (K : Type) [Field K] : MeanScan (oneBox (Arena d) K) 0 :=
  ⟨fun _ => 0, fun x => scans_unit (height x) K,integrable_zero _ _ _,by simp⟩

theorem scans_segment (K : Type) [Field K] (g : Grid d) (i j : Site d) (h : Arena d → ℝ) :
    Scans h (signal K g (fun k => k = i ∨ k = j))
      |h (place g (.inl i)) - h (place g (.inl j))| := by
  rcases le_total (h (place g (.inl i))) (h (place g (.inl j))) with a | a
  · rw [abs_of_nonpos (sub_nonpos.mpr a),neg_sub]
    apply scans_signal _ _ _ ⟨i,Or.inl rfl,rfl⟩ ⟨j,Or.inr rfl,rfl⟩
    rintro k (rfl | rfl)
    · exact ⟨le_rfl,a⟩
    · exact ⟨a,le_rfl⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    apply scans_signal _ _ _ ⟨j,Or.inr rfl,rfl⟩ ⟨i,Or.inl rfl,rfl⟩
    rintro k (rfl | rfl)
    · exact ⟨a,le_rfl⟩
    · exact ⟨le_rfl,a⟩

theorem mean_segment (K : Type) [Field K] (g : Grid d) (i j : Site d) :
    MeanScan (signal K g (fun k => k = i ∨ k = j))
      ‖location (place g (.inl i)) - location (place g (.inl j))‖ := by
  let v := location (place g (.inl i)) - location (place g (.inl j))
  refine ⟨fun x => |inner ℝ v x|,?_,?_,project_segment v⟩
  · intro x
    dsimp only
    rw [show inner ℝ v x = height x (place g (.inl i)) -
      height x (place g (.inl j)) from inner_sub_left _ _ _]
    exact scans_segment K g i j (height x)
  · have hi : Integrable (InnerProductSpace.toDual ℝ (Space d) v)
        (stdGaussian (Space d)) :=
      (IsGaussian.memLp_two_id.continuousLinearMap_comp _).integrable (by norm_num)
    exact hi.abs

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
