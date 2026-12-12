import DeltaCircuitAlgebraicComplexity.ValiantGridProjectionLength

/-! A projected bit contributes one binary log rank exactly on the
half-open interval between its extreme receivers. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open MeasureTheory
variable {d : ℕ} {K : Type} [Field K] {h : Arena d → ℝ}
  {z y : Format (Arena d) K} {u v : ℝ}

def sweep (h : Arena d → ℝ) (z : Format (Arena d) K) (t : ℝ) : ℝ :=
  letI := z.finite
  Real.log (Cut.value (Equiv.sumCompl fun i => h i < t) z.data) / Real.log 2

structure Scans (h : Arena d → ℝ) (z : Format (Arena d) K) (u : ℝ) : Prop where
  nz : z.data ≠ 0
  integrable : Integrable (sweep h z)
  total : (∫ t, sweep h z t) = u

theorem Scans.le (a : Scans h z u) (b : Scans h y v) (f : Locally z y) : v ≤ u := by
  let := z.finite
  let := y.finite
  change Restricts z.data y.data at f
  rw [← a.total, ← b.total]
  apply integral_mono b.integrable a.integrable
  intro t
  exact div_le_div_of_nonneg_right (Cut.log_mono (Equiv.sumCompl fun i => h i < t) f)
    (Real.log_nonneg (by norm_num))

theorem Scans.pair (a : Scans h z u) (b : Scans h y v) :
    Scans h (z.pair y) (u+v) := by
  let := z.finite
  let := y.finite
  have nz : tensor z.data y.data ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp a.nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp b.nz
    exact fun eq => mul_ne_zero hi hj (congrFun eq (fun k => (i k,j k)))
  have eq : sweep h (z.pair y) = sweep h z + sweep h y := by
    funext t
    let e := Equiv.sumCompl (fun i => h i < t)
    change Real.log (Cut.value e (tensor z.data y.data)) / Real.log 2 = _
    rw [Cut.log_product e _ _ nz, add_div]
    rfl
  refine ⟨nz,eq.symm ▸ a.integrable.add b.integrable,?_⟩
  rw [eq]
  simp only [Pi.add_apply]
  rw [integral_add a.integrable b.integrable,a.total,b.total]

theorem scans_unit (h : Arena d → ℝ) (K : Type) [Field K] :
    Scans h (oneBox _ K) 0 := by
  have eq : sweep h (oneBox _ K) = 0 := by
    funext t
    change Real.log (Cut.value (Equiv.sumCompl fun i => h i < t)
      (fun _ : Arena d → Unit => (1:K))) / Real.log 2 = 0
    rw [Cut.unit_value,Nat.cast_one,Real.log_one,zero_div]
  refine ⟨fun e => one_ne_zero (congrFun e (fun _ => ())),?_,?_⟩ <;> simp [eq]

theorem scans_signal (K : Type) [Field K] (g : Grid d) (S : Site d → Prop)
    (lo : ∃ i, S i ∧ h (place g (.inl i)) = u)
    (hi : ∃ i, S i ∧ h (place g (.inl i)) = v)
    (bounds : ∀ i, S i → u ≤ h (place g (.inl i)) ∧ h (place g (.inl i)) ≤ v) :
    Scans h (signal K g S) (v-u) := by
  classical
  obtain ⟨i,si,ei⟩ := lo
  obtain ⟨j,sj,ej⟩ := hi
  have uv := ei.ge.trans (bounds i si).2
  have mem (k : Site d) (sk : S k) : Idle.image (place g) S (place g (.inl k)) := by
    simpa only [Idle.image,Equiv.symm_apply_apply,Sum.elim_inl] using sk
  have bound (k : Arena d) (sk : Idle.image (place g) S k) : u ≤ h k ∧ h k ≤ v := by
    obtain ⟨l | l,rfl⟩ := (place g).surjective k
    · exact bounds l (by simpa only [Idle.image,Equiv.symm_apply_apply,Sum.elim_inl] using sk)
    · simp [Idle.image] at sk
  have eq : sweep h (signal K g S) = (Set.Ioc u v).indicator 1 := by
    funext t
    let e := Equiv.sumCompl fun k => h k < t
    have cross : Cut.crosses e (Idle.image (place g) S) ↔ t ∈ Set.Ioc u v := by
      constructor
      · rintro ⟨⟨l,sl⟩,⟨r,sr⟩⟩
        exact ⟨lt_of_le_of_lt (bound _ sl).1 l.property,
          (not_lt.mp r.property).trans (bound _ sr).2⟩
      · rintro ⟨a,b⟩
        exact ⟨⟨⟨_,ei.trans_lt a⟩,mem i si⟩,⟨⟨_,not_lt.mpr (b.trans ej.ge)⟩,mem j sj⟩⟩
    change Real.log (Cut.value e (array K (share false (Idle.image (place g) S)))) /
      Real.log 2 = _
    rw [Cut.share_rank e K false ⟨_,mem i si⟩]
    by_cases ht : t ∈ Set.Ioc u v
    · rw [ite_eq_left (cross.mpr ht),Set.indicator_of_mem ht,Fintype.card_bool]
      exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    · rw [ite_eq_right (mt cross.mp ht),Set.indicator_of_notMem ht,Nat.cast_one,Real.log_one,zero_div]
  refine ⟨signal_ne K g ⟨i,si⟩,?_,?_⟩
  · rw [eq,integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  · rw [eq,integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc_of_le uv]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
