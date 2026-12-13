import DeltaCircuitAlgebraicComplexity.ValiantGridRadialLinks

/-! Any two receivers can keep the broadcast while all other sites
are pinned. Their distance bounds the radial span of the whole signal. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K] {z : Format (Arena d) K} {u c p : ℝ}

theorem signal_subset (K : Type) [Field K] (g : Grid d) {A B : Site d → Prop}
    (sub : ∀ i, B i → A i) : Locally (signal K g A) (signal K g B) := by
  classical
  have inc (i : Arena d) : Idle.image (place g) B i → Idle.image (place g) A i := by
    unfold Idle.image
    cases (place g).symm i with
    | inl a => exact sub a
    | inr => exact id
  exact relabel K (share false (Idle.image (place g) A)) (share false (Idle.image (place g) B))
    (fun i b => share false (Idle.image (place g) B) b i) (by
      intro b i
      by_cases hi : Idle.image (place g) B i
      · simp [share,hi,inc i hi]
      · simp [share,hi])

theorem radial_broadcast (K : Type) [Field K] (g : Grid d) (s : Profile ℕ)
    (fits : ∀ i ∈ s.slots, i ≤ d) :
    ∃ u, Scans (radial d) (signal K g (members d s)) u ∧
      u ≤ stepSize d * width d (read g) s := by
  let f (i : Fin (d+1)) := radial d (place g (.inl (.inl i)))
  let r := Finset.univ.filter fun i : Fin (d+1) => i.val ∈ s.slots
  have mem (i : Fin (d+1)) : i ∈ r ↔ i.val ∈ s.slots := by simp [r]
  have ne : r.Nonempty := by
    obtain ⟨i,hi⟩ := slot_nonempty s
    have h := List.mem_toFinset.mp hi
    exact ⟨⟨i,Nat.lt_succ_of_le (fits i h)⟩,(mem _).mpr h⟩
  obtain ⟨i,hi,lo⟩ := Finset.exists_min_image r f ne
  obtain ⟨j,hj,up⟩ := Finset.exists_max_image r f ne
  refine ⟨f j - f i,scans_signal K g _ ⟨.inl i,(mem i).mp hi,rfl⟩
    ⟨.inl j,(mem j).mp hj,rfl⟩ ?_,?_⟩
  · rintro (l | l) hl
    · exact ⟨lo l ((mem l).mpr hl),up l ((mem l).mpr hl)⟩
    · exact False.elim hl
  apply le_trans (le_abs_self _)
  apply le_trans (radial_slots (j,g j) (i,g i))
  have q := mean_segment K g (.inl j) (.inl i)
  apply (mean_share K g s fits).le q
  apply signal_subset
  rintro l (rfl | rfl)
  · exact (mem j).mp hj
  · exact (mem i).mp hi

theorem radial_demand (K : Type) [Field K] (e : Fin d) :
    Scans (radial d) (demand K e) (radialSpan d) := by
  have h := scans_segment K (0 : Grid d) (.inr (e,false)) (.inr (e,true)) (radial d)
  change Scans (radial d) (demand K e) |0 - radialSpan d| at h
  rwa [zero_sub,abs_neg,abs_of_nonneg (by linarith [(radial_bounds d).1,reach_lt_one d] :
    0 ≤ radialSpan d)] at h

theorem Supply.radial_scan (a : Supply d K c z p) (hc : 0 < c) :
    ∃ u, Scans (radial d) z u ∧ u ≤ c * Real.log p := by
  cases a with
  | target e =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact ⟨_,radial_demand K e,(radial_bounds d).2⟩
  | diagonal g s fits =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact radial_broadcast K g s fits
  | link g i =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact ⟨_,scans_segment K g (.inl (endpoint i)) (.inr i) (radial d),radial_link g i⟩

theorem Stock.radial_scan (a : Stock d K c z p) (hc : 0 < c) :
    ∃ u, Scans (radial d) z u ∧ u ≤ c * Real.log p := by
  induction a with
  | empty => exact ⟨_,scans_unit _ _,by simp⟩
  | push b e ih =>
    obtain ⟨_,i,li⟩ := ih
    obtain ⟨_,j,lj⟩ := e.radial_scan hc
    rw [Real.log_mul e.pos.ne' b.pos.ne',add_comm,mul_add]
    exact ⟨_,i.pair j,add_le_add li lj⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
