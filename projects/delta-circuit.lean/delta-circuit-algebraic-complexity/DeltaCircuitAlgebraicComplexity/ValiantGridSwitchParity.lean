import DeltaCircuitAlgebraicComplexity.ValiantGridSwitchRepair

/-! After paying to repair the cheap switches, the remaining rank
shortfall forces an odd incidence supported entirely on expensive switches. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K I : Type} [Field K] [Fintype I] {c p : ℝ}
    {y : Format (Arena d) K} {z : I → Format (Arena d) K}
    {g : I → Arena d → ℝ} {u M : I → ℝ}

theorem Targets.screen_ratios (a : Targets d K c y p) (f : FromFamily y z)
    (stock : ∀ i, ∃ q, Stock d K c (z i) q) (m : ∀ i, 1 ≤ M i)
    (small : (∑ i, (levelRank (g i) (u i) (z i) : ℝ) * (M i)^d /
      levelRank (g i) (u i) y) < 1) :
    OddIncidence (fun i => screen (z i) (g i) (u i) (M i)) u := by
  rw [odd_iff_incompatible]
  rintro ⟨σ,ok⟩
  obtain ⟨w,total,cap⟩ := a.allocate f σ
  apply small.not_ge
  refine total.trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨_,s⟩ := stock i
  obtain ⟨r,al,le⟩ := s.repair (m i) (ok i)
  have pos : (0:ℝ) < levelRank (g i) (u i) y := by exact_mod_cast a.binary.pos _ _
  have b := ((cap i).compatible al).trans le
  rw [a.exchange_eq] at b
  exact (le_div_iff₀ pos).mpr b

theorem Targets.screen_shortfall {z : Fin k → Format (Arena d) K}
    {g : Fin k → Arena d → ℝ} {u : Fin k → ℝ} {m : ℕ}
    (a : Targets d K c y p) (f : FromFamily y z) (stock : ∀ i, ∃ q, Stock d K c (z i) q)
    (hm : 1 ≤ m)
    (low : ∀ i, k * m^d * levelRank (g i) (u i) (z i) < levelRank (g i) (u i) y) :
    OddIncidence (fun i => screen (z i) (g i) (u i) m) u := by
  rw [odd_iff_incompatible]
  rintro ⟨σ,ok⟩
  have bound (i : Fin k) : ∃ s : Finset (Fin d), Compatible σ (exchange (g i) s) (u i) ∧
      levelRank (exchange (g i) s) (u i) (z i) ≤ levelRank (g i) (u i) (z i) * m^d := by
    obtain ⟨_,b⟩ := stock i
    obtain ⟨s,al,le⟩ := b.repair (by exact_mod_cast hm) (ok i)
    exact ⟨s,al,by exact_mod_cast le⟩
  choose r aligned cap using bound
  have bad := a.parity_shortfall (g := fun i => exchange (g i) (r i)) (u := u) f
  apply (odd_iff_incompatible _ _).mp (bad _) ⟨σ,aligned⟩
  intro i
  rw [Fintype.card_fin,a.exchange_eq]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left k (cap i))
  rw [mul_comm _ (m^d),← mul_assoc]
  exact low i

theorem one_expensive_no_odd (g : I → Arena d → ℝ) (u M : I → ℝ)
    (few : ∀ i e j b v, Faces (g i) (u i) e b → Faces (g i) (u i) j v →
      M i < switchFactor (z i) (g i) (u i) e → M i < switchFactor (z i) (g i) (u i) j →
      e = j) :
    ¬OddIncidence (fun i => screen (z i) (g i) (u i) (M i)) u := by
  rw [odd_iff_incompatible,not_not]
  refine ⟨fun _ => false,fun i => thin_aligned ?_ _⟩
  intro e j b v l r
  obtain ⟨le,be⟩ := (screen_face _ _).mp l
  obtain ⟨lj,bj⟩ := (screen_face _ _).mp r
  exact few i e j b v le lj be bj

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
