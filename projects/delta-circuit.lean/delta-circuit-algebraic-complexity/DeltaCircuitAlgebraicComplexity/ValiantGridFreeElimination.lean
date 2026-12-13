import DeltaCircuitAlgebraicComplexity.ValiantGridLiveTip

/-! Each occurrence may certify its own deficient cut on the live sites.
The elimination itself is still a single operation on the whole sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A I : Type} [Field K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  {s : Finset (Fin d)} {z : I → Format (Arena d) K} {t : Finset I} {i : Fin d}

omit [Fintype I] in
theorem WordSum.erase_free (src : WordSum A z s t) (mem : i ∈ s) (g : Finset I)
    (h : I → Arena d → ℝ) (u : I → ℝ) (ok : ∀ a ∈ g, LoneTip s i (h a) (u a))
    (low : (∑ a ∈ g, levelRank (h a) (u a) (z a)) < Fintype.card A) :
    WordSum A z (s.erase i) (t \ g) := by
  obtain ⟨f,sum,loc⟩ := src
  let b := Classical.arbitrary A
  let p (a : I) := evaluateAt (freezeSites s b) (f a)
  let y (a : I) := box (p a)
  have base : WordSum A y s t := by
    refine ⟨p,?_,fun a => Locally.id (y a)⟩
    rw [← freeze_target K s b,← sum]
    funext x
    simp only [p,evaluateAt,Finset.sum_apply]
  have bound : (∑ a ∈ g, levelRank (isolateTip i) 1 (y a)) < Fintype.card A :=
    lt_of_le_of_lt (Finset.sum_le_sum fun a ha => (ok a ha).rank b (loc a)) low
  obtain ⟨r,total,m⟩ := base.erase mem g bound
  exact ⟨r,total,fun a => ((loc a).comp (evaluate_local (freezeSites s b) (f a))).comp (m a)⟩

def strongTip (s : Finset (Fin d)) (i : Fin d) (q k : ℕ) (w : Format (Arena d) K) : Prop :=
  ∀ h u, LoneTip s i h u → q ≤ k * levelRank h u w

theorem WordSum.retain (src : WordSum A z s t) (mem : i ∈ s) :
    ∃ t' ⊆ t, WordSum A z (s.erase i) t' ∧
      ∀ a ∈ t', strongTip s i (Fintype.card A) (Fintype.card I) (z a) := by
  classical
  let g := t.filter (fun a => ¬strongTip s i (Fintype.card A) (Fintype.card I) (z a))
  have bad (a) (ha : a ∈ g) : ∃ h u, LoneTip s i h u ∧
      Fintype.card I * levelRank h u (z a) < Fintype.card A := by
    have fail := (Finset.mem_filter.mp ha).2
    unfold strongTip at fail
    push Not at fail
    exact fail
  choose! h u ok small using bad
  refine ⟨t \ g,Finset.sdiff_subset,src.erase_free mem g h u ok
    (small_total _ _ Fintype.card_pos small),?_⟩
  intro a ha
  obtain ⟨at',out⟩ := Finset.mem_sdiff.mp ha
  exact of_not_not fun ne => out (Finset.mem_filter.mpr ⟨at',ne⟩)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
