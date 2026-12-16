import DeltaCircuitAlgebraicComplexity.ValiantWireFacingCrossRank

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}
  {F G : Table E K w} {p : Press E K w} {z : Input E w}

/-- If even one mismatch does not cross the cut, it serves as an anchor
without consuming any of the crossing coordinates. -/
theorem BottomHit.outside_rank (h : BottomHit F p z) (total : F + G = agree K)
    (c : Ends E Bool) {e : E} (mem : e ∈ mismatch z) (same : c.1 e = c.2 e) :
    2 ^ ((mismatch z).filter fun i => c.1 i ≠ c.2 i).card ≤
      cutRank c (p.run G ∘ sampleBits z) := by
  let L := (mismatch z).filter fun i => c.1 i ≠ c.2 i
  have proper : L ⊂ mismatch z :=
    ⟨filter_subset _ _,fun sub => (mem_filter.mp (sub mem)).2 same⟩
  rw [← h.complement_rank total L proper c.1]
  exact aligned_cost p z L c (fun _ he => (mem_filter.mp he).2) G

/-- A nonempty layer permits a simultaneous bound even on cuts crossing
all mismatches. There the anchor costs at most one binary coordinate. -/
theorem BottomHit.joint_rank (h : BottomHit F p z) (total : F + G = agree K)
    (ne : (mismatch z).Nonempty) (c : Ends E Bool) :
    let b := ((mismatch z).filter fun i => c.1 i ≠ c.2 i).card
    2^b ≤ cutRank c (p.run F ∘ sampleBits z) ∧
    2^(min b ((mismatch z).card - 1)) ≤ cutRank c (p.run G ∘ sampleBits z) := by
  refine ⟨h.cross_rank c,?_⟩
  by_cases all : ∀ e ∈ mismatch z, c.1 e ≠ c.2 e
  · obtain ⟨e,he⟩ := ne
    have proper := erase_ssubset he
    have le := aligned_cost p z ((mismatch z).erase e) c
      (fun i hi => all i (mem_of_mem_erase hi)) G
    rw [h.complement_rank total _ proper c.1,card_erase_of_mem he] at le
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans le
  · push Not at all
    obtain ⟨e,mem,same⟩ := all
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans
      (h.outside_rank total c mem same)

/-- For a rank-one complement, any cut separating a mismatched pair
must actually separate the entire mismatch set, which is then a singleton. -/
theorem BottomHit.rank_one_outside (h : BottomHit F p z) (total : F + G = agree K)
    (c : Ends E Bool) (low : cutRank c G ≤ 1) (many : 2 ≤ (mismatch z).card)
    {e : E} (mem : e ∈ mismatch z) : c.1 e = c.2 e := by
  by_contra ne
  have pos := card_pos.mpr (show ((mismatch z).filter fun i => c.1 i ≠ c.2 i).Nonempty
    from ⟨e,mem_filter.mpr ⟨mem,ne⟩⟩)
  have ub := (h.joint_rank total ⟨e,mem⟩ c).2.trans ((sample_rank z p c G).trans low)
  have two := Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_min (show 1 ≤ _ from pos) (show 1 ≤ (mismatch z).card - 1 by omega))
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
