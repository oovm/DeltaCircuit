import DeltaCircuitAlgebraicComplexity.ValiantWireFacingDiagonal

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}
  {F G : Table E K w} {p : Press E K w} {z : Input E w}

/-- Reading the subtotal itself needs no anchor outside the probe. -/
theorem BottomHit.self_rank (h : BottomHit F p z) (L : Finset E)
    (sub : L ⊆ mismatch z) (s : E → Bool) :
    (probeMatrix p z L s F).rank = 2^L.card := by
  let D := fun x => (-1 : K)^(reversedBits z (experiment L s x x).1).card * p.run F z
  have nz (x) : D x ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h.hit
  have eq : probeMatrix p z L s F = Matrix.diagonal D := by
    ext x y
    rw [probeMatrix,Matrix.of_apply,h.binary,Matrix.diagonal_apply]
    by_cases same : x = y
    · subst y
      rw [ite_eq_left ((experiment_diag sub s x x).mpr rfl),ite_eq_left rfl]
    · rw [ite_eq_right (mt (experiment_diag sub s x y).mp same),ite_eq_right same]
  rw [eq,Matrix.rank_diagonal]
  let all : {x // D x ≠ 0} ≃ Choices L :=
    ⟨Subtype.val,fun x => ⟨x,nz x⟩,fun x => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr all]
  simp [Choices]

omit [Fintype E] in
theorem aligned_free (L : Finset E) (c : Ends E Bool)
    (cross : ∀ e ∈ L, c.1 e ≠ c.2 e) : leaks L (orient c.1 c) false = 0 := by
  have l : wrong L (orient c.1 c).1 true = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨mem,bad⟩ := mem_filter.mp he
    have ne := cross e mem
    cases h₁ : c.1 e <;> cases h₂ : c.2 e <;> simp_all [orient]
  have r : wrong L (orient c.1 c).2 false = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨mem,bad⟩ := mem_filter.mp he
    have ne := cross e mem
    cases h₁ : c.1 e <;> cases h₂ : c.2 e <;> simp_all [orient]
  simp [leaks,l,r]

theorem aligned_cost (p : Press E K w) (z : Input E w) (L : Finset E)
    (c : Ends E Bool) (cross : ∀ e ∈ L, c.1 e ≠ c.2 e) (H : Table E K w) :
    (probeMatrix p z L c.1 H).rank ≤ cutRank c (p.run H ∘ sampleBits z) := by
  simpa only [aligned_free L c cross,pow_zero,mul_one] using probe_cost p z L c.1 H c false

/-- The complete bottom set works simultaneously on every cut, even on
the sampled matrix before lifting back to the original subtotal. -/
theorem BottomHit.cross_rank (h : BottomHit F p z) (c : Ends E Bool) :
    2 ^ ((mismatch z).filter fun e => c.1 e ≠ c.2 e).card ≤
      cutRank c (p.run F ∘ sampleBits z) := by
  let L := (mismatch z).filter fun e => c.1 e ≠ c.2 e
  rw [← h.self_rank L (filter_subset _ _) c.1]
  exact aligned_cost p z L c (fun _ he => (mem_filter.mp he).2) F

theorem BottomHit.uncrossed (c : Ends E Bool) (o : Input E w) (U V : Table E K w)
    (h : BottomHit (piece c o U V) p z) {e : E} (mem : e ∈ mismatch z) :
    c.1 e = c.2 e := by
  by_contra ne
  have pos := card_pos.mpr (show ((mismatch z).filter fun i => c.1 i ≠ c.2 i).Nonempty
    from ⟨e,mem_filter.mpr ⟨mem,ne⟩⟩)
  have bound := (h.cross_rank c).trans ((sample_rank z p c _).trans (one_factor c o U V))
  have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ _ from pos)
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
