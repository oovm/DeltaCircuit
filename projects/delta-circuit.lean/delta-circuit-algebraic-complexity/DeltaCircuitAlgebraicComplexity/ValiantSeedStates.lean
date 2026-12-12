import DeltaCircuitAlgebraicComplexity.ValiantSeedBounds

/-! The normalized section of all context inequalities is compact,
contains the seed and is stable under every nonzero tensor shift. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Seed
open Projective Set

variable {I K : Type} [Field K] [Fintype I] [DecidableEq I] (S : Seed I K)

def states := slice (oneBox I K) (range S.raw)

theorem mem_states : S.val ∈ S.states := by
  refine slice_mem (Set.mem_range.mpr ⟨oneBox I K, ?_⟩) S.unit
  funext x
  exact (S.pair_comm _ x).trans (S.pair_unit x)

variable {S} {f : Format I K → ℝ}

theorem holds (hf : f ∈ S.states) (l r : Test (Format I K))
    (h : ∀ z, l (S.raw z) ≤ r (S.raw z)) : l f ≤ r f := by
  apply hf.2 l r
  rintro _ ⟨z,rfl⟩
  exact h z

theorem agrees (hf : f ∈ S.states) (x y : Format I K)
    (h : ∀ z, S.raw z x = S.raw z y) : f x = f y :=
  le_antisymm (holds hf (ev x) (ev y) fun z => (h z).le)
    (holds hf (ev y) (ev x) fun z => (h z).ge)

variable [Nonempty I]

theorem states_compact (S : Seed I K) : IsCompact S.states := by
  apply slice_compact
  intro x
  let := x.finite
  refine ⟨Fintype.card (I → x.alphabet), ?_⟩
  rintro _ ⟨z,rfl⟩
  rw [S.raw_unit]
  exact ⟨S.nonneg _, S.raw_upper z x.data⟩

theorem states_pos (hf : f ∈ S.states) (x : Format I K) (hx : x.data ≠ 0) :
    0 < f x := by
  let := x.finite
  have h : f (oneBox I K) ≤ f x := holds hf (ev _) (ev _) fun z =>
    (S.raw_unit z).le.trans (S.raw_lower z hx)
  rw [hf.1] at h
  exact zero_lt_one.trans_le h

theorem states_shift (hf : f ∈ S.states) (a : Format I K) (ha : a.data ≠ 0) :
    shift Format.pair a f ∈ S.states := by
  apply slice_shift a hf (states_pos hf a ha)
  · rintro _ ⟨z,rfl⟩
    exact (S.raw_shift _ _ _).trans (S.raw_unit _)
  · rintro _ ⟨z,rfl⟩
    exact ⟨z.pair a, funext fun x => (S.raw_shift z a x).symm⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Seed
