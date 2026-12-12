import DeltaCircuitAlgebraicComplexity.ValiantLabelTensor

/-! One collection of local decoders for the whole coefficient tensor.
All leaf products use the original slot order, independently of the group. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
open MvPolynomial

variable {K σ I : Type} [Field K]

def localSum (s : Profile I) (l : List I) (f : Profile.Decoder σ K s) (x : I → σ) : K :=
  ∑ r : s.Labels, (l.map fun i => Profile.factor i s f r (x i)).prod

theorem localSum_eq (s : Profile I) (l : List I) (perm : s.slots.Perm l)
    (nd : l.Nodup) (f : Profile.Decoder σ K s) (x : I → σ) :
    localSum s l f x = s.contract x f := by
  rw [Profile.tensor_sum x s f (perm.nodup_iff.mpr nd)]
  exact Finset.sum_congr rfl (fun r _ =>
    (perm.symm.map (fun i => Profile.factor i s f r (x i))).prod_eq)

structure AdmissibleGroup (l : List I) (h : ℕ) (s : Profile I) : Prop where
  order : s.slots.Perm l
  depth : s.longest ≤ h
  cost : s.total ≤ h*l.length

/-- The list of groups is independent of the formula. Within one formula
the same decoders work simultaneously for all coordinates. -/
theorem local_expansion (l : List I) (nd : l.Nodup) (pos : 0 < l.length) (t : ℕ) :
    ∃ groups : List (Profile I),
      groups.length ≤ 2^(l.length*l.length) * (4*t+2)^(l.length-1) ∧
      (∀ s ∈ groups, AdmissibleGroup l (4*t+1) s) ∧
      ∀ p : MvPolynomial σ K, Formula p (2^t) →
        ∃ f : ∀ s : Profile I, Profile.Decoder σ K s,
        ∀ x : I → σ, (l.map x).Nodup →
          p.coeff (powers (l.map x)) =
            (groups.map fun s => localSum s l (f s) x).sum := by
  classical
  let h := 4*t+1
  refine ⟨shapes h l, shape_count _ _, ?_, ?_⟩
  · intro s hs
    have cost := shape_budget _ _ _ hs
    exact ⟨slots_perm _ _ _ hs, cost.2.1, cost.2.2⟩
  intro p small
  have all (s : Profile I) : ∃ f : Profile.Decoder σ K s, s ∈ shapes h l →
      ∀ x : I → σ, localSum s l f x = packet x s h p := by
    by_cases hs : s ∈ shapes h l
    · obtain ⟨f, eq⟩ := packet_local s h p (small.balance le_rfl)
        (shape_budget _ _ _ hs).2.1 1
      refine ⟨f, fun _ x => ?_⟩
      rw [localSum_eq _ _ (slots_perm _ _ _ hs) nd, eq, one_mul]
    · exact ⟨s.silent, fun mem => (hs mem).elim⟩
  choose f eq using all
  refine ⟨f, fun x dist => ?_⟩
  rw [(formula_table small le_rfl l pos).1 x dist]
  exact congrArg List.sum (List.map_congr_left (fun s hs => (eq s hs x).symm))

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
