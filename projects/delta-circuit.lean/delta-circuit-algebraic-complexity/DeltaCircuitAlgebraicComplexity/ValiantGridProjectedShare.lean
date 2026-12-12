import DeltaCircuitAlgebraicComplexity.ValiantGridProjectedSites

/-! A broadcast pays for its entire projected span exactly once, even
when receivers repeat or coincide. Reflection recovers the prescribed width. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open MeasureTheory ProbabilityTheory Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K]

theorem scans_share (K : Type) [Field K] (g : Grid d) (s : Profile ℕ)
    (fits : ∀ i ∈ s.slots, i ≤ d) (x : Space d) :
    Scans (height x) (signal K g (members d s))
      (stepSize d * (gaussian d).spanAt d (read g) s x) := by
  let f := fun i => (gaussian d).project d (read g i) x
  let M := s.slots.toFinset.sup' (slot_nonempty s) f
  let m := s.slots.toFinset.sup' (slot_nonempty s) (fun i => -f i)
  change Scans _ _ (stepSize d * (M + m))
  rw [show stepSize d * (M + m) = stepSize d * M - stepSize d * (-m) by ring]
  apply scans_signal
  · obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' (slot_nonempty s) (fun i => -f i)
    have mem := List.mem_toFinset.mp hi
    refine ⟨.inl ⟨i,Nat.lt_succ_of_le (fits i mem)⟩,mem,?_⟩
    rw [slot_height,show m = -f i from eq,neg_neg]
  · obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' (slot_nonempty s) f
    have mem := List.mem_toFinset.mp hi
    refine ⟨.inl ⟨i,Nat.lt_succ_of_le (fits i mem)⟩,mem,?_⟩
    rw [slot_height,show M = f i from eq]
  · rintro (i | p) hi
    · have mem : i.val ∈ s.slots.toFinset := List.mem_toFinset.mpr hi
      have pos : 0 ≤ stepSize d := by unfold stepSize; positivity
      rw [slot_height]
      exact ⟨mul_le_mul_of_nonneg_left
        (neg_le.mp (Finset.le_sup' (fun i => -f i) mem)) pos,
        mul_le_mul_of_nonneg_left (Finset.le_sup' f mem) pos⟩
    · exact False.elim hi

theorem mean_share (K : Type) [Field K] (g : Grid d) (s : Profile ℕ)
    (fits : ∀ i ∈ s.slots, i ≤ d) :
    MeanScan (signal K g (members d s)) (stepSize d * width d (read g) s) := by
  refine ⟨fun x => stepSize d * (gaussian d).spanAt d (read g) s x,
    scans_share K g s fits,?_,?_⟩
  · have a := peak_integrable _ (slot_nonempty s)
      (fun i => (gaussian d).project d (read g i))
      (fun _ => (gaussian d).project_integrable _ _)
    have b := peak_integrable _ (slot_nonempty s)
      (fun i x => -(gaussian d).project d (read g i) x)
      (fun _ => ((gaussian d).project_integrable _ _).neg)
    exact (a.add b).const_mul _
  · dsimp only
    rw [integral_const_mul,span_twice,width]
    ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
