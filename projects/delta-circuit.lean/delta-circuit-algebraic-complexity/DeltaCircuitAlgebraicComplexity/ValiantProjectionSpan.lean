import DeltaCircuitAlgebraicComplexity.ValiantDirectionProbe

/-! On a finite set of slots, ties are broken by the least slot number.
This produces an actual measurable selector even on atoms of the law. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
open MeasureTheory Mixed

variable {X : Type*} [MeasurableSpace X]

theorem choose_peak (S : Finset ℕ) (ne : S.Nonempty) (f : ℕ → X → ℝ)
    (meas : ∀ i, Measurable (f i)) :
    ∃ p : X → ℕ, Measurable p ∧ (∀ x, p x ∈ S) ∧
      ∀ x, S.sup' ne (fun i => f i x) = f (p x) x := by
  classical
  let wins (i : ℕ) (x : X) := i ∈ S ∧ ∀ j : ↥S, f j x ≤ f i x
  have has (x : X) : ∃ i, wins i x := by
    obtain ⟨i, hi, win⟩ := S.exists_max_image (fun j => f j x) ne
    exact ⟨i, hi, fun j => win j j.property⟩
  have cells (i : ℕ) : MeasurableSet {x | wins i x} := by
    by_cases hi : i ∈ S
    · have e : {x | wins i x} = ⋂ j : ↥S, {x | f j x ≤ f i x} := by
        ext x
        simp [wins, hi]
      rw [e]
      exact MeasurableSet.iInter fun j => measurableSet_le (meas j) (meas i)
    · simp [wins, hi]
  refine ⟨fun x => Nat.find (has x), Measurable.find (f := fun i _ => i)
    (fun _ => measurable_const) cells has, fun x => (Nat.find_spec (has x)).1, ?_⟩
  intro x
  obtain ⟨mem, win⟩ := Nat.find_spec (has x)
  exact le_antisymm (Finset.sup'_le _ _ (fun j hj => win ⟨j,hj⟩))
    (Finset.le_sup' (fun i => f i x) mem)

variable {μ : MeasureTheory.Measure X} (D : Directions μ)

theorem project_measurable (h : ∀ i, Measurable (D.coord i)) (d : ℕ) (z : ℕ → ℤ) :
    Measurable (D.project d z) :=
  Finset.measurable_fun_sum _ fun i _ => (h i).const_mul _

theorem slot_nonempty (t : Profile ℕ) : t.slots.toFinset.Nonempty := by
  induction t with
  | tip i => exact ⟨i, by simp [Profile.slots]⟩
  | node j l r il _ =>
    obtain ⟨i, hi⟩ := il
    exact ⟨i, by simp [Profile.slots, List.mem_toFinset.mp hi]⟩

def spanAt (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) (x : X) :=
  t.slots.toFinset.sup' (slot_nonempty t) (fun i => D.project d (z i) x) +
  t.slots.toFinset.sup' (slot_nonempty t) (fun i => -D.project d (z i) x)

theorem peak_integrable (S : Finset ℕ) (ne : S.Nonempty) (f : ℕ → X → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => S.sup' ne (fun i => f i x)) μ := by
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert i S _ ih =>
    by_cases hs : S.Nonempty
    · simp_rw [Finset.sup'_insert hs]
      exact (hf i).sup (ih hs)
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      simpa using hf i

theorem span_integrable (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) :
    Integrable (D.spanAt d z t) μ :=
  (peak_integrable _ (slot_nonempty t) _ (fun i => D.project_integrable d (z i))).add
    (peak_integrable _ (slot_nonempty t) (fun i x => -D.project d (z i) x)
      (fun i => (D.project_integrable d (z i)).neg))

theorem span_le_extent [IsProbabilityMeasure μ] (h : ∀ i, Measurable (D.coord i))
    {s t : Profile ℕ} (d n : ℕ) (ht : Profile.Below t s) (nd : s.slots.Nodup) :
    (∫ x, D.spanAt d (site s n) t x ∂μ) ≤ extent d (site s n) t := by
  let f (i : ℕ) := D.project d (site s n i)
  have hm (i : ℕ) : Measurable (f i) := D.project_measurable h _ _
  obtain ⟨u, mu, hu, high⟩ := choose_peak _ (slot_nonempty t) f hm
  obtain ⟨v, mv, hv, low⟩ :=
    choose_peak _ (slot_nonempty t) (fun i x => -f i x) (fun i => (hm i).neg)
  let A := ↥t.slots.toFinset
  let p (x : X) : A × A := (⟨u x,hu x⟩,⟨v x,hv x⟩)
  have hp (a : A × A) : MeasurableSet {x | p x = a} := by
    have eq : {x | p x = a} = {x | u x = a.1.val} ∩ {x | v x = a.2.val} := by
      ext x
      simp [p, Prod.ext_iff]
      exact and_congr ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
        ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [eq]
    exact (measurableSet_eq_fun mu measurable_const).inter
      (measurableSet_eq_fun mv measurable_const)
  have e : D.spanAt d (site s n) t = fun x => f (u x) x - f (v x) x := by
    funext x
    unfold spanAt
    rw [high x, low x, sub_eq_add_neg]
  rw [e]
  exact D.selected_le_extent d n ht nd hp (fun a => a.1.val) (fun a => a.2.val)
    (fun a => List.mem_toFinset.mp a.1.property) (fun a => List.mem_toFinset.mp a.2.property)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
