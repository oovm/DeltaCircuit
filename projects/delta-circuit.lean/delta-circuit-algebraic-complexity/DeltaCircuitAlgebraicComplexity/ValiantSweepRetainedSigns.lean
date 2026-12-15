import DeltaCircuitAlgebraicComplexity.ValiantEdgeCluster

/-! Choose signs using only retained edges. Ignored edges do not
contribute to the norm and need not admit any common encoding. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Finset
open scoped Classical

variable {R : Type} [Fintype R] {d : ℕ}

def retained (d : ℕ) (S : Finset ℕ) (c : Cut) := (boundary c d) ∩ S

theorem retained_signs (d : ℕ) (S : Finset ℕ) (cuts : R → Cut) :
    ∃ s : R → Bool, let g := fun k => turn (cuts k) (s k)
      ∀ j, ((retained d S (cuts j)).card : ℤ) ≤
        ∑ i ∈ range d, (if i ∈ S then total g i else 0) * step (g j) i := by
  let oriented := fun (s : R → Bool) k => turn (cuts k) (s k)
  let energyOn := fun s => ∑ i ∈ range d, if i ∈ S then (total (oriented s) i)^2 else 0
  obtain ⟨s,_,best⟩ := exists_max_image univ energyOn univ_nonempty
  refine ⟨s,?_⟩
  intro g j
  let t := Function.update s j (!(s j))
  have diff (i : ℕ) : total (oriented t) i = total g i - 2 * step (g j) i := by
    have atTerm (k : R) : step (oriented t k) i =
        step (g k) i - if k = j then 2 * step (g j) i else 0 := by
      by_cases same : k = j
      · subst k
        simp only [oriented,t,g,Function.update_self,turn_step,ite_true]
        ring
      · simp [oriented,t,g,same]
    unfold total
    simp only [atTerm,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have exactSize : ((retained d S (cuts j)).card : ℤ) =
      ∑ i ∈ range d, if i ∈ S then (step (g j) i)^2 else 0 := by
    rw [show retained d S (cuts j) = (range d).filter (fun i => i ∈ S ∧ g j i ≠ g j (i+1)) by
      unfold retained
      rw [← turn_boundary (cuts j) (s j)]
      ext i
      simp only [boundary,mem_inter,mem_filter,g]
      tauto,← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases mem : i ∈ S <;> cases h : g j i <;> cases k : g j (i+1) <;> simp [step,mem,h,k]
  rw [exactSize]
  have identity : energyOn t - energyOn s =
      4 * ((∑ i ∈ range d, if i ∈ S then (step (g j) i)^2 else 0) -
        ∑ i ∈ range d, (if i ∈ S then total g i else 0) * step (g j) i) := by
    unfold energyOn
    rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    change (if i ∈ S then (total (oriented t) i)^2 else 0) -
      (if i ∈ S then (total g i)^2 else 0) = _
    by_cases mem : i ∈ S <;> simp only [diff,mem,ite_true,ite_false] <;> ring
  have le := best t (mem_univ _)
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
