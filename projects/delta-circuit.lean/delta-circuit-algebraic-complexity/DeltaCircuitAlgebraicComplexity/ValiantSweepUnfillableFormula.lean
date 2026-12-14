import DeltaCircuitAlgebraicComplexity.ValiantSweepUnfillable

/-! Allow independent, unlimited edits on all legal paths.
The extra pair comparisons cost at most one more crossing. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live

theorem completion_scale {w G p : ℕ} (wide : 11 ≤ w) (few : G < w^p) (h : ℕ) :
    completionBudget G (w^h) < w^(p*3+(h*12+1)+1) := by
  let n := w^h
  have pos : 1 ≤ n := Nat.one_le_pow _ _ (by omega)
  have sq : n ≤ n*n := by simpa using Nat.mul_le_mul_right n pos
  have le : G^2 ≤ G^3 := by
    by_cases hz : G = 0
    · simp [hz]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have extra := Nat.mul_le_mul le (twoCost_mono sq sq)
  have gap := triple_scale wide few h
  change tripleBudget G n (twoCost (n*n) (n*n)) < _ at gap
  rw [pow_succ]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (show 2 ≤ w by omega))
  change completionBudget G n < _
  unfold tripleBudget at gap
  unfold completionBudget
  omega

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m h t : ℕ}

def UnfillableTable (K : Type) [Field K] (d m h t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ g : Atom d t → Ports Q d → K, Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    UnfillableSource g m (Fintype.card Q ^ h)

theorem formula_unfillable [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d)
    (few : let n := Fintype.card Q ^ h
           completionBudget (allowance d t) n < Fintype.card Q ^ m) :
    UnfillableTable K d m h t a b := by
  obtain ⟨g,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  obtain ⟨u,hu,root⟩ := oriented t long
  let _ : Nonempty Q := ⟨a⟩
  refine ⟨⟨fun i => u i.1,fun i => ⟨(hu i.1).1,root _,?_⟩⟩,g,pure,eq,?_⟩
  · rw [← across_card]
    exact (hu i.1).2
  apply unfillable_source pure eq hd (Nat.one_le_pow _ _ Fintype.card_pos)
  apply lt_of_le_of_lt _ few
  unfold completionBudget
  have le := atom_count d t
  gcongr

theorem collapse_unfillable (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p*3+(h*12+1)+1
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, UnfillableTable K d m h t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+10)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_unfillable bound long hd
  simp only [Fintype.card_fin]
  exact completion_scale (by omega) few h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
