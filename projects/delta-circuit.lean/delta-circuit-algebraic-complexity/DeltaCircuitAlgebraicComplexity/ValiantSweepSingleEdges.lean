import DeltaCircuitAlgebraicComplexity.ValiantSweepRetainedSigns

/-! Replace every retained incidence by one step function. Only the
two ends of the selected edge carry a symbol in that coordinate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Finset
open scoped Classical

variable {R : Type} [Fintype R] {d : ℕ}

def jump (e : ℕ) (c : Cut) : Cut := fun i => if i ≤ e then c e else c (e+1)

theorem jump_step (e i : ℕ) (c : Cut) :
    step (jump e c) i = if i = e then step c i else 0 := by
  rcases lt_trichotomy i e with h|rfl|h
  · simp [step,jump,h.le,h.ne,h]
  · simp [step,jump]
  · simp [step,jump,h.ne',Nat.not_le.mpr h,show ¬i+1 ≤ e by omega]

def singles (d : ℕ) (S : Finset ℕ) (g : R → Cut) : (R × Fin d) → Cut :=
  fun a => if a.2.val ∈ S then jump a.2.val (g a.1) else fun _ => false

theorem singles_total (S : Finset ℕ) (g : R → Cut) (i : ℕ) (hi : i < d) :
    total (singles d S g) i = if i ∈ S then total g i else 0 := by
  unfold total
  rw [Fintype.sum_prod_type]
  have one (k : R) : ∑ j : Fin d, step (singles d S g (k,j)) i =
      if i ∈ S then step (g k) i else 0 := by
    rw [sum_eq_single_of_mem (⟨i,hi⟩ : Fin d) (mem_univ _)]
    · by_cases h : i ∈ S <;> simp [singles,h,jump_step,show step (fun _ => false) i = 0 by simp [step]]
    intro j _ ne
    have diff : i ≠ j.val := fun same => ne (Fin.ext same.symm)
    by_cases h : j.val ∈ S
    · simp [singles,h,jump_step,diff]
    · simp [singles,h,step]
  simp_rw [one]
  by_cases h : i ∈ S <;> simp [h]

theorem singles_active (d : ℕ) (S : Finset ℕ) (g : R → Cut) (i : ℕ) :
    (active d (singles d S g) i).card ≤ if i ∈ S then (active d g i).card else 0 := by
  have hit (k : R) (j : Fin d) (h : (k,j) ∈ active d (singles d S g) i) :
      i ∈ S ∧ j.val = i ∧ k ∈ active d g i := by
    obtain ⟨inside,ne⟩ := mem_filter.mp (mem_filter.mp h).2
    by_cases mem : j.val ∈ S
    · simp only [singles,mem,ite_true,jump] at ne
      rcases lt_trichotomy i j.val with lt|eq|gt
      · simp [lt.le,lt] at ne
      · subst i
        exact ⟨mem,rfl,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨inside,by simpa using ne⟩⟩⟩
      · simp [Nat.not_le.mpr gt,show ¬i+1 ≤ j.val by omega] at ne
    · simp [singles,mem] at ne
  split
  · apply card_le_card_of_injOn Prod.fst
    · rintro ⟨k,j⟩ h
      exact (hit k j h).2.2
    · rintro ⟨k,j⟩ h ⟨l,t⟩ h' eq
      exact Prod.ext eq (Fin.ext ((hit k j h).2.1.trans (hit l t h').2.1.symm))
  · rename_i out
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    rintro ⟨k,j⟩ h
    exact out (hit k j h).1

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
