import DeltaCircuitAlgebraicComplexity.ValiantMixtureGap

/-! A single positive coordinate already shortens the sum of the two
legs from a positive endpoint to either end of another axis. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions

variable {d : ℕ}

def direction (j : Fin d) (k : ℕ) : ℤ := if k = j.val then 1 else 0

def shift (hd : 3 ≤ d) (j : Fin d) : Grid d :=
  fun _ k => if k = j then ⟨1, by omega⟩ else 0

theorem shift_read (hd : 3 ≤ d) (j : Fin d) {i : ℕ} (hi : i ≤ d) :
    read (shift hd j) i = direction j := by
  funext k
  by_cases h : k < d
  · by_cases he : k = j.val
    · subst k; simp [read, hi, shift, direction, j.isLt]
    · have ne : (⟨k,h⟩ : Fin d) ≠ j := fun e => he (congrArg Fin.val e)
      simp [read, hi, shift, direction, h, he, ne]
  · have ne : k ≠ j.val := fun e => h (e ▸ j.isLt)
    simp [read, hi, direction, h, ne]

theorem shift_width (hd : 3 ≤ d) (j : Fin d) (t : Profile ℕ)
    (fits : ∀ i ∈ t.slots, i ≤ d) : width d (read (shift hd j)) t = 0 := by
  have eq : peak d (read (shift hd j)) t = peak d (fun _ => direction j) t := by
    funext x
    apply Finset.sup'_congr _ rfl
    intro i hi
    rw [shift_read hd j (fits i (List.mem_toFinset.mp hi))]
  unfold width
  rw [eq]
  exact width_translate d (direction j) t

theorem shift_length (hd : 3 ≤ d) (j : Fin d) (p : Port d) :
    lengthAt d (read (shift hd j)) (stepSize d) p =
      leg d (direction j) p.1.val (polarity p.2) (stepSize d) := by
  rcases p with ⟨i,b⟩
  cases b
  · rw [lengthAt, shift_read hd j i.isLt.le]
    simp [polarity]
  · rw [lengthAt, shift_read hd j (show i.val+1 ≤ d from i.isLt)]
    simp [polarity]

theorem shift_short (hd : 3 ≤ d) (i j : Fin d) (ne : i ≠ j) (b : Bool) :
    lengthAt d (read (shift hd j)) (stepSize d) (i,b) +
    lengthAt d (read (shift hd j)) (stepSize d) (j,true) < 2 := by
  have en : energy d (direction j) = 1 := by
    unfold energy
    rw [Finset.sum_eq_single j.val]
    · simp [direction]
    · intro k _ hk
      simp [direction, hk]
    · simp [j.isLt]
  have left := leg_le i.isLt (direction j) (polarity_sq b) (stepSize d)
  have right := leg_le j.isLt (direction j) (polarity_sq true) (stepSize d)
  have n : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have h0 : direction j i.val = 0 := ite_eq_right n
  have h1 : direction j j.val = 1 := ite_eq_left rfl
  rw [en, h0] at left
  rw [en, h1] at right
  rw [shift_length, shift_length]
  refine (add_le_add left right).trans_lt ?_
  have pos : 0 < stepSize d := by unfold stepSize; positivity
  have small : stepSize d < 1 := by
    unfold stepSize
    have pd : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  norm_num [polarity]
  nlinarith

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
