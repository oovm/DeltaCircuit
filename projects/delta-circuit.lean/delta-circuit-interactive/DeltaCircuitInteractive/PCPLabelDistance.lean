import DeltaCircuitInteractive.PCPSelector

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open BLR Finset

variable {q : ℕ}

def errors (word : Cube q → Bool) (i : Fin q) : ℕ :=
  weight fun r => r i != word r

theorem half_distance {i j : Fin q} (ne : i ≠ j) :
    2^q = 2 * weight (fun r : Cube q => r i != r j) := by
  have lin : Linear (fun r : Cube q => r i != r j) := by
    intro x y
    simp only [shift]
    cases x i <;> cases x j <;> cases y i <;> cases y j <;> decide
  have hit : (unitMask i i != unitMask i j) = true := by simp [unitMask, ne.symm]
  simpa only [Cube, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    linear_half lin (unitMask i) hit

theorem disagreement {i j : Fin q} (ne : i ≠ j) (word : Cube q → Bool)
    (nearest : errors word i ≤ errors word j) : 2^q ≤ 4 * errors word j := by
  have tri : weight (fun r : Cube q => r i != r j) ≤ errors word i + errors word j := by
    unfold errors weight
    rw [← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    dsimp only
    cases r i <;> cases r j <;> cases word r <;> decide
  rw [half_distance ne]
  omega

/-- Ties are broken once at each vertex, before considering any edge. -/
theorem decode_exists {V : Type} [NeZero q] (w : V × Cube q → Bool) :
    ∃ label : V → Fin q, ∀ v i, errors (fun r => w (v,r)) (label v) ≤
      errors (fun r => w (v,r)) i := by
  have each (v : V) : ∃ j, ∀ i, errors (fun r => w (v,r)) j ≤ errors (fun r => w (v,r)) i := by
    obtain ⟨j, _, best⟩ := exists_min_image univ (errors (fun r => w (v,r))) univ_nonempty
    exact ⟨j, fun i => best i (mem_univ _)⟩
  choose label nearest using each
  exact ⟨label, nearest⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
