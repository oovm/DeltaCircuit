import DeltaCircuitAlgebraicComplexity.ValiantClusterCount

/-! Each noninitial color selects the path edge entering its first
occurrence. The color may return later, in any order. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement

def first (c : ℕ → ℕ) (i : ℕ) := Nat.find (show ∃ j, c j = c i from ⟨i,rfl⟩)

theorem first_spec (c : ℕ → ℕ) (i : ℕ) : c (first c i) = c i :=
  Nat.find_spec (show ∃ j, c j = c i from ⟨i,rfl⟩)

theorem first_min {c : ℕ → ℕ} {i j : ℕ} (eq : c j = c i) : first c i ≤ j :=
  Nat.find_min' (show ∃ j, c j = c i from ⟨i,rfl⟩) eq

theorem first_same {c : ℕ → ℕ} {i j : ℕ} (eq : c i = c j) :
    first c i = first c j :=
  Nat.le_antisymm (first_min ((first_spec c j).trans eq.symm))
    (first_min ((first_spec c i).trans eq))

def starts (c : ℕ → ℕ) (d : ℕ) :=
  (Finset.range d).filter fun e => first c (e+1) = e+1

theorem crosses {c : ℕ → ℕ} {d e : ℕ} (h : e ∈ starts c d) : c e ≠ c (e+1) := by
  intro eq
  have step := (Finset.mem_filter.mp h).2
  have le := first_min eq
  omega

theorem starts_count (c : ℕ → ℕ) (d : ℕ) :
    (starts c d).card + 1 = ((Finset.range (d+1)).image c).card := by
  induction d with
  | zero => simp [starts]
  | succ d ih =>
    have fresh : d ∉ starts c d := by simp [starts]
    have seen : c (d+1) ∈ (Finset.range (d+1)).image c ↔ first c (d+1) < d+1 := by
      constructor
      · intro mem
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp mem
        exact (first_min eq).trans_lt (Finset.mem_range.mp hj)
      · intro lt
        exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr lt, first_spec _ _⟩
    have step : starts c (d+1) = if first c (d+1) = d+1 then
        insert d (starts c d) else starts c d := by
      rw [starts, Finset.range_add_one, Finset.filter_insert]
      rfl
    rw [step, Finset.range_add_one, Finset.image_insert]
    split
    · rename_i h
      rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem
        (mt seen.mp (by omega)), ih]
    · rename_i h
      have le : first c (d+1) ≤ d+1 := first_min rfl
      rw [Finset.insert_eq_of_mem (seen.mpr (by omega)), ih]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
