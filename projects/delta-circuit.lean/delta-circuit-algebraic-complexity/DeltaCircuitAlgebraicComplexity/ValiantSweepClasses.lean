import DeltaCircuitAlgebraicComplexity.ValiantSweepMask

/-! Partition the summands by the addresses where they interact. Only
exceptional addresses with nonzero contributions incur a masking cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K L : Type} [Field K] {d m : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {E : Finset (Ports Q d)} {c : J → Side} {r : J → ℕ}

def touched (E : Finset (Ports Q d)) (f : Ports Q d → K) :=
  E.filter (fun z => f z ≠ 0)

theorem touched_cost {s : Side} {f : Ports Q d → K} {n : ℕ}
    (h : Separated (fun x y => f (join s x y)) n) (E : Finset (Ports Q d)) :
    Separated (fun x y => mask E f (join s x y)) (n + (touched E f).card) := by
  have same : mask E f = mask (touched E f) f := by
    funext z
    by_cases hz : f z = 0 <;> simp [mask,touched,hz]
  rw [same]
  exact mask_cost h _

def Together (g : J → Ports Q d → K) (E : Finset (Ports Q d)) (i j : J) : Prop :=
  ∃ z, Off z ∧ z ∉ E ∧ g i z ≠ 0 ∧ g j z ≠ 0

variable [Fintype J] [DecidableEq L]

theorem class_zero (tag : J → L)
    (joint : ∀ i j, Together g E i j → tag i = tag j)
    (zero : ∀ z, Off z → ∑ j, g j z = 0) (l : L) (z : Ports Q d) (off : Off z) :
    ∑ j with tag j = l, mask E (g j) z = 0 := by
  by_cases bad : z ∈ E
  · simp [mask,bad]
  simp only [mask,ite_eq_right bad]
  by_contra nz
  obtain ⟨i,hi,live⟩ := exists_ne_zero_of_sum_ne_zero nz
  apply nz
  refine Eq.trans (sum_subset (filter_subset _ _) ?_) (zero z off)
  intro j _ out
  by_contra nonzero
  have same := joint i j ⟨z,off,bad,live,nonzero⟩
  exact out (mem_filter.mpr ⟨mem_univ _,same.symm.trans (mem_filter.mp hi).2⟩)

variable [Fintype Q] [Fintype L]

theorem partition_bound (tag : J → L)
    (joint : ∀ i j, Together g E i j → tag i = tag j)
    (compatible : ∀ i j, i ≠ j → tag i = tag j → ¬ Cross d (c i) (c j))
    (root : ∀ i, c i 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (bad : ∀ z ∈ E, Off z) (hd : m ≤ d) :
    Fintype.card Q ^ m ≤ (∑ j, r j) + ∑ j, (touched E (g j)).card := by
  let D := fun l => univ.filter fun j => tag j = l
  let f := fun j => mask E (g j)
  let A := fun l => live line (fun z => ∑ j ∈ D l, f j z)
  have zero (z) (off : Off z) : ∑ j, g j z = 0 := by
    rw [← eq,diagonal_input,ite_eq_right off]
  have sub : (univ : Finset (PathWord Q d)) ⊆ univ.biUnion A := by
    intro x _
    have keep : line x ∉ E := fun h => bad _ h rfl
    have nonzero : ∑ l, ∑ j ∈ D l, f j (line x) ≠ 0 := by
      unfold D
      rw [sum_fiberwise]
      have same (j : J) : f j (line x) = g j (line x) := ite_eq_right keep
      simp only [same]
      rw [← eq,diagonal_input,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
      exact one_ne_zero
    obtain ⟨l,hl,h⟩ := exists_ne_zero_of_sum_ne_zero nonzero
    exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let R := fun j => r j + (touched E (g j)).card
  have one (l : L) : (A l).card ≤ (∑ j ∈ D l, R j) * Fintype.card Q ^ (d-m) := by
    apply isolated (D l) f c root _ (fun j => touched_cost (cost j) E) large a
      (class_zero tag joint zero l)
    intro i hi j hj ne
    exact compatible i j ne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have all := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum (fun l _ => one l)))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,← sum_mul] at all
  unfold D at all
  rw [sum_fiberwise] at all
  let _ : Nonempty Q := ⟨a⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd,← sum_add_distrib]
  exact all

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
