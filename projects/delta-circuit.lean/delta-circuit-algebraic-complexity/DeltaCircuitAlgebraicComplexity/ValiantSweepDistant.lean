import DeltaCircuitAlgebraicComplexity.ValiantSweepDistance

/-! The same scalar test is used for every summand. The resulting walk
is expressed entirely in terms of the original, unweighted functions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] {d m n k : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {c : J → Side} {r : J → ℕ}

def screened (g : J → Ports Q d → K) (k : ℕ) (i : J) (z : Ports Q d) : K :=
  sieve K k z * g i z

def distant (g : J → Ports Q d → K) (k : ℕ) (i j : J) :=
  (common g i j).filter fun z => k < (breaksAt z).card

def FarLink (g : J → Ports Q d → K) (c : J → Side) (k n : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ Cross d (c i) (c j) ∧
    Relation.ReflTransGen (fun u v => n < (distant g k u v).card) i j

theorem distant_step {i j : J} (edge : Frequent (screened g k) n i j) :
    n < (distant g k i j).card := by
  apply lt_of_lt_of_le edge
  apply card_le_card
  intro z hz
  obtain ⟨off,hi,hj⟩ := (mem_filter.mp hz).2
  have nz := left_ne_zero_of_mul hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,off,right_ne_zero_of_mul hi,
    right_ne_zero_of_mul hj⟩,sieve_far off nz⟩

variable [Fintype J]

omit [Fintype Q] in
theorem screened_eq (k : ℕ)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) :
    ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, screened g k j z := by
  intro z
  unfold screened
  rw [← mul_sum,← eq,diagonal_input]
  split
  next e => rw [sieve_diag K k e,mul_one]
  next => rw [mul_zero]

theorem far_link (root : ∀ i, c i 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d)
    (few : charge (Fintype.card Q) d k * (∑ j, r j) + Fintype.card J ^ 2 * n <
      Fintype.card Q ^ m) :
    FarLink g c k n := by
  rw [mul_sum] at few
  obtain ⟨i,j,ne,cross,path⟩ := strong_link root
    (fun j => (sieve_cost K (c j) d k).mul (cost j)) large (screened_eq k eq) hd few
  refine ⟨i,j,ne,cross,?_⟩
  clear ne cross
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (distant_step step)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
