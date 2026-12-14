import DeltaCircuitAlgebraicComplexity.ValiantSweepNeighborhood

/-! Use the full product on a prescribed neighbourhood and its wrong
part elsewhere. All these rows can be tested on the same legal path. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q]
  {a b : Q} {d m n : ℕ} {g : J → Ports Q d → K} {c : J → Side} {R : J → J → Prop}

def mixedRow (g : J → Ports Q d → K) (R : J → J → Prop) (i j : J) :=
  if R i j then g i * g j else wrongPart (g i * g j)

def rowSum (g : J → Ports Q d → K) (R : J → J → Prop) (i : J) :=
  subtotal (mixedRow g R i) univ

omit [Fintype Q] in
theorem mixed_diag (g : J → Ports Q d → K) (R : J → J → Prop) (i : J) (x : PathWord Q d) :
    rowSum g R i (line x) = g i (line x) * ∑ j ∈ nearby univ R i, g j (line x) := by
  have legal : ¬ Off (line x) := fun h => h rfl
  unfold rowSum subtotal nearby
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : R i j <;> simp [mixedRow,h,wrongPart,legal]

theorem row_bound
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (i : J) (root : c i 0 = true) (large : m ≤ (boundary (c i) d).card)
    (cheap : ∀ j, ¬ Expensive (mixedRow g R i j) (c i) n) :
    (live line (rowSum g R i)).card ≤ Fintype.card J * n * Fintype.card Q ^ (d-m) := by
  unfold Expensive at cheap
  push Not at cheap
  choose r cost cap using cheap
  have zero (z) (off : Off z) : ∑ j, mixedRow g R i j z = 0 := by
    have same (j) : mixedRow g R i j z = g i z * g j z := by
      by_cases h : R i j <;> simp [mixedRow,h,wrongPart,off]
    simp only [same,← mul_sum,← eq,diagonal_input,ite_eq_right off,mul_zero]
  have le := isolated univ (mixedRow g R i) (fun _ => c i) (fun _ => root) (by
    intro j _ k _ _ cross
    obtain ⟨_,_,l,h⟩ := cross false true
    exact Bool.false_ne_true (l.symm.trans h)) cost (fun _ => large) a zero
  have cnt := sum_le_card_nsmul univ r n (fun j _ => cap j)
  rw [card_univ,smul_eq_mul] at cnt
  exact le.trans (Nat.mul_le_mul_right _ cnt)

def exceptions (g : J → Ports Q d → K) (R : J → J → Prop) :=
  univ.biUnion fun i => live line (rowSum g R i)

theorem exceptions_bound
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (root : ∀ i, c i 0 = true) (large : ∀ i, m ≤ (boundary (c i) d).card)
    (cheap : ∀ i j, ¬ Expensive (mixedRow g R i j) (c i) n) :
    (exceptions g R).card ≤ Fintype.card J ^ 2 * n * Fintype.card Q ^ (d-m) := by
  have le := card_biUnion_le_card_mul univ (fun i => live line (rowSum g R i)) _
    (fun i _ => row_bound eq i (root i) (large i) (cheap i))
  rw [card_univ,← mul_assoc,← mul_assoc,← sq] at le
  exact le

theorem simultaneous
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (self : ∀ i, R i i) (x : PathWord Q d) (good : x ∉ exceptions g R) :
    ∃ i j k, g i (line x) ≠ 0 ∧ g j (line x) ≠ 0 ∧ g k (line x) ≠ 0 ∧
      R i j ∧ R j k ∧ ¬ R i k := by
  apply active_break R (fun i => g i (line x)) self
  · rw [← eq,diagonal_input,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
    exact one_ne_zero
  · intro i nz
    by_contra bad
    apply good
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [mixed_diag]
    exact mul_ne_zero nz bad

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
