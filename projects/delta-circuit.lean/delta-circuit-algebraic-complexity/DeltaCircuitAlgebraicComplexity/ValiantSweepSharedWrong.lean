import DeltaCircuitAlgebraicComplexity.ValiantSweepBothScale

/-! Localize the zero sum on wrong inputs to a fixed term. Leave that
term untouched and erase the legal paths of every other product. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q]
  {a b : Q} {d m n : ℕ} {c : Side} {g : J → Ports Q d → K} {i : J}

def retain (g : J → Ports Q d → K) (i j : J) (z : Ports Q d) :=
  if i = j then (g i * g i) z else wrongPart (g i * g j) z

omit [Fintype Q] in
theorem retained_sum
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (i : J) (z : Ports Q d) :
    ∑ j, retain g i j z = if Off z then 0 else g i z * g i z := by
  by_cases bad : Off z
  · have same (j : J) : retain g i j z = g i z * g j z := by
      by_cases h : i = j
      · subst j
        simp [retain]
      · simp [retain,h,wrongPart,bad]
    simp only [same,← mul_sum,← eq,diagonal_input,ite_eq_right bad,ite_eq_left bad,mul_zero]
  · simp [retain,wrongPart,bad]

theorem shared_wrong
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (root : c 0 = true) (large : m ≤ (boundary c d).card)
    (one : Separated (fun x y => g i (join c x y)) 1)
    (pos : 1 ≤ n)
    (rich : Fintype.card J * n * Fintype.card Q ^ (d-m) < (live line (g i)).card) :
    ∃ j, i ≠ j ∧ Expensive (wrongPart (g i * g j)) c n := by
  by_contra no
  have cheap (j : J) :
      ∃ r, Separated (fun x y => retain g i j (join c x y)) r ∧ r ≤ n := by
    by_cases same : i = j
    · subst j
      exact ⟨1,by simpa [retain] using one.mul one,pos⟩
    · have small : ¬ Expensive (wrongPart (g i * g j)) c n := fun h => no ⟨j,same,h⟩
      unfold Expensive at small
      push Not at small
      simpa only [retain,ite_eq_right same] using small
  choose r cost cap using cheap
  have zero (z) (bad : Off z) : ∑ j, retain g i j z = 0 := by
    rw [retained_sum eq,ite_eq_left bad]
  have diag : live line (fun z => ∑ j, retain g i j z) = live line (g i) := by
    ext x
    have legal : ¬ Off (line x) := fun t => t rfl
    simp only [live,mem_filter,retained_sum eq,ite_eq_right legal]
    exact and_congr_right fun _ => ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h h⟩
  have bound := isolated univ (retain g i) (fun _ => c) (fun _ => root) (by
    intro u _ v _ _ cross
    obtain ⟨_,_,l,h⟩ := cross false true
    exact Bool.false_ne_true (l.symm.trans h)) cost (fun _ => large) a zero
  rw [diag] at bound
  have cnt := sum_le_card_nsmul univ r n (fun j _ => cap j)
  rw [card_univ,smul_eq_mul] at cnt
  exact rich.not_ge (bound.trans (Nat.mul_le_mul_right _ cnt))

theorem two_partners
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d) (pos : 1 ≤ n) (few : Fintype.card J ^ 2 * n < Fintype.card Q ^ m) :
    ∃ i, ∀ c : Side, c 0 = true → m ≤ (boundary c d).card →
      Separated (fun x y => g i (join c x y)) 1 →
      (∃ j, i ≠ j ∧ Expensive (g i * g j) c n) ∧
      (∃ j, i ≠ j ∧ Expensive (wrongPart (g i * g j)) c n) := by
  obtain ⟨i,rich⟩ := broad_term eq hd few
  refine ⟨i,fun c root large one => ⟨?_,shared_wrong eq root large one pos rich⟩⟩
  by_contra no
  have cheap (j : J) : ∃ r, Separated (fun x y => (g i * g j) (join c x y)) r ∧ r ≤ n := by
    by_cases same : i = j
    · subst j
      exact ⟨1,one.mul one,pos⟩
    · by_contra! low
      exact no ⟨j,same,low⟩
  choose r cost cap using cheap
  have le := sum_le_card_nsmul univ r n (fun j _ => cap j)
  rw [card_univ,smul_eq_mul] at le
  exact rich.not_ge ((overlap_bound (g i) eq root large cost).trans (Nat.mul_le_mul_right _ le))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
