import DeltaCircuitAlgebraicComplexity.ValiantSweepCoherence

/-! Arbitrary completions are independent for every ordered pair.
One path has to escape all three kinds of exceptions at once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q] {a b : Q} {d m n : ℕ}
  {g : J → Ports Q d → K} {H : J → J → Ports Q d → K} {c : J → Side} {r : J → J → ℕ}

def completionBudget (G n : ℕ) := G^2*n + G^2*twoCost n n + G^3*twoCost (n*n) (n*n)

def completedTriple (g : J → Ports Q d → K) (H : J → J → Ports Q d → K)
    (i j k : J) (z : Ports Q d) := H i j z * (H i k z * (g i z)⁻¹)

theorem quiet_row_cost
    (a : Q) (quiet : ∀ z, Off z → ∑ i, g i z = 0)
    (off : ∀ i j z, Off z → H i j z = g i z * g j z)
    (cost : ∀ i j, Separated (fun x y => H i j (join (c i) x y)) (r i j))
    (cap : ∀ i j, r i j ≤ n) (i : J) (root : c i 0 = true)
    (large : m ≤ (boundary (c i) d).card) :
    (live line (subtotal (H i) univ)).card ≤ Fintype.card J * n * Fintype.card Q ^ (d-m) := by
  have zero (z) (bad : Off z) : ∑ j, H i j z = 0 := by
    rw [sum_congr rfl (fun j _ => off i j z bad),← mul_sum,quiet z bad,mul_zero]
  have bd := isolated univ (H i) (fun _ => c i) (fun _ => root) (by
    intro j _ k _ _ cross
    obtain ⟨_,_,l,h⟩ := cross false true
    exact Bool.false_ne_true (l.symm.trans h)) (cost i) (fun _ => large) a zero
  have cnt := sum_le_card_nsmul univ (r i) n (fun j _ => cap i j)
  rw [card_univ,smul_eq_mul] at cnt
  exact bd.trans (Nat.mul_le_mul_right _ cnt)

omit [Fintype J] [Fintype Q] in
theorem completed_triple_cost
    (one : ∀ i, Separated (fun x y => g i (join (c i) x y)) 1)
    (cost : ∀ i j, Separated (fun x y => H i j (join (c i) x y)) (r i j))
    (i j k : J) : Separated (fun x y => completedTriple g H i j k (join (c i) x y))
      (r i j * r i k) := by
  simpa only [completedTriple,mul_one] using (cost i j).mul ((cost i k).mul (reciprocal_one (one i)))

omit [Fintype J] [Fintype Q] in
theorem completed_triple_off (off : ∀ i j z, Off z → H i j z = g i z * g j z)
    (i j k : J) (z) (bad : Off z) : completedTriple g H i j k z = g i z * g j z * g k z := by
  unfold completedTriple
  rw [off i j z bad,off i k z bad]
  by_cases h : g i z = 0
  · simp [h]
  rw [mul_comm (g i z) (g k z),mul_assoc (g k z),mul_inv_cancel₀ h,mul_one]

theorem quiet_support
    (a : Q) (quiet : ∀ z, Off z → ∑ i, g i z = 0)
    (one : ∀ i, Separated (fun x y => g i (join (c i) x y)) 1)
    (root : ∀ i, c i 0 = true) (large : ∀ i, m ≤ (boundary (c i) d).card)
    (diag : ∀ i, H i i = g i * g i)
    (off : ∀ i j z, Off z → H i j z = g i z * g j z)
    (cost : ∀ i j, Separated (fun x y => H i j (join (c i) x y)) (r i j))
    (cap : ∀ i j, r i j ≤ n) :
    (live line (fun z => ∑ i, g i z)).card ≤ completionBudget (Fintype.card J) n * Fintype.card Q ^ (d-m) := by
  let A := fun i => live line (subtotal (H i) univ)
  let B := fun p : J × J => changed (H p.1 p.2) (H p.2 p.1)
  let T := completedTriple g H
  let D := fun p : (J × J) × J => changed (T p.1.1 p.1.2 p.2) (T p.1.2 p.1.1 p.2)
  have cover : live line (fun z => ∑ i, g i z) ⊆
      (univ.biUnion A ∪ univ.biUnion B) ∪ univ.biUnion D := by
    intro x hx
    have total : ∑ i, g i (line x) ≠ 0 := (mem_filter.mp hx).2
    rcases coherence_failure (fun i => g i (line x)) (fun i j => H i j (line x))
      (fun i => by rw [diag]; rfl) total with ⟨i,hi⟩ | ⟨i,j,hij⟩ | ⟨i,j,k,hijk⟩
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hij⟩⟩))
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨((i,j),k),mem_univ _,mem_filter.mpr ⟨mem_univ _,hijk⟩⟩)
  have rows := card_biUnion_le_card_mul univ A _ (fun i _ =>
    quiet_row_cost a quiet off cost cap i (root i) (large i))
  rw [card_univ,← mul_assoc,← mul_assoc,← sq] at rows
  have pair (i j : J) : (B (i,j)).card ≤ twoCost n n * Fintype.card Q ^ (d-m) := by
    have same (z) (bad : Off z) : H j i z = H i j z := by
      rw [off j i z bad,off i j z bad,mul_comm]
    exact (two_cut_disagreement a same (root j) (large j) (large i) (cost i j) (cost j i)).trans
      (Nat.mul_le_mul_right _ (twoCost_mono (cap i j) (cap j i)))
  have pairs := card_biUnion_le_card_mul univ B _ (fun p _ => pair p.1 p.2)
  rw [card_univ,Fintype.card_prod,← sq,← mul_assoc] at pairs
  have triple (i j k : J) :
      (D ((i,j),k)).card ≤ twoCost (n*n) (n*n) * Fintype.card Q ^ (d-m) := by
    have same (z) (bad : Off z) : T j i k z = T i j k z := by
      unfold T
      rw [completed_triple_off off j i k z bad,completed_triple_off off i j k z bad,
        mul_comm (g j z) (g i z)]
    have bound := two_cut_disagreement a same (root j) (large j) (large i)
      (completed_triple_cost one cost i j k) (completed_triple_cost one cost j i k)
    exact bound.trans (Nat.mul_le_mul_right _ (twoCost_mono
      (Nat.mul_le_mul (cap i j) (cap i k)) (Nat.mul_le_mul (cap j i) (cap j k))))
  have triples := card_biUnion_le_card_mul univ D _ (fun p _ => triple p.1.1 p.1.2 p.2)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,← sq,← pow_succ,← mul_assoc] at triples
  have cnt := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add rows pairs)) triples))
  rw [← add_mul,← add_mul] at cnt
  exact cnt

theorem completion_row_cost
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (off : ∀ i j z, Off z → H i j z = g i z * g j z)
    (cost : ∀ i j, Separated (fun x y => H i j (join (c i) x y)) (r i j))
    (cap : ∀ i j, r i j ≤ n) (i : J) (root : c i 0 = true)
    (large : m ≤ (boundary (c i) d).card) :
    (live line (subtotal (H i) univ)).card ≤ Fintype.card J * n * Fintype.card Q ^ (d-m) := by
  apply quiet_row_cost a _ off cost cap i root large
  intro z bad
  rw [← eq,diagonal_input,ite_eq_right bad]

theorem completion_count
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (one : ∀ i, Separated (fun x y => g i (join (c i) x y)) 1)
    (root : ∀ i, c i 0 = true) (large : ∀ i, m ≤ (boundary (c i) d).card)
    (diag : ∀ i, H i i = g i * g i)
    (off : ∀ i j z, Off z → H i j z = g i z * g j z)
    (cost : ∀ i j, Separated (fun x y => H i j (join (c i) x y)) (r i j))
    (cap : ∀ i j, r i j ≤ n) (hd : m ≤ d) :
    Fintype.card Q ^ m ≤ completionBudget (Fintype.card J) n := by
  have quiet (z) (bad : Off z) : ∑ i, g i z = 0 := by
    rw [← eq,diagonal_input,ite_eq_right bad]
  have cnt := quiet_support a quiet one root large diag off cost cap
  have full : live line (fun z => ∑ i, g i z) = (univ : Finset (PathWord Q d)) := by
    apply eq_univ_of_forall
    intro x
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change ∑ i, g i (line x) ≠ 0
    rw [← eq,diagonal_input,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
    exact one_ne_zero
  rw [full,card_univ,Fintype.card_fun,Fintype.card_fin] at cnt
  let _ : Nonempty Q := ⟨a⟩
  apply le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd]
  exact cnt

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
