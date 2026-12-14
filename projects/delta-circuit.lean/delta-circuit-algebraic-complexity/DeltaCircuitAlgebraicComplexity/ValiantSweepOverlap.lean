import DeltaCircuitAlgebraicComplexity.ValiantSweepAtoms

/-! Localize the identity to the support of one fixed multiplier.
Even if the other terms have unrelated cuts, their pointwise products
with this multiplier must pay for its entire surviving diagonal. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K J : Type} [Field K] [Fintype Q] [Fintype J]
  {a b : Q} {d m n : ℕ} {g : J → Ports Q d → K} {c : Side}

def Expensive (f : Ports Q d → K) (c : Side) (n : ℕ) : Prop :=
  ∀ r, Separated (fun x y => f (join c x y)) r → n < r

theorem overlap_bound (f : Ports Q d → K)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (root : c 0 = true) (large : m ≤ (boundary c d).card)
    {r : J → ℕ}
    (cost : ∀ j, Separated (fun x y => (f * g j) (join c x y)) (r j)) :
    (live line f).card ≤ (∑ j, r j) * Fintype.card Q ^ (d-m) := by
  let h := fun j => f * g j
  have all (z) : subtotal h univ z = f z * (if z.1 = z.2 then 1 else 0) := by
    simp only [subtotal,h,Pi.mul_apply,← mul_sum,← eq,diagonal_input]
  have same : live line f = live line (subtotal h univ) := by
    ext x
    simp only [live,mem_filter,all,ite_eq_left (show (line x).1 = (line x).2 from rfl),mul_one]
  rw [same]
  apply isolated univ h (fun _ => c) (fun _ => root) _ cost (fun _ => large) a
  · intro z off
    change subtotal h univ z = 0
    rw [all,ite_eq_right off,mul_zero]
  · intro i _ j _ _ cross
    obtain ⟨_,_,e,f'⟩ := cross false true
    exact Bool.false_ne_true (e.symm.trans f')

theorem broad_term
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d) (few : Fintype.card J ^ 2 * n < Fintype.card Q ^ m) :
    ∃ i, (Fintype.card J * n) * Fintype.card Q ^ (d-m) < (live line (g i)).card := by
  have sub : (univ : Finset (PathWord Q d)) ⊆ univ.biUnion (fun i => live line (g i)) := by
    intro x _
    have nz : ∑ j, g j (line x) ≠ 0 := by
      rw [← eq,diagonal_input,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
      exact one_ne_zero
    obtain ⟨i,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  by_contra! no
  have le := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul univ (fun i => (live line (g i)).card) _ (fun i _ => no i)))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,card_univ,smul_eq_mul,
    ← mul_assoc,← mul_assoc,← sq] at le
  let _ : Nonempty Q := ⟨a⟩
  have gap := Nat.mul_lt_mul_of_pos_right few (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd] at gap
  exact gap.not_ge le

theorem expensive_overlap
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d) (few : Fintype.card J ^ 2 * n < Fintype.card Q ^ m) :
    ∃ i, ∀ c : Side, c 0 = true → m ≤ (boundary c d).card →
      ∃ j, Expensive (g i * g j) c n := by
  obtain ⟨i,rich⟩ := broad_term eq hd few
  refine ⟨i,fun c root large => ?_⟩
  by_contra bad
  have cheap (j) : ∃ r, Separated (fun x y => (g i * g j) (join c x y)) r ∧ r ≤ n := by
    by_contra! no
    exact bad ⟨j,no⟩
  choose r cost cap using cheap
  have le := sum_le_card_nsmul univ r n (fun j _ => cap j)
  rw [card_univ,smul_eq_mul] at le
  exact rich.not_ge ((overlap_bound (g i) eq root large cost).trans (Nat.mul_le_mul_right _ le))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
