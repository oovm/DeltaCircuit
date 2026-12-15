import DeltaCircuitAlgebraicComplexity.ValiantWirePairedViews

/-! Transfer the two-reading bound to original products after removing
the outside terms. The pinned test and the factors do not depend on
the choice of the cheaper reading. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

variable {A B : Type} [Fintype A] [Fintype B] {J : Set E}
  {test : A × B → A × B → Input E w}

omit [Fintype E] in
theorem best_piece {c : Ends E Bool} {r : ℕ}
    (cheap : Charge c o test r ∨ Charge c o (twist test) r)
    (f g : Table E K w) : bestView test (piece c o f g) ≤ r := by
  rcases cheap with easy | easy
  · exact (min_le_left _ _).trans (easy.separated f g).rank_le
  · exact (min_le_right _ _).trans (easy.separated f g).rank_le

theorem Least.fiber_pair (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (p : Ends E Bool) (cover : ∀ i ∉ S, coversPin p (a i) (side i))
    (pin : ∀ i ∈ S, ∃ b, held J p (a i) b)
    (diag : ∀ x y, onBlock K J (test x y) = if x = y then 1 else 0)
    (n : I → ℕ)
    (bill : ∀ i ∈ S, Charge (a i) o test (n i) ∨ Charge (a i) o (twist test) (n i))
    (six : 6 ≤ min (Fintype.card A) (Fintype.card B)) :
    181 * min (Fintype.card A) (Fintype.card B) +
      150 * max (Fintype.card A) (Fintype.card B) ≤
        150 * (∑ i ∈ S, n i) + 1081 := by
  obtain ⟨L,R,eq⟩ := h.fiber_sum S ne J side locality p cover pin
  let F := fun i => piece (a i) o (L i) (R i)
  have lo := paired_floor S F eq test diag six
  have hi : (∑ i ∈ S, bestView test (F i)) ≤ ∑ i ∈ S, n i :=
    sum_le_sum fun i hi => best_piece (bill i hi) _ _
  omega

theorem Least.fiber_pair_count (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (p : Ends E Bool) (cover : ∀ i ∉ S, coversPin p (a i) (side i))
    (pin : ∀ i ∈ S, ∃ b, held J p (a i) b)
    (diag : ∀ x y, onBlock K J (test x y) = if x = y then 1 else 0)
    (bill : ∀ i ∈ S, Charge (a i) o test 1 ∨ Charge (a i) o (twist test) 1)
    (large : 1082 ≤ min (Fintype.card A) (Fintype.card B)) :
    11 * min (Fintype.card A) (Fintype.card B) < 5 * S.card := by
  have lo := h.fiber_pair S ne side locality p cover pin diag (fun _ => 1) bill (by omega)
  simp only [sum_const,smul_eq_mul,mul_one] at lo
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
