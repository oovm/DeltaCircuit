import DeltaCircuitAlgebraicComplexity.ValiantSweepBoxCycle

/-! Removing a row or a column costs at most one separated product.
The two exceptional sets can be chosen after seeing the actual table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {X Y K : Type} [Field K] {n r : ℕ} {F : X → Y → K}

theorem box_removed_rows (F : X → Y → K) (S : Finset X) :
    Separated (masked (· ∈ S) (fun _ => True) F) S.card := by
  refine ⟨↥S,inferInstance,fun i x => if i.val = x then 1 else 0,
    fun i y => F i.val y,Fintype.card_coe S,?_⟩
  intro x y
  dsimp only
  rw [sum_coe_sort S (fun i => (if i = x then (1 : K) else 0) * F i y)]
  simp [masked,ite_mul]

theorem box_removed_cols (F : X → Y → K) (S : Finset X) (D : Finset Y) :
    Separated (masked (· ∉ S) (· ∈ D) F) D.card := by
  refine ⟨↥D,inferInstance,fun i x => if x ∈ S then 0 else F x i.val,
    fun i y => if i.val = y then 1 else 0,Fintype.card_coe D,?_⟩
  intro x y
  dsimp only
  rw [sum_coe_sort D (fun i => (if x ∈ S then 0 else F x i) * (if i = y then (1 : K) else 0))]
  by_cases hx : x ∈ S <;> simp [masked,hx,mul_ite]

theorem box_erased_high (high : BoxHigh F (n+r)) {S : Finset X} {D : Finset Y}
    (small : S.card+D.card ≤ r) :
    BoxHigh (masked (· ∉ S) (· ∉ D) F) n := by
  intro k low
  have cost := low.add ((box_removed_rows F S).add (box_removed_cols F S D))
  have eq : (fun x y => masked (· ∉ S) (· ∉ D) F x y +
      (masked (· ∈ S) (fun _ => True) F x y + masked (· ∉ S) (· ∈ D) F x y)) = F := by
    funext x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ D <;> simp [masked,hx,hy]
  rw [eq] at cost
  have gap := high _ cost
  omega

theorem box_avoids (high : BoxHigh F n) {S : Finset X} {D : Finset Y}
    (small : S.card+D.card ≤ n) : ∃ x y, x ∉ S ∧ y ∉ D ∧ F x y ≠ 0 := by
  have hard := box_erased_high (n := 0) (r := n) (by simpa using high : BoxHigh F (0+n)) small
  by_contra! miss
  have zero : masked (· ∉ S) (· ∉ D) F = fun _ _ => 0 := by
    funext x y
    unfold masked
    split
    next h => exact miss x y h.1 h.2
    · rfl
  rw [zero] at hard
  exact (Nat.not_lt_zero 0) (hard 0 Separated.zero)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
