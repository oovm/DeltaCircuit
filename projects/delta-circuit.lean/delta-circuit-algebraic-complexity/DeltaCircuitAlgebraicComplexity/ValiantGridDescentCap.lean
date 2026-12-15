import DeltaCircuitAlgebraicComplexity.ValiantGridDescentSignals

/-! The number of new summands depends on the sites and the extension, never on the block power. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

variable {d k : ℕ} {A J K E : Type} [Field K] [Field E] [Algebra K E]
  [Fintype J] [Fintype A] {c r B : ℝ}

theorem collect (f : J → Tensor (Arena d) A K) (h : ∀ j, Single c (box (f j)) r)
    (le : r ≤ B) : Capped d K c A B (∑ j, f j) (Fintype.card J) := by
  suffices ∀ s : Finset J, Capped d K c A B (∑ j ∈ s, f j) s.card by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,card_empty]; exact .zero
  | @insert j s out ih =>
    rw [sum_insert out,card_insert_of_notMem out,Nat.add_comm s.card]
    exact .plus (.term (h j) le) ih

theorem term_down (b : Module.Basis J K E) (π : E →ₗ[K] K)
    {u : Tensor (Arena d) A E} (h : Single c (box u) r) (le : r ≤ B) :
    Capped d K c A B (π ∘ u) (Fintype.card (Arena d → J)) := by
  obtain ⟨z,s,loc⟩ := h
  obtain ⟨v,stock,rfl⟩ := stock_down (algebraMap K E) s
  let := v.finite
  change Restricts (algebraMap K E ∘ v.data) u at loc
  obtain ⟨L,rfl⟩ := loc
  rw [split_action b π]
  apply collect _ _ le
  intro j
  have localMap : Locally v (box (action v.data (coordinate b L j))) := ⟨_,rfl⟩
  exact ⟨v,stock,localMap.scale _⟩

theorem capped_down (b : Module.Basis J K E) (π : E →ₗ[K] K)
    {u : Tensor (Arena d) A E} (h : Capped d E c A B u k) :
    Capped d K c A B (π ∘ u) (Fintype.card (Arena d → J) * k) := by
  induction h with
  | zero =>
    rw [mul_zero,show π ∘ (0 : Tensor (Arena d) A E) = 0 from funext fun _ => map_zero π]
    exact .zero
  | term h le => rw [mul_one]; exact term_down b π h le
  | @plus x y i j _ _ l r =>
    rw [Nat.mul_add,show π ∘ (x+y) = π ∘ x + π ∘ y from funext fun _ => map_add π _ _]
    exact .plus l r

theorem cap_down (b : Module.Basis J K E) {z : Format (Arena d) K}
    (h : UnderCap c (transport (algebraMap K E) z) B k) :
    UnderCap c z B (Fintype.card (Arena d → J) * k) := by
  obtain ⟨π,eq⟩ := retract K E
  let := z.finite
  have res := capped_down b π (u := algebraMap K E ∘ z.data) h
  rw [show π ∘ (algebraMap K E ∘ z.data) = z.data from funext fun _ => eq _] at res
  exact res

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
