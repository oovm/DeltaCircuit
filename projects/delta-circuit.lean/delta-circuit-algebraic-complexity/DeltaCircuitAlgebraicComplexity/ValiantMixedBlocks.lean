import DeltaCircuitAlgebraicComplexity.ValiantPackedCuts

/-! Mixed partitions may cancel. A short list of cuts, each respected by
some of the terms, still forces many products on a wide enough chain. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Mixed Profile Finset
open scoped Classical

variable {R J W K : Type} [Field K] [Fintype R] [Fintype J] [Fintype W]
  {d q m : ℕ} {a b : W} {terms : J → (ℕ → Var ℕ W) → K}

theorem covered (pos : 0 < q) (room : q ^ Fintype.card R ≤ Fintype.card W)
    (cuts : R → Cut) (large : ∀ i, m ≤ (boundary (cuts i) d).card)
    (blocks : J → List (List ℕ)) (locality : ∀ j, Factored (blocks j) (terms j))
    (cover : ∀ j, ∃ i, BlockCut.Respects (cuts i) (blocks j))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, terms j (pick z)) :
    q ^ m ≤ Fintype.card J := by
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (R → Fin q) ≤ Fintype.card W by simpa [Fintype.card_fun] using room)
  obtain ⟨s,hs⟩ := signs d cuts
  let g := fun k => turn (cuts k) (s k)
  choose idx ok using cover
  have fixed (j : J) : BlockCut.Respects (g (idx j)) (blocks j) := by
    intro l hl
    obtain ⟨v,hv⟩ := ok j l hl
    exact ⟨if s (idx j) then !v else v,fun i hi => by simp only [g,turn,hv i hi]⟩
  have bound := simultaneous enc (⟨0,pos⟩ : Fin q) a b g blocks terms (g ∘ idx) locality fixed eq
  simp only [Fintype.card_fin,Function.comp_apply] at bound
  have budget (j : J) : expense d g (g (idx j)) + m ≤ width d g :=
    (Nat.add_le_add_left (large (idx j)) _).trans (hs (idx j))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q ^ width d g from pow_pos pos _)
  calc
    q ^ m * q ^ width d g ≤ q ^ m * ∑ j, q ^ expense d g (g (idx j)) :=
      Nat.mul_le_mul_left _ bound
    _ = ∑ j, q ^ m * q ^ expense d g (g (idx j)) := mul_sum _ _ _
    _ ≤ ∑ _j : J, q ^ width d g := by
      apply sum_le_sum
      intro j _
      rw [← pow_add,Nat.add_comm]
      exact Nat.pow_le_pow_right pos (budget j)
    _ = Fintype.card J * q ^ width d g := by simp

/-- Arbitrary scattered partitions, with any number of products of each
type. The partition of a term need not agree with that of any other term. -/
theorem mixed (pos : 0 < q) (room : q ^ Fintype.card R ≤ Fintype.card W)
    (blocks : R → List (List ℕ))
    (order : ∀ i, (blocks i).flatten.Perm (List.range (d+1)))
    (ne : ∀ i, ∀ u ∈ blocks i, u ≠ []) (size : ∀ i, m + 1 ≤ (blocks i).length)
    (locality : ∀ j, ∃ i, Factored (blocks i) (terms j))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, terms j (pick z)) :
    q ^ m ≤ Fintype.card J := by
  choose c ok bound using fun i => BlockCut.block_coloring (order i) (ne i)
  choose idx facts using locality
  exact covered pos room c (fun i => Nat.le_of_succ_le_succ ((size i).trans (bound i)))
    (blocks ∘ idx) facts (fun j => ⟨idx j,ok _⟩) eq

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
