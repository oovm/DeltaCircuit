import DeltaCircuitAlgebraicComplexity.ValiantBranchWires

/-! Local coefficient experiments transfer the cost of equality wires to any branching program. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

variable {E V σ K : Type} [Field K] [Fintype E] {b m w : ℕ}

/-- The reader of a variable sees only the endpoints owned by its vertex.
No order of reading these variables is specified. -/
structure Test (p : MvPolynomial σ K) (V E : Type) [Fintype E] (m w : ℕ) where
  target : Finset V
  menu : Finset (Finset V)
  large : ∀ U ∈ menu, 2 ≤ U.card
  passed : Passed menu target
  owner : σ → V
  color : Finset V → Ends E Bool
  wide : ∀ U ∈ menu, m ≤ crossings (color U)
  read : Ends E (Fin w) → σ → K
  localize : ∀ U ∈ menu, ∀ x y j, read (splice (color U) x y) j =
    if owner j ∈ U then read x j else read y j
  value : ∀ z, probe owner target p (read z) = agree K z

variable {p : MvPolynomial σ K}

theorem Test.of_program (t : Test p V E m w) (small : Computes .branch p b) :
    WireSum K E m w (b * t.menu.card) := by
  obtain ⟨G,cost,R,_,loc,eq⟩ := decompose t.owner small t.large t.passed
  let I := Index G t.menu
  let c : I → Ends E Bool := fun i => t.color (cut i)
  let g : I → Ends E (Fin w) → K := fun i z =>
    left t.owner i (t.read z) * R i (t.read z)
  refine ⟨I,inferInstance,c,g,fun _ => 1,fun i => t.wide _ i.2.property,?_,?_,?_⟩
  · intro i
    have split : (fun x y => g i (splice (c i) x y)) =
        fun x y => left t.owner i (t.read x) * R i (t.read y) := by
      funext x y
      apply congrArg₂ (· * ·)
      · apply probe_local
        intro j hj
        exact (t.localize _ i.2.property x y j).trans (ite_eq_left hj)
      · apply loc
        intro j _ hj
        exact (t.localize _ i.2.property x y j).trans (ite_eq_right hj)
    rw [split]
    exact Separated.single _ _
  · intro z
    rw [← t.value z]
    exact eq _
  · simpa [I,index_card] using Nat.mul_le_mul_right t.menu.card cost

theorem Test.lower (t : Test p V E m w) {k : ℕ}
    (hard : ∀ r, WireSum K E m w r → w^k ≤ r)
    (small : Computes .branch p b) : w^k ≤ b * t.menu.card :=
  hard _ (t.of_program small)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
