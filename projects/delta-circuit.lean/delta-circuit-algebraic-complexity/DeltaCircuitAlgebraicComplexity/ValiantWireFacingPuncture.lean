import DeltaCircuitAlgebraicComplexity.ValiantWireFacingAxes

/-! Checking both axes on a common hyperplane still misses a genuine
coefficient of the equality table. No small decomposition is asserted. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

open Module

def puncture (K : Type) [Field K] (b : Word E w) (z : Input E w) : K :=
  if z.1 = z.2 ∧ z.1 ≠ b then 1 else 0

theorem puncture_ne (b : Word E w) : puncture K b ≠ agree K := by
  intro eq
  have same := congrFun eq (dup b)
  simp [dup,puncture,agree] at same

theorem read_puncture (s : E → Bool) (b : Word E w) :
    read s (puncture K b) = Matrix.diagonal (fun i => if i = b then (0 : K) else 1) := by
  ext x y
  by_cases eq : x = y
  · subst y
    simp [read,puncture,assemble,splice_same,dup,Matrix.diagonal_apply]
  · have val := congrArg (fun A : Square E K w => A x y) (read_agree (K := K) (w := w) s)
    have diff : (assemble s x y).1 ≠ (assemble s x y).2 := by
      intro same
      simp [read,agree,same,Matrix.one_apply,eq] at val
    simp [read,puncture,diff,Matrix.diagonal_apply,eq]

theorem puncture_witness (K : Type) [Field K] (b : Word E w) :
    ∃ W : Submodule K (Word E w → K), finrank K W + 1 = w^Fintype.card E ∧
      puncture K b ≠ agree K ∧ ∀ s, ∀ x ∈ W,
        read s (puncture K b) *ᵥ x = x ∧ x ᵥ* read s (puncture K b) = x := by
  let f : Module.Dual K (Word E w → K) := LinearMap.proj b
  have nz : f ≠ 0 := by
    intro eq
    have hit : f (fun _ => 1) = 0 := by rw [eq]; rfl
    exact one_ne_zero hit
  refine ⟨LinearMap.ker f,?_,puncture_ne b,?_⟩
  · simpa only [Word,finrank_pi,Fintype.card_fun,Fintype.card_fin] using
      (Module.Dual.finrank_ker_add_one_of_ne_zero nz)
  · intro s x hx
    have zero : x b = 0 := LinearMap.mem_ker.mp hx
    rw [read_puncture]
    constructor <;> funext i <;> by_cases eq : i = b <;>
      simp [Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,eq,zero,ite_mul,mul_ite]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
