import DeltaCircuitAlgebraicComplexity.ValiantWireTransferPair
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Mix each side independently before testing separability. The
generators may be nonlinear families: it is their spans that compete
for the same space of coefficient vectors. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Shear
open Module Submodule

private theorem pair_dim {T : Type} [Fintype T] (X Y : Set (T → K))
    (zero : ∀ x ∈ X, ∀ y ∈ Y, y ⬝ᵥ x = 0) :
    finrank K (span K X) + finrank K (span K Y) ≤ Fintype.card T := by
  let A := span K X
  let B := span K Y
  let Φ : B →ₗ[K] Module.Dual K (T → K) :=
    { toFun := fun y =>
        { toFun := fun x => y.val ⬝ᵥ x
          map_add' := fun x z => dotProduct_add _ x z
          map_smul' := fun t x => dotProduct_smul t _ x }
      map_add' := fun y z => by
        apply LinearMap.ext
        intro x
        exact add_dotProduct y.val z.val x
      map_smul' := fun t y => by
        apply LinearMap.ext
        intro x
        exact smul_dotProduct t y.val x }
  have inj : Function.Injective Φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y eq
    apply Subtype.ext
    funext j
    have step : y.val ⬝ᵥ (Pi.single j 1 : T → K) = 0 :=
      LinearMap.congr_fun eq _
    simpa [dotProduct,Pi.single_apply] using step
  have sub : Φ.range ≤ A.dualAnnihilator := by
    rintro _ ⟨y,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    have inside : A ≤ LinearMap.ker (Φ y) := by
      rw [show A = span K X from rfl,span_le]
      intro x hx
      apply LinearMap.mem_ker.mpr
      change y.val ⬝ᵥ x = 0
      have hy : y.val ∈ span K Y := y.property
      generalize y.val = z at hy ⊢
      induction hy using Submodule.span_induction with
      | mem z hz => exact zero x hx z hz
      | zero => exact zero_dotProduct _
      | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
      | smul t a _ ha => rw [smul_dotProduct,ha,smul_zero]
    exact fun x hx => LinearMap.mem_ker.mp (inside hx)
  have bound := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at bound
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  rw [Module.finrank_pi] at dim
  exact (Nat.add_le_add_left bound _).trans_eq dim

def Split (d : Ends E Bool) (o : Input E w) (F : Table E K w) : Prop :=
  ∃ f g, F = piece d o f g

def firstSet (S : Finset I) (c d : Ends E Bool) (o : Input E w)
    (u : I → Table E K w) : Set (↥S → K) :=
  {x | Split d o (fun z => mix S x u (splice c z o))}

def secondSet (S : Finset I) (c d : Ends E Bool) (o : Input E w)
    (v : I → Table E K w) : Set (↥S → K) :=
  {y | Split d o (fun z => mix S y v (splice c o z))}

end Shear
open Shear Module Submodule

theorem Preferred.split_dim (h : Preferred cost m o a u v)
    (S : Finset I) (c d : Ends E Bool) (wc : m ≤ crossings c) (wd : m ≤ crossings d)
    (same : ∀ i ∈ S, a i = c) (less : cost d < cost c) :
    finrank K (span K (firstSet S c d o u)) +
      finrank K (span K (secondSet S c d o v)) ≤ S.card := by
  rw [← Fintype.card_coe]
  apply Shear.pair_dim
  rintro x ⟨f,g,ex⟩ y ⟨p,q,ey⟩
  apply h.transfer_pair S c d wc wd same less (fun _ => true) x y
    (fun z => f z * p z) (fun z => g z * q z)
  have eq : block S c o u v (Matrix.vecMulVec x y) =
      piece d o (fun z => f z * p z) (fun z => g z * q z) := by
    rw [dyad_eq]
    funext z
    change mix S x u (splice c z o) * mix S y v (splice c o z) = _
    have l : mix S x u (splice c z o) = piece d o f g z := congrFun ex z
    have r : mix S y v (splice c o z) = piece d o p q z := congrFun ey z
    rw [l,r]
    unfold piece
    ring
  rw [eq,sub_self]
  exact Submodule.zero_mem _

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
