import DeltaCircuitAlgebraicComplexity.ValiantWireDefectRank

/-! A transfer on a cheaper cut may depend on both coefficient
vectors. Even the chosen outside partners may vary from pair to pair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Matrix

theorem Preferred.transfer_pair (h : Preferred cost m o a u v)
    (S : Finset I) (c d : Ends E Bool) (wc : m ≤ crossings c) (wd : m ≤ crossings d)
    (same : ∀ i ∈ S, a i = c) (less : cost d < cost c)
    (side : I → Bool) (x y : ↥S → K) (f g : Table E K w)
    (mem : block S c o u v (vecMulVec x y) - piece d o f g ∈ outside S o a u v side) :
    y ⬝ᵥ x = 0 := by
  by_contra nz
  let t := (y ⬝ᵥ x)⁻¹
  let W := outside S o a u v side ⊔ LinearMap.range (slot d o f)
  have inside : block S c o u v (vecMulVec x y) ∈ W := by
    have fg : piece d o f g ∈ LinearMap.range (slot d o f) := ⟨g,rfl⟩
    simpa only [sub_add_cancel] using
      W.add_mem (Submodule.mem_sup_left mem) (Submodule.mem_sup_right fg)
  have unit := h.one_more_unit S c wc same side (t • vecMulVec x y)
    (slot_room (o := o) _ c d wd less f _ (by rw [map_smul]; exact W.smul_mem t inside))
  have fix : (t • vecMulVec x y) *ᵥ x = x := by
    rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
    funext j
    change (y ⬝ᵥ x)⁻¹ * (x j * (y ⬝ᵥ x)) = x j
    rw [mul_comm (x j),← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have zero : x = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr unit
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,fix,sub_self,Matrix.mulVec_zero]
  exact nz (by rw [zero,dotProduct_zero])

namespace Shear

def mix (S : Finset I) (x : ↥S → K) (u : I → Table E K w) :=
  ∑ i : ↥S, x i • u i.val

omit [Fintype E] [Fintype I] in
theorem dyad_eq (S : Finset I) (c : Ends E Bool) (o : Input E w)
    (u v : I → Table E K w) (x y : ↥S → K) :
    block S c o u v (vecMulVec x y) = piece c o (mix S x u) (mix S y v) := by
  funext z
  change (∑ i : ↥S, ∑ j : ↥S, (vecMulVec x y) i j • piece c o (u i) (v j)) z = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vecMulVec_apply,piece,mix]
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

end Shear
end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
