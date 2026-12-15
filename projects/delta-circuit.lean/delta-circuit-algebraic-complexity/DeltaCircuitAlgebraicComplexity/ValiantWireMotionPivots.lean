import DeltaCircuitAlgebraicComplexity.ValiantWireMotionCover

/-! A family of cheaper replacement directions is independent even
modulo all outside partners. No order or distinct wires are needed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Motion

omit [Fintype E] in
theorem outside_partner {S : Finset I} {i : I} (hi : i ∉ S) (side : I → Bool) :
    LinearMap.range (partner (a i) o (u i) (v i) (side i)) ≤ outside S o a u v side := by
  rintro _ ⟨f,rfl⟩
  refine ⟨Pi.single i f,?_⟩
  change (∑ j ∈ univ \ S, replace (a j) o (u j) (v j) (side j)
    ((Pi.single i f : I → Table E K w) j)) = _
  rw [sum_eq_single_of_mem i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)]
  · rw [Pi.single_eq_same]; rfl
  · intro j _ ne
    funext z
    cases h : side j <;> simp [replace,piece,h,Pi.single_eq_of_ne ne]

omit [Fintype E] in
theorem outside_shrink {S T : Finset I} (sub : T ⊆ S) (side : I → Bool) :
    outside S o a u v side ≤ outside T o a u v side := by
  rintro _ ⟨f,rfl⟩
  change (∑ j ∈ univ \ S, replace (a j) o (u j) (v j) (side j) (f j)) ∈ _
  exact Submodule.sum_mem _ fun i hi =>
    outside_partner (fun ht => (mem_sdiff.mp hi).2 (sub ht)) side ⟨f i,rfl⟩

theorem Preferred.pivot_ne (h : Preferred cost m o a u v) (i : I) (side : I → Bool)
    (d : Ends E Bool) (wd : m ≤ crossings d) (less : cost d < cost (a i))
    (D : Table E K w) (low : cutRank d (piece (a i) o (u i) (v i) + D) ≤ 1) :
    D ∉ outside {i} o a u v side := by
  intro mem
  have gap := h.toLeast.gap_mem {i} (a i) (by simp) side
  rw [block_one,sum_singleton] at gap
  have strict := h.strict_residual {i} side (Submodule.sub_mem _ gap mem) d wd
    (by simpa using less)
  have iden : agree K - (agree K - piece (a i) o (u i) (v i) - D) = piece (a i) o (u i) (v i) + D := by abel
  rw [card_singleton,iden] at strict
  exact strict.not_ge low

theorem Preferred.pivots (h : Preferred cost m o a u v) (S : Finset I) (side : I → Bool)
    (d : ↥S → Ends E Bool) (D : ↥S → Table E K w)
    (wide : ∀ i, m ≤ crossings (d i)) (less : ∀ i, cost (d i) < cost (a i))
    (localMove : ∀ i : ↥S, D i ∈ LinearMap.range (partner (a i) o (u i) (v i) (side i)))
    (low : ∀ i : ↥S, cutRank (d i) (piece (a i) o (u i) (v i) + D i) ≤ 1) :
    LinearIndependent K (fun i => (outside S o a u v side).mkQ (D i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro x eq i
  have mem : (∑ j, x j • D j) ∈ outside S o a u v side := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (outside S o a u v side).mkQ _ = 0
    simpa only [map_sum,map_smul] using eq
  have hit := outside_shrink (singleton_subset_iff.mpr i.property) side mem
  have rest : (∑ j ∈ univ.erase i, x j • D j) ∈ outside {i.val} o a u v side := by
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    exact outside_partner (fun q => (mem_erase.mp hj).1
      (Subtype.ext (mem_singleton.mp q))) side (localMove j)
  have single := Submodule.sub_mem _ hit rest
  rw [← sum_erase_add _ _ (mem_univ i),add_sub_cancel_left] at single
  by_contra ne
  apply h.pivot_ne i side (d i) (wide i) (less i) (D i) (low i)
  simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul] using
    Submodule.smul_mem _ (x i)⁻¹ single

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
