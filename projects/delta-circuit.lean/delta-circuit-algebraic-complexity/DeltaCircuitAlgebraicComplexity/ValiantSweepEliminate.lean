import DeltaCircuitAlgebraicComplexity.ValiantSweepUnfillableFormula

/-! One actual nonzero entry removes a separated product.  Both
the pivot and the deleted index are chosen from the given table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {X Y K : Type} [Field K] {F : X → Y → K} {r : ℕ}

def pivotRest (F : X → Y → K) (a : X) (b : Y) (x : X) (y : Y) :=
  F x y - F x b * ((F a b)⁻¹ * F a y)

theorem pivot_drop (cost : Separated F r) (a : X) (b : Y) (nz : F a b ≠ 0) :
    ∃ s, s < r ∧ Separated (pivotRest F a b) s := by
  obtain ⟨I,inst,u,v,card,eq⟩ := cost
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero ((eq a b) ▸ nz :
    ∑ i, u i a * v i b ≠ 0)
  have up : u p a ≠ 0 := left_ne_zero_of_mul hp
  let S := (univ : Finset I).erase p
  let U := fun i x => u i x - (u p x * (u p a)⁻¹) * u i a
  let V := fun i y => v i y - v i b * ((F a b)⁻¹ * F a y)
  have rows (x y) : ∑ i, u i x * V i y = pivotRest F a b x y := by
    simp only [V,pivotRest,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,← eq]
  have vanish (y) : pivotRest F a b a y = 0 := by
    rw [pivotRest,← mul_assoc,mul_inv_cancel₀ nz,one_mul,sub_self]
  have kill (x) : U p x = 0 := by
    rw [show U p x = u p x - u p x * (u p a)⁻¹ * u p a from rfl,
      mul_assoc,inv_mul_cancel₀ up,mul_one,sub_self]
  refine ⟨S.card,?_,↥S,inferInstance,fun i => U i.val,fun i => V i.val,Fintype.card_coe S,?_⟩
  · rw [← card,← card_univ]
    exact card_lt_card (erase_ssubset (mem_univ p))
  intro x y
  rw [sum_coe_sort S (fun i => U i x * V i y)]
  unfold S
  have back := sum_erase_add univ (fun i => U i x * V i y) (mem_univ p)
  rw [kill,zero_mul,add_zero] at back
  rw [back]
  simp only [U,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,rows,vanish,mul_zero,sub_zero]

def masked (L : X → Prop) (T : Y → Prop) (F : X → Y → K) (x : X) (y : Y) : K :=
  if L x ∧ T y then F x y else 0

theorem masked_cost (L : X → Prop) (T : Y → Prop) (cost : Separated F r) :
    Separated (masked L T F) r := by
  have one := Separated.single (fun x => if L x then (1 : K) else 0)
    (fun y => if T y then (1 : K) else 0)
  have val : masked L T F = fun x y =>
      ((if L x then (1 : K) else 0) * (if T y then (1 : K) else 0)) * F x y := by
    funext x y
    by_cases l : L x <;> by_cases t : T y <;> simp [masked,l,t]
  rw [val]
  simpa only [one_mul] using one.mul cost

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
