import DeltaCircuitAlgebraicComplexity.ValiantWireMinimum

/-! A private test is normalized on the full target and kills every
allowed replacement of every other term, not only their original values. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def partners (o : Input E w) (a : I → Ends E Bool) (u v : I → Table E K w)
    (S : Finset I) (side : I → Bool) : (I → Table E K w) →ₗ[K] Table E K w where
  toFun f := ∑ j ∈ S, replace (a j) o (u j) (v j) (side j) (f j)
  map_add' f g := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    funext z
    cases side j <;> simp [replace,piece,mul_add,add_mul]
  map_smul' c f := by
    simp only [RingHom.id_apply,smul_sum]
    refine sum_congr rfl fun j _ => ?_
    funext z
    cases side j <;> simp [replace,piece,mul_left_comm,mul_assoc]

structure Private (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) (i : I) (side : I → Bool)
    (φ : Table E K w →ₗ[K] K) : Prop where
  norm : φ (agree K) = 1
  kill : ∀ j, j ≠ i → ∀ f, φ (replace (a j) o (u j) (v j) (side j) f) = 0

theorem Least.private_test (h : Least m o a u v) (i : I) (side : I → Bool) :
    ∃ φ, Private o a u v i side φ := by
  let S := (univ : Finset I).erase i
  let P := partners o a u v S side
  have out : (agree K) ∉ LinearMap.range P := by
    rintro ⟨f,eq⟩
    have full := h.full S side f (fun z => by
      simpa only [P,partners,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply] using congrFun eq.symm z)
    exact notMem_erase i univ (show i ∈ S from full.symm ▸ mem_univ _)
  obtain ⟨ψ,ne,ker⟩ := Submodule.exists_le_ker_of_notMem out
  refine ⟨(ψ (agree K))⁻¹ • ψ,inv_mul_cancel₀ ne,fun j hj f => ?_⟩
  have mem : replace (a j) o (u j) (v j) (side j) f ∈ LinearMap.range P := by
    refine ⟨Pi.single j f,?_⟩
    change ∑ k ∈ S, replace (a k) o (u k) (v k) (side k) ((Pi.single j f : I → Table E K w) k) = _
    rw [sum_eq_single_of_mem j (show j ∈ S from mem_erase.mpr ⟨hj,mem_univ _⟩)]
    · rw [Pi.single_eq_same]
    · intro k _ ne'
      funext z
      cases side k <;> simp [replace,piece,Pi.single_eq_of_ne ne']
  simp [LinearMap.mem_ker.mp (ker mem)]

omit [Fintype E] [Fintype I] in
theorem Private.other {i : I} {side : I → Bool} {φ : Table E K w →ₗ[K] K}
    (t : Private o a u v i side φ) (j : I) (ne : j ≠ i) :
    φ (piece (a j) o (u j) (v j)) = 0 := by
  cases e : side j
  · simpa only [replace,e,Bool.false_eq_true,↓reduceIte] using t.kill j ne (v j)
  · simpa only [replace,e,↓reduceIte] using t.kill j ne (u j)

theorem Least.detect (h : Least m o a u v) {i : I} {side : I → Bool}
    {φ : Table E K w →ₗ[K] K} (t : Private o a u v i side φ) :
    φ (piece (a i) o (u i) (v i)) = 1 := by
  have eq : (agree K) = ∑ j, piece (a j) o (u j) (v j) := by
    funext z
    rw [Finset.sum_apply,h.total]
  have val := t.norm
  rw [eq,map_sum,sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => t.other j hj)] at val
  exact val

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
