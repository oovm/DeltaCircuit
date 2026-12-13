import DeltaCircuitAlgebraicComplexity.ValiantGridMismatchQuotient

/-! A local matrix chooses a separate linear combination for every output
row. Pooling such matrices gives exactly the common span of input rows. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

def legRow (s : Arena d) (a : A) :
    Tensor (Arena d) A K →ₗ[K] Tensor (Arena d) A K where
  toFun g y := g (Function.update y s a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def jointRows (s : Arena d) (g : Fin k → Tensor (Arena d) A K) :=
  Submodule.span K (Set.range fun t : Fin k × A => legRow s t.2 (g t.1))

theorem legMap_apply (s : Arena d) (g : Tensor (Arena d) A K) (M : A → A → K)
    (y : Arena d → A) :
    legMap s g M y = ∑ a, M a (y s) * g (Function.update y s a) := by
  classical
  let L (_ : Arena d) (a b : A) : K := if a = b then 1 else 0
  let h (v : Arena d → A) :=
    g v * (M (v s) (y s) * ∏ i ∈ Finset.univ.erase s, L i (v i) (y i))
  change action g (Function.update L s M) y = _
  rw [vary_action]
  change (∑ v, h v) = _
  have split (v : Arena d → A) : h v = ∑ a, if v s = a then h v else 0 := by simp
  rw [Finset.sum_congr rfl (fun v _ => split v),Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (Function.update y s a)]
  · have one : (∏ i ∈ Finset.univ.erase s, L i (Function.update y s a i) (y i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [L,Function.update_of_ne (Finset.mem_erase.mp hi).1]
    simp [h,one,mul_comm]
  · intro v _ ne
    split
    · rename_i eq
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      have is : i ≠ s := by rintro rfl; simp [eq] at hi
      rw [Function.update_of_ne is] at hi
      unfold h
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨is,Finset.mem_univ _⟩)
        (by simp [L,hi]),mul_zero,mul_zero]
    · rfl
  · simp

theorem mem_leg_pool (s : Arena d) (g : Fin k → Tensor (Arena d) A K)
    (v : Tensor (Arena d) A K) :
    v ∈ LinearMap.range (JointResponse.poolMap (fun i => legMap s (g i))) ↔
      ∀ a, legRow s a v ∈ jointRows s g := by
  classical
  constructor
  · rintro ⟨M,rfl⟩ a
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨fun t => M t.1 t.2 a,?_⟩
    funext y
    change (∑ t : Fin k × A, M t.1 t.2 a • legRow s t.2 (g t.1)) y =
      (∑ i, legMap s (g i) (M i)) (Function.update y s a)
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      legMap_apply,Function.update_self,Function.update_idem]
    rfl
  · intro all
    choose c eq using fun a => (Submodule.mem_span_range_iff_exists_fun K).mp (all a)
    refine ⟨fun i a b => c b (i,a),?_⟩
    funext y
    have h := congrFun (eq (y s)) y
    change (∑ i, legMap s (g i) (fun a b => c b (i,a))) y = v y
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      legMap_apply,legRow,LinearMap.coe_mk,AddHom.coe_mk,Function.update_eq_self] at h ⊢
    exact h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
