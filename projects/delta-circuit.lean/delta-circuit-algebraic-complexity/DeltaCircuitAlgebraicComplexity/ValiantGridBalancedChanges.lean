import DeltaCircuitAlgebraicComplexity.ValiantGridEndpointIndependence

/-! Changes with a common parameter sum to zero. Subtracting the pivot
parameter then deletes an entire branch even when changes were chosen separately. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A U : Type} [Field K] [Fintype A]
  [AddCommGroup U] [Module K U] {B : ℝ}
  {f : Fin k → Tensor (Arena d) A K}

theorem Essential.balanced_changes (ess : Essential B f)
    (a : Fin k → Tensor (Arena d) A K)
    (Z : Fin k → U →ₗ[K] Tensor (Arena d) A K)
    (R : Module.End K (Tensor (Arena d) A K))
    (restore : R (∑ i, a i) = ∑ i, f i)
    (balance : ∀ u, ∑ i, Z i u = 0)
    (cost : ∀ i (t : K) u, Within 1 B (R (t • a i + Z i u)))
    (c : Fin k → K) (v : Fin k → U)
    (rel : ∑ i, c i • a i = ∑ i, Z i (v i)) : ∀ i, c i = 0 := by
  intro j
  by_contra nz
  let g (i : Fin k) := (1 - (c j)⁻¹ * c i) • a i + Z i ((c j)⁻¹ • (v i - v j))
  have sum : ∑ i, g i = ∑ i, a i := by
    simp only [g,sub_smul,one_smul,mul_smul,map_smul,map_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.smul_sum,balance,rel,sub_zero,sub_add_cancel]
  have gone : g j = 0 := by simp [g,nz]
  have cap (i) : Within 1 B (R (g i)) := cost i _ _
  have fewer := within_sum cap le_rfl (Finset.univ.erase j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),gone,map_zero,sub_zero,← map_sum,sum,
    restore] at fewer
  exact ess Finset.univ _ (Finset.card_erase_lt_of_mem (Finset.mem_univ j)) fewer

theorem Essential.independent_mod_changes (ess : Essential B f)
    (a : Fin k → Tensor (Arena d) A K)
    (Z : Fin k → U →ₗ[K] Tensor (Arena d) A K)
    (R : Module.End K (Tensor (Arena d) A K))
    (restore : R (∑ i, a i) = ∑ i, f i)
    (balance : ∀ u, ∑ i, Z i u = 0)
    (cost : ∀ i (t : K) u, Within 1 B (R (t • a i + Z i u))) :
    LinearIndependent K ((LinearMap.range (JointResponse.poolMap Z)).mkQ ∘ a) := by
  let W := LinearMap.range (JointResponse.poolMap Z)
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have mem : (∑ i, c i • a i) ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ _ = 0
    rw [map_sum]
    simpa only [Function.comp_apply,map_smul] using h
  obtain ⟨v,hv⟩ := mem
  exact ess.balanced_changes a Z R restore balance cost c v hv.symm

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
