import DeltaCircuitAlgebraicComplexity.ValiantGridLiveBudget

/-! Only one decoder matrix varies. Its whole image can be absorbed by
an existing branch without buying any new signals. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]

omit [Fintype B] in
theorem vary_action (x : Tensor (Arena d) A K) (L : Arena d → A → B → K)
    (s : Arena d) (M : A → B → K) (y : Arena d → B) :
    action x (Function.update L s M) y =
      ∑ a, x a * (M (a s) (y s) *
        ∏ i ∈ Finset.univ.erase s, L i (a i) (y i)) := by
  unfold action
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),Function.update_self]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

def varyMap (x : Tensor (Arena d) A K) (L : Arena d → A → B → K) (s : Arena d) :
    (A → B → K) →ₗ[K] Tensor (Arena d) B K where
  toFun M := action x (Function.update L s M)
  map_add' M N := by
    funext y
    simp only [Pi.add_apply,vary_action,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' c M := by
    funext y
    simp only [Pi.smul_apply,vary_action,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

def FreeSpace (z : Format (Arena d) K) (W : Submodule K (Tensor (Arena d) B K)) : Prop :=
  ∀ u ∈ W, Locally z (box u)

theorem decoder_space (x : Tensor (Arena d) A K) (L : Arena d → A → B → K)
    (s : Arena d) :
    FreeSpace (box x) (LinearMap.range (varyMap x L s)) ∧
      action x L ∈ LinearMap.range (varyMap x L s) := by
  constructor
  · rintro _ ⟨M,rfl⟩
    exact ⟨Function.update L s M,rfl⟩
  · refine ⟨L s,?_⟩
    change action x (Function.update L s (L s)) = _
    rw [Function.update_eq_self]

theorem Locally.free_space {z : Format (Arena d) K} {u : Tensor (Arena d) B K}
    (loc : Locally z (box u)) (s : Arena d) :
    ∃ W : Submodule K (Tensor (Arena d) B K), FreeSpace z W ∧ u ∈ W ∧
      ∃ L : Arena d → z.alphabet → B → K,
        let := z.finite
        action z.data L = u ∧ W = LinearMap.range (varyMap z.data L s) := by
  let := z.finite
  change Restricts z.data u at loc
  obtain ⟨L,rfl⟩ := loc
  obtain ⟨free,mem⟩ := decoder_space z.data L s
  exact ⟨_,free,mem,L,rfl,rfl⟩

theorem Locally.scale {z : Format (Arena d) K} {u : Tensor (Arena d) B K}
    (loc : Locally z (box u)) (c : K) : Locally z (box (c • u)) := by
  obtain ⟨W,free,mem,_⟩ := loc.free_space (.inl (0,0))
  exact free _ (W.smul_mem c mem)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
