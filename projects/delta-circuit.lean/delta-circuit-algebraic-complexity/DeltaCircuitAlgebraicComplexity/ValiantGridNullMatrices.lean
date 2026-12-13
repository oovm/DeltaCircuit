import DeltaCircuitAlgebraicComplexity.ValiantGridBalancedChanges

/-! The null matrices are determined by the total, not by its individual
summands. Each branch can choose a different matrix from this same kernel. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

open scoped Classical in
def legMap (s : Arena d) (g : Tensor (Arena d) A K) :
    (A → A → K) →ₗ[K] Tensor (Arena d) A K :=
  varyMap g (fun _ a b => if a = b then 1 else 0) s

theorem legMap_sum (s : Arena d) (g : Fin k → Tensor (Arena d) A K) (M : A → A → K) :
    legMap s (∑ a, g a) M = ∑ a, legMap s (g a) M := by
  classical
  funext y
  simp only [legMap,varyMap,LinearMap.coe_mk,AddHom.coe_mk,action,Finset.sum_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem legMap_local (s : Arena d) (g : Tensor (Arena d) A K) (t : K) (M : A → A → K) :
    Locally (box g) (box (t • g + legMap s g M)) := by
  classical
  let L (_ : Arena d) (a b : A) : K := if a = b then 1 else 0
  obtain ⟨free,mem⟩ := decoder_space g L s
  have eq : action g L = g := Idle.identity_action g
  rw [eq] at mem
  let W := LinearMap.range (varyMap g L s)
  exact free _ (W.add_mem (W.smul_mem t mem) ⟨M,rfl⟩)

theorem Within.mirror_local {g : Tensor (Arena d) A K} (h : Within 1 p x)
    (bit : Single 1 (allBit d K) q) (pay : q*p ≤ B) (F : Arena d → A → A)
    (loc : Locally (box x) (box g)) : Within 1 B (mirrorAdd F g) := by
  obtain ⟨z,t,buy,le,m⟩ := h
  have a := m.comp loc
  have s := a.select (a.comp (evaluate_local F g))
  obtain ⟨u,b,im⟩ := (bit.pair (show Single 1 z t from ⟨_,buy,.id _⟩)).image s
  exact ⟨u,_,b,(mul_le_mul_of_nonneg_left le bit.pos.le).trans pay,im⟩

def nullLeg (s : Arena d) (y g : Tensor (Arena d) A K) :=
  (legMap s g).comp (LinearMap.ker (legMap s y)).subtype

theorem Essential.null_independent (ess : Essential B f) (w : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (pay : q*p ≤ B) (F : Arena d → A → A)
    (g : Fin k → Tensor (Arena d) A K) (s : Arena d)
    (loc : ∀ a, Locally (box (f a)) (box (g a)))
    (restore : mirrorAdd F (∑ a, g a) = ∑ a, f a) :
    let Z := fun a => nullLeg s (∑ i, g i) (g a)
    LinearIndependent K ((LinearMap.range (JointResponse.poolMap Z)).mkQ ∘ g) := by
  let Z := fun a => nullLeg s (∑ i, g i) (g a)
  apply ess.independent_mod_changes g Z (mirrorAdd F) restore
  · intro M
    change ∑ a, legMap s (g a) M.val = 0
    rw [← legMap_sum]
    exact LinearMap.mem_ker.mp M.property
  · intro i t M
    exact (w i).mirror_local bit pay F ((loc i).comp (legMap_local s (g i) t M.val))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
