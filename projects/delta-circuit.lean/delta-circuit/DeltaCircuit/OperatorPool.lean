module

public import DeltaCircuit.OperatorSamples

/-! One linear correction may be followed by a whole family of reusable
operators. Charge the latter once before taking the next quotient. -/

@[expose] public noncomputable section
namespace DeltaCircuit.JointResponse
variable {K U V B T : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [Fintype B] [Fintype T]

def poolMap (G : T → U →ₗ[K] V) : (T → U) →ₗ[K] V where
  toFun m := ∑ t, G t (m t)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

def pool (W : Submodule K V) (G : T → U →ₗ[K] V) : Submodule K V :=
  W ⊔ LinearMap.range (poolMap G)

theorem mem_pool (W : Submodule K V) (G : T → U →ₗ[K] V) (x : V) :
    x ∈ pool W G ↔ ∃ m : T → U, x - ∑ t, G t (m t) ∈ W := by
  constructor
  · intro h
    obtain ⟨w,hw,_,⟨m,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨m,by change w + poolMap G m - poolMap G m ∈ W; simpa⟩
  · rintro ⟨m,hm⟩
    exact Submodule.mem_sup.mpr ⟨_,hm,_,⟨m,rfl⟩,sub_add_cancel _ _⟩

theorem pool_hit (W : Submodule K V) (G : T → U →ₗ[K] V) (t : T) (m : U) :
    G t m ∈ pool W G := by
  classical
  refine (mem_pool ..).mpr ⟨fun a => if a = t then m else 0,?_⟩
  simp [apply_ite]

theorem operatorRank_le (W : Submodule K V) (G : T → U →ₗ[K] V) :
    operatorRank W G ≤ Fintype.card T := by
  obtain ⟨a,inj,_⟩ := collect_operators W G
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a inj

theorem collect_pool (W : Submodule K V) (G : T → U →ₗ[K] V) (v : B → V) (x : V)
    (diff : x - ∑ b, v b ∈ pool W G) :
    ∃ (a : Fin (operatorRank W G) → T) (m : Fin (operatorRank W G) → U)
      (b : Fin (residualRank (pool W G) v) → B) (c : Fin (residualRank (pool W G) v) → K),
      x - ((∑ t, G (a t) (m t)) + ∑ t, c t • v (b t)) ∈ W := by
  obtain ⟨b,c,w,hw,h⟩ := residual_sum (pool W G) v
  have hh := (pool W G).add_mem diff hw
  rw [h,add_comm w,← sub_sub,sub_add_cancel] at hh
  obtain ⟨u,hu⟩ := (mem_pool ..).mp hh
  obtain ⟨a,_,reduce⟩ := collect_operators W G
  obtain ⟨m,hm⟩ := reduce u
  refine ⟨a,m,b,c,?_⟩
  have step := W.add_mem hu hm
  rw [sub_add_sub_cancel] at step
  rw [add_comm,← sub_sub]
  exact step

end DeltaCircuit.JointResponse
