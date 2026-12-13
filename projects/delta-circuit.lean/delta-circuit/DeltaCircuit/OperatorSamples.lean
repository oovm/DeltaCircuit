module

public import DeltaCircuit.ResidualSamples

/-! When each observation admits a freely variable input, collect the
linear operators before evaluating them. Only their action modulo W matters. -/

@[expose] public noncomputable section
namespace DeltaCircuit.JointResponse
variable {K U V B T : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [Fintype B] [Fintype T]

def operatorRank (W : Submodule K V) (F : B → U →ₗ[K] V) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range fun b => W.mkQ.comp (F b)))

theorem collect_span (W : Submodule K V) (F : B → U →ₗ[K] V)
    (G : T → U →ₗ[K] V)
    (cover : ∀ b, W.mkQ.comp (F b) ∈ Submodule.span K (Set.range fun t => W.mkQ.comp (G t)))
    (u : B → U) :
    ∃ m : T → U, (∑ b, F b (u b)) - ∑ t, G t (m t) ∈ W := by
  classical
  choose c hc using fun b => (Submodule.mem_span_range_iff_exists_fun K).mp (cover b)
  refine ⟨fun t => ∑ b, c b t • u b,(Submodule.Quotient.eq W).mp ?_⟩
  change W.mkQ _ = W.mkQ _
  simp only [map_sum,map_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset T))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply] using
    (congrArg (fun L => L (u b)) (hc b)).symm

theorem collect_operators (W : Submodule K V) (F : B → U →ₗ[K] V) :
    ∃ a : Fin (operatorRank W F) → B, Function.Injective a ∧
      ∀ u : B → U, ∃ m : Fin (operatorRank W F) → U,
        (∑ b, F b (u b)) - ∑ t, F (a t) (m t) ∈ W := by
  classical
  obtain ⟨J,z,inj,eq,ind⟩ := exists_linearIndependent' K (fun b => W.mkQ.comp (F b))
  let := Fintype.ofInjective z inj
  have card : operatorRank W F = Fintype.card J := by
    unfold operatorRank
    rw [← eq,finrank_span_eq_card ind]
  rw [card]
  let e := (Fintype.equivFin J).symm
  refine ⟨z ∘ e,inj.comp e.injective,fun u => collect_span W F (F ∘ z ∘ e) ?_ u⟩
  intro b
  have h : W.mkQ.comp (F b) ∈ Submodule.span K (Set.range fun b => W.mkQ.comp (F b)) :=
    Submodule.subset_span ⟨b,rfl⟩
  rw [← eq] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨j,rfl⟩
  exact ⟨e.symm j,by simp⟩

end DeltaCircuit.JointResponse
