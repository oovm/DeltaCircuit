module

public import DeltaCircuit.JointSamples
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Price only the response directions that survive after subtracting a
permitted linear correction. The selected representatives are actual samples. -/

@[expose] public noncomputable section
namespace DeltaCircuit.JointResponse
variable {K V B : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype B]

def residualRank (W : Submodule K V) (f : B → V) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range (W.mkQ ∘ f)))

theorem residual_samples (W : Submodule K V) (f : B → V) :
    ∃ b : Fin (residualRank W f) → B, Function.Injective b ∧
      ∀ z : V, W.mkQ z ∈ Submodule.span K (Set.range (W.mkQ ∘ f)) →
        ∃ c : Fin (residualRank W f) → K, z - ∑ t, c t • f (b t) ∈ W := by
  classical
  obtain ⟨J,a,inj,eq,ind⟩ := exists_linearIndependent' K (W.mkQ ∘ f)
  let := Fintype.ofInjective a inj
  have card : residualRank W f = Fintype.card J := by
    unfold residualRank
    rw [← eq,finrank_span_eq_card ind]
  rw [card]
  let e := (Fintype.equivFin J).symm
  refine ⟨a ∘ e,inj.comp e.injective,?_⟩
  intro z hz
  rw [← eq] at hz
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hz
  refine ⟨c ∘ e,(Submodule.Quotient.eq W).mp ?_⟩
  change W.mkQ z = W.mkQ _
  rw [map_sum]
  simp only [map_smul,Function.comp_apply]
  exact ((Equiv.sum_comp e (fun t => c t • W.mkQ (f (a t)))).trans hc).symm

theorem residual_sum (W : Submodule K V) (f : B → V) :
    ∃ (b : Fin (residualRank W f) → B) (c : Fin (residualRank W f) → K) (w : V),
      w ∈ W ∧ (∑ i, f i) = w + ∑ t, c t • f (b t) := by
  obtain ⟨b,_,ok⟩ := residual_samples W f
  have mem : W.mkQ (∑ i, f i) ∈ Submodule.span K (Set.range (W.mkQ ∘ f)) := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,h⟩ := ok _ mem
  exact ⟨b,c,_,h,(sub_add_cancel _ _).symm⟩

theorem residualRank_le (W : Submodule K V) (f : B → V) :
    residualRank W f ≤ Fintype.card B := by
  obtain ⟨b,inj,_⟩ := residual_samples W f
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective b inj

end DeltaCircuit.JointResponse
