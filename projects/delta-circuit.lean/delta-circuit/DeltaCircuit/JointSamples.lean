module

public import DeltaCircuit.JointResponse
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A single set of observations suffices for all linear readouts.
Its size is controlled by the response space rather than the observation space. -/

@[expose] public noncomputable section
namespace DeltaCircuit.JointResponse
variable {K I V B : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I] [Fintype B] [Module.Finite K V]
  {F : B → I → V} {x : V}

omit [DecidableEq I] in
theorem common_samples (K : Type*) [Field K] [Module K V] [Module.Finite K V]
    (F : B → I → V) :
    ∃ n ≤ Fintype.card I * Module.finrank K V, ∃ b : Fin n → B,
      Function.Injective b ∧ ∀ z ∈ Submodule.span K (Set.range F),
        ∃ c : Fin n → K, ∑ t, c t • F (b t) = z := by
  classical
  obtain ⟨J,a,inj,eq,ind⟩ := exists_linearIndependent' K F
  let := Fintype.ofInjective a inj
  let e := (Fintype.equivFin J).symm
  have le := ind.fintype_card_le_finrank
  rw [Module.finrank_pi_fintype] at le
  refine ⟨Fintype.card J,by simpa using le,a ∘ e,inj.comp e.injective,?_⟩
  intro z hz
  rw [← eq] at hz
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hz
  exact ⟨c ∘ e,(Equiv.sum_comp e (fun t => c t • F (a t))).trans hc⟩

theorem common_readouts (h : ∀ j, Reads K F x j) :
    ∃ n ≤ Fintype.card I * Module.finrank K V, ∃ b : Fin n → B,
      Function.Injective b ∧ ∀ j : I, ∃ c : Fin n → K,
        ∀ i, ∑ t, c t • F (b t) i = if i = j then x else 0 := by
  obtain ⟨n,le,b,inj,span⟩ := common_samples K F
  refine ⟨n,le,b,inj,?_⟩
  intro j
  obtain ⟨c,eq⟩ := span _ (h j)
  refine ⟨c,?_⟩
  intro i
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply] using congrFun eq i

end DeltaCircuit.JointResponse
