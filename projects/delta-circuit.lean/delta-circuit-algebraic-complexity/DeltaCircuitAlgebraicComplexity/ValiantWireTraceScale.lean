import DeltaCircuitAlgebraicComplexity.ValiantWireAllTraces
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Move only the budget to the algebraic closure, then minimize anew.
The two original simulations still run over the base field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K L E : Type} [Field K] [Field L] [Fintype E] {m w b : ℕ}

theorem transfer (f : K →+* L) (h : WireSum K E m w b) (o : Input E w) :
    WireSum L E m w b := by
  obtain ⟨I,fi,a,u,v,le,wide,eq⟩ := (products_iff o).mpr h
  apply (products_iff o).mp
  refine ⟨I,fi,a,fun i => f ∘ u i,fun i => f ∘ v i,le,wide,fun z => ?_⟩
  have t := congrArg f (eq z)
  rw [map_sum] at t
  by_cases q : z.1 = z.2 <;> simpa [agree,q] using t

/-- The entire trace test is imposed on a single decomposition. No
claim is made that an optimum is unchanged by scalar extension. -/
def TraceBudget (L E : Type) [Field L] [Fintype E] (m w b : ℕ) (o : Input E w) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → Ends E Bool) (u v : I → Table E L w),
    Fintype.card I ≤ b ∧ Least m o a u v ∧
    ∀ p : Ends E Bool → L, ∃ φ : Table E L w →ₗ[L] L,
      (∀ i j, a i = a j → φ (piece (a i) o (u i) (v j)) = if i = j then p (a i) else 0) ∧
      φ (agree L) = ∑ i, p (a i)

theorem trace_budget [IsAlgClosed L] (f : K →+* L) (h : WireSum K E m w b) (o : Input E w) :
    TraceBudget L E m w b o := by
  obtain ⟨I,fi,a,u,v,le,opt⟩ := choose_minimum (transfer f h o) o
  exact ⟨I,fi,a,u,v,le,opt,opt.weighted_test⟩

theorem trace_iff [IsAlgClosed L] (o : Input E w) :
    TraceBudget L E m w b o ↔ WireSum L E m w b := by
  constructor
  · rintro ⟨I,fi,a,u,v,le,opt,_⟩
    exact (products_iff o).mp ⟨I,fi,a,u,v,le,opt.wide,opt.total⟩
  · exact fun h => trace_budget (RingHom.id L) h o

theorem trace_first_two (K : Type) [Field K]
    (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧
      ∃ o : Input (Fin (wireCount m)) w, ∀ b < w^(8*k+1),
        ¬ TraceBudget (AlgebraicClosure K) (Fin (wireCount m)) m w b o) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,w,t,fit,o,no⟩ := hard N
  refine ⟨k,hk,m,w,t,fit,?_⟩
  rintro ⟨b,small,sum⟩
  exact no b small (trace_budget (algebraMap K (AlgebraicClosure K)) sum o)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
