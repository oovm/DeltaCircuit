import DeltaCircuitAlgebraicComplexity.ValiantWireMotionJoint
import DeltaCircuitAlgebraicComplexity.ValiantWireTwoState

/-! Recover a line from actual matrix-vector products on competing
cuts. Apply this to the two-state example even when the ambient
alphabet is much larger than two. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

def responses (a : I → Ends E Bool) (o : Input E w) (u v : I → Table E K w)
    (i : I) (e : E) (b : Fin w → K) : Set (Fin w → K) :=
  {x | ∃ j, Rival a o u v i e b j ∧
    ∃ z, contracted e b (piece (a j) o (u j) (v j)) z = x}

theorem recover_sources (i : I) (e : E) (b : Fin w → K) :
    Submodule.span K (sources a o u v i e b) ≤ Submodule.span K (responses a o u v i e b) := by
  rw [Submodule.span_le]
  rintro _ ⟨j,rival,x,rfl⟩
  obtain ⟨y,live⟩ := rival.2.2.2
  let F := piece (a j) o (u j) (v j)
  let k := ∑ t, b t * fibre true e F y t
  let z := joinAt (a j) e x y
  let r := F (joinAt (a j) e y x)
  have eq : (k⁻¹ * r) • contracted e b F z = fibre false e F x := by
    funext t
    have identity : contracted e b F z t * r = fibre false e F x t * k :=
      join_contraction rival.2.1 b x y t
    change k⁻¹ * r * contracted e b F z t = _
    rw [mul_assoc,mul_comm r,identity,mul_comm (fibre false e F x t),
      ← mul_assoc,inv_mul_cancel₀ (show k ≠ 0 from live),one_mul]
  rw [← eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (show contracted e b F z ∈ responses a o u v i e b from ⟨j,rival,z,rfl⟩))

theorem two_state_line {c : Ends E Bool} {r e : E} (root : c.1 r = false)
    (back : e ∈ backwards c) (b : Bool ↪ Fin w) :
    along e (fun _ => (1 : K)) (TwoState.common K c r b) := by
  have diff : r ≠ e := by
    intro eq
    subst r
    exact Bool.false_ne_true (root.symm.trans (mem_filter.mp back).2.1)
  intro z
  exact ⟨TwoState.common K c r b z,fun t => by
    simp only [TwoState.common,edit,Bool.false_eq_true,↓reduceIte,Function.update_of_ne diff,one_mul]⟩

end Motion
open Motion

theorem Preferred.response_span (h : Preferred penalty m o a u v) (i : I) (e : E)
    (back : e ∈ backwards (a i)) {b : Fin w → K}
    (line : along e b (piece (a i) o (u i) (v i))) :
    b ∈ Submodule.span K (responses a o u v i e b) :=
  recover_sources i e b (h.rival_span i e back line)

theorem Preferred.two_state_cover (h : Preferred penalty m o a u v) (i : I)
    {r : E} (root : (a i).1 r = false) (b : Bool ↪ Fin w)
    (eq : piece (a i) o (u i) (v i) = TwoState.common K (a i) r b)
    (e : E) (back : e ∈ backwards (a i)) (t : Fin w) :
    ∃ j, Rival a o u v i e (fun _ => 1) j ∧
      ∃ z, contracted e (fun _ => 1) (piece (a j) o (u j) (v j)) z t ≠ 0 := by
  have line : along e (fun _ => 1) (piece (a i) o (u i) (v i)) := by
    rw [eq]
    exact two_state_line root back b
  by_contra! no
  have sub : Submodule.span K (responses a o u v i e (fun _ => 1)) ≤
      LinearMap.ker (LinearMap.proj t : (Fin w → K) →ₗ[K] K) := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rival,z,rfl⟩
    exact LinearMap.mem_ker.mpr (no j rival z)
  exact one_ne_zero (LinearMap.mem_ker.mp (sub (h.response_span i e back line)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
