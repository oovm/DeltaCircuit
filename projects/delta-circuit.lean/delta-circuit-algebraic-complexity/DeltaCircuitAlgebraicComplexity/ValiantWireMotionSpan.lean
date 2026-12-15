import DeltaCircuitAlgebraicComplexity.ValiantWireMotionRival

/-! A first-end line lies in the span of nonparallel competitors
selected by the contraction at the other end of the very same wire. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

theorem separate {b : Fin w → K} (W : Submodule K (Fin w → K)) (out : b ∉ W) :
    ∃ d : Fin w → K, (∑ t, d t * b t) = 1 ∧ ∀ y ∈ W, (∑ t, d t * y t) = 0 := by
  obtain ⟨φ,ne,kill⟩ := Submodule.exists_le_ker_of_notMem out
  let ψ := (φ b)⁻¹ • φ
  let d (t : Fin w) := ψ (Pi.single t 1)
  have acts (y : Fin w → K) : (∑ t, d t * y t) = ψ y := by
    have expansion : (∑ t, y t • (Pi.single t (1 : K) : Fin w → K)) = y := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = ∑ t, ψ (y t • (Pi.single t (1 : K) : Fin w → K)) := by
        exact sum_congr rfl fun t _ => by rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum,expansion]
  refine ⟨d,(acts b).trans (inv_mul_cancel₀ ne),fun y hy => ?_⟩
  rw [acts]
  simp [ψ,LinearMap.mem_ker.mp (kill hy)]

def sources (a : I → Ends E Bool) (o : Input E w) (u v : I → Table E K w)
    (i : I) (e : E) (b : Fin w → K) : Set (Fin w → K) :=
  {x | ∃ j, Rival a o u v i e b j ∧
    ∃ z, fibre false e (piece (a j) o (u j) (v j)) z = x}

end Motion
open Motion

theorem Preferred.rival_span (h : Preferred penalty m o a u v) (i : I) (e : E)
    (back : e ∈ backwards (a i)) {b : Fin w → K}
    (line : along e b (piece (a i) o (u i) (v i))) :
    b ∈ Submodule.span K (sources a o u v i e b) := by
  by_contra out
  obtain ⟨d,norm,kill⟩ := Motion.separate _ out
  obtain ⟨j,rival,z,nz⟩ := h.rival i e back line norm
  exact nz (kill _ (Submodule.subset_span
    (show fibre false e (piece (a j) o (u j) (v j)) z ∈ sources a o u v i e b from
      ⟨j,rival,z,rfl⟩)))

theorem Preferred.rival_at (h : Preferred penalty m o a u v) (i : I) (e : E)
    (back : e ∈ backwards (a i)) {b : Fin w → K}
    (line : along e b (piece (a i) o (u i) (v i))) (t : Fin w) (nz : b t ≠ 0) :
    ∃ j, Rival a o u v i e b j ∧
      ∃ z, fibre false e (piece (a j) o (u j) (v j)) z t ≠ 0 := by
  by_contra! no
  have sub : Submodule.span K (sources a o u v i e b) ≤
      LinearMap.ker (LinearMap.proj t : (Fin w → K) →ₗ[K] K) := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rival,z,rfl⟩
    exact LinearMap.mem_ker.mpr (no j rival z)
  exact nz (LinearMap.mem_ker.mp (sub (h.rival_span i e back line)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
