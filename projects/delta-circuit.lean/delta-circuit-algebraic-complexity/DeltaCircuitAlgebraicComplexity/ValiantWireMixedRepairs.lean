import DeltaCircuitAlgebraicComplexity.ValiantWireRepairFlag

/-! Products of arbitrary linear combinations of the absorbable dyads.
The combinations need not be dyads themselves. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Matrix Submodule Module
open scoped Classical

variable {K X E I : Type} [Field K] [Fintype X] [DecidableEq X]
  [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def simplePart (D : Submodule K (Matrix X X K)) : Submodule K (Matrix X X K) :=
  span K {M | M ∈ D ∧ ∃ x y, M = vecMulVec x y}

omit [DecidableEq X] in
theorem simple_action (D : Submodule K (Matrix X X K)) (W : Submodule K (X → K))
    {M : Matrix X X K} (mem : M ∈ simplePart D) {z : X → K} (hz : z ∈ W) :
    M *ᵥ z ∈ descend D W := by
  unfold simplePart at mem
  induction mem using Submodule.span_induction with
  | mem A h =>
    obtain ⟨inside,x,y,rfl⟩ := h
    rw [vecMulVec_mulVec]
    by_cases nz : y ⬝ᵥ z = 0
    · simp [nz]
    · have hx : x ∈ descend D W := subset_span (s := reached D W) ⟨y,inside,z,hz,nz⟩
      convert (descend D W).smul_mem (y ⬝ᵥ z) hx using 1
      funext i
      exact mul_comm _ _
  | zero => simp
  | add A B _ _ ha hb =>
    rw [Matrix.add_mulVec]
    exact (descend D W).add_mem ha hb
  | smul c A _ ha =>
    rw [Matrix.smul_mulVec]
    exact (descend D W).smul_mem c ha

theorem word_action (D : Submodule K (Matrix X X K)) (L : List (Matrix X X K))
    (mem : ∀ M ∈ L, M ∈ simplePart D) (z : X → K) :
    L.prod *ᵥ z ∈ repairFlag D L.length := by
  induction L with
  | nil => exact mem_top
  | cons A L ih =>
    rw [List.prod_cons,← Matrix.mulVec_mulVec]
    exact simple_action D _ (mem A (List.mem_cons_self ..))
      (ih (fun B h => mem B (List.mem_cons_of_mem _ h)))

theorem word_zero (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) (L : List (Matrix X X K))
    (mem : ∀ M ∈ L, M ∈ simplePart D) (long : Fintype.card X ≤ L.length) :
    L.prod = 0 := by
  have bot : repairFlag D L.length = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    exact Nat.eq_zero_of_le_zero ((flag_dim D unit _).trans (Nat.sub_eq_zero_of_le long).le)
  ext i j
  have v := word_action D L mem (Pi.single j 1)
  rw [bot,Matrix.mulVec_single_one] at v
  have z : L.prod.col j = 0 := v
  exact congrFun z i

/-- All factors refer to one original decomposition, one cut group
and the same choices of fixed outside partners. -/
theorem Least.mixed_zero (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    (L : List (Matrix (↥S) (↥S) K))
    (mem : ∀ M ∈ L, M ∈ simplePart (repairs S c o a u v side))
    (long : S.card ≤ L.length) : L.prod = 0 :=
  word_zero _ (h.repair_unit S c wide same side) L mem (by simpa using long)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
