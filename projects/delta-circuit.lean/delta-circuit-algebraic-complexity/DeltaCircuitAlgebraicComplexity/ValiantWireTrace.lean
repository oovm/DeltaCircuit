import DeltaCircuitAlgebraicComplexity.ValiantWirePencil

/-! Over an algebraically closed field, a direction absorbed by outside
terms has trace zero. Minimality here is taken in that same field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Matrix
open scoped Classical

variable {K E I X : Type} [Field K] [Fintype X] [Fintype I] [Fintype E] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem pencil_root [DecidableEq X] {M : Matrix X X K} (unit : ∀ t : K, IsUnit (1 - t • M))
    {x : K} (root : x ∈ M.charpoly.roots) : x = 0 := by
  have bad := spectrum.mem_iff.mp (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp root))
  by_contra hx
  apply bad
  have eq : algebraMap K (Matrix X X K) x - M =
      algebraMap K (Matrix X X K) x * (1 - x⁻¹ • M) := by
    rw [mul_sub,mul_one,← Algebra.smul_def,smul_smul,mul_inv_cancel₀ hx,one_smul]
  rw [eq]
  exact ((isUnit_iff_ne_zero.mpr hx).map (algebraMap K (Matrix X X K))).mul (unit _)

theorem pencil_trace [DecidableEq X] [IsAlgClosed K] {M : Matrix X X K}
    (unit : ∀ t : K, IsUnit (1 - t • M)) : M.trace = 0 := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  have zero (s : Multiset K) (all : ∀ x ∈ s, x = 0) : s.sum = 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.sum_cons,all x (by simp),zero_add]
      exact ih fun y hy => all y (Multiset.mem_cons_of_mem hy)
  exact zero _ fun _ root => pencil_root unit root

theorem Least.absorbed_trace [IsAlgClosed K] (h : Least m o a u v) (S : Finset I)
    (c : Ends E Bool) (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c)
    (side : I → Bool) {M : Matrix (↥S) (↥S) K}
    (mem : block S c o u v M ∈ outside S o a u v side) : M.trace = 0 :=
  pencil_trace (h.pencil S c wide same side mem)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
