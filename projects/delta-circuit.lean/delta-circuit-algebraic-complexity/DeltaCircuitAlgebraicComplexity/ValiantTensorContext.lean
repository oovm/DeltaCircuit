import DeltaCircuitAlgebraicComplexity.ValiantProjectiveSlice

/-! Tensoring a local map with an identity is local. The cost of
adjoining a finite tensor to any context is bounded by the number
of its entries: attach each weighted basis vector separately. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
variable {I K A B C : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] [Fintype C]

omit [Fintype C] in
theorem action_pair {D : Type} (x : Tensor I A K) (y : Tensor I B K)
    (L : I → A → C → K) (R : I → B → D → K) :
    action (tensor x y) (fun i v w => L i v.1 w.1 * R i v.2 w.2) =
      tensor (action x L) (action y R) := by
  funext z
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)
  simp only [action, tensor]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

omit [Fintype C] in
theorem Restricts.left (z : Tensor I A K) {x : Tensor I B K} {y : Tensor I C K}
    (h : Restricts x y) : Restricts (tensor z x) (tensor z y) := by
  classical
  obtain ⟨R,rfl⟩ := h
  have eq := action_pair z x (fun _ a b => if a = b then 1 else 0) R
  rw [Idle.identity_action] at eq
  exact ⟨_,eq⟩

open scoped Classical in
def atom (b : I → B) (k : K) : Tensor I B K := fun v => if b = v then k else 0

omit [Fintype B] in
theorem attach_atom [Nonempty I] (z : Tensor I A K) (b : I → B) (k : K) :
    Restricts z (tensor z (atom b k)) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty I›
  refine ⟨fun i a w => if (a,b i) = w then (if i = j then k else 1) else 0, ?_⟩
  funext y
  unfold action tensor atom
  rw [Finset.sum_eq_single (fun i => (y i).1)]
  · rw [Fintype.prod_ite_zero]
    simp [Prod.ext_iff, funext_iff]
  · intro x _ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ?_, mul_zero]
    exact ite_eq_right fun h => hi (congrArg Prod.fst h)
  · simp

omit [Fintype A] in
theorem sum_atoms (z : Tensor I A K) (x : Tensor I B K) :
    tensor z x = ∑ b, tensor z (atom b (x b)) := by
  classical
  funext y
  rw [Finset.sum_apply]
  simp [tensor, atom]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
