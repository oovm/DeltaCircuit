import DeltaCircuitAlgebraicComplexity.ValiantForwardCriterion

/-! Local decoding commutes with ordinary addition and composes into
one family of matrices without changing the sites or the field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
variable {I A B C K : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B]

theorem action_compose (x : Tensor I A K) (L : I → A → B → K) (M : I → B → C → K) :
    action (action x L) M = action x (fun i a c => ∑ b, L i a b * M i b c) := by
  funext z
  unfold action
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem Restricts.then_map {x : Tensor I A K} {y : Tensor I B K} {z : Tensor I C K}
    (h : Restricts x y) (g : Restricts y z) : Restricts x z := by
  obtain ⟨L,rfl⟩ := h
  obtain ⟨M,rfl⟩ := g
  exact ⟨_, (action_compose x L M).symm⟩

theorem action_add (x y : Tensor I A K) (L : I → A → C → K) :
    action (x+y) L = action x L + action y L := by
  funext z
  simp [action,add_mul,Finset.sum_add_distrib]

theorem action_zero (L : I → A → C → K) : action 0 L = 0 := by
  funext z
  simp [action]

theorem Restricts.right {x : Tensor I A K} {y : Tensor I C K} (h : Restricts x y)
    (z : Tensor I B K) : Restricts (tensor x z) (tensor y z) := by
  classical
  obtain ⟨L,rfl⟩ := h
  have eq := action_pair x z L (fun _ a b => if a = b then 1 else 0)
  rw [Idle.identity_action] at eq
  exact ⟨_,eq⟩

omit [Fintype A] in
theorem atom_from_unit [Nonempty I] (b : I → A) (k : K) :
    Restricts (fun _ : I → Unit => (1 : K)) (atom b k) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty I›
  refine ⟨fun i _ a => if b i = a then (if i = j then k else 1) else 0, ?_⟩
  funext y
  simp [action, Fintype.prod_ite_zero, atom, funext_iff]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
