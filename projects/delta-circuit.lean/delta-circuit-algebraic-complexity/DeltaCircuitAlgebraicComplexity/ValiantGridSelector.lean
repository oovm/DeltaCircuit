import DeltaCircuitAlgebraicComplexity.ValiantGridGlobalTag

/-! A common stock is used only once. A global selector controls the
local decoder at every site and sums the outputs over both labels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal
variable {d : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {x : Format (Arena d) K} {f g : Tensor (Arena d) A K}

def allBit (d : ℕ) (K : Type) [Field K] := tag K (fun _ : Arena d => True)

theorem tag_weight {I : Type} [Fintype I] [DecidableEq I] (v : (I → Bool) → K) :
    (∑ a, array K (share false (fun _ : I => True)) a * v a) =
      v (fun _ => false) + v (fun _ => true) := by
  classical
  simp only [array,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rw [Fintype.sum_bool,add_comm]
  have same (r : Bool) : share false (fun _ : I => True) r = fun _ => r := by
    funext i
    simp [share]
  rw [same,same]

omit [Fintype B] in
theorem select_action {I : Type} [Fintype I] [DecidableEq I]
    (x : Tensor I A K) (L : Bool → I → A → B → K) :
    action (tensor (array K (share false (fun _ : I => True))) x)
      (fun i s b => L s.1 i s.2 b) = action x (L false) + action x (L true) := by
  classical
  funext y
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => A)
  rw [action,← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  change (∑ a : I → Bool, ∑ z : I → A,
    array K (share false (fun _ : I => True)) a * x z *
      ∏ i, L (a i) i (z i) (y i)) = _
  simp only [mul_assoc,← Finset.mul_sum]
  exact tag_weight (fun a : I → Bool => ∑ z : I → A, x z * ∏ i, L (a i) i (z i) (y i))

theorem Locally.select (a : Locally x (box f)) (b : Locally x (box g)) :
    Locally ((allBit d K).pair x) (box (f+g)) := by
  let := x.finite
  change Restricts x.data f at a
  change Restricts x.data g at b
  obtain ⟨L,rfl⟩ := a
  obtain ⟨R,rfl⟩ := b
  let choose (i : Bool) := if i then R else L
  exact ⟨_,select_action x.data choose⟩

theorem Locally.zero_image (x : Format (Arena d) K) (A : Type) [Fintype A] :
    Locally x (box (0 : Tensor (Arena d) A K)) := by
  let := x.finite
  change Restricts x.data (0 : Tensor (Arena d) A K)
  refine ⟨fun _ _ _ => 0,?_⟩
  funext y
  simp [action]

def selectTree (x : Format (Arena d) K) : ℕ → Format (Arena d) K
  | 0 => x
  | n+1 => (allBit d K).pair (selectTree x n)

theorem Locally.select_sum (x : Format (Arena d) K) (n : ℕ)
    (l : List (Tensor (Arena d) A K)) (len : l.length ≤ 2^n)
    (localize : ∀ f ∈ l, Locally x (box f)) :
    Locally (selectTree x n) (box l.sum) := by
  induction n generalizing l with
  | zero =>
    rw [selectTree]
    match l with
    | [] => exact .zero_image x A
    | [a] => rw [List.sum_singleton]; exact localize a (by simp)
    | a :: b :: l => simp at len
  | succ n ih =>
    rw [pow_succ] at len
    have left := ih (l.take (2^n)) (by rw [List.length_take]; omega)
      (fun f h => localize f (List.mem_of_mem_take h))
    have right := ih (l.drop (2^n)) (by rw [List.length_drop]; omega)
      (fun f h => localize f (List.mem_of_mem_drop h))
    rw [selectTree,← List.take_append_drop (2^n) l,List.sum_append]
    exact left.select right

theorem Single.select_tree {p q : ℝ} (h : Single 1 x p) (t : Single 1 (allBit d K) q)
    (n : ℕ) : Single 1 (selectTree x n) (q^n*p) := by
  induction n with
  | zero => rw [selectTree,pow_zero,one_mul]; exact h
  | succ n ih => rw [selectTree,pow_succ',mul_assoc]; exact t.pair ih

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
