import DeltaCircuitAlgebraicComplexity.ValiantTensorSeed

/-! Every finite tensor has a uniform cost relative to an arbitrary
background, including backgrounds whose entries all vanish. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Seed

variable {I K A B : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] (S : Seed I K)

theorem raw_zero (z : Format I K) (A : Type) [Fintype A] :
    S.raw z (box (0 : Tensor I A K)) = 0 := by
  let := z.finite
  have h : tensor z.data (0 : Tensor I A K) = 0 := by
    funext v
    simp [tensor]
  change S.val (box (tensor z.data (0 : Tensor I A K))) = 0
  rw [h, S.zero]

theorem raw_mono (z : Format I K) {x : Tensor I A K} {y : Tensor I B K}
    (h : Restricts x y) : S.raw z (box y) ≤ S.raw z (box x) := by
  let := z.finite
  exact S.mono (x := tensor z.data x) (y := tensor z.data y) (h.left z.data)

theorem raw_add (z : Format I K) (x y : Tensor I A K) :
    S.raw z (box (x + y)) ≤ S.raw z (box x) + S.raw z (box y) := by
  let := z.finite
  have h : tensor z.data (x+y) = tensor z.data x + tensor z.data y := by
    funext v
    simp [tensor, mul_add]
  change S.val (box (tensor z.data (x+y))) ≤ _
  rw [h]
  exact S.add _ _

theorem sum_le {J : Type} (s : Finset J) (x : J → Tensor I A K) :
    S.val (box (∑ i ∈ s, x i)) ≤ ∑ i ∈ s, S.val (box (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (S.add _ _).trans (add_le_add_right ih _)

variable [Nonempty I]

theorem raw_lower (z : Format I K) {x : Tensor I A K} (hx : x ≠ 0) :
    S.val z ≤ S.raw z (box x) :=
  (S.raw_unit z).symm.le.trans (S.raw_mono z (extract_unit (Classical.arbitrary I) x hx))

theorem raw_upper (z : Format I K) (x : Tensor I A K) :
    S.raw z (box x) ≤ Fintype.card (I → A) * S.val z := by
  let := z.finite
  change S.val (box (tensor z.data x)) ≤ _
  rw [sum_atoms]
  refine (S.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I → A, S.val z :=
      Finset.sum_le_sum fun b _ => S.mono (attach_atom z.data b (x b))
    _ = _ := by simp

theorem nonneg (x : Format I K) : 0 ≤ S.val x := by
  let := x.finite
  by_cases hx : x.data = 0
  · change 0 ≤ S.val (box x.data)
    rw [hx, S.zero]
  exact zero_le_one.trans (S.unit.symm.le.trans
    (S.mono (extract_unit (Classical.arbitrary I) x.data hx)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Seed
