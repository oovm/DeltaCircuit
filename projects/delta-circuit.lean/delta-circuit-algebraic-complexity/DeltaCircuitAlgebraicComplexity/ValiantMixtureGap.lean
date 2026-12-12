import DeltaCircuitAlgebraicComplexity.ValiantDisjointBlocks

/-! An ordinary sum, without any numerical direct-sum axiom, detects
a mixture of incompatible binary prices. The two inputs can have
arbitrarily unequal support sizes in the same alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Blocks
open Terminal
variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]

def rate (P : Cost I K) (S : I → Prop) : ℝ := P.val (array K (share false S))

def Decomposes (P : Cost I K) (Q : J → Cost I K) : Prop :=
  ∀ (w : ℕ) (f : Tensor I (Fin (2^w)) K), P.val f = ∑ j, (Q j).val f

variable {P : Cost I K} {Q : J → Cost I K} {S T : I → Prop}

omit [Nonempty I] in
theorem Decomposes.rate_eq (rep : Decomposes P Q) (hs : ∃ i, S i) :
    rate P S = ∑ j, rate (Q j) S := by
  have h := rep 1 (array K (share 0 S))
  simp only [Cost.share_bits _ hs, Nat.cast_one, one_mul] at h
  exact h

theorem Decomposes.gap (rep : Decomposes P Q) (hs : ∃ i, S i) (ht : ∃ i, T i)
    (binary : ∀ j, rate (Q j) S = 0 ∨ rate (Q j) S = rate (Q j) T) (n : ℕ) :
    ∃ x y : Tensor I (Fin (2^(2*n+1))) K, x ≠ 0 ∧ y ≠ 0 ∧ x + y ≠ 0 ∧
      P.val x = 2*n*rate P S ∧ P.val y = n*rate P T ∧
      n*(rate P S + rate P T) ≤ P.val (x+y) := by
  obtain ⟨u,v,sep⟩ := split_width n
  let a := array K (share (0 : Fin (2^(2*n))) S)
  let b := array K (share (0 : Fin (2^n)) T)
  have ha : a ≠ 0 := Cut.share_ne K _ hs
  have hb : b ≠ 0 := Cut.share_ne K _ ht
  have left (R : Cost I K) : R.val a = 2*n*rate R S := by
    unfold a
    rw [R.share_bits hs]
    push_cast
    rfl
  have right (R : Cost I K) : R.val b = n*rate R T := R.share_bits ht _ _
  refine ⟨put u a, put v b, put_ne u ha, put_ne v hb, sum_ne sep ha b,
    (price P u a).trans (left P), (price P v b).trans (right P), ?_⟩
  rw [rep _ _, rep.rate_eq hs, rep.rate_eq ht, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (max_price (Q j) sep a b)
  rw [left, right]
  rcases binary j with z | same
  · rw [z, zero_add]
    exact le_max_right _ _
  · rw [same, show (n:ℝ) * (rate (Q j) T + rate (Q j) T) = 2*n*rate (Q j) T by ring]
    exact le_max_left _ _

theorem Decomposes.rigid (rep : Decomposes P Q) (hs : ∃ i, S i) (ht : ∃ i, T i)
    (binary : ∀ j, rate (Q j) S = 0 ∨ rate (Q j) S = rate (Q j) T)
    {B : ℝ} (add : ∀ w : ℕ, BinaryBound (fun x : Tensor I (Fin (2^w)) K => P.val x) B) :
    rate P S = 0 ∨ rate P S = rate P T := by
  have le : rate P S ≤ rate P T := by
    rw [rep.rate_eq hs, rep.rate_eq ht]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases binary j with z | same
    · rw [z]; exact (Q j).nonneg _
    · exact same.le
  by_contra! bad
  have pos : 0 < rate P S := lt_of_le_of_ne (P.nonneg _) (Ne.symm bad.1)
  have diff := sub_pos.mpr (lt_of_le_of_ne le bad.2)
  have small := lt_min pos diff
  obtain ⟨n,hn⟩ := exists_nat_gt (B / min (rate P S) (rate P T - rate P S))
  have bound := (div_lt_iff₀ small).mp hn
  obtain ⟨x,y,hx,hy,hxy,l,r,both⟩ := rep.gap hs ht binary n
  have h := both.trans (add _ x y hx hy hxy)
  dsimp only at h
  rw [l,r] at h
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  rcases le_total (2*n*rate P S) (n*rate P T) with hle | hle
  · rw [max_eq_right hle] at h
    linarith only [h, bound.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hn')]
  · rw [max_eq_left hle] at h
    linarith only [h, bound.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hn')]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Blocks
