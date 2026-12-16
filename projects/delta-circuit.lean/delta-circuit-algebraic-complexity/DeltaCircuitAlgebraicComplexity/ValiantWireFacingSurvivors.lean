import DeltaCircuitAlgebraicComplexity.ValiantWireFacingBilling

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w m : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem one_factor (c : Ends E Bool) (o : Input E w) (u v : Table E K w) :
    cutRank c (piece c o u v) ≤ 1 := by
  refine cutRank_le ⟨Unit,inferInstance,(fun _ x => u (splice c x o)),
    (fun _ y => v (splice c o y)),by simp,?_⟩
  intro x y
  simp [piece,splice_left,splice_right]

theorem portion_bottom (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty) :
    ∃ p z, BottomHit (portion S o a u v) p z := by
  apply bottom_exists
  obtain ⟨i,hi⟩ := ne
  have lb := h.residual S _ (h.portion_gap S) (a i) (h.wide i)
  rw [sub_sub_cancel] at lb
  intro eq
  rw [eq] at lb
  have zero : cutRank (a i) (0 : Table E K w) ≤ 0 := cutRank_le Separated.zero
  exact (not_lt_of_ge (lb.trans zero)) (card_pos.mpr ⟨i,hi⟩)

/-- Keep only original factors not annihilated by this particular common test. -/
def survivors (S : Finset I) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) (p : Press E K w) (z : Input E w) : Finset I :=
  (univ \ S).filter fun i => p.run (piece (a i) o (u i) (v i)) ∘ sampleBits z ≠ 0

theorem survivor_bound (h : Least m o a u v) (S : Finset I)
    {p : Press E K w} {z : Input E w} (hit : BottomHit (portion S o a u v) p z)
    (L : Finset E) (proper : L ⊂ mismatch z) (s : E → Bool) (rev : I → Bool)
    {d : ℕ} (save : ∀ i ∈ survivors S o a u v p z,
      (d : ℤ) ≤ ∑ e ∈ L, signAt (orient s (a i)) (rev i) e) :
    2^d ≤ (survivors S o a u v p z).card := by
  let G := fun i => piece (a i) o (u i) (v i)
  let R := fun i => cutRank (a i) (p.run (G i) ∘ sampleBits z)
  let T := survivors S o a u v p z
  have tot : portion S o a u v + ∑ i ∈ univ \ S, G i = agree K := by
    rw [add_comm,portion]
    change (∑ i ∈ univ \ S, G i) + ∑ i ∈ S, G i = _
    rw [sum_sdiff (subset_univ S)]
    funext x
    rw [Finset.sum_apply,h.total]
  have bound : 2^L.card ≤ ∑ i ∈ T, R i * 2 ^ leaks L (orient s (a i)) (rev i) := by
    refine (hit.billing tot L proper s a rev).trans_eq (sum_subset
      (show T ⊆ univ \ S from filter_subset _ _) ?_).symm
    intro i hi out
    have zero : p.run (G i) ∘ sampleBits z = 0 := by
      by_contra nz
      exact out (mem_filter.mpr ⟨hi,nz⟩)
    have r : R i = 0 := by
      unfold R
      rw [zero]
      exact Nat.eq_zero_of_le_zero (cutRank_le Separated.zero)
    change R i * 2 ^ leaks L (orient s (a i)) (rev i) = 0
    rw [r,zero_mul]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^L.card by positivity)
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [mul_sum,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have one : R i ≤ 1 := (sample_rank z p (a i) (G i)).trans (one_factor _ _ _ _)
  have bal := sign_sum L (orient s (a i)) (rev i)
  have pos := save i hi
  refine (Nat.mul_le_mul_left (2^d) (Nat.mul_le_mul_right _ one)).trans ?_
  rw [one_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
