import DeltaCircuitAlgebraicComplexity.ValiantChainAddresses
import DeltaCircuitAlgebraicComplexity.ValiantWeightObstruction
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
An additive test preserving the diagonal partitions alternating words
into few classes. Every class still demands an entire identity matrix.
Only rows with an actual erroneous coefficient are discarded.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Address
open MvPolynomial Finset Matrix

variable {K : Type} [Field K] {n W : ℕ}

abbrev Check (K : Type) [Field K] (n W : ℕ) :=
  WeightFilter.Test (squareEntry K n) (n+2) W

def table (q : MvPolynomial (Vars n) K) : Matrix (Index n) (Index n) K :=
  Matrix.of fun x y => q.coeff (addr x y)

def color (T : Check K n W) (x : Index n) : ℕ :=
  Finsupp.weight T.weight (addr x (fun _ => 0))

theorem color_le (T : Check K n W) (x : Index n) : color T x ≤ (n+2)*W := by
  simpa only [degree, color] using WeightFilter.bound _ T.bound (addr x (fun _ => 0))

theorem same_color (T : Check K n W) (x y : Index n) :
    Finsupp.weight T.weight (addr x y) = T.level ↔ color T x = color T y := by
  classical
  have diag := T.valid _ (degree y y) (by simp [read])
  have add := congrArg (Finsupp.weight T.weight) (switch x y y (fun _ => 0))
  rw [map_add, map_add, diag] at add
  unfold color
  omega

private theorem clean_rank {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X K)
    (c : X → ℕ) (L : ℕ) (hc : ∀ x, c x < L) (good : Finset X)
    (ok : ∀ x ∈ good, ∀ y, c x = c y → M x y = (if x = y then 1 else 0)) :
    good.card ≤ L*M.rank := by
  classical
  have size (i : ℕ) : (good.filter fun x => c x = i).card ≤ M.rank := by
    let S := good.filter fun x => c x = i
    have iden : M.submatrix (fun x : S => x.val) (fun y : S => y.val) = 1 := by
      ext x y
      obtain ⟨mem,hx⟩ := mem_filter.mp x.property
      have hy := (mem_filter.mp y.property).2
      rw [submatrix_apply, ok _ mem _ (hx.trans hy.symm), Matrix.one_apply]
      simp only [Subtype.val_inj]
    have h := rank_submatrix_le M (fun x : S => x.val) (fun y : S => y.val)
    rw [iden, rank_one, Fintype.card_coe] at h
    exact h
  have image : Set.MapsTo c good (range L) := fun x _ => mem_range.mpr (hc x)
  rw [card_eq_sum_card_fiberwise image]
  exact (sum_le_sum fun i _ => size i).trans (by simp)

theorem rank_errors (T : Check K n W) (q : MvPolynomial (Vars n) K) :
    (n+1)^(n+1) ≤ ((n+2)*W+1)*(table q).rank + (T.errors q).card := by
  classical
  let bad := (univ : Finset (Index n)).filter fun x =>
    ∃ y, color T x = color T y ∧ q.coeff (addr x y) ≠ (squareEntry K n).coeff (addr x y)
  have err : bad.card ≤ (T.errors q).card := by
    have fail (x : bad) := (mem_filter.mp x.property).2
    choose y same wrong using fail
    rw [← Fintype.card_coe bad, ← Fintype.card_coe (T.errors q)]
    apply Fintype.card_le_of_injective
      (fun x : bad => (⟨addr x.val (y x), mem_filter.mpr
        ⟨(Repair.mem_errors _).mpr ⟨degree _ _,wrong x⟩,(same_color _ _ _).mpr (same x)⟩⟩ :
          ↥(T.errors q)))
    intro x z eq
    have pair := injective (n := n) (a₁ := (x.val,y x)) (a₂ := (z.val,y z))
      (congrArg Subtype.val eq)
    exact Subtype.ext (congrArg Prod.fst pair)
  have clean : (univ \ bad).card ≤ ((n+2)*W+1)*(table q).rank := by
    refine clean_rank _ (color T) _ (fun x => Nat.lt_succ_of_le (color_le T x)) _ ?_
    intro x hx y same
    rw [← read K]
    exact not_ne_iff.mp fun ne => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨mem_univ _,y,same,ne⟩)
  have total := card_sdiff_add_card_eq_card (subset_univ bad)
  rw [card_univ, show Fintype.card (Index n) = (n+1)^(n+1) by
    simp [Index,Word]] at total
  exact total ▸ (Nat.add_le_add clean err)

/-- The leaf-optimal positive formula has rank at most one on every
alternating table, so a weight filter alone leaves many false positives. -/
theorem rectangle_errors (T : Check K n W) :
    (n+1)^(n+1) ≤ (n+2)*W+1 + (T.errors (rectangle K (liveSet n) (slots n))).card := by
  have tr : table (rectangle K (liveSet n) (slots n)) =
      vecMulVec (fun _ : Index n => (1 : K)) (fun _ => 1) := by
    ext x y
    simp [table, rectangle_read, vecMulVec]
  have h := rank_errors T (rectangle K (liveSet n) (slots n))
  rw [tr] at h
  apply h.trans
  apply Nat.add_le_add_right
  have r := rank_vecMulVec_le (fun _ : Index n => (1 : K)) (fun _ : Index n => 1)
  simpa using Nat.mul_le_mul_left ((n+2)*W+1) r

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Address
