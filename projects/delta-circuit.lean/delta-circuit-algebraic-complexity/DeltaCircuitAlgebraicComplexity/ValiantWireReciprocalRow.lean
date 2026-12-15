import DeltaCircuitAlgebraicComplexity.ValiantWireDistinctProfiles

/-! Clear all denominators before choosing the alphabet. One row then
witnesses the load bound simultaneously at every integer threshold. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w q : ℕ}
  {a : I → Ends E Bool} {o : Ends E (Fin w)}

namespace Digits

def denominator (E : Type) [Fintype E] := Nat.factorial (Fintype.card (Ends E Bool))

theorem denominator_pos (E : Type) [Fintype E] : 0 < denominator E :=
  Nat.factorial_pos _

def reciprocalWeight (a : I → Ends E Bool) (e : E) :=
  denominator E / loadAt (representatives a) e

theorem divides (a : I → Ends E Bool) (e : E)
    (pos : 0 < loadAt (representatives a) e) :
    loadAt (representatives a) e ∣ denominator E := by
  have inj : Function.Injective (representatives a) := by
    intro s t eq
    exact Subtype.ext ((represents s).symm.trans ((congrArg signature eq).trans (represents t)))
  exact Nat.dvd_factorial pos ((card_le_univ _).trans (Fintype.card_le_of_injective _ inj))

theorem crossing_pos (a : I → Ends E Bool) (i : I) (e : E)
    (h : (a i).1 e ≠ (a i).2 e) : 0 < loadAt (representatives a) e := by
  obtain ⟨s,matchSide⟩ := covers_patterns a (fun _ => 1) i
  obtain ⟨r,eq⟩ := matchSide false
  have step := congrArg (fun z : ℤ => z ^ 2) (eq e one_ne_zero)
  simp only [square_at] at step
  rw [if_pos h] at step
  apply card_pos.mpr
  refine ⟨s,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro same
  simp [same] at step

theorem scale_weight (a : I → Ends E Bool) (i : I) (e : E)
    (h : (a i).1 e ≠ (a i).2 e) :
    reciprocalWeight a e * loadAt (representatives a) e = denominator E :=
  Nat.div_mul_cancel (divides a e (crossing_pos a i e h))

theorem all_levels {p : ℕ} {i : I} (small : budgetAt (reciprocalWeight a) (a i) ≤ denominator E * p)
    (L : ℕ) : crossings (a i) ≤ L*p + crowded L a i := by
  have cost : budgetAt (light L (representatives a)) (a i) * denominator E ≤
      budgetAt (reciprocalWeight a) (a i) * L := by
    simp only [budgetAt,sum_mul]
    apply sum_le_sum
    intro e _
    by_cases h : (a i).1 e ≠ (a i).2 e
    · rw [if_pos h,if_pos h]
      unfold light
      split
      next le =>
        rw [one_mul]
        exact (scale_weight a i e h).symm.le.trans (Nat.mul_le_mul_left _ le)
      next => rw [zero_mul]; exact Nat.zero_le _
    · rw [if_neg h,if_neg h,zero_mul,zero_mul]
  rw [split_load L]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_right _ (denominator_pos E)
  exact cost.trans ((Nat.mul_le_mul_right _ small).trans_eq (by ring))

end Digits
open Digits

theorem Realizes.reciprocal_row (h : Realizes K a o) {p : ℕ}
    (large : (2^denominator E)^(denominator E*p) ≤ w) (cheap : Fintype.card I < w^p) :
    ∃ i, budgetAt (reciprocalWeight a) (a i) ≤ denominator E * p := by
  obtain ⟨q,positive,fit,gap⟩ := alphabet_gap (denominator_pos E) large
  by_contra! high
  apply cheap.not_ge
  refine gap.trans (h.menu_capacity (representatives a) (reciprocalWeight a)
    (covers_patterns a _) positive (fun e => ?_) (fun s => high (selected a s)))
  exact (Nat.pow_le_pow_right positive (Nat.div_mul_le_self _ _)).trans fit

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
