import DeltaCircuitAlgebraicComplexity.ValiantWireSignedCapacity
import DeltaCircuitAlgebraicComplexity.ValiantWireForeignSlot

/-! A subthreshold implementation contains a cut with many crossings
of both polarities. Every nonempty subset of its backward crossings
gives a strictly preferred receiving cut, with no loss of width. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w b : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

def backwards (c : Ends E Bool) : Finset E :=
  univ.filter fun e => c.1 e = true ∧ c.2 e = false

def penalty (c : Ends E Bool) := (backwards c).card

def straight (c : Ends E Bool) (J : Finset E) : Ends E Bool :=
  orient (fun e => decide (e ∈ J)) c

theorem straight_width (c : Ends E Bool) (J : Finset E) :
    crossings (straight c J) = crossings c := by
  unfold crossings
  congr 1
  ext e
  by_cases he : e ∈ J <;> simp [straight,orient,he,ne_comm]

theorem straight_gain (c : Ends E Bool) (J : Finset E) (sub : J ⊆ backwards c) :
    penalty (straight c J) + J.card = penalty c := by
  have eq : backwards (straight c J) = backwards c \ J := by
    ext e
    by_cases he : e ∈ J
    · obtain ⟨l,r⟩ := (mem_filter.mp (sub he)).2
      simp [backwards,straight,orient,he,l,r]
    · simp [backwards,straight,orient,he]
  unfold penalty
  rw [eq,card_sdiff_add_card_eq_card sub]

theorem polarity_sum (c : Ends E Bool) :
    (∑ e, signAt c false e) + 2 * (penalty c : ℤ) = crossings c := by
  simp only [penalty,backwards,crossings,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  cases l : c.1 e <;> cases r : c.2 e <;> simp [signAt,l,r] <;> norm_num

theorem mixed_cut {p : ℕ} (h : Realizes K a o) (pos : 0 < w)
    (small : Fintype.card I < w^p) :
    ∃ i, crossings (a i) < 2 * penalty (a i) + p ∧
      2 * penalty (a i) < crossings (a i) + p := by
  by_contra! bad
  have possible (i : I) : ∃ r, (p : ℤ) ≤ ∑ e, (1 : ℤ) * signAt (a i) r e := by
    have val := polarity_sum (a i)
    have neg : (∑ e, signAt (a i) true e) = -(∑ e, signAt (a i) false e) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun e _ => Digits.reverse_at (a i) false e
    by_cases ge : 2 * penalty (a i) + p ≤ crossings (a i)
    · refine ⟨false,?_⟩
      simp only [one_mul]
      omega
    · have other := bad i (by omega)
      refine ⟨true,?_⟩
      simp only [one_mul,neg]
      omega
  choose rev save using possible
  exact small.not_ge (h.signed_capacity (fun _ => 1) (fun _ => by simp) pos rev save)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
