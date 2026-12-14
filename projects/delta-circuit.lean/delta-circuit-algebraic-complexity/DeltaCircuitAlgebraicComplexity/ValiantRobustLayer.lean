import DeltaCircuitAlgebraicComplexity.ValiantCoefficientRepair

/-!
The separating length can be fixed before looking at any candidate. At
that length every cheap candidate makes more than a prescribed polynomial
number of errors. No relative distance claim is made.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial LowDegree

variable {K : Type} [Field K] {m : Mode} {p : Family K}

def FarLayer (cost : Measure K) (p : Family K) (i : ℕ → ℕ) : Prop :=
  ∀ u v : ℕ → ℕ, Bounded u → Bounded v → ∃ n,
    ∀ q : MvPolynomial (p.vars n) K, cost q (u n) →
      v n < (Repair.errors (p.poly n) q (i n)).card

private theorem no_errors {σ : Type} {p q : MvPolynomial σ K} {i : ℕ}
    (h : ∀ d : σ →₀ ℕ, d.degree = i → q.coeff d = p.coeff d) :
    (Repair.errors p q i).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  obtain ⟨eq, ne⟩ := (Repair.mem_errors d).mp hd
  exact ne (h d eq)

private theorem budget (a d : ℕ) : Bounded (fun n => a * (n+1)^d) :=
  ⟨a, d, fun _ => le_rfl⟩

theorem program_far_iff (adm : Admissible p) :
    (∃ i : ℕ → ℕ, (∀ n, i n ≤ (p.poly n).totalDegree) ∧ FarLayer (Computes m) p i) ↔
    ¬ Small (Computes m) p := by
  rw [← hardLayer_iff adm]
  constructor
  · rintro ⟨i, hi, far⟩
    refine ⟨i, hi, fun a d => ?_⟩
    obtain ⟨n, fail⟩ := far _ _ (budget a d) (constant 0)
    refine ⟨n, ?_⟩
    rintro ⟨q, hq, agree⟩
    exact (Nat.ne_of_gt (fail q hq)) (no_errors agree)
  · rintro ⟨i, hi, hard⟩
    refine ⟨i, hi, fun u v hu hv => ?_⟩
    obtain ⟨c, e, deg⟩ := adm.2
    have bi : Bounded i := ⟨c, e, fun n => (hi n).trans (deg n)⟩
    obtain ⟨a, d, le⟩ := bounded_add (bounded_add hu
      (bounded_add (bounded_mul (constant 2) (bounded_mul hv (bounded_add bi (constant 1))))
        (constant 1))) (constant 1)
    obtain ⟨n, fail⟩ := hard a d
    refine ⟨n, fun q hq => lt_of_not_ge fun few => ?_⟩
    exact fail ((Repair.program hq few).mono (le n))

theorem chain_far_iff (K : Type) [Field K] :
    FarLayer Formula (Chain.family K) (fun n => n+2) ↔ Chain.Hard K := by
  constructor
  · intro far a d
    obtain ⟨n, fail⟩ := far _ _ (budget a d) (constant 0)
    refine ⟨n, ?_⟩
    rintro ⟨q, hq, agree⟩
    exact (Nat.ne_of_gt (fail q hq)) (no_errors agree)
  · intro hard u v hu hv
    have bi : Bounded (fun n => n+2) := ⟨2, 1, fun n => by simp only [pow_one]; omega⟩
    obtain ⟨a, d, le⟩ := bounded_add
      (bounded_add hu (bounded_mul hv (bounded_add bi (constant 1)))) (constant 1)
    obtain ⟨n, fail⟩ := hard a d
    refine ⟨n, fun q hq => lt_of_not_ge fun few => ?_⟩
    obtain ⟨r, ⟨j, tree, cost⟩, agree⟩ := Repair.formula hq few
    exact fail ⟨r, ⟨j, tree, cost.trans (le n)⟩, agree⟩

theorem vf_far_iff :
    (∀ (K : Type) [Field K], VF K ⊂ VBP K) ↔
    (∀ (L : Type) [Field L] [IsAlgClosed L],
      FarLayer Formula (Chain.family L) (fun n => n+2)) := by
  simp_rw [chain_far_iff, Chain.all_fields_iff]

theorem vbp_far_iff (K : Type) [Field K] :
    VBP K ⊂ VP K ↔ ∃ p ∈ VP K, ∃ i : ℕ → ℕ,
      (∀ n, i n ≤ (p.poly n).totalDegree) ∧ FarLayer (Computes .branch) p i := by
  rw [vbp_strict_iff]
  apply exists_congr
  intro p
  exact and_congr_right fun hp => (hardLayer_iff hp.1).trans (program_far_iff hp.1).symm

theorem vp_far_iff (K : Type) [Field K] :
    VP K ⊂ VNP K ↔ ∃ p ∈ VNP K, ∃ i : ℕ → ℕ,
      (∀ n, i n ≤ (p.poly n).totalDegree) ∧ FarLayer (Computes .circuit) p i := by
  rw [vp_strict_iff]
  apply exists_congr
  intro p
  exact and_congr_right fun hp => (hardLayer_iff hp.1).trans (program_far_iff hp.1).symm

end DeltaCircuit.AlgebraicComplexity.Valiant
