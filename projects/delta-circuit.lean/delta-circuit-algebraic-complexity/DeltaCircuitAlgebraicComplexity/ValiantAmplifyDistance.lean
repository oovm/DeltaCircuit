import DeltaCircuitAlgebraicComplexity.ValiantAmplifySeparation

/-! Ordinary coefficient distance alone characterizes all three gaps, over any field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {K : Type} [Field K] {p : Family K} {M : Measure K}

theorem distance_growth (a d n : ℕ) (large : a ≤ n) (long : 2^(d+1) ≤ n+1) :
    a*(n+1)^d < distance n := by
  have h : d+1 ≤ depth n := Nat.le_log_of_pow_le Nat.one_lt_two long
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (Nat.succ_pos n) h)
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem unbounded_exponent (a d : ℕ) :
    ∃ N, ∀ n ≥ N, a*(n+1)^d < distance n :=
  ⟨max a (2^(d+1)),fun n hn => distance_growth a d n (le_of_max_le_left hn)
    (Nat.le_succ_of_le (le_of_max_le_right hn))⟩

/-- Here all errors count, even those that miss a group. The conclusion
may use an arbitrary strong-side family, without assuming a factorization. -/
def Far (M : Measure K) (p : Family K) : Prop :=
  ∀ a d : ℕ, ∃ n, ∀ q : MvPolynomial (p.vars n) K,
    M q (a*(n+1)^d) → distance n ≤ (q - p.poly n).support.card

theorem Robust.far (h : Robust M p) : Far M (encoded p) := by
  intro a d
  obtain ⟨n,fail⟩ := h a d
  exact ⟨n,fun q hq => (fail q hq).trans (filtered_size _)⟩

theorem Far.not_small (h : Far M p) : ¬ Small M p := by
  rintro ⟨a,d,run⟩
  obtain ⟨n,fail⟩ := h a d
  have bad := fail _ (run n)
  rw [sub_self,support_zero,card_empty] at bad
  exact (Nat.pow_pos (Nat.succ_pos n) (n := depth n)).not_ge bad

theorem vf_far_iff (K : Type) [Field K] :
    VF K ⊂ VBP K ↔ ∃ p ∈ VBP K, Far Formula p := by
  constructor
  · exact fun h => ⟨_,encode_vbp (Chain.family_in_vbp K),((vf_iff K).mp h).far⟩
  · rintro ⟨p,member,hard⟩
    exact ⟨vf_subset_vbp,fun back => hard.not_small (back member).2⟩

theorem vbp_far_iff (K : Type) [Field K] :
    VBP K ⊂ VP K ↔ ∃ p ∈ VP K, Far (Computes .branch) p := by
  constructor
  · intro h
    obtain ⟨p,member,hard⟩ := (vbp_iff K).mp h
    exact ⟨_,encode_vp member,hard.far⟩
  · rintro ⟨p,member,hard⟩
    exact ⟨vbp_subset_vp,fun back => hard.not_small (back member).2⟩

theorem vp_far_iff (K : Type) [Field K] :
    VP K ⊂ VNP K ↔ ∃ p ∈ VNP K, Far (Computes .circuit) p := by
  constructor
  · intro h
    obtain ⟨p,member,hard⟩ := (vp_iff K).mp h
    exact ⟨_,encode_vnp member,hard.far⟩
  · rintro ⟨p,member,hard⟩
    exact ⟨vp_subset_vnp,fun back => hard.not_small (back member).2⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
