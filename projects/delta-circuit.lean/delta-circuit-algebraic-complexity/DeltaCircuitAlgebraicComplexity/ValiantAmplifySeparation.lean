import DeltaCircuitAlgebraicComplexity.ValiantAmplifyVerifier

/-! The same lower bound on coefficient errors is equivalent to each strict inclusion, with the appropriate weak model. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

open LowDegree
variable {K : Type} [Field K] {M : Measure K} {p : Family K}

abbrev Inputs (p : Family K) (n : ℕ) := Input (p.vars n) (Group n) (Letter n)
def distance (n : ℕ) := (n+1)^depth n

def errors (p : Family K) (n : ℕ) (q : MvPolynomial (Inputs p n) K) : ℕ :=
  (filtered (q - tag (Group n) (Letter n) (p.poly n))).support.card

/-- One polynomial per length. All its coefficients involving every new
group are tested, with a strict threshold on the total number of errors. -/
def Robust (M : Measure K) (p : Family K) : Prop :=
  ∀ a d : ℕ, ∃ n, ∀ q : MvPolynomial (Inputs p n) K,
    M q (a*(n+1)^d) → distance n ≤ errors p n q

theorem Stable.robust_iff (h : Stable M) (mul : CanMultiply M) :
    Robust M p ↔ ¬ Small M p := by
  constructor
  · intro hard small
    obtain ⟨a,d,run⟩ := h.small mul small
    obtain ⟨n,fail⟩ := hard a d
    have le := fail (tag (Group n) (Letter n) (p.poly n)) (run n)
    have zero : filtered (0 : MvPolynomial (Inputs p n) K) = 0 :=
      keep_fixed _ _ (fun _ _ => map_zero _)
    rw [errors,sub_self,zero,support_zero,card_empty] at le
    exact (Nat.pow_pos (Nat.succ_pos n) (n := depth n)).not_ge le
  · intro hard
    by_contra hbad
    unfold Robust at hbad
    push Not at hbad
    obtain ⟨a,d,run⟩ := hbad
    have base : Bounded (fun n => a*(n+1)^d) := ⟨a,d,fun n => le_rfl⟩
    obtain ⟨c,e,b⟩ := bounded_mul copies_bound (bounded_add base (constant 1))
    apply hard
    refine ⟨c,e,fun n => ?_⟩
    obtain ⟨q,small,few⟩ := run n
    have decoded := h.decode (p := p.poly n) (I := Group n) (A := Letter n) small
      (by simpa only [distance,errors,Group,Letter,Fintype.card_fin] using few)
    rw [show Fintype.card (Group n) = depth n by simp [Group]] at decoded
    exact h.weaken decoded (b n)

theorem vf_iff (K : Type) [Field K] :
    VF K ⊂ VBP K ↔ Robust Formula (Chain.family K) := by
  rw [Chain.separation_iff,(stable_tree K).robust_iff (tree_multiply K)]
  exact not_congr (and_iff_right (Chain.family_in_vbp K).1)

theorem vbp_iff (K : Type) [Field K] :
    VBP K ⊂ VP K ↔ ∃ p ∈ VP K, Robust (Computes .branch) p := by
  rw [Set.ssubset_iff_of_subset vbp_subset_vp]
  apply exists_congr
  intro p
  refine and_congr_right fun hp => ?_
  rw [(stable_program K .branch).robust_iff (program_multiply K .branch)]
  exact not_congr (and_iff_right hp.1)

theorem vp_iff (K : Type) [Field K] :
    VP K ⊂ VNP K ↔ ∃ p ∈ VNP K, Robust (Computes .circuit) p := by
  rw [Set.ssubset_iff_of_subset vp_subset_vnp]
  apply exists_congr
  intro p
  refine and_congr_right fun hp => ?_
  rw [(stable_program K .circuit).robust_iff (program_multiply K .circuit)]
  exact not_congr (and_iff_right hp.1)

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
