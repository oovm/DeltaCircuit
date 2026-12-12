import DeltaCircuitAlgebraicComplexity.ValiantCappedSum

/-! A weighted expansion can use a different tail decomposition on
each branch. The total count is bounded by summing the branch budgets. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid

variable {d : ℕ} {K A : Type} [Field K] [Fintype A] {c r : ℝ}
  {x : Tensor (Arena d) A K} {u : Format (Arena d) K}

def Branches (c : ℝ) (u : Format (Arena d) K) (r a : ℝ) : Prop :=
  ∀ (v : Format (Arena d) K) (b w l : ℝ),
    (∀ t : ℝ, a ≤ t → t ≤ r → ∃ n : ℕ, UnderCap c v (b/t) n ∧ n*w ≤ t*l) →
    ∃ n : ℕ, UnderCap c (u.pair v) b n ∧ n*w ≤ r*l

theorem Flat.branches (h : Flat d K c A x r) :
    ∃ a : ℝ, 0 < a ∧ Branches c (box x) r a := by
  induction h with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro v b w l _
    let := v.finite
    refine ⟨0,?_,by simp⟩
    change Capped d K c (A × v.alphabet) b (tensor (0 : Tensor (Arena d) A K) v.data) 0
    have eq : tensor (0 : Tensor (Arena d) A K) v.data = 0 := by funext i; simp [tensor]
    rw [eq]
    exact .zero
  | @term z t x s f =>
    refine ⟨t,s.pos,?_⟩
    intro v b w l next
    let := v.finite
    obtain ⟨n,hv,le⟩ := next t le_rfl le_rfl
    have cap : Capped d K c v.alphabet (b/t) v.data n := hv
    have single : Single c (box x) t := ⟨z,s,f⟩
    have out := cap.prefix_term single
    rw [mul_div_cancel₀ _ s.pos.ne'] at out
    exact ⟨n,out,le⟩
  | @plus x y p q lft rgt i j =>
    obtain ⟨a,ha,hl⟩ := i
    obtain ⟨a',ha',hr⟩ := j
    refine ⟨min a a',lt_min ha ha',?_⟩
    intro v b w l next
    let := v.finite
    obtain ⟨n,hn,ln⟩ := hl v b w l fun t lo hi =>
      next t ((min_le_left _ _).trans lo) (hi.trans (le_add_of_nonneg_right rgt.nonneg))
    obtain ⟨m,hm,lm⟩ := hr v b w l fun t lo hi =>
      next t ((min_le_right _ _).trans lo) (hi.trans (le_add_of_nonneg_left lft.nonneg))
    refine ⟨n+m,?_,by rw [Nat.cast_add,add_mul,add_mul]; exact add_le_add ln lm⟩
    change Capped d K c (A × v.alphabet) b (tensor (x+y) v.data) (n+m)
    have eq : tensor (x+y) v.data = tensor x v.data + tensor y v.data := by
      funext z
      simp [tensor,add_mul]
    rw [eq]
    exact .plus hn hm

theorem Expanded.branches (h : Expanded c u r) :
    ∃ a : ℝ, 0 < a ∧ Branches c u r a := by
  let := u.finite
  exact Flat.branches (A := u.alphabet) (x := u.data) h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
