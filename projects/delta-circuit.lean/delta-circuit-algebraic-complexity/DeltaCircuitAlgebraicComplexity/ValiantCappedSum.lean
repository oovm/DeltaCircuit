import DeltaCircuitAlgebraicComplexity.ValiantSingleTensorTerm

/-! Count summands under one common cap. Prefixing every summand by
the same independent tensor changes the cap, not the count. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid

variable {d : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {c p b : ℝ} {n : ℕ} {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
  {z : Format (Arena d) K}

theorem Supply.pos (h : Supply d K c z p) : 0 < p := by
  cases h <;> exact Real.exp_pos _

theorem Stock.pos (h : Stock d K c z p) : 0 < p := by
  induction h with
  | empty => exact zero_lt_one
  | push _ h i => exact mul_pos h.pos i

theorem Single.pos (h : Single c z p) : 0 < p := by
  obtain ⟨_,a,_⟩ := h
  exact a.pos

theorem Flat.nonneg (h : Flat d K c A x p) : 0 ≤ p := by
  induction h with
  | zero => exact le_rfl
  | term s _ => exact s.pos.le
  | plus _ _ i j => exact add_nonneg i j

inductive Capped (d : ℕ) (K : Type) [Field K] (c : ℝ) (A : Type) [Fintype A] (b : ℝ) :
    Tensor (Arena d) A K → ℕ → Prop where
  | zero : Capped d K c A b 0 0
  | term {u t} (a : Single c (box u) t) (le : t ≤ b) : Capped d K c A b u 1
  | plus {u v i j} (a : Capped d K c A b u i) (a' : Capped d K c A b v j) :
      Capped d K c A b (u+v) (i+j)

theorem Capped.weight (h : Capped d K c A b x n) :
    ∃ r, Flat d K c A x r ∧ r ≤ n * b := by
  induction h with
  | zero => exact ⟨0,.zero,by simp⟩
  | term a le =>
    obtain ⟨_,s,f⟩ := a
    exact ⟨_,.term s f,by simpa using le⟩
  | plus _ _ i j =>
    obtain ⟨_,h₁,t⟩ := i
    obtain ⟨_,h₂,u⟩ := j
    exact ⟨_,.plus h₁ h₂,by rw [Nat.cast_add,add_mul]; exact add_le_add t u⟩

theorem Capped.prefix_term (h : Capped d K c B b y n) (a : Single c (box x) p) :
    Capped d K c (A × B) (p*b) (tensor x y) n := by
  induction h with
  | zero =>
    have e : tensor x (0 : Tensor (Arena d) B K) = 0 := by funext i; simp [tensor]
    rw [e]
    exact .zero
  | term t le => exact .term (a.pair t) (mul_le_mul_of_nonneg_left le a.pos.le)
  | @plus u v i j _ _ l r =>
    have e : tensor x (u+v) = tensor x u + tensor x v := by
      funext w
      simp [tensor,mul_add]
    rw [e]
    exact .plus l r

def UnderCap (c : ℝ) (z : Format (Arena d) K) (b : ℝ) (n : ℕ) : Prop :=
  @Capped d K _ c z.alphabet z.finite b z.data n

def UniformBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∀ ⦃u p b n⦄, Targets d K c u p → 0 < b → UnderCap c u b n → p ≤ n * b

theorem FlatBound.uniform (h : FlatBound d K c) : UniformBound d K c := by
  intro u r b n t _ a
  let := u.finite
  obtain ⟨w,hw,le⟩ := Capped.weight (A := u.alphabet) a
  exact (h t hw).trans le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
