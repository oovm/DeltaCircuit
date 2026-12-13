import DeltaCircuitAlgebraicComplexity.ValiantGridBlockCapacity

/-! A term can choose its own cut isolating the row ends of an entire block.
All choices bound the same matrix, with all other letters as column parameters. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {I A K : Type} [Field K] [Fintype A] [Nonempty A]
  {s b : Finset (Fin d)} {σ : Fin d → Bool} {z : I → Format (Arena d) K}
  {t : Finset I} {P : (Arena d → ℝ) → ℝ → Prop}

def JointSum (A : Type) [Fintype A] (z : I → Format (Arena d) K)
    (s : Finset (Fin d)) (t : Finset I) (P : (Arena d → ℝ) → ℝ → Prop) : Prop :=
  ∃ f : I → Tensor (Arena d) A K, (∑ a ∈ t, f a) = wordTarget K A s ∧
    ∀ a ∈ t, ∀ h u, P h u → LiveBound s h u (f a) (levelRank h u (z a))

theorem WordSum.joint (src : WordSum A z s t) : JointSum A z s t (fun _ _ => True) := by
  classical
  obtain ⟨f,sum,loc⟩ := src
  let b := Classical.arbitrary A
  refine ⟨fun a => evaluateAt (freezeSites s b) (f a),?_,?_⟩
  · rw [← freeze_target K s b,← sum]
    funext x
    simp only [Finset.sum_apply,evaluateAt]
  intro a _ h u _ X Y fx fy nx ny w dep
  let p := fun x y i => freezeSites s b i (w x y i)
  apply read_rank (y := box (f a)) (f := f a) (loc a) h u p
  · rintro x y y' (i | ⟨e,j⟩) hi
    · simp [p,freezeSites,liveEnd]; rfl
    by_cases he : e ∈ s
    · exact congrArg (freezeSites s b (tipAt e j)) ((dep e he j x x y y').1 hi)
    · simp [p,freezeSites,liveEnd,he]; rfl
  · rintro x x' y (i | ⟨e,j⟩) hi
    · simp [p,freezeSites,liveEnd]; rfl
    by_cases he : e ∈ s
    · exact congrArg (freezeSites s b (tipAt e j)) ((dep e he j x x' y y).2 hi)
    · simp [p,freezeSites,liveEnd,he]; rfl

def isolatesBlock (s b : Finset (Fin d)) (σ : Fin d → Bool) (h : Arena d → ℝ) (u : ℝ) :=
  ∀ e ∈ s, ∀ j, h (tipAt e j) < u ↔ e ∈ b ∧ j = σ e

def blockMatrix (b : Finset (Fin d)) (σ : Fin d → Bool) (f : Tensor (Arena d) A K) :
    Matrix (b → A) ((b → A) × (Arena d → A)) K :=
  Matrix.of fun x p => f (blockView b σ x p.1 p.2)

theorem LiveBound.block {f : Tensor (Arena d) A K} {r : ℕ} {h : Arena d → ℝ} {u : ℝ}
    (cap : LiveBound s h u f r) (iso : isolatesBlock s b σ h u) :
    (blockMatrix b σ f).rank ≤ r := by
  refine cap (b → A) ((b → A) × (Arena d → A)) (fun x p => blockView b σ x p.1 p.2) ?_
  intro e es j x x' y y'
  rw [iso e es j]
  by_cases eb : e ∈ b
  · by_cases eq : j = σ e <;> simp [block_view_tip,eb,eq]
  · simp [block_view_tip,eb]

omit [Nonempty A] in
theorem joint_total (b : Finset (Fin d)) (σ : Fin d → Bool)
    (f : I → Tensor (Arena d) A K) (g : Finset I) :
    (blockMatrix b σ (∑ a ∈ g, f a)).rank ≤ ∑ a ∈ g, (blockMatrix b σ (f a)).rank := by
  classical
  induction g using Finset.induction_on with
  | empty =>
    have zero : blockMatrix b σ (0 : Tensor (Arena d) A K) = 0 := rfl
    rw [Finset.sum_empty,Finset.sum_empty,zero,rank_zero]
  | @insert a g ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (rank_plus (blockMatrix b σ (f a)) (blockMatrix b σ (∑ i ∈ g, f i))).trans
      (Nat.add_le_add_left ih _)

omit [Nonempty A] in
theorem joint_kernel {f : Tensor (Arena d) A K}
    (small : (blockMatrix b σ f).rank < (Fintype.card A)^b.card) :
    ∃ (v : (b → A) → K) (x : b → A), v x = 1 ∧ contractBlock b σ v x f = 0 := by
  have lt : (blockMatrix b σ f).rank < Fintype.card (b → A) := by
    rwa [Fintype.card_fun,Fintype.card_coe]
  obtain ⟨v,x,one,zero⟩ := slice_kernel _ lt
  exact ⟨v,x,one,funext fun y => zero (x,y)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
