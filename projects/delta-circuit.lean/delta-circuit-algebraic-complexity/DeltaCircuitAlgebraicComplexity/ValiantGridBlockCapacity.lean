import DeltaCircuitAlgebraicComplexity.ValiantGridBlockRead

/-! After a joint contraction we retain rank bounds for cuts keeping the
contracted row endpoints together. No product structure of the kernel is assumed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {A K L R Q : Type} [Field K] [Fintype Q] [Fintype L] [Fintype R]
  {s b : Finset (Fin d)} {σ : Fin d → Bool} {h : Arena d → ℝ} {u : ℝ}

theorem joint_rows (M : Matrix (Q × L) R K) (v : Q → K) :
    (Matrix.of fun x y => ∑ a, v a * M (a,x) y).rank ≤ M.rank := by
  classical
  let P : Matrix L (Q × L) K := Matrix.of fun x p => if x = p.2 then v p.1 else 0
  have eq : (Matrix.of fun x y => ∑ a, v a * M (a,x) y) = P * M := by
    ext x y
    simp [P,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  rw [eq]
  exact rank_mul_le_right _ _

theorem joint_cols (M : Matrix L (Q × R) K) (v : Q → K) :
    (Matrix.of fun x y => ∑ a, v a * M x (a,y)).rank ≤ M.rank := by
  have eq : (Matrix.of fun x y => ∑ a, v a * M x (a,y)) =
      (Matrix.of fun y x => ∑ a, v a * M.transpose (a,y) x).transpose := rfl
  rw [eq,rank_transpose]
  exact (joint_rows _ v).trans_eq (rank_transpose _)

def LiveRead (s : Finset (Fin d)) (h : Arena d → ℝ) (u : ℝ)
    (w : L → R → Arena d → A) : Prop :=
  ∀ e ∈ s, ∀ p x x' y y',
    (h (tipAt e p) < u → w x y (tipAt e p) = w x y' (tipAt e p)) ∧
    (¬h (tipAt e p) < u → w x y (tipAt e p) = w x' y (tipAt e p))

def JointSide (b : Finset (Fin d)) (σ : Fin d → Bool) (h : Arena d → ℝ) (u : ℝ) : Prop :=
  (∀ e ∈ b, h (tipAt e (σ e)) < u) ∨ (∀ e ∈ b, ¬h (tipAt e (σ e)) < u)

def LiveBound (s : Finset (Fin d)) (h : Arena d → ℝ) (u : ℝ)
    (f : Tensor (Arena d) A K) (r : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (w : X → Y → Arena d → A), LiveRead s h u w →
      (Matrix.of fun x y => f (w x y)).rank ≤ r

theorem LiveBound.contract [Fintype A] [Nonempty A] {f : Tensor (Arena d) A K} {r : ℕ}
    (cap : LiveBound s h u f r) (same : JointSide b σ h u)
    (v : (b → A) → K) (z : b → A) :
    LiveBound (s \ b) h u (contractBlock b σ v z f) r := by
  classical
  intro X Y fx fy nx ny w dep
  rcases same with left | right
  · let p (a : (b → A) × X) (y : Y) := blockView b σ a.1 z (w a.2 y)
    have ok : LiveRead s h u p := by
      intro e es j a a' y y'
      by_cases eb : e ∈ b
      · by_cases eq : j = σ e
        · subst j; simp [p,block_view_tip,eb,left e eb]
        · simp [p,block_view_tip,eb,eq]
      · simpa only [p,block_view_tip,dite_eq_right eb] using
          dep e (Finset.mem_sdiff.mpr ⟨es,eb⟩) j a.2 a'.2 y y'
    exact (joint_rows (Matrix.of fun a y => f (p a y)) v).trans (cap _ _ p ok)
  · let p (x : X) (a : (b → A) × Y) := blockView b σ a.1 z (w x a.2)
    have ok : LiveRead s h u p := by
      intro e es j x x' a a'
      by_cases eb : e ∈ b
      · by_cases eq : j = σ e
        · subst j; simp [p,block_view_tip,eb,right e eb]
        · simp [p,block_view_tip,eb,eq]
      · simpa only [p,block_view_tip,dite_eq_right eb] using
          dep e (Finset.mem_sdiff.mpr ⟨es,eb⟩) j x x' a.2 a'.2
    exact (joint_cols (Matrix.of fun x a => f (p x a)) v).trans (cap _ _ p ok)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
