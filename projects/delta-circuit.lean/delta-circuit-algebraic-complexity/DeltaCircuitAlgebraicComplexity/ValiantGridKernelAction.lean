import DeltaCircuitAlgebraicComplexity.ValiantGridKernelRank

/-! Split the same kernel on each later cut. Its two row-address parts
become extra indices of the live matrix before the matching trace. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {A K : Type} [Field K] [Fintype A] [Nonempty A]
  {s b : Finset (Fin d)} {h : Arena d → ℝ} {u : ℝ} {f : Tensor (Arena d) A K} {r : ℕ}

theorem LiveBound.kernel (cap : LiveBound s h u f r)
    (v : (b → A) → K) (z : b → A) (σ : Fin d → Bool) :
    LiveBound (s \ b) h u (contractBlock b σ v z f) (kernelRank b σ v h u * r) := by
  classical
  intro X Y fx fy nx ny w dep
  let P (e : b) := h (tipAt e (σ e)) < u
  let E := Equiv.sumCompl P
  let W (i : ({e // P e} → A) × X) (j : ({e // ¬P e} → A) × Y) :=
    blockView b σ (Cut.join E i.1 j.1) z (w i.2 j.2)
  have ok : LiveRead s h u W := by
    intro e es p x x' y y'
    by_cases eb : e ∈ b
    · by_cases eq : p = σ e
      · subst p
        let a : b := ⟨e,eb⟩
        have left (hp : P a) : E.symm a = .inl ⟨a,hp⟩ :=
          E.symm_apply_eq.mpr rfl
        have right (hp : ¬P a) : E.symm a = .inr ⟨a,hp⟩ :=
          E.symm_apply_eq.mpr rfl
        simp only [W,block_view_tip,dite_eq_left eb,↓reduceIte]
        constructor
        · intro hp
          simp only [Cut.join,show E.symm ⟨e,eb⟩ = _ from left hp,Sum.elim_inl]
        · intro hp
          simp only [Cut.join,show E.symm ⟨e,eb⟩ = _ from right hp,Sum.elim_inr]
      · simp [W,block_view_tip,eb,eq]
    · simpa only [W,block_view_tip,dite_eq_right eb] using
        dep e (Finset.mem_sdiff.mpr ⟨es,eb⟩) p x.2 x'.2 y.2 y'.2
  let M := Matrix.of fun i j => f (W i j)
  have le : M.rank ≤ r := cap _ _ W ok
  have read : (Matrix.of fun x y => contractBlock b σ v z f (w x y)) =
      Matrix.of fun x y => ∑ i, ∑ j, Cut.flat E v i j * M (i,x) (j,y) := by
    ext x y
    simp only [of_apply,contractBlock]
    rw [← Equiv.sum_comp (Cut.split E A).symm,Fintype.sum_prod_type]
    rfl
  rw [read]
  exact (joint_trace (Cut.flat E v) M).trans (Nat.mul_le_mul_left _ le)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
