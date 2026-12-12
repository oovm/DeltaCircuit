import DeltaCircuitAlgebraicComplexity.ValiantGridResidualPrice

/-! Two terms admit a common allocation on a whole orientation.
If one drops strictly below half, the other stock loses no bit there. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {y z w : Format (Arena d) K}
  {c p : ℝ} {σ : Fin d → Bool} {h g : Arena d → ℝ} {t u : ℝ}

theorem TwoFrom.swap (b : TwoFrom y z w) : TwoFrom y w z := by
  obtain ⟨f,g,eq,m,n⟩ := b
  exact ⟨g,f,(add_comm _ _).trans eq,n,m⟩

theorem TwoFrom.family (b : TwoFrom y z w) :
    FromFamily y (fun i : Bool => if i then z else w) := by
  obtain ⟨f,g,eq,m,n⟩ := b
  refine ⟨fun i => if i then f else g,?_,?_⟩
  · rw [Fintype.sum_bool]
    exact eq
  · intro i
    cases i
    · exact n
    · exact m

theorem Targets.two_shares (a : Targets d K c y p) (b : TwoFrom y z w)
    (σ : Fin d → Bool) :
    ∃ r s, 1 ≤ r+s ∧ ShareBound σ z y r ∧ ShareBound σ w y s := by
  obtain ⟨v,total,le⟩ := a.allocate b.family σ
  rw [Fintype.sum_bool] at total
  exact ⟨v true,v false,total,le true,le false⟩

theorem Targets.full_partner (a : Targets d K c y p) (b : TwoFrom y z w)
    (bin : BinaryRanks w) (left : Compatible σ h t) (right : Compatible σ g u)
    (low : 2 * levelRank h t z < levelRank h t y) :
    levelRank g u y ≤ levelRank g u w := by
  obtain ⟨r,s,total,rz,sw⟩ := a.two_shares b σ
  have le := rz.compatible left
  have low' : 2 * (levelRank h t z : ℝ) < levelRank h t y := by exact_mod_cast low
  have pos : (0:ℝ) < levelRank h t y := by exact_mod_cast a.binary.pos h t
  have small : r < 1/2 := lt_of_mul_lt_mul_right (by linarith) pos.le
  by_contra! fail
  have bit : 2^1 * levelRank g u w ≤ levelRank g u y :=
    a.binary.round (m := 0) bin (by simpa using fail)
  have half := sw.fraction a.binary (m := 1) ⟨g,u,right,bit⟩
  norm_num [bitFraction] at half
  linarith

theorem Targets.strict_crossing (a : Targets d K c y p) (b : TwoFrom y z w)
    (bin : BinaryRanks w)
    (left : 2 * levelRank h t z < levelRank h t y)
    (right : levelRank g u w < levelRank g u y) : Crossed h t g u := by
  apply crossed_of_incompatible
  intro σ al
  have no : ¬Compatible σ g u := fun f =>
    right.not_ge (a.full_partner b bin (σ := σ) (Or.inl al) f left)
  exact ⟨fun f => no (Or.inl f), fun f => no (Or.inr f)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
