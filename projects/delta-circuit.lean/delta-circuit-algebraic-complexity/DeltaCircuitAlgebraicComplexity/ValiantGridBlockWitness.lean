import DeltaCircuitAlgebraicComplexity.ValiantGridBlockElimination

/-! One original occurrence carries the full joint threshold at every step
of an ordered block test. Only the past row groups must stay unsplit. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {K A I : Type} [Field K] [Fintype A] [Nonempty A] [Fintype I]
  {s : Finset (Fin d)} {P : (Arena d → ℝ) → ℝ → Prop} {c B : ℝ}
  {z : I → Format (Arena d) K} {t : Finset I}

def disjointSteps : Finset (Fin d) → List (Finset (Fin d)) → Prop
  | _, [] => True
  | s, b :: l => b ⊆ s ∧ disjointSteps (s \ b) l

def passesBlocks (σ : Fin d → Bool) (q k : ℕ) (y : Format (Arena d) K) :
    Finset (Fin d) → ((Arena d → ℝ) → ℝ → Prop) → List (Finset (Fin d)) → Prop
  | _, _, [] => True
  | s, P, b :: l => blockPass s b σ P q k y ∧
      passesBlocks σ q k y (s \ b) (fun h u => P h u ∧ JointSide b σ h u) l

omit [Fintype I] in
theorem JointSum.some (src : JointSum A z s t P) : t.Nonempty := by
  classical
  obtain ⟨f,sum,_⟩ := src
  by_contra empty
  rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sum_empty] at sum
  have eq := congrFun sum (fun _ => Classical.arbitrary A)
  simp [wordTarget] at eq

theorem JointSum.sequence (src : JointSum A z s t P)
    (σ : Fin d → Bool) (l : List (Finset (Fin d))) (valid : disjointSteps s l) :
    ∃ a ∈ t, passesBlocks σ (Fintype.card A) (Fintype.card I) (z a) s P l := by
  classical
  induction l generalizing s t P with
  | nil =>
    obtain ⟨a,ha⟩ := src.some
    exact ⟨a,ha,trivial⟩
  | cons b l ih =>
    rw [disjointSteps] at valid
    obtain ⟨t',sub,next,high⟩ := src.retain valid.1 σ
    obtain ⟨a,ha,ok⟩ := ih next valid.2
    exact ⟨a,sub ha,high a ha,ok⟩

theorem FromFamily.blocks (src : FromFamily (copies (fullBlock d K) N) z)
    (σ : Fin d → Bool) (l : List (Finset (Fin d))) (valid : disjointSteps Finset.univ l) :
    ∃ a, passesBlocks σ (2^N) (Fintype.card I) (z a) Finset.univ (fun _ _ => True) l := by
  obtain ⟨Q,fq,card,sum⟩ := src.words
  have pos : 0 < Fintype.card Q := by rw [card]; positivity
  let := Fintype.card_pos_iff.mp pos
  obtain ⟨a,_,ok⟩ := sum.joint.sequence σ l valid
  rw [card] at ok
  exact ⟨a,ok⟩

theorem block_sources (src : UnderCap c (copies (fullBlock d K) N) B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z ∧
      (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ B) ∧
      ∀ (σ : Fin d → Bool) (l : List (Finset (Fin d))), disjointSteps Finset.univ l →
        ∃ a, passesBlocks σ (2^N) k (z a) Finset.univ (fun _ _ => True) l := by
  obtain ⟨z,f,buy⟩ := indexed_sources src
  exact ⟨z,f,buy,fun σ l valid => by simpa only [Fintype.card_fin] using f.blocks σ l valid⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
