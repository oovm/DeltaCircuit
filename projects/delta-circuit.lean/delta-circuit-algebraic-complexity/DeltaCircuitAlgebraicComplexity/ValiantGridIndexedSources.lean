import DeltaCircuitAlgebraicComplexity.ValiantGridRankShares

/-! Fix the stock and the decoder of every indexed occurrence before
testing any orientation. Repeated terms remain separate occurrences. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A I : Type} [Field K] [Fintype A] [Fintype I]
  {c B p : ℝ} {y : Format (Arena d) K} {z : I → Format (Arena d) K}

def FromFamily (y : Format (Arena d) K) (z : I → Format (Arena d) K) : Prop :=
  ∃ f : I → Tensor (Arena d) y.alphabet K, (∑ i, f i) = y.data ∧
    ∀ i, Locally (z i) (rebox y (f i))

theorem Capped.indexed {f : Tensor (Arena d) A K} (h : Capped d K c A B f k) :
    ∃ g : Fin k → Tensor (Arena d) A K, (∑ i, g i) = f ∧ ∀ i, Within c B (g i) := by
  obtain ⟨l,len,sum,within⟩ := h.list
  subst k
  refine ⟨l.get,?_,fun i => within _ (List.get_mem l i)⟩
  rw [← List.sum_ofFn,List.ofFn_get,sum]

theorem indexed_sources (h : UnderCap c y B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily y z ∧
      ∀ i, ∃ q, Stock d K c (z i) q ∧ q ≤ B := by
  let := y.finite
  obtain ⟨f,sum,le⟩ := Capped.indexed (A := y.alphabet) (f := y.data) h
  unfold Within at le
  choose z r s b m using le
  exact ⟨z,⟨f,sum,m⟩,fun i => ⟨r i,s i,b i⟩⟩

theorem Targets.allocate (a : Targets d K c y p) (h : FromFamily y z)
    (σ : Fin d → Bool) :
    ∃ w : I → ℝ, 1 ≤ ∑ i, w i ∧ ∀ i, ShareBound σ (z i) y (w i) := by
  obtain ⟨f,sum,m⟩ := h
  obtain ⟨w,total,le⟩ := (a.oriented σ).allocate f sum
  exact ⟨w,total,fun i => (le i).source (m i)⟩

theorem Targets.fixed_sources (a : Targets d K c y p) (h : UnderCap c y B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily y z ∧
      (∀ i, ∃ q, Stock d K c (z i) q ∧ q ≤ B) ∧
      ∀ σ : Fin d → Bool, ∃ w : Fin k → ℝ, 1 ≤ ∑ i, w i ∧
        ∀ i, ShareBound σ (z i) y (w i) := by
  obtain ⟨u,f,s⟩ := indexed_sources h
  exact ⟨u,f,s,a.allocate f⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
