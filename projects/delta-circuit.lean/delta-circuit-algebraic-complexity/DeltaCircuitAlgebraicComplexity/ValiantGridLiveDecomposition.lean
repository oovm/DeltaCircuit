import DeltaCircuitAlgebraicComplexity.ValiantGridFixedLetter

/-! A common product mask removes unused letters from every summand.
It preserves the target and the original stocks even in the presence of cancellation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

open scoped Classical in
def livePart (x g : Tensor (Arena d) A K) : Tensor (Arena d) A K :=
  fun y => if ∀ i, y i ∈ letters (box x) i then g y else 0

theorem livePart_local (x g : Tensor (Arena d) A K) :
    Locally (box g) (box (livePart x g)) := by
  classical
  apply restore_rows (A := A) (g := g) (x := livePart x g) (fun i a => a ∈ letters (box x) i)
  · intro y ne
    by_contra bad
    exact ne (ite_eq_right bad)
  · intro y ok
    exact (ite_eq_left ok).symm

theorem livePart_total (total : (∑ i, f i) = x) :
    (∑ i, livePart x (f i)) = x := by
  classical
  funext y
  have h := congrFun total y
  rw [Finset.sum_apply] at h ⊢
  by_cases ok : ∀ i, y i ∈ letters (box x) i
  · simpa only [livePart,ite_eq_left ok] using h
  · have zero : x y = 0 := by
      by_contra ne
      exact ok fun i => mem_letters.mpr ⟨y,ne,rfl⟩
    simp only [livePart,ite_eq_right ok,Finset.sum_const_zero,zero]

theorem Within.livePart {g : Tensor (Arena d) A K} (w : Within 1 p g)
    (x : Tensor (Arena d) A K) : Within 1 p (Grid.livePart x g) := by
  obtain ⟨s,t,h,le,loc⟩ := w
  exact ⟨s,t,h,le,loc.comp (livePart_local x g)⟩

theorem Essential.livePart (ess : Essential B f) (total : (∑ i, f i) = x)
    (w : ∀ i, Within 1 p (f i)) (le : p ≤ B) :
    Essential B (fun i => Grid.livePart x (f i)) := by
  apply essential_of_minimal (livePart_total total) (fun i => (w i).livePart x) le
  intro m lt
  rw [← total]
  exact ess Finset.univ m (by simpa using lt)

theorem livePart_zero (x g : Tensor (Arena d) A K) (s : Arena d) (y : Arena d → A)
    (bad : y s ∉ letters (box x) s) : livePart x g y = 0 := by
  classical
  exact ite_eq_right fun h => bad (h s)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
