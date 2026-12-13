import DeltaCircuitAlgebraicComplexity.ValiantGridEndpointSwitch

/-! Filter either endpoint or both. The two copies of a filtered branch
use the original stock once, paying one selector bit to restore the target. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

open scoped Classical in
def keepEnds (e : Fin d) (read : A → Bool) (E : Finset Bool) (b : Bool) :
    Tensor (Arena d) A K →ₗ[K] Tensor (Arena d) A K where
  toFun g y := if ∀ s ∈ E, read (y (tipAt e s)) = b then g y else 0
  map_add' g h := by funext y; simp only [Pi.add_apply]; split <;> simp
  map_smul' c g := by funext y; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem keepEnds_local (e : Fin d) (read : A → Bool) (E : Finset Bool) (b : Bool)
    (g : Tensor (Arena d) A K) : Locally (box g) (box (keepEnds e read E b g)) := by
  classical
  apply restore_rows (fun i a => ∀ s ∈ E, i = tipAt e s → read a = b)
  · intro y ne i s hs eq
    have ok : ∀ t ∈ E, read (y (tipAt e t)) = b := by
      by_contra bad
      exact ne (ite_eq_right bad)
    exact eq.symm ▸ ok s hs
  · intro y h
    exact (ite_eq_left (fun s hs => h (tipAt e s) s hs rfl)).symm

def mirrorAdd (F : Arena d → A → A) :
    Tensor (Arena d) A K →ₗ[K] Tensor (Arena d) A K where
  toFun g := g + evaluateAt F g
  map_add' g h := by funext y; simp only [Pi.add_apply,evaluateAt]; abel
  map_smul' c g := by funext y; simp [evaluateAt,mul_add]

theorem mirror_filter (e : Fin d) (read : A → Bool) (E : Finset Bool) (b : Bool)
    (F : Arena d → A → A) :
    LocalFilter 1 ((mirrorAdd (K := K) F).comp (keepEnds e read E b)).toAddMonoidHom := by
  intro g
  have m := keepEnds_local e read E b g
  exact m.select (m.comp (evaluate_local F _))

omit [Fintype A] in
theorem keepEnds_sync (sync : ∀ y, x y ≠ 0 →
    read (y (tipAt e true)) = read (y (tipAt e false)))
    (E : Finset Bool) (hne : E.Nonempty) (b : Bool) (y : Arena d → A) :
    keepEnds e read E b x y = if read (y (tipAt e true)) = b then x y else 0 := by
  classical
  by_cases zero : x y = 0
  · simp [keepEnds,zero]
  have same (s : Bool) : read (y (tipAt e s)) = read (y (tipAt e true)) := by
    cases s
    · exact (sync y zero).symm
    · rfl
  obtain ⟨s,hs⟩ := hne
  by_cases eq : read (y (tipAt e true)) = b
  · rw [ite_eq_left eq]
    exact ite_eq_left fun t _ => (same t).trans eq
  · rw [ite_eq_right eq]
    exact ite_eq_right fun h => eq ((same s).symm.trans (h s hs))

omit [Fintype A] in
theorem mirror_fix (sync : ∀ y, x y ≠ 0 →
    read (y (tipAt e true)) = read (y (tipAt e false)))
    (toggle : ∀ s a, read (F (tipAt e s) a) = !(read a))
    (fix : evaluateAt F x = x) (E : Finset Bool) (hne : E.Nonempty) (b : Bool) :
    mirrorAdd F (keepEnds e read E b x) = x := by
  funext y
  change keepEnds e read E b x y + keepEnds e read E b x (fun i => F i (y i)) = x y
  have eq : x (fun i => F i (y i)) = x y := congrFun fix y
  rw [keepEnds_sync sync E hne,keepEnds_sync sync E hne,toggle,eq]
  cases b <;> cases h : read (y (tipAt e true)) <;> simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
