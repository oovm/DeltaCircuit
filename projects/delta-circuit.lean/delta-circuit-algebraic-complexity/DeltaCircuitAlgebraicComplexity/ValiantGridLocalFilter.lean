import DeltaCircuitAlgebraicComplexity.ValiantGridEssentialFamily

/-! A sum of local actions can be applied independently to every term
of an essential decomposition. If it stabilizes the total, no nonempty
partial sum may disappear within the selector budget. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k r : ℕ} {K A : Type} [Field K] [Fintype A] {p q B : ℝ}
  {f : Fin k → Tensor (Arena d) A K} {x : Tensor (Arena d) A K}

def LocalFilter (r : ℕ) (T : Tensor (Arena d) A K →+ Tensor (Arena d) A K) : Prop :=
  ∀ x, Locally (selectTree (box x) r) (box (T x))

theorem Within.filtered (w : Within 1 p x) (bit : Single 1 (allBit d K) q)
    {T : Tensor (Arena d) A K →+ Tensor (Arena d) A K} (filter : LocalFilter r T) :
    Within 1 (q^r*p) (T x) := by
  obtain ⟨z,u,buy,le,loc⟩ := w
  have h : Single 1 (box x) u := ⟨z,buy,loc⟩
  obtain ⟨y,s,m⟩ := ((h.select_tree bit r).image (filter x))
  exact ⟨y,_,s,mul_le_mul_of_nonneg_left le (pow_pos bit.pos r).le,m⟩

theorem Essential.filter (e : Essential B f) (w : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (pay : q^r*p ≤ B)
    {T : Tensor (Arena d) A K →+ Tensor (Arena d) A K} (localT : LocalFilter r T)
    (fix : T (∑ i, f i) = ∑ i, f i) : Essential B (fun i => T (f i)) := by
  rw [map_sum] at fix
  apply essential_of_minimal fix (fun i => (w i).filtered bit localT) pay
  intro j lt
  apply e Finset.univ j
  simpa using lt

theorem Essential.no_erasure (e : Essential B f) (w : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (pay : q^r*p ≤ B)
    {T : Tensor (Arena d) A K →+ Tensor (Arena d) A K} (localT : LocalFilter r T)
    (fix : T (∑ i, f i) = ∑ i, f i) (s : Finset (Fin k)) (hs : s.Nonempty) :
    T (∑ i ∈ s, f i) ≠ 0 := by
  rw [map_sum]
  exact (e.filter w bit pay localT fix).nonzero s hs

theorem two_local_filter (T U : Tensor (Arena d) A K →+ Tensor (Arena d) A K)
    (a : ∀ x, Locally (box x) (box (T x))) (b : ∀ x, Locally (box x) (box (U x))) :
    LocalFilter 1 (T+U) := fun x => (a x).select (b x)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
