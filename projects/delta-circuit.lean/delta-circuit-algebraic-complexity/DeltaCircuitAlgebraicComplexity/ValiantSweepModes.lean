import DeltaCircuitAlgebraicComplexity.ValiantSweepPivots

/-! Extending individual coordinate vectors yields relations that are
unique up to scale on their support, even after further erasures. Their
sum reconstructs the given all-ones relation on every input. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {J X K : Type} [Field K] [Fintype J]
  {g : J → X → K} {bad : X → Prop} {n : ℕ} {E : Finset X} {F : Finset J}

def Rigid (g : J → X → K) (bad : X → Prop) (E : Finset X) (n : ℕ)
    (p : J) (v : J → K) : Prop :=
  v p = 1 ∧ Silent g bad E v ∧
  ∀ D : Finset X, D.card ≤ n → ∀ u, Silent g bad (E ∪ D) u →
    (∀ i, v i = 0 → u i = 0) → ∀ i, u i = u p * v i

theorem detect_equal (det : Detects g bad E F n) {D : Finset X} (small : D.card ≤ n)
    {u v : J → K} (hu : Silent g bad (E ∪ D) u) (hv : Silent g bad E v)
    (a : K) (agree : ∀ i ∈ F, u i = a * v i) : ∀ i, u i = a * v i := by
  have eq := det D small (fun i => u i + -a * v i) (by
    intro x hx out
    rw [combine_step, hu x hx out, hv x hx (fun he => out (mem_union_left _ he))]
    simp) (fun i hi => by simp [agree i hi])
  intro i
  exact sub_eq_zero.mp (by simpa only [neg_mul,← sub_eq_add_neg] using eq i)

theorem rigid_mode (det : Detects g bad E F n) {p : J} (hp : p ∈ F)
    {v : J → K} (hv : Silent g bad E v)
    (basis : ∀ i ∈ F, v i = if p = i then 1 else 0) : Rigid g bad E n p v := by
  have one : v p = 1 := by simpa using basis p hp
  refine ⟨one,hv,fun D small u hu sub => detect_equal det small hu hv (u p) ?_⟩
  intro i hi
  by_cases same : p = i
  · subst i
    simp [one]
  · have zero : v i = 0 := by simpa [same] using basis i hi
    simp [zero,sub i zero]

theorem combine_sum (g : J → X → K) (F : Finset J) (v : J → J → K) (x : X) :
    combine g (fun i => ∑ p ∈ F, v p i) x = ∑ p ∈ F, combine g (v p) x := by
  simp only [combine,sum_mul]
  rw [sum_comm]

theorem modes (g : J → X → K) (bad : X → Prop) (n : ℕ)
    (total : ∀ x, bad x → ∑ i, g i x = 0) :
    ∃ (E : Finset X) (F : Finset J) (v : J → J → K),
      E.card ≤ F.card * n ∧ (∀ x ∈ E, bad x) ∧ (∀ p ∈ F, Rigid g bad E n p (v p)) ∧
      (∀ i, ∑ p ∈ F, v p i = 1) ∧ ∀ x, ∑ p ∈ F, combine g (v p) x = ∑ i, g i x := by
  obtain ⟨E,F,size,wrong,free,det⟩ := robust_pivots g bad n
  choose v hv basis using fun p : J => free (fun i => if p = i then 1 else 0)
  have sum : ∀ i, ∑ p ∈ F, v p i = 1 := by
    have silent : Silent g bad (E ∪ ∅) (fun i => ∑ p ∈ F, v p i) := by
      intro x hx out
      rw [combine_sum]
      exact sum_eq_zero fun p _ => hv p x hx (fun h => out (mem_union_left _ h))
    have all : Silent g bad E (fun _ => 1) := fun x hx _ => by simpa [combine] using total x hx
    have same := detect_equal det (by simp : (∅ : Finset X).card ≤ n) silent all 1 (by
      intro i hi
      simp [fun p => basis p i hi,hi])
    simpa using same
  refine ⟨E,F,v,size,wrong,fun p hp => rigid_mode det hp (hv p) (basis p),sum,?_⟩
  intro x
  rw [← combine_sum]
  simp [combine,sum]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
