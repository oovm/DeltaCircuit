import DeltaCircuitAlgebraicComplexity.ValiantProjectiveShift

/-! Homogeneous linear inequalities valid on a family of raw evaluations
define a closed convex cone. Its normalized slice is compact whenever
each coordinate has a bound relative to the normalization coordinate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Projective
open Set
variable {X : Type*}

abbrev Test (X : Type*) := (X → ℝ) →L[ℝ] ℝ
def ev (x : X) : Test X := ContinuousLinearMap.proj x

def slice (e : X) (R : Set (X → ℝ)) : Set (X → ℝ) :=
  {f | f e = 1 ∧ ∀ l r : Test X, (∀ g ∈ R, l g ≤ r g) → l f ≤ r f}

variable {e : X} {R : Set (X → ℝ)} {f : X → ℝ}

theorem slice_mem (hf : f ∈ R) (hn : f e = 1) : f ∈ slice e R :=
  ⟨hn, fun _ _ h => h f hf⟩

theorem slice_closed (e : X) (R : Set (X → ℝ)) : IsClosed (slice e R) := by
  have eq : slice e R = {f : X → ℝ | f e = 1} ∩
      ⋂ l : Test X, ⋂ r : Test X, ⋂ _ : (∀ g ∈ R, l g ≤ r g), {f | l f ≤ r f} := by
    ext f
    simp [slice]
  rw [eq]
  exact (isClosed_eq (continuous_apply e) continuous_const).inter
    (isClosed_iInter fun l => isClosed_iInter fun r =>
      isClosed_iInter fun _ => isClosed_le l.continuous r.continuous)

theorem slice_convex (e : X) (R : Set (X → ℝ)) : Convex ℝ (slice e R) := by
  intro f hf g hg a b ha hb hab
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.1, hg.1, mul_one, hab]
  · intro l r h
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2 l r h) ha)
      (mul_le_mul_of_nonneg_left (hg.2 l r h) hb)

theorem slice_bounds (hf : f ∈ slice e R) (x : X) {lo hi : ℝ}
    (h : ∀ g ∈ R, lo * g e ≤ g x ∧ g x ≤ hi * g e) : lo ≤ f x ∧ f x ≤ hi := by
  have lower := hf.2 (lo • ev e) (ev x) (fun g hg => (h g hg).1)
  have upper := hf.2 (ev x) (hi • ev e) (fun g hg => (h g hg).2)
  change lo * f e ≤ f x at lower
  change f x ≤ hi * f e at upper
  rw [hf.1, mul_one] at lower upper
  exact ⟨lower,upper⟩

theorem slice_compact (e : X) (R : Set (X → ℝ))
    (h : ∀ x, ∃ c : ℝ, ∀ g ∈ R, 0 ≤ g x ∧ g x ≤ c * g e) :
    IsCompact (slice e R) := by
  choose c bound using h
  apply (isCompact_Icc (a := (0 : X → ℝ)) (b := c)).of_isClosed_subset (slice_closed e R)
  intro f hf
  have both (x : X) : 0 ≤ f x ∧ f x ≤ c x := by
    apply slice_bounds hf
    intro g hg
    rw [zero_mul]
    exact bound x g hg
  exact ⟨fun x => (both x).1,fun x => (both x).2⟩

def pull (u : X → X) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun i => ev (u i)

theorem slice_shift {p : X → X → X} (a : X) (hf : f ∈ slice e R) (pos : 0 < f a)
    (unit : ∀ g ∈ R, g (p a e) = g a)
    (stable : ∀ g ∈ R, (fun x => g (p a x)) ∈ R) :
    shift p a f ∈ slice e R := by
  constructor
  · have h : f (p a e) = f a := le_antisymm
      (hf.2 (ev _) (ev _) fun g hg => (unit g hg).le)
      (hf.2 (ev _) (ev _) fun g hg => (unit g hg).ge)
    exact (div_eq_iff pos.ne').mpr (by rw [one_mul,h])
  · intro l r h
    have le := hf.2 (l.comp (pull (p a))) (r.comp (pull (p a)))
      (fun g hg => h _ (stable g hg))
    have eq : shift p a f = (f a)⁻¹ • pull (p a) f := by
      funext x
      exact div_eq_inv_mul _ _
    rw [eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left le (by positivity)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Projective
