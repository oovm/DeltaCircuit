import DeltaCircuitAlgebraicComplexity.ValiantProjectiveExtreme

/-! Normalize left multiplication and interpolate it with the identity.
Only commutation as evaluated by the states is required: tensor formats
need not form a definitionally associative or commutative monoid. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Projective
open Set
variable {X : Type*} (p : X → X → X)

def shift (a : X) (f : X → ℝ) (x : X) := f (p a x) / f a

def midpoint (a : X) (f : X → ℝ) (x : X) := (f x + f (p a x)) / (1 + f a)

theorem interpolates (f : X → ℝ) (a : X) (ha : 0 < f a) :
    midpoint p a f ∈ openSegment ℝ f (shift p a f) := by
  refine ⟨1/(1+f a), f a/(1+f a), by positivity, by positivity, ?_, ?_⟩
  · field_simp
  · funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift, midpoint]
    field_simp

theorem shift_midpoint (a b : X) (f : X → ℝ) (ha : 0 < f a) (hb : 0 < f b)
    (hab : 0 < f (p a b)) (swap : f (p a b) = f (p b a))
    (comm : ∀ x, f (p a (p b x)) = f (p b (p a x))) :
    shift p b (midpoint p a f) = midpoint p a (shift p b f) := by
  funext x
  simp only [shift, midpoint, ← swap, ← comm]
  field_simp

theorem midpoint_comm (a b : X) (f : X → ℝ) (ha : 0 < f a) (hb : 0 < f b)
    (swap : f (p a b) = f (p b a))
    (comm : ∀ x, f (p a (p b x)) = f (p b (p a x))) :
    midpoint p b (midpoint p a f) = midpoint p a (midpoint p b f) := by
  funext x
  simp only [midpoint, ← swap, ← comm]
  have norm (a b c d : ℝ) (h : 0 < a) :
      (b / a + c / a) / (1 + d / a) = (b+c)/(a+d) := by
    rw [← add_div, show 1 + d / a = (a + d) / a by rw [add_div, div_self h.ne'],
      div_div_div_cancel_right₀ h.ne']
  rw [norm _ _ _ _ (by exact add_pos zero_lt_one ha),
      norm _ _ _ _ (by exact add_pos zero_lt_one hb)]
  congr 1 <;> ring

theorem extract {s : Set (X → ℝ)} (A : Set X) (compact : IsCompact s)
    (ne : s.Nonempty) (cv : Convex ℝ s)
    (pos : ∀ f ∈ s, ∀ a ∈ A, 0 < f a)
    (stable : ∀ f ∈ s, ∀ a ∈ A, shift p a f ∈ s)
    (swap : ∀ f ∈ s, ∀ a b, f (p a b) = f (p b a))
    (comm : ∀ f ∈ s, ∀ a b x, f (p a (p b x)) = f (p b (p a x))) :
    ∃ f ∈ s, ∀ a ∈ A, ∀ x, f (p a x) = f a * f x := by
  let T (a : A) := shift p a.val
  let U (a : A) := midpoint p a.val
  have seg (a : A) (f : X → ℝ) (hf : f ∈ s) : U a f ∈ openSegment ℝ f (T a f) :=
    interpolates p f a (pos f hf a a.property)
  have closed : Stable T U s := by
    intro a
    have inc : MapsTo (T a) s s := fun f hf => stable f hf a a.property
    exact ⟨inc,fun f hf => cv.openSegment_subset hf (inc hf) (seg a f hf)⟩
  have cont (a : A) : ContinuousOn (U a) s := by
    apply continuousOn_pi.mpr
    intro x
    exact ((continuous_apply x).add (continuous_apply (p a.val x))).continuousOn.div
      (continuous_const.add (continuous_apply a.val)).continuousOn
      (fun f hf => (add_pos zero_lt_one (pos f hf a a.property)).ne')
  have tu (a b : A) (f : X → ℝ) (hf : f ∈ s) : T b (U a f) = U a (T b f) := by
    have ha := pos f hf a a.property
    have hab := pos _ (stable f hf a a.property) b b.property
    exact shift_midpoint p a b f ha (pos f hf b b.property)
      ((div_pos_iff_of_pos_right ha).mp hab) (swap f hf a b) (comm f hf a b)
  have uu (a b : A) (f : X → ℝ) (hf : f ∈ s) : U b (U a f) = U a (U b f) :=
    midpoint_comm p a b f (pos f hf a a.property) (pos f hf b b.property)
      (swap f hf a b) (comm f hf a b)
  obtain ⟨f,hf,h⟩ := common_fixed compact ne closed cont tu uu seg
  refine ⟨f,hf,fun a ha x => ?_⟩
  rw [mul_comm]
  exact (div_eq_iff (pos f hf a ha).ne').mp (congrFun (h ⟨a,ha⟩) x)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Projective
