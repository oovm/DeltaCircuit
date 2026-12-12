import DeltaCircuitAlgebraicComplexity.ValiantGaugePrice
import Mathlib.Analysis.Convex.KreinMilman

/-! On a compact family of evaluations, retain a minimal closed family
stable under the shifts and their strict interpolants. Each interpolant
is onto this family, so an extreme evaluation is fixed by every shift. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Projective
open Set

variable {E J : Type*} [TopologicalSpace E] [T2Space E]

def Stable (T U : J → E → E) (s : Set E) : Prop :=
  ∀ a, MapsTo (T a) s s ∧ MapsTo (U a) s s

theorem minimal_family {T U : J → E → E} {s : Set E} (hs : IsCompact s)
    (ne : s.Nonempty) (stable : Stable T U s) :
    ∃ k : Set E, k ⊆ s ∧ k.Nonempty ∧ IsCompact k ∧ Stable T U k ∧
      ∀ l ⊆ k, l.Nonempty → IsCompact l → Stable T U l → k ⊆ l := by
  let C : Set (Set E) := {k | k ⊆ s ∧ k.Nonempty ∧ IsCompact k ∧ Stable T U k}
  have ex : ∃ k, Minimal (· ∈ C) k := by
    apply zorn_superset
    intro F sub chain
    rcases F.eq_empty_or_nonempty with rfl | has
    · exact ⟨s, ⟨Subset.rfl, ne, hs, stable⟩, by simp⟩
    have : Nonempty (↥F) := has.to_subtype
    have down : DirectedOn (· ⊇ ·) F := by
      intro x hx y hy
      rcases chain.total hx hy with h | h
      · exact ⟨x,hx,Subset.rfl,h⟩
      · exact ⟨y,hy,h,Subset.rfl⟩
    have comp : ∀ k ∈ F, IsCompact k := fun k h => (sub h).2.2.1
    have closed : ∀ k ∈ F, IsClosed k := fun k h => (comp k h).isClosed
    have inside : ⋂₀ F ⊆ s :=
      (sInter_subset_of_mem has.choose_spec).trans (sub has.choose_spec).1
    refine ⟨⋂₀ F, ⟨inside, ?_, hs.of_isClosed_subset (isClosed_sInter closed) inside, ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed down
        (fun _ h => (sub h).2.1) comp closed
    · intro a
      constructor
      · exact fun x hx => mem_sInter.mpr fun k hk =>
          ((sub hk).2.2.2 a).1 (mem_sInter.mp hx k hk)
      · exact fun x hx => mem_sInter.mpr fun k hk =>
          ((sub hk).2.2.2 a).2 (mem_sInter.mp hx k hk)
  obtain ⟨k,h⟩ := ex
  obtain ⟨sub,hn,hc,hst⟩ := h.prop
  exact ⟨k,sub,hn,hc,hst,fun l le hn' hc' hst' => h.2 ⟨le.trans sub,hn',hc',hst'⟩ le⟩

variable {X : Type*}

theorem common_fixed {T U : J → (X → ℝ) → (X → ℝ)} {s : Set (X → ℝ)}
    (hs : IsCompact s) (ne : s.Nonempty) (stable : Stable T U s)
    (cont : ∀ a, ContinuousOn (U a) s)
    (tu : ∀ a b x, x ∈ s → T b (U a x) = U a (T b x))
    (uu : ∀ a b x, x ∈ s → U b (U a x) = U a (U b x))
    (between : ∀ a x, x ∈ s → U a x ∈ openSegment ℝ x (T a x)) :
    ∃ x ∈ s, ∀ a, T a x = x := by
  obtain ⟨k,sub,hn,hc,hst,minimal⟩ := minimal_family hs ne stable
  obtain ⟨x,hx⟩ := hc.extremePoints_nonempty hn
  refine ⟨x,sub hx.1,fun a => ?_⟩
  have inv : Stable T U (U a '' k) := by
    intro b
    constructor
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨T b y,(hst b).1 hy,(tu a b y (sub hy)).symm⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨U b y,(hst b).2 hy,(uu a b y (sub hy)).symm⟩
  have onto := minimal _ (hst a).2.image_subset (hn.image _)
    (hc.image_of_continuousOn ((cont a).mono sub)) inv
  obtain ⟨y,hy,eq⟩ := onto hx.1
  have seg := between a y (sub hy)
  rw [eq] at seg
  have back := (mem_extremePoints_iff_left.mp hx).2 y hy (T a y) ((hst a).1 hy) seg
  rw [← back]
  exact (mem_extremePoints_iff_left.mp hx).2 _ ((hst a).1 hy) y hy
    (by rw [openSegment_symm]; exact seg) |>.trans back.symm

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Projective
