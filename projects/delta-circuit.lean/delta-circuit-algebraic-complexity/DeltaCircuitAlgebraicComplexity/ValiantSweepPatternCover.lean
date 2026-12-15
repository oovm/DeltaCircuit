import DeltaCircuitAlgebraicComplexity.ValiantSweepWindowPattern

/-! Count distinct exact fault sets, not partner labels. A large
fault set cannot account for many different windows of the same size. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {X : Type} [DecidableEq X] {B T : Finset X} {v k : ℕ}

theorem window_supersets (sub : T ⊆ B) (big : v ≤ T.card+k) (size : k ≤ v) :
    ((B.powersetCard v).filter fun S => T ⊆ S).card ≤ (B.card-(v-k)).choose k := by
  obtain ⟨U,inside,sz⟩ := exists_subset_card_eq (by omega : v-k ≤ T.card)
  have le : ((B.powersetCard v).filter fun S => T ⊆ S).card ≤
      ((B \ U).powersetCard k).card := by
    apply card_le_card_of_injOn (fun S => S \ U)
    · intro S hs
      obtain ⟨mem,inc⟩ := mem_filter.mp hs
      obtain ⟨small,count⟩ := mem_powersetCard.mp mem
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff small (Subset.refl _),?_⟩
      rw [card_sdiff_of_subset (inside.trans inc),count,sz]
      omega
    · intro S hs R hr eq
      have a := sdiff_union_of_subset (inside.trans (mem_filter.mp hs).2)
      have b := sdiff_union_of_subset (inside.trans (mem_filter.mp hr).2)
      exact a.symm.trans ((congrArg (fun V => V ∪ U) eq).trans b)
  rw [card_powersetCard,card_sdiff_of_subset (inside.trans sub),sz] at le
  exact le

theorem catalogue_bound {D : Finset (Finset X)} (size : k ≤ v)
    (large : ∀ T ∈ D, T ⊆ B ∧ v ≤ T.card+k)
    (cover : ∀ S ⊆ B, S.card = v → ∃ T ∈ D, T ⊆ S) :
    B.card.choose v ≤ D.card * (B.card-(v-k)).choose k := by
  let supers := fun T => (B.powersetCard v).filter fun S => T ⊆ S
  have all : B.powersetCard v ⊆ D.biUnion supers := by
    intro S hs
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    obtain ⟨T,mem,inside⟩ := cover S sub sz
    exact mem_biUnion.mpr ⟨T,mem,mem_filter.mpr ⟨hs,inside⟩⟩
  rw [← card_powersetCard]
  exact (card_le_card all).trans (card_biUnion_le_card_mul _ _ _ fun T ht =>
    window_supersets (large T ht).1 (large T ht).2 size)

variable {J W K : Type} [Field K] [Fintype W] {d m p : ℕ} {f : J → Ports W d → K}

def catalogue (f : J → Ports W d → K) (i : J) (B : Finset (Fin d)) (v p r : ℕ) :=
  B.powerset.filter fun T => T.card ≤ v ∧ v ≤ T.card+2*p ∧
    ∃ j, j ≠ i ∧ Fintype.card W^(d+r) < (pattern f i j T).card

def CatalogueLaw (f : J → Ports W d → K) (m p : ℕ) : Prop :=
  let w := Fintype.card W
  ∃ i, (∃ c, Route d m c ∧ ¬ Unfillable (f i) c (w^p)) ∧
    ∀ c, Route d m c → ¬ Unfillable (f i) c (w^p) →
    ∀ B ⊆ across d c, ∀ v r : ℕ, 4*p+2+r ≤ v →
      (∀ S ⊆ B, S.card = v → ∃ T ∈ catalogue f i B v p r, T ⊆ S) ∧
      B.card.choose v ≤ (catalogue f i B v p r).card * (B.card-(v-2*p)).choose (2*p)

theorem pattern_catalogues (law : PatternLaw f m p) : CatalogueLaw f m p := by
  obtain ⟨i,route,all⟩ := law
  refine ⟨i,route,fun c wide cheap B sub v r size => ?_⟩
  have cover (S) (inc : S ⊆ B) (sz : S.card = v) :
      ∃ T ∈ catalogue f i B v p r, T ⊆ S := by
    subst v
    obtain ⟨j,ne,T,small,large,num⟩ := all c wide cheap S (inc.trans sub) r size
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (small.trans inc),card_le_card small,large,
      j,ne,num⟩,small⟩
  refine ⟨cover,catalogue_bound (by omega) ?_ cover⟩
  intro T ht
  obtain ⟨inside,_,big,_⟩ := mem_filter.mp ht
  exact ⟨mem_powerset.mp inside,big⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
