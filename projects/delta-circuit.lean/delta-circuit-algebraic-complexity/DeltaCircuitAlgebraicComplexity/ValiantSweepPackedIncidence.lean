import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedSupport

/-! Counting actual wrong entries in a family of experiments. Remember
the first port word before renaming, in addition to the observed entry.
This suffices to recover the translation and both experimental indices. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {X R Q W K : Type} [Field K] {d : ℕ} {g : R → Cut}
  {enc : ℕ → (R → Q) → W}

def firstWord (x y : Bundle Q d g) : Bundle Q d g :=
  fun k i => if g k i.val then y k i else x k i

theorem packed_first (enc : ℕ → (R → Q) → W) (u : Q) (x y : Bundle Q d g) :
    (packed enc u x y).1 = sampleWord enc u (firstWord x y) := by
  funext i
  apply congrArg (enc i.val)
  funext k
  by_cases h : i.val ∈ boundary (g k) d <;> cases e : g k i.val <;>
    simp [EdgeProbe.read,port,h,firstWord,e]

theorem packed_inj (faith : Faithful d g enc) (u : Q) {x y v w : Bundle Q d g}
    (eq : packed enc u x y = packed enc u v w) : x = v ∧ y = w := by
  have both (k : R) (i : ↥(boundary (g k) d)) :
      x k i = v k i ∧ y k i = w k i := by
    obtain ⟨i,hi⟩ := i
    have lt := mem_range.mp (mem_filter.mp hi).1
    have l := faith i _ _ (congrFun (congrArg Prod.fst eq) ⟨i,lt⟩) k hi
    have r := faith i _ _ (congrFun (congrArg Prod.snd eq) ⟨i,lt⟩) k hi
    cases e : g k i <;> simp [EdgeProbe.read,port,hi,e] at l r <;> first | exact ⟨l,r⟩ | exact ⟨r,l⟩
  exact ⟨funext fun k => funext fun i => (both k i).1,
    funext fun k => funext fun i => (both k i).2⟩

variable [Fintype X] [Fintype W] [Fintype Q] [Fintype R]

def wrongEntries (F : Ports W d → K) := univ.filter fun z => Off z ∧ F z ≠ 0

def offPairs (M : X → X → K) := (univ : Finset (X × X)).filter fun z =>
  z.1 ≠ z.2 ∧ M z.1 z.2 ≠ 0

theorem offPairs_spec {M : X → X → K} {z : X × X} (h : z ∈ offPairs M) :
    z.1 ≠ z.2 ∧ M z.1 z.2 ≠ 0 := (mem_filter.mp h).2

theorem mass_offPairs (M : X → X → K) :
    Live.mass M (fun x => {x}) ≤ (offPairs M).card := by
  rw [Live.mass,← card_sigma]
  apply card_le_card_of_injOn (fun z => (z.1,z.2))
  · intro z hz
    obtain ⟨_,h⟩ := mem_sigma.mp hz
    obtain ⟨yes,no⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_univ _,Ne.symm (mt mem_singleton.mpr no),(mem_filter.mp yes).2⟩
  · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

theorem packed_incidence (faith : Faithful d g enc) (u : Q) (F : Ports W d → K)
    (p : PathWord W d → Names W d)
    (reg : ∀ z : PathWord W d, Function.Bijective (fun s => fun i => p s i (z i))) :
    (∑ s, (offPairs (fun x y : Bundle Q d g => F (renamePorts (p s) (packed enc u x y)))).card)
      ≤ Fintype.card (Bundle Q d g) * (wrongEntries F).card := by
  let locate := fun s (xy : Bundle Q d g × Bundle Q d g) =>
    renamePorts (p s) (packed enc u xy.1 xy.2)
  rw [← card_sigma,← card_univ,← card_product]
  apply card_le_card_of_injOn (fun z => (firstWord z.2.1 z.2.2,locate z.1 z.2))
  · intro z hz
    obtain ⟨ne,nz⟩ := offPairs_spec (mem_sigma.mp hz).2
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨mem_univ _,(rename_off _ _).mpr (packed_off faith u ne),nz⟩⟩
  · rintro ⟨s,x,y⟩ _ ⟨t,v,w⟩ _ h
    have words : firstWord x y = firstWord v w := congrArg Prod.fst h
    have same : renamePorts (p s) (packed enc u x y) =
        renamePorts (p t) (packed enc u v w) := congrArg Prod.snd h
    have st : s = t := by
      have e := congrArg Prod.fst same
      simp only [renamePorts,packed_first,words] at e
      exact (reg (sampleWord enc u (firstWord v w))).1 e
    subst t
    have ports : packed enc u x y = packed enc u v w := by
      apply Prod.ext
      · exact funext fun i => (p s i).injective (congrFun (congrArg Prod.fst same) i)
      · exact funext fun i => (p s i).injective (congrFun (congrArg Prod.snd same) i)
    obtain ⟨rfl,rfl⟩ := packed_inj faith u ports
    rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
