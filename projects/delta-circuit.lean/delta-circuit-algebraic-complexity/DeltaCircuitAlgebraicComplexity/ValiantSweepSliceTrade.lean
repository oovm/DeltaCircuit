import DeltaCircuitAlgebraicComplexity.ValiantSweepSliceAlphabet

/-! For a fully crossing cut the whole-table bound is exact. For every
split of the budget, pay for some retained paths and leave the others
as distinct errors. The discarded paths use one fixed endpoint space. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {K W : Type} [Field K] [Fintype W] {d b t s : ℕ} {c : Side}

def SliceBudget (K : Type) [Field K] (a y : W) (d s : ℕ) (c : Side) (b t : ℕ) : Prop :=
  ∃ U : Pin d → Submodule K (W → K), (∀ i, s + jointDim U i ≤ Fintype.card W) ∧
    ∃ G : Ports W d → K, Readable c b G ∧
      ∃ (I : Type) (f : I → Ports W d → K) (S : Finset I), (∀ i ∈ S, InSlice U (f i)) ∧
        ∃ E : Finset (Ports W d), E.card ≤ t ∧
          ∀ z ∉ E, target K (List.range (d+1)) a y (input a y z) = G z + subtotal f S z

theorem slice_attain (K : Type) [Field K] (a y : W) (S : Finset W) (c : Side)
    (budget : S.card^d ≤ b+t) : SliceBudget K a y d S.card c b t := by
  let R := kept S d
  have count : R.card = S.card^d := kept_count S d
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (min_le_right b R.card)
  have inj : Function.Injective (line : PathWord W d → Ports W d) :=
    fun _ _ h => congrArg Prod.fst h
  obtain ⟨G,low,val⟩ := patch_points c (A.image line) (fun _ => (1 : K))
  rw [card_image_of_injective _ inj] at low
  refine ⟨alphabetSpace K S,alphabet_room K S,G,read_raise low (by omega),
    PathWord W d,pathPoint K,univ \ R,fun x hx => outside_slice K S x (mem_sdiff.mp hx).2,
    (R \ A).image line,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_sdiff_of_subset sub]
    omega
  intro z good
  rw [diagonal_input,val,path_sum]
  by_cases hz : z.1 = z.2
  · have eq : z = line z.1 := Prod.ext rfl hz.symm
    have mem : z ∈ A.image line ↔ z.1 ∈ A := by
      constructor
      · intro h
        obtain ⟨x,hx,hz'⟩ := mem_image.mp h
        rw [← hz']
        exact hx
      · exact fun h => mem_image.mpr ⟨_,h,eq.symm⟩
    have back (h : z.1 ∈ R) : z.1 ∈ A := by
      by_contra out
      exact good (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨h,out⟩,eq.symm⟩)
    have iffA : z.1 ∈ A ↔ z.1 ∈ R := ⟨fun h => sub h,back⟩
    by_cases h : z.1 ∈ R <;> simp [← hz,mem,iffA,h]
  · have out : z ∉ A.image line := by
      intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hz rfl
    simp [hz,out]

theorem slice_trade (K : Type) [Field K] (a y : W) (pos : 0 < s) (room : s ≤ Fintype.card W)
    (root : c 0 = true) (cross : d ≤ (boundary c d).card) :
    SliceBudget K a y d s c b t ↔ s^d ≤ b+t := by
  constructor
  · rintro ⟨U,cap,G,low,I,f,T,free,E,few,ok⟩
    have bound := slice_price (U := U) a y (⟨0,pos⟩ : Fin s) root cross le_rfl low
      (by simpa only [Fintype.card_fin,jointDim] using cap) f T free E ok
    rw [Fintype.card_fin] at bound
    omega
  · intro budget
    obtain ⟨S,_,sz⟩ := exists_subset_card_eq (show s ≤ (univ : Finset W).card by simpa using room)
    rw [← sz] at budget ⊢
    exact slice_attain K a y S c budget

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
