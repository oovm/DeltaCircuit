import DeltaCircuitAlgebraicComplexity.ValiantSweepSliceFormula

/-! Use the left endpoint to absorb a path whenever it visits a
discarded state. Each such point function is charged to a single
endpoint even if the path leaves the alphabet many times. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {K W : Type} [Field K] [Fintype W] {d : ℕ}

def kept (S : Finset W) (d : ℕ) : Finset (PathWord W d) :=
  univ.filter fun x => ∀ i, x i ∈ S

def axis (K : Type) [Field K] (a : W) : W → K := fun x => if x = a then 1 else 0

def alphabetSpace (K : Type) [Field K] (S : Finset W) (j : Pin d) : Submodule K (W → K) :=
  if j.2 then ⊥ else Submodule.span K (↑((univ \ S).image (axis K)) : Set (W → K))

theorem alphabet_room (K : Type) [Field K] (S : Finset W) (a : Fin d) :
    S.card + jointDim (alphabetSpace K S) a ≤ Fintype.card W := by
  let T := (univ \ S).image (axis K)
  have dim := finrank_span_le_card (R := K) (T : Set (W → K))
  have le : Module.finrank K (Submodule.span K (T : Set (W → K))) ≤ T.card := by
    simpa using dim
  have size : T.card ≤ Fintype.card W - S.card := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ S),card_univ]
  have sub := card_le_univ S
  change S.card + (Module.finrank K (Submodule.span K (T : Set (W → K))) +
    Module.finrank K (⊥ : Submodule K (W → K))) ≤ Fintype.card W
  simpa using (show S.card + Module.finrank K (Submodule.span K (T : Set (W → K))) ≤
    Fintype.card W by omega)

def pathPoint (K : Type) [Field K] (x : PathWord W d) (z : Ports W d) : K :=
  if z = line x then 1 else 0

theorem outside_slice (K : Type) [Field K] (S : Finset W) (x : PathWord W d)
    (out : x ∉ kept S d) : InSlice (alphabetSpace K S) (pathPoint K x) := by
  have miss : ¬ ∀ i, x i ∈ S := fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨i,hi⟩ := not_forall.mp miss
  let j : Pin d := (i,false)
  have mem : axis K (x i) ∈ alphabetSpace K S j := by
    apply Submodule.subset_span
    exact mem_image.mpr ⟨x i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,rfl⟩
  refine ⟨j,fun z => ?_⟩
  have eq : (fun y => pathPoint K x (putPin j y z)) =
      pathPoint K x (putPin j (x i) z) • axis K (x i) := by
    funext y
    by_cases h : y = x i
    · subst y
      simp [axis]
    have diff : putPin j y z ≠ line x := by
      intro he
      apply h
      simpa [putPin,pin,j,line] using congrArg (fun u : Ports W d => u.1 i) he
    simp [pathPoint,axis,h,diff]
  rw [eq]
  exact Submodule.smul_mem _ _ mem

theorem kept_count (S : Finset W) (d : ℕ) : (kept S d).card = S.card^d := by
  let embed := fun (x : Fin d → ↥S) (i : Fin d) => (x i).val
  have inj : Function.Injective embed :=
    fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  have eq : kept S d = univ.image embed := by
    ext x
    constructor
    · intro h
      exact mem_image.mpr ⟨fun i => ⟨x i,(mem_filter.mp h).2 i⟩,mem_univ _,rfl⟩
    · intro h
      obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,fun i => (y i).property⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

omit [Fintype W] in
theorem path_sum (K : Type) [Field K] (R : Finset (PathWord W d)) (z : Ports W d) :
    subtotal (pathPoint K) R z = if z.1 ∈ R then (if z.1 = z.2 then 1 else 0) else 0 := by
  have eq (x : PathWord W d) : pathPoint K x z =
      if x = z.1 then (if z.1 = z.2 then 1 else 0) else 0 := by
    simp only [pathPoint,line,Prod.ext_iff]
    split_ifs <;> grind
  simp only [subtotal,eq,sum_ite_eq']

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
