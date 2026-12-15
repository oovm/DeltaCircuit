import DeltaCircuitAlgebraicComplexity.ValiantWireFreeRow

/-! Count only directions in a fixed ambient subspace. Each new row
is independent even modulo *all* outside right-factor replacements. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Module Submodule
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def space (o : Input E w) (a : I → Ends E Bool) (u v : I → Table E K w)
    (R : Finset I) := outside R o a u v (fun _ => false)

omit [Fintype E] in
theorem in_space {R : Finset I} {i : I} (hi : i ∉ R) (f : Table E K w) :
    piece (a i) o (u i) f ∈ space o a u v R := by
  refine ⟨Pi.single i f,?_⟩
  change ∑ j ∈ univ \ R, piece (a j) o (u j) ((Pi.single i f : I → Table E K w) j) = _
  rw [sum_eq_single_of_mem i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)]
  · rw [Pi.single_eq_same]
  · intro j _ ne
    funext z
    simp [piece,Pi.single_eq_of_ne ne]

omit [Fintype E] in
theorem space_anti {S R : Finset I} (sub : S ⊆ R) :
    space o a u v R ≤ space o a u v S := by
  rintro _ ⟨f,rfl⟩
  change (∑ j ∈ univ \ R, piece (a j) o (u j) (f j)) ∈ _
  exact Submodule.sum_mem _ fun j hj =>
    in_space (fun mem => (mem_sdiff.mp hj).2 (sub mem)) _

def mass (W : Submodule K (Table E K w)) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) (R : Finset I) :=
  finrank K ↥(W ⊓ space o a u v R)

theorem Least.gain (h : Least m o a u v) (W : Submodule K (Table E K w))
    (S R : Finset I) (ne : S.Nonempty) (sub : S ⊆ R)
    (same : ∀ i ∈ S, ∀ j ∈ S, a i = a j)
    (inside : ∀ i ∈ S, ∀ j ∈ S, piece (a i) o (u i) (v j) ∈ W) :
    ∃ i ∈ S, mass W o a u v R + S.card ≤ mass W o a u v (R.erase i) := by
  obtain ⟨i,hi,free⟩ := h.free_row S ne same (fun _ => false)
  let B := W ⊓ space o a u v R
  let Z := W ⊓ space o a u v (R.erase i)
  let row := fun j => piece (a i) o (u i) (v j)
  let F : (↥S → K) →ₗ[K] Table E K w :=
    { toFun := fun c => ∑ j : ↥S, c j • row j
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have key (c : ↥S → K) (mem : F c ∈ B) : c = 0 := by
    let d : I → K := fun j => if h : j ∈ S then c ⟨j,h⟩ else 0
    have eq : (∑ j ∈ S, d j • row j) = F c := by
      rw [← sum_finset_coe]
      exact sum_congr rfl fun j _ => by simp [d,j.property]
    have ok : (∑ j ∈ S, d j • row j) ∈ space o a u v S := by
      rw [eq]
      exact space_anti sub mem.2
    funext j
    simpa [d,j.property] using free d ok j j.property
  have inject : Function.Injective F := (injective_iff_map_eq_zero _).mpr
    fun c eq => key c (eq.symm ▸ B.zero_mem)
  have disj : Disjoint B F.range := Submodule.disjoint_def.mpr (by
    rintro _ mem ⟨c,rfl⟩
    rw [key c mem,map_zero])
  have inc : B ⊔ F.range ≤ Z := by
    apply sup_le (inf_le_inf_left _ (space_anti (erase_subset i R)))
    rintro _ ⟨c,rfl⟩
    exact Submodule.sum_mem Z fun j _ => Z.smul_mem _
      ⟨inside i hi _ j.property,in_space (notMem_erase i R) _⟩
  have equality := Submodule.finrank_sup_add_finrank_inf_eq B F.range
  rw [disj.eq_bot,finrank_bot,add_zero,LinearMap.finrank_range_of_inj inject,
    Module.finrank_pi,Fintype.card_coe] at equality
  exact ⟨i,hi,equality.ge.trans (Submodule.finrank_mono inc)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
