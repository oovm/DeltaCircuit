import DeltaCircuitAlgebraicComplexity.ValiantWireOneMore

/-! A new cut can use an arbitrary prescribed first factor and every
possible second factor. The readout can depend on the first factor. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w b : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

def slot (d : Ends E Bool) (o : Input E w) (f : Table E K w) :
    Table E K w →ₗ[K] Table E K w where
  toFun := piece d o f
  map_add' g k := by funext z; simp [piece,mul_add]
  map_smul' t g := by funext z; simp [piece,mul_left_comm]

omit [Fintype I] in
theorem slot_room (W : Submodule K (Table E K w)) (c d : Ends E Bool)
    (wd : m ≤ crossings d) (less : cost d < cost c) (f : Table E K w)
    (F : Table E K w) (mem : F ∈ W ⊔ LinearMap.range (slot d o f)) :
    OneMore cost m c W F := by
  obtain ⟨G,inside,_,⟨g,rfl⟩,rfl⟩ := Submodule.mem_sup.mp mem
  refine ⟨d,wd,less,G,inside,?_⟩
  rw [add_sub_cancel_left]
  apply cutRank_le
  change Separated (fun x y => piece d o f g (splice d x y)) 1
  simp only [piece,splice_left,splice_right]
  exact Separated.single _ _

theorem Preferred.slot_test [IsAlgClosed K] (h : Preferred cost m o a u v)
    (S : Finset I) (c d : Ends E Bool) (wc : m ≤ crossings c) (wd : m ≤ crossings d)
    (same : ∀ i ∈ S, a i = c) (less : cost d < cost c) (side : I → Bool)
    (f : Table E K w) :
    ∃ φ : Table E K w →ₗ[K] K,
      outside S o a u v side ≤ LinearMap.ker φ ∧
      (∀ g, φ (piece d o f g) = 0) ∧
      (∀ i j : ↥S, φ (piece c o (u i) (v j)) = if i = j then 1 else 0) ∧
      φ (agree K) = (S.card : K) := by
  obtain ⟨φ,kill,read⟩ := h.extra_test S c wc same side _
    (slot_room (o := o) _ c d wd less f)
  have keep := le_sup_left.trans kill
  refine ⟨φ,keep,fun g => ?_,fun i j => ?_,?_⟩
  · exact LinearMap.mem_ker.mp (kill (Submodule.mem_sup_right
      (show piece d o f g ∈ LinearMap.range (slot d o f) from ⟨g,rfl⟩)))
  · rw [← block_single S c o u v i j,read]
    simp [Matrix.trace,Matrix.single_apply,ite_and]
    by_cases e : i = j
    · subst j; simp
    · simp [e,Ne.symm e]
  · have hit := LinearMap.mem_ker.mp (keep (h.toLeast.gap_mem S c same side))
    rw [map_sub,sub_eq_zero,read,Matrix.trace_one,Fintype.card_coe] at hit
    exact hit

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
