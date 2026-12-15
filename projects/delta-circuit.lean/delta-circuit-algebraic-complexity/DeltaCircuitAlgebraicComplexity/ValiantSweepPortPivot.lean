import DeltaCircuitAlgebraicComplexity.ValiantSweepPortFormula
import DeltaCircuitAlgebraicComplexity.ValiantCommonKernel

/-! Local interpolation on one alphabet block. Left pivot states
are removed before selecting the right pivots. The two annihilators
meet only at a free coordinate, with pairing exactly one over any field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Submodule
open scoped Classical

variable {Q K A B : Type} [Field K] [Fintype Q] [Fintype A] [Fintype B]

theorem select_pins (u : A → Q → K) (S : Finset Q) :
    ∃ L ⊆ S, L.card ≤ Fintype.card A ∧ ∀ x ∈ S, ∃ h : Q → K,
      (∀ i ∉ L, h i = 0) ∧ ∀ a, ∑ i, h i * u a i = u a x := by
  let V : ↥S → A → K := fun x a => u a x.val
  obtain ⟨J,p,inj,spanEq,li⟩ := exists_linearIndependent' K V
  let _ := Fintype.ofInjective p inj
  let e := fun j => (p j).val
  let L := univ.image e
  have cost : L.card ≤ Fintype.card A := by
    apply card_image_le.trans
    rw [card_univ]
    simpa only [Module.finrank_pi] using li.fintype_card_le_finrank
  refine ⟨L,?_,cost,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (p j).property
  intro x hx
  have mem : V ⟨x,hx⟩ ∈ span K (Set.range (V ∘ p)) := by
    rw [spanEq]
    exact subset_span (Set.mem_range_self _)
  obtain ⟨c,rep⟩ := (mem_span_range_iff_exists_fun K).mp mem
  refine ⟨fun i => ∑ j, if e j = i then c j else 0,?_,?_⟩
  · intro i hi
    exact sum_eq_zero fun j hj => ite_eq_right fun h => hi (mem_image.mpr ⟨j,hj,h⟩)
  intro a
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simpa [e,Finset.sum_apply,V] using congrFun rep a

theorem paired_pins (u : A → Q → K) (v : B → Q → K)
    (room : Fintype.card A + Fintype.card B < Fintype.card Q) :
    ∃ l r : Q → K, (∀ a, ∑ i, l i * u a i = 0) ∧ (∀ b, ∑ i, r i * v b i = 0) ∧
      ∃ x : Q, ∀ i, l i * r i = if i = x then 1 else 0 := by
  obtain ⟨L,_,nl,left⟩ := select_pins u univ
  obtain ⟨R,sub,nr,right⟩ := select_pins v (univ \ L)
  have lt : (L ∪ R).card < (univ : Finset Q).card := by
    rw [card_univ]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add nl nr)) room
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨xl,xr⟩ := not_or.mp (mt mem_union.mpr out)
  obtain ⟨f,left0,lf⟩ := left x hx
  obtain ⟨g,right0,rg⟩ := right x (mem_sdiff.mpr ⟨hx,xl⟩)
  let diff := fun (h : Q → K) i => (if i = x then (1 : K) else 0) - h i
  refine ⟨diff f,diff g,fun a => ?_,fun b => ?_,x,fun i => ?_⟩
  · simp [diff,sub_mul,sum_sub_distrib,ite_mul,lf]
  · simp [diff,sub_mul,sum_sub_distrib,ite_mul,rg]
  by_cases hi : i = x
  · subst i
    simp [diff,left0 x xl,right0 x xr]
  by_cases h : i ∈ L
  · have hr : i ∉ R := fun t => (mem_sdiff.mp (sub t)).2 h
    simp [diff,hi,right0 i hr]
  · simp [diff,hi,left0 i h]

theorem paired_spans (U V : Submodule K (Q → K))
    (room : Module.finrank K U + Module.finrank K V < Fintype.card Q) :
    ∃ l r : Q → K, (∀ f ∈ U, ∑ i, l i * f i = 0) ∧ (∀ g ∈ V, ∑ i, r i * g i = 0) ∧
      ∃ x : Q, ∀ i, l i * r i = if i = x then 1 else 0 := by
  let basis := fun (S : Submodule K (Q → K)) => Module.finBasis K S
  let vec := fun (S : Submodule K (Q → K)) j => (basis S j).val
  obtain ⟨l,r,hl,hr,x,hx⟩ := paired_pins (vec U) (vec V) (by simpa using room)
  have extend (S : Submodule K (Q → K)) (z : Q → K)
      (kill : ∀ a, ∑ i, z i * vec S a i = 0) (f : Q → K) (hf : f ∈ S) :
      ∑ i, z i * f i = 0 := by
    let D : (Q → K) →ₗ[K] K := ∑ i, z i • (LinearMap.proj i : (Q → K) →ₗ[K] K)
    have zero (j) : D (vec S j) = 0 := by
      simpa [D,LinearMap.sum_apply] using kill j
    have repr := (basis S).sum_repr (⟨f,hf⟩ : S)
    have val : ∑ j, (basis S).repr ⟨f,hf⟩ j • vec S j = f := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply,vec] using congrArg S.subtype repr
    change (∑ i, z i * f i) = 0
    have hz : D f = 0 := by
      rw [← val,map_sum]
      simp only [map_smul,zero,smul_zero,sum_const_zero]
    simpa [D,LinearMap.sum_apply] using hz
  exact ⟨l,r,extend U l hl,extend V r hr,x,hx⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
