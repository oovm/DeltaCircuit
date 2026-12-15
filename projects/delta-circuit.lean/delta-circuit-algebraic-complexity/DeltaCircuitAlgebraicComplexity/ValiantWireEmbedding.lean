import DeltaCircuitAlgebraicComplexity.ValiantBranchTreeFamily

/-! Restricting the alphabet and adding idle wires preserve a decomposition's entire budget. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E D : Type} [Field K] [Fintype D] [Fintype E] {m w v b : ℕ}

/-- A restriction acts on the original summands, before any cancellation. -/
theorem WireSum.restrict (h : WireSum K E m w b) (le : v ≤ w) : WireSum K E m v b := by
  obtain ⟨I,fi,c,g,r,wide,low,eq,cost⟩ := h
  let lift (z : Ends E (Fin v)) : Ends E (Fin w) :=
    (Fin.castLE le ∘ z.1,Fin.castLE le ∘ z.2)
  refine ⟨I,fi,c,fun i => g i ∘ lift,r,wide,?_,?_,cost⟩
  · intro i
    obtain ⟨A,fa,u,t,card,sep⟩ := low i
    refine ⟨A,fa,fun j => u j ∘ lift,fun j => t j ∘ lift,card,fun x y => ?_⟩
    have comm : lift (splice (c i) x y) = splice (c i) (lift x) (lift y) := by
      apply Prod.ext <;> funext e <;> simp only [lift,splice,Function.comp_apply] <;>
        split <;> rfl
    exact (congrArg (g i) comm).trans (sep (lift x) (lift y))
  · intro z
    refine Eq.trans ?_ (eq (lift z))
    have iff : (lift z).1 = (lift z).2 ↔ z.1 = z.2 := by
      constructor
      · exact fun e => funext fun j => Fin.ext (congrArg (@Fin.val w) (congrFun e j))
      · intro e
        simp [lift,e]
    by_cases hz : z.1 = z.2 <;> simp [agree,iff,hz]

def extendCut (e : E ↪ D) (c : Ends E Bool) : Ends D Bool :=
  (Function.extend e c.1 (fun _ => false),Function.extend e c.2 (fun _ => false))

def pullEnds {Q : Type} (e : E ↪ D) (z : Ends D Q) : Ends E Q := (z.1 ∘ e,z.2 ∘ e)

theorem extend_wide (e : E ↪ D) (c : Ends E Bool) :
    crossings c ≤ crossings (extendCut e c) := by
  unfold crossings
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa [extendCut,e.injective.extend_apply] using (mem_filter.mp hi).2

/-- Both ends of every newly added wire stay on the first side, so a
single local indicator suffices even when the old cuts are all different. -/
theorem WireSum.pad (h : WireSum K E m w b) (e : E ↪ D) : WireSum K D m w b := by
  obtain ⟨I,fi,c,g,r,wide,low,eq,cost⟩ := h
  let ok (z : Ends D (Fin w)) := ∀ j, j ∉ Set.range e → z.1 j = z.2 j
  let mask (z : Ends D (Fin w)) : K := if ok z then 1 else 0
  refine ⟨I,fi,fun i => extendCut e (c i),fun i z => mask z * g i (pullEnds e z),r,
    fun i => (wide i).trans (extend_wide e _),?_,?_,cost⟩
  · intro i
    obtain ⟨A,fa,u,t,card,sep⟩ := low i
    refine ⟨A,fa,fun j x => mask x * u j (pullEnds e x),fun j y => t j (pullEnds e y),
      card,fun x y => ?_⟩
    have comm : pullEnds e (splice (extendCut e (c i)) x y) =
        splice (c i) (pullEnds e x) (pullEnds e y) := by
      ext j <;> simp [pullEnds,splice,extendCut,e.injective.extend_apply]
    have side (j : D) (hj : j ∉ Set.range e) :
        (extendCut e (c i)).1 j = false ∧ (extendCut e (c i)).2 j = false := by
      simp [extendCut,Function.extend,show ¬∃ i, e i = j from hj]
    have test : ok (splice (extendCut e (c i)) x y) ↔ ok x := by
      unfold ok
      exact forall_congr' fun j => forall_congr' fun hj => by simp [splice,(side j hj).1,(side j hj).2]
    simp only [mask,test,comm]
    dsimp only at sep
    rw [sep (pullEnds e x) (pullEnds e y),mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
  · intro z
    rw [← mul_sum,← eq]
    have full : z.1 = z.2 ↔ ok z ∧ (pullEnds e z).1 = (pullEnds e z).2 := by
      constructor
      · intro h
        simp [ok,pullEnds,h]
      · rintro ⟨outside,inside⟩
        funext j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i,rfl⟩ := hj
          exact congrFun inside i
        · exact outside j hj
    by_cases a : ok z <;> simp [agree,full,mask,a]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
