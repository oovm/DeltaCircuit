import DeltaCircuitAlgebraicComplexity.ValiantWireCrossedWitness

/-! A separate injection on every wire, shared by its two endpoints.
Every restriction preserves the target and weakly decreases all cut ranks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Box
open Finset Matrix
open scoped Classical

variable {E K I J D : Type} [Field K] [Fintype E] [Fintype I] [Fintype J] [Fintype D]
  {u v w : ℕ}

abbrev Map (E : Type) (v w : ℕ) := E → (Fin v ↪ Fin w)

def lift (e : Map E v w) (z : Ends E (Fin v)) : Ends E (Fin w) :=
  (fun j => e j (z.1 j),fun j => e j (z.2 j))

def pull (e : Map E v w) (F : Ends E (Fin w) → K) : Ends E (Fin v) → K :=
  fun z => F (lift e z)

omit [Fintype E] [Field K] in
theorem compose (e : Map E v w) (g : Map E u v) (F : Ends E (Fin w) → K) :
    pull g (pull e F) = pull (fun j => (g j).trans (e j)) F := rfl

omit [Fintype E] in
theorem target (K : Type) [Field K] (e : Map E v w) (z : Ends E (Fin v)) :
    agree K (lift e z) = agree K z := by
  have iff : (lift e z).1 = (lift e z).2 ↔ z.1 = z.2 := by
    constructor
    · exact fun h => funext fun j => (e j).injective (congrFun h j)
    · intro h
      simp [lift,h]
  by_cases h : z.1 = z.2 <;> simp [agree,iff,h]

omit [Fintype E] in
theorem total (F : I → Ends E (Fin w) → K) (eq : ∀ z, agree K z = ∑ i, F i z)
    (e : Map E v w) (z : Ends E (Fin v)) :
    agree K z = ∑ i, pull e (F i) z :=
  (target K e z).symm.trans (eq _)

omit [Fintype E] in
theorem commute (e : Map E v w) (a : Ends E Bool) (x y : Ends E (Fin v)) :
    lift e (splice a x y) = splice a (lift e x) (lift e y) := by
  apply Prod.ext <;> funext k <;> simp only [lift,splice] <;> split <;> rfl

theorem monotone (e : Map E v w) (a : Ends E Bool) (F : Ends E (Fin w) → K) :
    cutRank a (pull e F) ≤ cutRank a F := by
  obtain ⟨T,ft,U,V,num,h⟩ := factor_rank (fun x y => F (splice a x y))
  refine cutRank_le ⟨T,ft,fun i => U i ∘ lift e,fun i => V i ∘ lift e,num,?_⟩
  intro x y
  exact (congrArg F (commute e a x y)).trans (h _ _)

theorem disjoint (room : Fintype.card E * v ≤ w) :
    ∃ e : Map E v w, ∀ i j, i ≠ j → ∀ x y, e i x ≠ e j y := by
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (E × Fin v) ≤ Fintype.card (Fin w) by simpa using room)
  let e : Map E v w := fun i => ⟨fun x => enc (i,x),
    fun _ _ h => congrArg Prod.snd (enc.injective h)⟩
  exact ⟨e,fun i j ne x y h => ne (congrArg Prod.fst
    (enc.injective (show enc (i,x) = enc (j,y) from h)))⟩

theorem remove_crossed (K : Type) [Field K] [Nonempty J] [Nonempty D]
    (room : Fintype.card (Crossed.W J D) * v ≤ w) :
    ∃ e : Map (Crossed.W J D) v w, pull e (Crossed.crossed K) = 0 := by
  obtain ⟨e,sep⟩ := disjoint room
  refine ⟨e,?_⟩
  funext z
  apply Crossed.avoid
  intro j a
  exact sep (j,a,false) (j,a,true) (by simp) _ _

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Box
