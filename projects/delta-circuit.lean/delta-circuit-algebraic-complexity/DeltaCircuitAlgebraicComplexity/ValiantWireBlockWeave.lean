import DeltaCircuitAlgebraicComplexity.ValiantWireFiberPair

/-! Direct and crossed readings on disjoint blocks, with a separate
choice of orientation on each block for every native cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

abbrev BlockWord (L R : Set E) (w : ℕ) := (L → Fin w) × (R → Fin w)

def writeBlocks (L R : Set E) (b : E → Fin w) (x : BlockWord L R w) (e : E) :=
  if hl : e ∈ L then x.1 ⟨e,hl⟩ else if hr : e ∈ R then x.2 ⟨e,hr⟩ else b e

def blockTest (L R : Set E) (b : E → Fin w) (x y : BlockWord L R w) : Input E w :=
  (writeBlocks L R b x,writeBlocks L R b y)

def runs (c : Ends E Bool) (L : Set E) (d : Bool) : Prop :=
  ∀ e ∈ L, c.1 e = d ∧ c.2 e = !d

theorem blockTest_eq (L R : Set E) (apart : Disjoint L R) (b : E → Fin w)
    (x y : BlockWord L R w) :
    onBlock K (L ∪ R) (blockTest L R b x y) = if x = y then 1 else 0 := by
  unfold onBlock
  congr 1
  apply propext
  constructor
  · intro h
    apply Prod.ext
    · funext i
      simpa [blockTest,writeBlocks,i.property] using h i (Or.inl i.property)
    · funext j
      have off : j.val ∉ L := fun hj => Set.disjoint_left.mp apart hj j.property
      simpa [blockTest,writeBlocks,off,j.property] using h j (Or.inr j.property)
  · rintro rfl _ _
    rfl

omit [Fintype E] in
theorem charge_splice {X : Type} (c : Ends E Bool) (o : Input E w)
    (D : X → Input E w) (T : X → X → Input E w)
    (matchCut : (∀ x y, T x y = splice c (D x) (D y)) ∨
      (∀ x y, T x y = splice c (D y) (D x))) :
    Charge c o T 1 := by
  rcases matchCut with first | second
  · refine ⟨Unit,Unit,inferInstance,inferInstance,fun _ => (),fun _ => (),
      fun x _ => splice c (D x) o,fun p => splice c o (D p.2),by simp,Or.inl ?_⟩
    intro x y
    simp only [first,splice_left,splice_right,and_self]
  · refine ⟨Unit,Unit,inferInstance,inferInstance,fun _ => (),fun _ => (),
      fun x _ => splice c o (D x),fun p => splice c (D p.2) o,by simp,Or.inr ?_⟩
    intro x y
    simp only [second,splice_left,splice_right,and_self]

omit [Fintype E] in
theorem weave (L R : Set E) (b : E → Fin w) (c : Ends E Bool) (l r : Bool)
    (hl : runs c L l) (hr : runs c R r) (x y : BlockWord L R w) :
    splice c (blockTest L R b x x) (blockTest L R b y y) =
      blockTest L R b (if l then y.1 else x.1, if r then y.2 else x.2)
        (if l then x.1 else y.1, if r then x.2 else y.2) := by
  apply Prod.ext <;> funext e
  all_goals
    by_cases left : e ∈ L
    · cases l <;> simp [splice,blockTest,writeBlocks,left,(hl e left).1,(hl e left).2]
    · by_cases right : e ∈ R
      · cases r <;> simp [splice,blockTest,writeBlocks,left,right,(hr e right).1,(hr e right).2]
      · simp [splice,blockTest,writeBlocks,left,right]

omit [Fintype E] in
theorem blockTest_charge (L R : Set E) (b : E → Fin w) (c : Ends E Bool) (o : Input E w)
    (l r : Bool) (hl : runs c L l) (hr : runs c R r) :
    Charge c o (blockTest L R b) 1 ∨ Charge c o (twist (blockTest L R b)) 1 := by
  let D := fun x => blockTest L R b x x
  cases l <;> cases r
  · exact Or.inl (charge_splice c o D _ (Or.inl fun x y => (weave L R b c false false hl hr x y).symm))
  · exact Or.inr (charge_splice c o D _ (Or.inr fun x y => (weave L R b c false true hl hr y x).symm))
  · exact Or.inr (charge_splice c o D _ (Or.inl fun x y => (weave L R b c true false hl hr x y).symm))
  · exact Or.inl (charge_splice c o D _ (Or.inr fun x y => (weave L R b c true true hl hr y x).symm))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
