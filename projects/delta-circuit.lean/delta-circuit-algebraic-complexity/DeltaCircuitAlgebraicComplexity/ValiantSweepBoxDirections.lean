import DeltaCircuitAlgebraicComplexity.ValiantSweepTransverse

/-! On actual ports, the two secondary readings are e and c XOR e.
The row and column predicates need not descend to the spliced ports. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n r t : ℕ} {c e : Side} {f : Ports Q d → K}

def turnCut (c e : Side) : Side := fun i => c i ^^ e i

def cutTable (c : Side) (f : Ports Q d → K) (x y : Ports Q d) := f (join c x y)

theorem straight_recut (c : Side) (low : Separated (cutTable e f) r) :
    Separated (recutTable (join e) (join e) (cutTable c f)) r := by
  let p := fun z : Ports Q d × Ports Q d => join c z.1 z.2
  have pulled := pull_table low p p
  simp only [cutTable,p,commute_mix c e] at pulled
  exact pulled

theorem turn_join (c e : Side) (x y z w : Ports Q d) :
    join (turnCut c e) (join c x y) (join c z w) = join c (join e x z) (join e w y) := by
  apply Prod.ext <;> funext i
  · cases hc : c i.val <;> cases he : e i.val <;> simp [join,turnCut,hc,he]
  · cases hc : c (i.val+1) <;> cases he : e (i.val+1) <;> simp [join,turnCut,hc,he]

theorem turned_recut (low : Separated (cutTable (turnCut c e) f) r) :
    Separated (recutTable (join e) (flip (join e)) (cutTable c f)) r := by
  let p := fun z : Ports Q d × Ports Q d => join c z.1 z.2
  have pulled := pull_table low p p
  simp only [cutTable,p,turn_join] at pulled
  exact pulled

def boxSource (f : Ports Q d → K) (c : Side) (L T : Ports Q d → Prop) :=
  masked L T (cutTable c f)

variable {g : J → Ports Q d → K} {i j k : J} {L T : Ports Q d → Prop}

theorem box_as_product (g : J → Ports Q d → K) (i j : J) (c : Side) (L T : Ports Q d → Prop) :
    boxRow g i c L T j = boxSource (g i) c L T * cutTable c (g j) := by
  funext x y
  by_cases h : L x ∧ T y <;> simp [boxRow,boxSource,cutTable,masked,h]

theorem box_direction_conflict [Fintype Q]
    (one : Separated (cutTable c (g i)) 1) (left : Separated (cutTable e (g j)) 1)
    (right : Separated (cutTable (turnCut c e) (g k)) t)
    (source : Separated (recutTable (join e) (join e) (boxSource (g i) c L T)) r)
    (high : BoxHigh (boxRow g i c L T j) (r * (r * (n+t) * (n+t)))) :
    BoxHigh (boxRow g i c L T j + boxRow g i c L T k) n := by
  have same (x : Ports Q d) : join e x x = x := by ext l <;> simp [join]
  rw [box_as_product] at high
  rw [box_as_product,box_as_product]
  exact transverse_conflict same same (straight_recut c left) (turned_recut right)
    (masked_cost L T one) source high

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
