import DeltaCircuitAlgebraicComplexity.ValiantWireFacingSandwich
import DeltaCircuitAlgebraicComplexity.ValiantWireMotionPivots

/-! If the replaceable factor sees every column endpoint it can mix
columns arbitrarily without touching the other factor. Rows are dual. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {s : E → Bool} {c : Ends E Bool} {b : Bool} {U V : Table E K w}

def seesCols (s : E → Bool) (c : Ends E Bool) (b : Bool) : Prop :=
  ∀ e, (if s e then c.1 e else c.2 e) = !b

def seesRows (s : E → Bool) (c : Ends E Bool) (b : Bool) : Prop :=
  ∀ e, (if s e then c.2 e else c.1 e) = !b

def patchCol (s : E → Bool) (z : Input E w) (y : Word E w) :=
  splice (face s) z (dup y)

def patchRow (s : E → Bool) (z : Input E w) (x : Word E w) :=
  splice (face s) (dup x) z

def view (c : Ends E Bool) (o : Input E w) (b : Bool) (z : Input E w) :=
  if b then splice c z o else splice c o z

def held (c : Ends E Bool) (o : Input E w) (U V : Table E K w) (b : Bool) (z : Input E w) :=
  if b then V (splice c o z) else U (splice c z o)

omit [Fintype E] in
theorem factor (f : Table E K w) (z : Input E w) :
    replace c o U V b f z = held c o U V b z * f (view c o b z) := by
  cases b <;> simp [held,view,replace,piece,mul_comm]

omit [Fintype E] in
theorem column_views (cover : seesCols s c b) (z : Input E w) (y : Word E w) :
    colWord s (view c o b z) = colWord s z ∧
    view c o b (patchCol s z y) = patchCol s (view c o b z) y ∧
    view c o (!b) (patchCol s z y) = view c o (!b) z := by
  refine ⟨?_,?_,?_⟩
  · funext e
    have h := cover e
    cases b <;> cases hs : s e <;> simp [hs] at h <;> simp [colWord,view,splice,hs,h]
  all_goals
    apply Prod.ext <;> funext e <;> have h := cover e
    all_goals cases b <;> cases hs : s e <;> simp [hs] at h <;>
      simp [view,patchCol,face,splice,hs,h]

omit [Fintype E] in
theorem row_views (cover : seesRows s c b) (z : Input E w) (x : Word E w) :
    rowWord s (view c o b z) = rowWord s z ∧
    view c o b (patchRow s z x) = patchRow s (view c o b z) x ∧
    view c o (!b) (patchRow s z x) = view c o (!b) z := by
  refine ⟨?_,?_,?_⟩
  · funext e
    have h := cover e
    cases b <;> cases hs : s e <;> simp [hs] at h <;> simp [rowWord,view,splice,hs,h]
  all_goals
    apply Prod.ext <;> funext e <;> have h := cover e
    all_goals cases b <;> cases hs : s e <;> simp [hs] at h <;>
      simp [view,patchRow,face,splice,hs,h]

omit [Fintype E] [Field K] in
theorem held_same {z t : Input E w} (eq : view c o (!b) t = view c o (!b) z) :
    held c o U V b t = held c o U V b z := by
  cases b <;> simp [view] at eq <;> simp [held,eq]

theorem mix_columns (cover : seesCols s c b) (f : Table E K w) (M : Square E K w) :
    write s (read s (replace c o U V b f) * M) ∈
      LinearMap.range (Motion.partner c o U V b) := by
  let g : Table E K w := fun z => ∑ y, f (patchCol s z y) * M y (colWord s z)
  refine ⟨g,?_⟩
  change replace c o U V b g = _
  funext z
  have eq (y) : assemble s (rowWord s z) y = patchCol s z y := by
    have hy : colWord s (dup y) = y := by funext e; simp [colWord,dup]
    simpa only [hy,patchCol] using assemble_words s z (dup y)
  rw [factor]
  simp only [g,write,Matrix.mul_apply,read,Matrix.of_apply,eq,mul_sum]
  apply sum_congr rfl
  intro y _
  obtain ⟨hv,free,fixed⟩ := column_views (o := o) cover z y
  rw [factor,held_same fixed,free,hv,mul_assoc]

theorem mix_rows (cover : seesRows s c b) (f : Table E K w) (M : Square E K w) :
    write s (M * read s (replace c o U V b f)) ∈
      LinearMap.range (Motion.partner c o U V b) := by
  let g : Table E K w := fun z => ∑ x, M (rowWord s z) x * f (patchRow s z x)
  refine ⟨g,?_⟩
  change replace c o U V b g = _
  funext z
  have eq (x) : assemble s x (colWord s z) = patchRow s z x := by
    have hx : rowWord s (dup x) = x := by funext e; simp [rowWord,dup]
    simpa only [hx,patchRow] using assemble_words s (dup x) z
  rw [factor]
  simp only [g,write,Matrix.mul_apply,read,Matrix.of_apply,eq,mul_sum]
  apply sum_congr rfl
  intro x _
  obtain ⟨hv,free,fixed⟩ := row_views (o := o) cover z x
  rw [factor,held_same fixed,free,hv,mul_left_comm]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
