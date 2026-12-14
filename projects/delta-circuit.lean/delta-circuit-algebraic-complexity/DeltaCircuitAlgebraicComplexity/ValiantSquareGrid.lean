import DeltaCircuitAlgebraicComplexity.ValiantWitnessFamily

/-! The open square grid, with one Boolean label per actual edge.
Every real edge is read by both endpoints. Boundary ports are constant. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open LocalWitness MvPolynomial LowDegree

abbrev Vertex (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Edge (n : ℕ) := Bool × Fin n × Fin (n+1)
abbrev Port := Bool × Bool

variable {n : ℕ}

/-- The first bit selects the varying coordinate. The second selects
the forward or backward port along that axis. -/
def along (axis : Bool) (i j : Fin (n+1)) (forward : Bool) : Option (Edge n) :=
  if forward then
    if h : i.val < n then some (axis,⟨i.val,h⟩,j) else none
  else
    if h : 0 < i.val then some (axis,⟨i.val-1,by omega⟩,j) else none

def wire (n : ℕ) : Wire (Vertex n) Port (Edge n)
  | (i,j), (false,f) => along false i j f
  | (i,j), (true,f) => along true j i f

def point (axis : Bool) (i j : Fin (n+1)) : Vertex n :=
  if axis then (j,i) else (i,j)

theorem shared (axis : Bool) (i : Fin n) (j : Fin (n+1)) :
    wire n (point axis i.castSucc j) (axis,true) = some (axis,i,j) ∧
    wire n (point axis i.succ j) (axis,false) = some (axis,i,j) := by
  cases axis <;> simp [wire,point,along,i.isLt]

theorem boundary (axis : Bool) (j : Fin (n+1)) :
    wire n (point axis (Fin.last n) j) (axis,true) = none ∧
    wire n (point axis 0 j) (axis,false) = none := by
  cases axis <;> simp [wire,point,along]

def view (e : Edge n → Bool) (v : Vertex n) : Port → Bool :=
  value e ∘ wire n v

theorem recover (e : Edge n → Bool) (axis : Bool) (i : Fin n) (j : Fin (n+1)) :
    view e (point axis i.castSucc j) (axis,true) = e (axis,i,j) := by
  rw [view,Function.comp_apply,(shared axis i j).1,value]

theorem view_injective : Function.Injective (view (n := n)) := by
  intro e f h
  funext z
  rcases z with ⟨axis,i,j⟩
  rw [← recover e,← recover f,h]

def grid : Network Port where
  vertices := Vertex
  bits := Edge
  fv _ := inferInstance
  fb _ := inferInstance
  wire := wire

def family (K : Type) [Field K] := LocalWitness.family K grid

theorem in_vnp (K : Type) [Field K] : family K ∈ VNP K := by
  apply LocalWitness.in_vnp
  · refine ⟨1,2,fun n => ?_⟩
    change Fintype.card (Vertex n) ≤ _
    simp [Vertex,pow_two]
  · refine ⟨2,2,fun n => ?_⟩
    change Fintype.card (Edge n) ≤ _
    simp only [Edge,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem verifier_cost (K : Type) [Field K] (n : ℕ) :
    Formula (verifier K (wire n)) ((n+1)^2 * 161) := by
  simpa [Vertex,Port,pow_two] using cost K (wire n)

theorem grid_homogeneous (K : Type) [Field K] (n : ℕ) :
    ((family K).poly n).IsHomogeneous ((n+1)^2) := by
  have h := homogeneous K (wire n)
  rw [show Fintype.card (Vertex n) = (n+1)^2 by simp [Vertex,pow_two]] at h
  exact h

theorem separation (K : Type) [Field K] (h : family K ∉ VP K) : VP K ⊂ VNP K :=
  ⟨vp_subset_vnp,fun back => h (back (in_vnp K))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
