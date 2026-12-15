import DeltaCircuitAlgebraicComplexity.ValiantSpecializeCharacteristic
import DeltaCircuitAlgebraicComplexity.ValiantForkFamily
import DeltaCircuitAlgebraicComplexity.ValiantSquareGrid

/-! Integer forms of all three candidate families specialize to their exact field definitions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Chain Fork LocalWitness
variable {I Q σ K : Type} [Field K] [Fintype Q]

def line [DecidableEq Q] : List I → Q → Q → MvPolynomial (Var I Q) ℤ
  | [], a, b => if a = b then 1 else 0
  | i::l, a, b => ∑ j, line l a j * X (i,j,b)

theorem line_over [DecidableEq Q] (K : Type) [Field K] (l : List I) (a b : Q) :
    over K (line l a b) = entry K l a b := by
  unfold over
  induction l generalizing b with
  | nil => rw [line,entry]; split <;> simp
  | cons i l ih => simp only [line,entry,map_sum,map_mul,map_X,ih]

def fork : (t : Shape) → (Fork.Label Q t → MvPolynomial σ ℤ) → Q → MvPolynomial σ ℤ
  | .tip, w, a => w a
  | .node l r, w, a => ∑ z : Q × Q,
      fork l (fun i => w (.inr (.inl i))) z.1 *
      fork r (fun i => w (.inr (.inr i))) z.2 * w (.inl (a,z))

theorem fork_over (K : Type) [Field K] (t : Shape) (w : Fork.Label Q t → MvPolynomial σ ℤ)
    (a : Q) : over K (fork t w a) = state t (fun i => over K (w i)) a := by
  unfold over
  induction t generalizing a with
  | tip => rfl
  | node l r hl hr => simp only [fork,state,Fork.join,map_sum,map_mul,hl,hr]

def grid (n : ℕ) : MvPolynomial (LocalWitness.Label (SquareGrid.Vertex n) SquareGrid.Port) ℤ :=
  ∑ e : SquareGrid.Edge n → Bool, ∏ v : SquareGrid.Vertex n, X (v,SquareGrid.view e v)

theorem grid_over (K : Type) [Field K] (n : ℕ) :
    over K (grid n) = (SquareGrid.family K).poly n := by
  unfold over grid
  rw [map_sum]
  simp only [map_prod,map_X]
  change _ = LocalWitness.partition K (SquareGrid.wire n)
  unfold LocalWitness.partition
  apply sum_congr
  · exact Finset.ext (fun e => by simp)
  · intro e _
    rfl

def pathTask (n : ℕ) : MvPolynomial (Vars n) ℤ := line (slots n) 0 0
def treeTask (n : ℕ) : MvPolynomial (Fork.Label (Fin (n+1)) (Fork.balanced n)) ℤ :=
  fork (Fork.balanced n) X 0

theorem path_over (K : Type) [Field K] (n : ℕ) :
    over K (pathTask n) = (Chain.family K).poly n := line_over K (slots n) 0 0

theorem tree_over (K : Type) [Field K] (n : ℕ) :
    over K (treeTask n) = (Fork.family K Fork.balanced).poly n := by
  rw [treeTask,fork_over]
  simp only [over,map_X]
  rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
