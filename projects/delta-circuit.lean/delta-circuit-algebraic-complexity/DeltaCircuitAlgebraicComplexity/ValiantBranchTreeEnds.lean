import DeltaCircuitAlgebraicComplexity.ValiantBranchWireTest

/-! Assign both endpoints of each binary tree edge to its incident vertices. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

open Fork

def Vertex : Shape → Type
  | .tip => Unit
  | .node l r => Unit ⊕ (Vertex l ⊕ Vertex r)

def Edge : Shape → Type
  | .tip => Empty
  | .node l r => Bool ⊕ (Edge l ⊕ Edge r)

instance vertices : (t : Shape) → Fintype (Vertex t)
  | .tip => (inferInstance : Fintype Unit)
  | .node l r =>
    let _ := vertices l
    let _ := vertices r
    (inferInstance : Fintype (Unit ⊕ (Vertex l ⊕ Vertex r)))

instance edges : (t : Shape) → Fintype (Edge t)
  | .tip => (inferInstance : Fintype Empty)
  | .node l r =>
    let _ := edges l
    let _ := edges r
    (inferInstance : Fintype (Bool ⊕ (Edge l ⊕ Edge r)))

def top : (t : Shape) → Vertex t
  | .tip => ()
  | .node _ _ => Sum.inl ()

variable {l r : Shape} {Q : Type}

def west (r : Shape) {l : Shape} (i : Vertex l) : Vertex (.node l r) :=
  Sum.inr (Sum.inl i)
def east (l : Shape) {r : Shape} (i : Vertex r) : Vertex (.node l r) :=
  Sum.inr (Sum.inr i)

def headL (l r : Shape) : Edge (.node l r) := Sum.inl true
def headR (l r : Shape) : Edge (.node l r) := Sum.inl false

def subL (z : Ends (Edge (.node l r)) Q) : Ends (Edge l) Q :=
  (fun i => z.1 (.inr (.inl i)),fun i => z.2 (.inr (.inl i)))
def subR (z : Ends (Edge (.node l r)) Q) : Ends (Edge r) Q :=
  (fun i => z.1 (.inr (.inr i)),fun i => z.2 (.inr (.inr i)))

/-- The first endpoint is read by the parent, the second by the child. -/
def paint : (t : Shape) → (Vertex t → Bool) → Ends (Edge t) Bool
  | .tip, _ => (Empty.elim,Empty.elim)
  | .node l r, x =>
    let y := paint l (x ∘ west r)
    let z := paint r (x ∘ east l)
    (Sum.elim (fun _ => x (top (.node l r))) (Sum.elim y.1 z.1),
     Sum.elim (fun b => if b then x (west r (top l)) else x (east l (top r)))
       (Sum.elim y.2 z.2))

def count (t : Shape) (x : Vertex t → Bool) := crossings (paint t x)

def gap (a b : Bool) : ℕ := if a = b then 0 else 1

theorem count_node (x : Vertex (.node l r) → Bool) :
    count (.node l r) x =
      gap (x (top (.node l r))) (x (west r (top l))) +
      gap (x (top (.node l r))) (x (east l (top r))) +
      (count l (x ∘ west r) + count r (x ∘ east l)) := by
  have calcCount {I : Type} [Fintype I] (a : Ends I Bool) :
      crossings a = ∑ i, gap (a.1 i) (a.2 i) := by
    have f (s t : Bool) : gap s t = if s ≠ t then 1 else 0 := by
      cases s <;> cases t <;> rfl
    simp only [f,crossings,sum_boole,Nat.cast_id]
  unfold count
  rw [calcCount,calcCount,calcCount]
  change (∑ i : Bool ⊕ (Edge l ⊕ Edge r), _) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [paint,Sum.elim_inl,Sum.elim_inr,↓reduceIte,Bool.false_eq_true]
  <;> omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
