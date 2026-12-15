import DeltaCircuitAlgebraicComplexity.ValiantBranchTreeEnds

/-! Use a Boolean signal on three disjoint subtrees to track arbitrary vertex orders. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

open Fork

variable {t : Shape} {m : ℕ}

theorem gap_zero {a b : Bool} (h : gap a b = 0) : a = b := by
  simpa [gap] using h

theorem constant_of_zero (t : Shape) (x : Vertex t → Bool) (h : count t x = 0) :
    x = fun _ => x (top t) := by
  induction t with
  | tip => funext i; cases i; rfl
  | node l r ih jh =>
    rw [count_node] at h
    have left := ih (x ∘ west r) (by omega)
    have right := jh (x ∘ east l) (by omega)
    funext i
    change Unit ⊕ (Vertex l ⊕ Vertex r) at i
    rcases i with ⟨⟩ | i | i
    · rfl
    · exact (congrFun left i).trans (gap_zero (by omega :
        gap (x (top (.node l r))) (x (west r (top l))) = 0)).symm
    · exact (congrFun right i).trans (gap_zero (by omega :
        gap (x (top (.node l r))) (x (east l (top r))) = 0)).symm

/-- A change in this Boolean test under a one-vertex edit certifies
many crossing edges in the original coloring. -/
structure Signal (t : Shape) (m : ℕ) where
  vote : (Vertex t → Bool) → Bool
  constant : ∀ b, vote (fun _ => b) = b
  change : ∀ (x y : Vertex t → Bool) (i : Vertex t), (∀ j, j ≠ i → x j = y j) →
    vote x ≠ vote y → m ≤ count t x

def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem majority_pivot (a b c u v w : Bool) (h : majority a b c ≠ majority u v w)
    (one : (b = v ∧ c = w) ∨ (a = u ∧ c = w) ∨ (a = u ∧ b = v)) :
    (a ≠ u ∧ b ≠ c) ∨ (b ≠ v ∧ a ≠ c) ∨ (c ≠ w ∧ a ≠ b) := by
  revert h one
  decide +revert

def triple (t : Shape) := Shape.node t (.node t t)

def first (t : Shape) : Vertex t → Vertex (triple t) := west (.node t t)
def second (t : Shape) : Vertex t → Vertex (triple t) := east t ∘ west t
def third (t : Shape) : Vertex t → Vertex (triple t) := east t ∘ east t

/-- The three copies are disjoint. Editing a connector affects none of them. -/
theorem copies {A : Type} (x y : Vertex (triple t) → A) (i : Vertex (triple t))
    (e : ∀ j, j ≠ i → x j = y j) :
    (x ∘ second t = y ∘ second t ∧ x ∘ third t = y ∘ third t) ∨
    (x ∘ first t = y ∘ first t ∧ x ∘ third t = y ∘ third t) ∨
    (x ∘ first t = y ∘ first t ∧ x ∘ second t = y ∘ second t) := by
  change Unit ⊕ (Vertex t ⊕ (Unit ⊕ (Vertex t ⊕ Vertex t))) at i
  rcases i with _ | _ | _ | _ | _
  · left; constructor <;> exact funext fun j => e _ (by intro h; cases h)
  · left; constructor <;> exact funext fun j => e _ (by intro h; cases h)
  · left; constructor <;> exact funext fun j => e _ (by intro h; cases h)
  · right; left; constructor <;> exact funext fun j => e _ (by intro h; cases h)
  · right; right; constructor <;> exact funext fun j => e _ (by intro h; cases h)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
