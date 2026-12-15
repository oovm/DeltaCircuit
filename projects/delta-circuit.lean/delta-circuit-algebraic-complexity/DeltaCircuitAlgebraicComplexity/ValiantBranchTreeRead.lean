import DeltaCircuitAlgebraicComplexity.ValiantBranchTreeMenu

/-! Vertex-local assignments for the formal coefficient test on tree state sums. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Fork Finset
open scoped Classical

variable {Q K : Type} [Field K] {l r : Shape}

def owner : (t : Shape) → Label Q t → Vertex t
  | .tip, _ => ()
  | .node l r, j => Sum.elim (fun _ => top (.node l r))
      (Sum.elim (west r ∘ owner l) (east l ∘ owner r)) j

def matchBit (K : Type) [Field K] {A : Type} (u v : A) : K := if u = v then 1 else 0

/-- Each vertex checks its own incoming endpoint and both outgoing endpoints.
The root is supplied an external incoming value. -/
def weight (K : Type) [Field K] :
    (t : Shape) → Q → Ends (Edge t) Q → Label Q t → K
  | .tip, a, _, j => matchBit K j a
  | .node l r, a, z, j =>
    Sum.elim (fun p => matchBit K p (a,z.1 (headL l r),z.1 (headR l r)))
      (Sum.elim (weight K l (z.2 (headL l r)) (subL z))
        (weight K r (z.2 (headR l r)) (subR z))) j

theorem weight_splice (t : Shape) (c : Vertex t → Bool) (a b : Q)
    (x y : Ends (Edge t) Q) (j : Label Q t) :
    weight K t (if c (top t) then b else a) (splice (paint t c) x y) j =
      if c (owner t j) then weight K t b y j else weight K t a x j := by
  induction t generalizing a b with
  | tip =>
    change matchBit K j (if c () then b else a) = _
    cases h : c () <;> simp [weight,owner,h]
  | node l r hl hr =>
    change (Q × Q × Q) ⊕ (Label Q l ⊕ Label Q r) at j
    rcases j with p | j | j
    · simp only [weight,owner,Sum.elim_inl,splice,paint,headL,headR]
      by_cases h : c (top (.node l r)) = true <;> simp [h] <;> rfl
    · exact hl (c ∘ west r) (x.2 (headL l r)) (y.2 (headL l r)) (subL x) (subL y) j
    · exact hr (c ∘ east l) (x.2 (headR l r)) (y.2 (headR l r)) (subR x) (subR y) j

theorem weight_local (t : Shape) (U : Finset (Vertex t)) (a : Q)
    (x y : Ends (Edge t) Q) (j : Label Q t) :
    weight K t a (splice (paint t (outside U)) x y) j =
      if owner t j ∈ U then weight K t a x j else weight K t a y j := by
  simpa [outside,ite_not] using weight_splice (K := K) t (outside U) a a x y j

theorem ends_node (z : Ends (Edge (.node l r)) Q) :
    z.1 = z.2 ↔ z.1 (headL l r) = z.2 (headL l r) ∧ z.1 (headR l r) = z.2 (headR l r) ∧
      (subL z).1 = (subL z).2 ∧ (subR z).1 = (subR z).2 := by
  constructor
  · intro h
    simp [subL,subR,h]
  · rintro ⟨hl,hr,hx,hy⟩
    funext i
    change Bool ⊕ (Edge l ⊕ Edge r) at i
    rcases i with (_ | _) | i | i
    · exact hr
    · exact hl
    · exact congrFun hx i
    · exact congrFun hy i

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
