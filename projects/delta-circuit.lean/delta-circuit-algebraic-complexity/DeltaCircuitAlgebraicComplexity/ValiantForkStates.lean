import DeltaCircuitAlgebraicComplexity.ValiantHardLayer

/-!
A binary tree has one state on each edge, including a prescribed output
at the root. Every vertex has its own independent block of variables.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Fork
open MvPolynomial Finset

inductive Shape
  | tip
  | node (left right : Shape)

def size : Shape → ℕ
  | .tip => 1
  | .node l r => size l + size r + 1

def Label (Q : Type) : Shape → Type
  | .tip => Q
  | .node l r => (Q × Q × Q) ⊕ (Label Q l ⊕ Label Q r)

instance finiteLabel (Q : Type) [Fintype Q] : (t : Shape) → Fintype (Label Q t)
  | .tip => (inferInstance : Fintype Q)
  | .node l r =>
    let _ := finiteLabel Q l
    let _ := finiteLabel Q r
    (inferInstance : Fintype ((Q × Q × Q) ⊕ (Label Q l ⊕ Label Q r)))

variable {Q σ K : Type} [Fintype Q] [Field K]

theorem card_label (Q : Type) [Fintype Q] (t : Shape) :
    Fintype.card (Label Q t) ≤ size t * Fintype.card Q ^ 3 := by
  induction t with
  | tip =>
    change Fintype.card Q ≤ 1 * Fintype.card Q ^ 3
    rw [one_mul]
    by_cases hz : Fintype.card Q = 0
    · simp [hz]
    simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (show 1 ≤ 3 by decide)
  | node l r hl hr =>
    change Fintype.card ((Q × Q × Q) ⊕ (Label Q l ⊕ Label Q r)) ≤ _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      ← pow_two,← pow_succ',show (2+1 : ℕ) = 3 by rfl,size,Nat.add_mul,Nat.add_mul,one_mul]
    omega

def join (x y : Q → MvPolynomial σ K) (w : Q × Q × Q → MvPolynomial σ K) (a : Q) :=
  ∑ z : Q × Q, x z.1 * y z.2 * w (a,z)

def state : (t : Shape) → (Label Q t → MvPolynomial σ K) → Q → MvPolynomial σ K
  | .tip, w, a => w a
  | .node l r, w, a => join
    (state l (fun i => w (.inr (.inl i))))
    (state r (fun i => w (.inr (.inr i))))
    (fun i => w (.inl i)) a

theorem homogeneous (t : Shape) (w : Label Q t → MvPolynomial σ K)
    (h : ∀ i, (w i).IsHomogeneous 1) (a : Q) :
    (state t w a).IsHomogeneous (size t) := by
  induction t generalizing a with
  | tip => exact h a
  | node l r hl hr =>
    rw [state,join,size]
    apply IsHomogeneous.sum
    intro z _
    exact ((hl _ (fun _ => h _) _).mul (hr _ (fun _ => h _) _)).mul (h _)

theorem project {τ : Type} (t : Shape) (w : Label Q t → MvPolynomial σ K)
    (f : σ → MvPolynomial τ K) (a : Q) :
    bind₁ f (state t w a) = state t (fun i => bind₁ f (w i)) a := by
  induction t generalizing a with
  | tip => rfl
  | node l r hl hr => simp only [state,join,map_sum,map_mul,hl,hr]

end DeltaCircuit.AlgebraicComplexity.Valiant.Fork
