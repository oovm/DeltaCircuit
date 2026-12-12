import DeltaCircuitAlgebraicComplexity.ValiantCutAction

/-! Uniform tags give the two diagonal blocks. Every nonuniform tag
indexes a zero row or column. Select both blocks for the lower bound
and one additional zero row and column for the upper bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Matrix Terminal

variable {L R S A K : Type} [Field K] {d : ℕ} (e : L ⊕ R ≃ Port d)

def same (b : Bool) (x : S → Bool × A) : Prop := ∀ i, (x i).1 = b

def strip (x : S → Bool × A) (i : S) := (x i).2

theorem same_iff (b : Bool) (x : L → Bool × A) (y : R → Bool × A) :
    (fun i => (join e x y i).1) = (fun _ => b) ↔ same b x ∧ same b y := by
  rw [funext_iff, ← e.forall_congr_right]
  simp [join, same, Sum.forall]

open scoped Classical in
theorem tagged_entry (f g : Table d A K) (x : L → Bool × A) (y : R → Bool × A) :
    flat e (tagged f g) x y =
      (if same false x ∧ same false y then flat e f (strip x) (strip y) else 0) +
      (if same true x ∧ same true y then flat e g (strip x) (strip y) else 0) := by
  have eq : (fun i => (join e x y i).2) = join e (strip x) (strip y) := by
    funext i
    unfold join
    cases e.symm i <;> rfl
  simp only [flat, Matrix.of_apply, tagged, Pi.add_apply, block, same_iff, eq]

def uniform : (S → A) ⊕ (S → A) → (S → Bool × A)
  | .inl x => fun i => (false, x i)
  | .inr x => fun i => (true, x i)

open scoped Classical in
def decode (x : S → Bool × A) : ((S → A) ⊕ (S → A)) ⊕ Unit :=
  if same false x then .inl (.inl (strip x))
  else if same true x then .inl (.inr (strip x))
  else .inr ()

theorem exclusive [Nonempty S] {x : S → Bool × A} (h : same false x) : ¬same true x := by
  obtain ⟨i⟩ := ‹Nonempty S›
  intro t
  exact Bool.false_ne_true ((h i).symm.trans (t i))

variable [Nonempty L] [Nonempty R]

theorem tagged_core (f g : Table d A K) :
    (flat e (tagged f g)).submatrix uniform uniform =
      fromBlocks (flat e f) 0 0 (flat e g) := by
  ext x y
  cases x <;> cases y <;>
    simp [Matrix.submatrix_apply, tagged_entry, uniform, same] <;> rfl

theorem tagged_full (f g : Table d A K) :
    flat e (tagged f g) =
      (fromBlocks (fromBlocks (flat e f) 0 0 (flat e g)) 0 0
        (0 : Matrix Unit Unit K)).submatrix decode decode := by
  classical
  ext x y
  rw [tagged_entry, Matrix.submatrix_apply]
  by_cases hx : same false x
  · have nx := exclusive hx
    by_cases hy : same false y <;> simp [decode, hx, nx, hy]
    split <;> simp
  · by_cases tx : same true x <;> by_cases hy : same false y <;>
      by_cases ty : same true y <;> simp [decode, hx, tx, hy, ty]
    exact (exclusive hy ty).elim

theorem tagged_rank [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    [Fintype A] (f g : Table d A K) :
    value e (tagged f g) = value e f + value e g := by
  unfold value
  rw [← rank_blocks]
  apply le_antisymm
  · rw [tagged_full]
    exact (rank_submatrix_le _ _ _).trans_eq (by rw [rank_blocks, rank_zero, add_zero])
  · rw [← tagged_core]
    exact rank_submatrix_le _ _ _

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
