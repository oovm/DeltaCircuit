import DeltaCircuitAlgebraicComplexity.ValiantCompressedStates
import DeltaCircuitAlgebraicComplexity.ValiantWeightRank

/-!
An example in the same variables as the complete family. Comparing
compressed words produces an exponential rank at polynomial formula size.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Compressed
open MvPolynomial Matrix Address

variable {K R : Type} [Field K] {n : ℕ}

private theorem alternate_pair {Q : Type} (h : Q → R) (a : Q) (d : ℕ) (b : Q)
    (x y : Word Q d) (i : ℕ) :
    pair h (alternate a d b x y i) = alternate (h a) d (h b) (h ∘ x) (h ∘ y) i := by
  induction d generalizing b i with
  | zero => rfl
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ _ _

private theorem mapped_wires {I J : Type} (f : I → J) (e : J → R × R) (l : List I)
    (a b : R) : wires (e ∘ f) l a b ↔ wires e (l.map f) a b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, wires, wires, ih]; rfl

variable [DecidableEq R] [Fintype R]

def candidate (K : Type) [Field K] (h : Fin (n+1) → R) : MvPolynomial (Vars n) K :=
  product K h (slots n) 0 0

theorem table_entry (K : Type) [Field K] (h : Fin (n+1) → R) (x y : Index n) :
    table (candidate K h) x y = if h ∘ x = h ∘ y then 1 else 0 := by
  classical
  have eq : pair h ∘ edges x y =
      alternate (h 0) (n+1) (h 0) (h ∘ x) (h ∘ y) ∘ number (n := n) := by
    funext i
    exact alternate_pair h _ _ _ _ _ _
  rw [table, Matrix.of_apply, candidate, addr, coefficient K _ _ (slots_nodup n),eq]
  simp only [mapped_wires, numbering, word_match, true_and]

theorem table_rank (K : Type) [Field K] (h : Fin (n+1) → R) (onto : Function.Surjective h) :
    (table (candidate K h)).rank = Fintype.card R ^ (n+1) := by
  classical
  let f : Index n → Word R (n+1) := fun x => h ∘ x
  have diag : table (candidate K h) =
      (1 : Matrix (Word R (n+1)) (Word R (n+1)) K).submatrix f f := by
    ext x y
    rw [table_entry, Matrix.submatrix_apply, Matrix.one_apply]
  obtain ⟨g,inv⟩ := onto.hasRightInverse
  let lift : Word R (n+1) → Index n := fun x => g ∘ x
  have eq : (table (candidate K h)).submatrix lift lift = 1 := by
    ext x y
    rw [Matrix.submatrix_apply,table_entry,Matrix.one_apply]
    have undo (z : Word R (n+1)) : h ∘ lift z = z := funext fun i => inv (z i)
    rw [undo,undo]
  have lower := rank_submatrix_le (table (candidate K h)) lift lift
  rw [eq,rank_one] at lower
  have upper := rank_submatrix_le (1 : Matrix (Word R (n+1)) (Word R (n+1)) K) f f
  rw [← diag,rank_one] at upper
  simpa [Word,Fintype.card_fun] using le_antisymm upper lower

theorem binary_example (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    ∃ q : MvPolynomial (Vars n) K,
      Formula q (((n+1)*(n+1)+1)*(4*(n+3)^2)+(n+1)*(n+1)) ∧
      (∀ x : Index n, table q x x = 1) ∧ (table q).rank = 2^(n+1) := by
  let h : Fin (n+1) → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have onto : Function.Surjective h := by
    intro j
    refine ⟨⟨j.val, by omega⟩, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  refine ⟨candidate K h,?_,fun x => by simp [table_entry],?_⟩
  · simpa [candidate,slots] using binary K h (slots n) 0 0
  · rw [table_rank K h onto,Fintype.card_fin]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Compressed
