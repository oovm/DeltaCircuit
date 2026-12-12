import DeltaCircuitAlgebraicComplexity.ValiantChainObstruction

/-! Alternating slots turn all d internal equalities of a chain of
d+1 matrices into a single identity matrix on the words of length d. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain

variable {Q : Type}

abbrev Word (Q : Type) (d : ℕ) := Fin d → Q

def alternate (a : Q) : (d : ℕ) → Q → Word Q d → Word Q d → ℕ → Q × Q
  | 0, b, _, _, _ => (a,b)
  | _d+1, b, x, _, 0 => (x 0,b)
  | d+1, _, x, y, i+1 =>
    alternate a d (y 0) (fun j => y j.succ) (fun j => x j.succ) i

theorem shift_wires (e : ℕ → Q × Q) (l : List ℕ) (a b : Q) :
    wires e (l.map Nat.succ) a b ↔ wires (fun i => e i.succ) l a b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, wires, wires, ih]

theorem word_match (a b c : Q) (d : ℕ) (x y : Word Q d) :
    wires (alternate a d b x y) (List.range (d+1)) a c ↔ b = c ∧ x = y := by
  induction d generalizing b c with
  | zero =>
    have eq : x = y := Subsingleton.elim _ _
    simp [List.range_succ, wires, alternate, eq]
  | succ d ih =>
    rw [List.range_succ_eq_map, wires, shift_wires]
    simp only [alternate, ih]
    constructor
    · rintro ⟨bc, zero, rest⟩
      refine ⟨bc, ?_⟩
      funext i
      induction i using Fin.cases with
      | zero => exact zero.symm
      | succ j => exact (congrFun rest j).symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl,rfl,rfl⟩

/-- Each slot depends entirely on one word; only the first side can
depend on the final endpoint. This property does not involve the tree. -/
theorem one_side (a : Q) (d i : ℕ) :
    (∀ (b : Q) (x y z : Word Q d), alternate a d b x y i = alternate a d b x z i) ∨
    (∀ (b c : Q) (x y z : Word Q d), alternate a d b x y i = alternate a d c z y i) := by
  induction d generalizing i with
  | zero => exact .inl (fun _ _ _ _ => rfl)
  | succ d ih =>
    cases i with
    | zero => exact .inl (fun _ _ _ _ => rfl)
    | succ i =>
      rcases ih i with left | right
      · right
        intro b c x y z
        simp only [alternate]
        exact left _ _ _ _
      · left
        intro b x y z
        simp only [alternate]
        exact right _ _ _ _ _

open scoped Classical in
theorem identity_table (K : Type) [Field K] (a b : Q) (d : ℕ) (x y : Word Q d) :
    target K (List.range (d+1)) a b (alternate a d b x y) = if x = y then 1 else 0 := by
  simp [target, word_match]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
