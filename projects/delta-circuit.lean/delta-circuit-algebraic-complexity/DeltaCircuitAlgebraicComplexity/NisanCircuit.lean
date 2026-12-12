import DeltaCircuitAlgebraicComplexity.NisanPalindrome

namespace DeltaCircuit.AlgebraicComplexity.Nisan

variable {σ K : Type} [Field K] [DecidableEq σ]

abbrev Pool (σ K : Type) := Set (Series σ K)

def constants (σ K : Type) [Field K] : Pool σ K := Set.range scalar
def atoms (σ K : Type) [Field K] [DecidableEq σ] : Pool σ K :=
  constants σ K ∪ Set.range letter

/-- Reverse topological evaluation of an ABP. An edge can prepend
one variable or scale a suffix; a binary sum merges outgoing paths. -/
inductive BranchStep : Pool σ K → Nat → Pool σ K → Prop where
  | add {S : Pool σ K} {P Q : Series σ K} (hp : P ∈ S) (hq : Q ∈ S) :
      BranchStep S 1 (insert (P + Q) S)
  | scale {S : Pool σ K} {P : Series σ K} (hp : P ∈ S) (a : K) :
      BranchStep S 1 (insert (a • P) S)
  | prepend {S : Pool σ K} {P : Series σ K} (hp : P ∈ S) (x : σ) :
      BranchStep S 1 (insert (product (letter x) P) S)

/-- Ordered multiplication of any two earlier outputs; both remain available. -/
inductive CircuitStep : Pool σ K → Nat → Pool σ K → Prop where
  | add {S : Pool σ K} {P Q : Series σ K} (hp : P ∈ S) (hq : Q ∈ S) :
      CircuitStep S 1 (insert (P + Q) S)
  | mul {S : Pool σ K} {P Q : Series σ K} (hp : P ∈ S) (hq : Q ∈ S) :
      CircuitStep S 1 (insert (product P Q) S)

def HasBranch (P : Series σ K) (s : Nat) : Prop :=
  Budget.Achievable BranchStep (constants σ K) (fun S => P ∈ S) s

def HasCircuit (P : Series σ K) (s : Nat) : Prop :=
  Budget.Achievable CircuitStep (atoms σ K) (fun S => P ∈ S) s

theorem branch_simulation {S : Pool σ K} {s : Nat}
    (run : Budget.Run BranchStep (constants σ K) S s) :
    Budget.Run CircuitStep (atoms σ K) (S ∪ atoms σ K) s := by
  induction run with
  | initial =>
    rw [Set.union_eq_right.mpr (show constants σ K ⊆ atoms σ K from Set.subset_union_left)]
    exact .initial
  | extend _ step ih =>
    cases step with
    | add hp hq =>
      rw [Set.insert_union]
      exact ih.extend (.add (Or.inl hp) (Or.inl hq))
    | scale hp a =>
      rw [Set.insert_union, ← product_scalar]
      exact ih.extend (.mul (Or.inr (Or.inl ⟨a, rfl⟩)) (Or.inl hp))
    | prepend hp x =>
      rw [Set.insert_union]
      exact ih.extend (.mul (Or.inr (Or.inr ⟨x, rfl⟩)) (Or.inl hp))

theorem HasBranch.toCircuit {P : Series σ K} {s : Nat} (h : HasBranch P s) :
    HasCircuit P s := by
  obtain ⟨S, m, run, hp, cost⟩ := h
  exact ⟨_, m, branch_simulation run, Or.inl hp, cost⟩

/-- Both occurrences of the previous palindrome use the same wire. -/
theorem pal_run (e : Bool → σ) (n : Nat) :
    ∃ S : Pool σ K, Budget.Run CircuitStep (atoms σ K) S (5*n) ∧
      atoms σ K ⊆ S ∧ pal e n ∈ S := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨_, .initial, Set.Subset.rfl, Or.inl ⟨1, rfl⟩⟩
  | succ n ih =>
    obtain ⟨S, run, base, prev⟩ := ih
    have x : (letter (e false) : Series σ K) ∈ S := base (Or.inr ⟨_, rfl⟩)
    have y : (letter (e true) : Series σ K) ∈ S := base (Or.inr ⟨_, rfl⟩)
    have r₁ := run.extend (CircuitStep.mul x prev)
    have r₂ := r₁.extend (CircuitStep.mul (Set.mem_insert ..) (Set.mem_insert_of_mem _ x))
    have r₃ := r₂.extend (CircuitStep.mul (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ y))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ prev)))
    have r₄ := r₃.extend (CircuitStep.mul (Set.mem_insert ..)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ y))))
    have r₅ := r₄.extend (CircuitStep.add
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert ..))) (Set.mem_insert ..))
    rw [Nat.mul_succ]
    refine ⟨_, r₅, ?_, Set.mem_insert ..⟩
    exact fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (base h)))))

theorem pal_circuit (e : Bool → σ) (n : Nat) : HasCircuit (pal e n : Series σ K) (5*n) := by
  obtain ⟨S, run, _, out⟩ := pal_run (K := K) e n
  exact ⟨S, _, run, out, le_rfl⟩

end DeltaCircuit.AlgebraicComplexity.Nisan
