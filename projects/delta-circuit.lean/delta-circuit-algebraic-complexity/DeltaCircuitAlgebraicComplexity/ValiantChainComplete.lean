import DeltaCircuitAlgebraicComplexity.ValiantChain
import DeltaCircuitAlgebraicComplexity.ValiantPathComplete
import DeltaCircuitAlgebraicComplexity.ValiantLowDegree
import Mathlib.Data.Fintype.Option

/-!
An explicit homogeneous matrix product with fixed endpoints is complete
for the branching model under constant-size leaf substitutions. The
candidate formula may have arbitrary intermediate degrees and cancellations.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

variable {K σ τ : Type} [Field K]

theorem Tree.substitute {p : MvPolynomial σ K} {n : ℕ} (h : Tree p n)
    (f : σ → MvPolynomial τ K) {c : ℕ} (cheap : ∀ x, Formula (f x) c) :
    Formula (bind₁ f p) ((c+1)*n+c) := by
  induction h with
  | leaf a =>
    rcases a with ⟨k, rfl⟩ | ⟨x, rfl⟩
    · rw [bind₁_C_right]
      exact ⟨_, .leaf (.inl ⟨k, rfl⟩), Nat.zero_le _⟩
    · simpa using cheap x
  | add _ _ hl hr =>
    obtain ⟨_, l, a⟩ := hl
    obtain ⟨_, r, b⟩ := hr
    rw [map_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    exact ⟨_, l.add r, by omega⟩
  | sub _ _ hl hr =>
    obtain ⟨_, l, a⟩ := hl
    obtain ⟨_, r, b⟩ := hr
    rw [map_sub, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    exact ⟨_, l.sub r, by omega⟩
  | mul _ _ hl hr =>
    obtain ⟨_, l, a⟩ := hl
    obtain ⟨_, r, b⟩ := hr
    rw [map_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    exact ⟨_, l.mul r, by omega⟩

namespace Chain
variable {I Q : Type} [Fintype Q] [DecidableEq Q]

theorem homogeneous (K : Type) [Field K] (l : List I) (a b : Q) :
    (entry K l a b).IsHomogeneous l.length := by
  induction l generalizing b with
  | nil =>
    rw [entry, List.length_nil]
    split
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | cons i l ih =>
    rw [entry, List.length_cons]
    apply IsHomogeneous.sum
    intro j _
    exact (ih j).mul (isHomogeneous_X K _)

/-- The last slot in reading order sends a fixed source to all states. -/
def slots (n : ℕ) : List (Option (Fin (n+1))) :=
  List.ofFn (fun i : Fin (n+1) => some i) ++ [none]

abbrev Vars (n : ℕ) := Var (Option (Fin (n+1))) (Fin (n+1))

def squareEntry (K : Type) [Field K] (n : ℕ) : MvPolynomial (Vars n) K :=
  entry K (slots n) 0 0

def family (K : Type) [Field K] : Family K where
  vars := Vars
  finite _ := inferInstance
  poly := squareEntry K

theorem squareEntry_homogeneous (K : Type) [Field K] (n : ℕ) :
    (squareEntry K n).IsHomogeneous (n+2) := by
  simpa [squareEntry, slots] using homogeneous K (slots n) (0 : Fin (n+1)) 0

theorem family_in_vbp (K : Type) [Field K] : family K ∈ VBP K := by
  refine ⟨⟨⟨2,3, fun n => ?_⟩, ⟨2,1, fun n => ?_⟩⟩, 14,3, fun n => ?_⟩
  · change Fintype.card (Vars n) ≤ _
    simp only [Vars, Var, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    calc
      _ ≤ (2*(n+1))*((n+1)*(n+1)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by simp only [pow_succ, pow_zero, Nat.one_mul]; ac_rfl
  · exact (squareEntry_homogeneous K n).totalDegree_le.trans (by rw [pow_one]; omega)
  · apply (branch K (slots n) (0 : Fin (n+1)) 0).weaken
    simp only [slots, List.length_append, List.length_ofFn, List.length_singleton, Fintype.card_fin]
    calc
      _ ≤ (2*(n+1))*((n+1)*((n+1)*7)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [show 14 = 2*7 by decide]; simp only [pow_succ, pow_zero, Nat.one_mul]; ac_rfl

private def label (K : Type) [Field K] {n : ℕ} : Vars n → MvPolynomial (Path.Vars n) K
  | (none, _, _) => 1
  | (some i, a, b) =>
    X (i,a,b,0) * X (i,a,b,1) + X (i,a,b,2) - X (i,a,b,3)

private theorem cheap_label (K : Type) [Field K] {n : ℕ} (x : Vars n) : Formula (label K x) 3 := by
  rcases x with ⟨_ | i, a, b⟩
  · exact ⟨0, .leaf (.inl ⟨1, by simp [label]⟩), by decide⟩
  · have leaf (j : Fin 4) : Tree (X (i,a,b,j) : MvPolynomial (Path.Vars n) K) 0 :=
      .leaf (.inr ⟨_, rfl⟩)
    exact ⟨_, ((leaf 0 |>.mul (leaf 1)).add (leaf 2)).sub (leaf 3), by decide⟩

private theorem recover_states (K : Type) [Field K] {n : ℕ}
    (d : ℕ) (f : Fin d → Fin (n+1)) (b : Fin (n+1)) :
    bind₁ (label K) (entry K (List.ofFn (fun i => some (f i)) ++ [none]) 0 b) =
      Path.states d (fun z => X (f z.1, z.2)) b := by
  induction d generalizing b with
  | zero => simp [entry, Path.states, label]
  | succ d ih =>
    rw [List.ofFn_succ, List.cons_append, entry, map_sum, Path.states, Path.advance]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, bind₁_X_right, ih (fun i => f i.succ) j, label, Path.term,
      mul_sub, mul_add, ← mul_assoc]

theorem recover_universal (K : Type) [Field K] (n : ℕ) :
    bind₁ (label K) (squareEntry K n) = Path.universal K n :=
  recover_states K (n+1) id 0

theorem collapse (h : family K ∈ VF K) : VBP K ⊆ VF K := by
  obtain ⟨_, a, d, h⟩ := h
  apply Path.collapse
  refine ⟨(Path.family_in_vbp K).1, 4*a+3, d, fun n => ?_⟩
  obtain ⟨j, tree, le⟩ := h n
  obtain ⟨k, tr, bound⟩ := tree.substitute (label K) (cheap_label K)
  change Tree (bind₁ (label K) (squareEntry K n)) k at tr
  rw [recover_universal] at tr
  refine ⟨_, tr, bound.trans ?_⟩
  rw [Nat.add_mul (4*a) 3, Nat.mul_assoc 4 a]
  have pos := Nat.one_le_pow d (n+1) (Nat.succ_pos _)
  omega

theorem separation_iff (K : Type) [Field K] :
    VF K ⊂ VBP K ↔ family K ∉ VF K :=
  ⟨fun sep small => sep.2 (collapse small),
    fun hard => ⟨vf_subset_vbp, fun back => hard (back (family_in_vbp K))⟩⟩

end Chain
end DeltaCircuit.AlgebraicComplexity.Valiant
