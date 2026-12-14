import DeltaCircuitAlgebraicComplexity.ValiantFormulaLayer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
For all-field strictness it suffices, and is necessary, to defeat
formulas on a single explicit coefficient layer over algebraically closed
fields. Only scalar extension of an existing tree is used.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

variable {σ K L : Type} [Field K] [Field L]

theorem Tree.map_field (f : K →+* L) {p : MvPolynomial σ K} {n : ℕ} (h : Tree p n) :
    Tree (MvPolynomial.map f p) n := by
  induction h with
  | leaf h =>
    rcases h with ⟨k, rfl⟩ | ⟨x, rfl⟩
    · exact .leaf (.inl ⟨_, map_C f k⟩)
    · exact .leaf (.inr ⟨_, map_X f x⟩)
  | add _ _ a b => rw [map_add]; exact a.add b
  | sub _ _ a b => rw [map_sub]; exact a.sub b
  | mul _ _ a b => rw [map_mul]; exact a.mul b

namespace Chain

theorem entry_map {I Q : Type} [Fintype Q] [DecidableEq Q]
    (f : K →+* L) (l : List I) (a b : Q) :
    MvPolynomial.map f (entry K l a b) = entry L l a b := by
  induction l generalizing b with
  | nil => rw [entry, entry]; split <;> simp
  | cons i l ih => simp only [entry, map_sum, map_mul, map_X, ih]

/-- A small formula over the base field gives a tree with exactly the
same gates over the extension. No descent of coefficients is required. -/
theorem strict_of_extension (f : K →+* L) (sep : VF L ⊂ VBP L) : VF K ⊂ VBP K := by
  apply (separation_iff K).mpr
  rintro ⟨_, a, d, small⟩
  apply (separation_iff L).mp sep
  refine ⟨(family_in_vbp L).1, a, d, fun n => ?_⟩
  obtain ⟨j, tree, cost⟩ := small n
  have tr := tree.map_field f
  change Tree (MvPolynomial.map f (entry K (slots n) 0 0)) j at tr
  rw [entry_map] at tr
  exact ⟨_, tr, cost⟩

/-- The candidate may have any terms outside degree n+2. -/
def Answers (K : Type) [Field K] (n s : ℕ) : Prop :=
  ∃ q : MvPolynomial (Vars n) K, Formula q s ∧
    ∀ d : Vars n →₀ ℕ, d.degree = n+2 → q.coeff d = (squareEntry K n).coeff d

def Hard (K : Type) [Field K] : Prop :=
  ∀ a d : ℕ, ∃ n, ¬ Answers K n (a * (n+1)^d)

theorem Answers.recover {n s : ℕ} (h : Answers K n s) (v : Fin (s+2) ↪ K) :
    Formula (squareEntry K n) ((s+2) * (2*s+3)) := by
  obtain ⟨q, tree, agree⟩ := h
  have eq : homogeneousComponent (n+2) q = squareEntry K n := by
    ext1 d
    rw [coeff_homogeneousComponent]
    split
    · next hd => exact agree d hd
    · next hd => exact ((squareEntry_homogeneous K n).coeff_eq_zero hd).symm
  rw [← eq]
  exact FormulaLayer.extract tree v _

theorem Hard.strict (h : Hard K) : VF K ⊂ VBP K := by
  apply (separation_iff K).mpr
  rintro ⟨_, a, d, small⟩
  obtain ⟨n, no⟩ := h a d
  exact no ⟨_, small n, fun _ _ => rfl⟩

theorem strict_iff_hard (K : Type) [Field K] [Infinite K] : VF K ⊂ VBP K ↔ Hard K := by
  refine ⟨fun sep a d => ?_, Hard.strict⟩
  by_contra! small
  apply (separation_iff K).mp sep
  refine ⟨(family_in_vbp K).1, (a+2)*(2*a+3), d+d, fun n => ?_⟩
  let v : Fin (a*(n+1)^d+2) ↪ K :=
    ⟨fun i => Infinite.natEmbedding K i.val,
      fun _ _ h => Fin.ext ((Infinite.natEmbedding K).injective h)⟩
  obtain ⟨j, tree, cost⟩ := (small n).recover v
  refine ⟨_, tree, cost.trans ?_⟩
  have pos := Nat.one_le_pow d (n+1) (Nat.succ_pos _)
  rw [pow_add, mul_mul_mul_comm (a+2) (2*a+3)]
  apply Nat.mul_le_mul
  · rw [Nat.add_mul a 2]
    omega
  · rw [Nat.add_mul (2*a) 3, Nat.mul_assoc 2 a]
    omega

/-- All quantified fields have the same universe as the family definition. -/
theorem all_fields_iff :
    (∀ (K : Type) [Field K], VF K ⊂ VBP K) ↔
    (∀ (L : Type) [Field L] [IsAlgClosed L], Hard L) := by
  constructor
  · intro h L _ _
    exact (strict_iff_hard L).mp (h L)
  · intro h K _
    exact strict_of_extension (algebraMap K (AlgebraicClosure K)) (h (AlgebraicClosure K)).strict

end Chain
end DeltaCircuit.AlgebraicComplexity.Valiant
