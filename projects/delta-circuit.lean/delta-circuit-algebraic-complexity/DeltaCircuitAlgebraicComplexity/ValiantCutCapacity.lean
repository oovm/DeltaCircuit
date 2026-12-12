import DeltaCircuitAlgebraicComplexity.ValiantCrossBits
import DeltaCircuitAlgebraicComplexity.ValiantChainRank

/-! Every group is charged for its own mixed nodes, but all groups
must face the same row/column experiment. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open Mixed Matrix

variable {I Q X Y K : Type} [Field K] {l : List I} {h : ℕ}
  {c : I → Bool} {e : X → Y → I → Q × Q}

def capacity (c : I → Bool) (gs : List (Group I Q K)) :=
  (gs.map (fun g : Group I Q K => (2 : ℕ) ^ g.tree.crossBits c)).sum

theorem cut_factorization (nd : l.Nodup) (he : Profile.Local c e) (x₀ : X) (y₀ : Y)
    (gs : List (Group I Q K)) (ok : ∀ g ∈ gs, AdmissibleGroup l h g.tree) :
    Separated (fun x y => (gs.map fun g => g.table l (e x y)).sum) (capacity c gs) := by
  have hp : Profile.Local c (fun x y => pick (e x y)) := by
    intro i
    exact ⟨fun hi x y z => congrArg (i, ·) ((he i).1 hi x y z),
      fun hi x y z => congrArg (i, ·) ((he i).2 hi x y z)⟩
  induction gs with
  | nil => exact Separated.zero
  | cons g gs ih =>
    have perm := (ok g List.mem_cons_self).order
    have first : Separated (fun x y => g.table l (e x y)) (2 ^ g.tree.crossBits c) := by
      simp only [Group.table, localSum_eq _ _ perm nd]
      exact Profile.cross_separated hp x₀ y₀ _ _
    exact first.add (ih fun u hu => ok u (List.mem_cons_of_mem _ hu))

open scoped Classical in
theorem cut_lower [Fintype X] (nd : l.Nodup) {a b : Q} {test : X → X → I → Q × Q}
    (he : Profile.Local c test) (x₀ : X)
    (identity : ∀ x y, target K l a b (test x y) = if x = y then 1 else 0)
    (gs : List (Group I Q K)) (ok : ∀ g ∈ gs, AdmissibleGroup l h g.tree)
    (eq : ∀ z, target K l a b z = (gs.map fun g => g.table l z).sum) :
    Fintype.card X ≤ capacity c gs := by
  classical
  have le := (cut_factorization nd he x₀ x₀ gs ok).rank_le
  have id : Matrix.of (fun x y => (gs.map fun g => g.table l (test x y)).sum) =
      (1 : Matrix X X K) := by
    ext x y
    rw [Matrix.of_apply, ← eq, identity, Matrix.one_apply]
  rw [id, rank_one] at le
  exact le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
