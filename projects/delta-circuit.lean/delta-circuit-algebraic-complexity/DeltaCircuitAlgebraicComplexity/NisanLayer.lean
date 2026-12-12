import Mathlib.LinearAlgebra.Matrix.Rank

namespace DeltaCircuit.AlgebraicComplexity.Nisan

open Matrix

/-- Coefficients are indexed by words, including the empty word. -/
abbrev Series (σ K : Type) := List σ → K

/-- At length D only the first D transitions and the terminal weights
at D are used. Each edge reads exactly one letter. -/
structure Layered (σ K : Type) where
  width : Nat → Nat
  start : Fin (width 0) → K
  edge : ∀ j, σ → Matrix (Fin (width j)) (Fin (width (j+1))) K
  finish : ∀ j, Fin (width j) → K

variable {σ K : Type} [Field K]

def Layered.suffix (A : Layered σ K) (j : Nat) : List σ → Fin (A.width j) → K
  | [] => A.finish j
  | x :: xs => A.edge j x *ᵥ A.suffix (j+1) xs

def Layered.coeff (A : Layered σ K) : Series σ K :=
  fun w => A.start ⬝ᵥ A.suffix 0 w

/-- The intermediate state is computed from the prefix alone. -/
theorem Layered.split (A : Layered σ K) (u : List σ) (i k : Nat)
    (len : i + u.length = k) (row : Fin (A.width i) → K) :
    ∃ state : Fin (A.width k) → K, ∀ v : List σ,
      row ⬝ᵥ A.suffix i (u ++ v) = state ⬝ᵥ A.suffix k v := by
  induction u generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    subst k
    exact ⟨row, fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at len
    obtain ⟨state, eq⟩ := ih (i+1) (by omega) (row ᵥ* A.edge i x)
    refine ⟨state, fun v => ?_⟩
    rw [List.cons_append, Layered.suffix, Matrix.dotProduct_mulVec, eq]

variable {I J : Type}

/-- Arbitrary sampled prefix and suffix families, allowing reindexing of
either side. No assumption about independence of the samples is needed. -/
def sliceMatrix (P : Series σ K) (u : I → List σ) (v : J → List σ) : Matrix I J K :=
  Matrix.of fun a b => P (u a ++ v b)

theorem Layered.factor (A : Layered σ K) (k : Nat)
    (u : I → List σ) (v : J → List σ) (len : ∀ i, (u i).length = k) :
    ∃ L : Matrix I (Fin (A.width k)) K, ∃ R : Matrix (Fin (A.width k)) J K,
      sliceMatrix A.coeff u v = L * R := by
  choose state eq using fun i => A.split (u i) 0 k (by rw [zero_add, len]) A.start
  refine ⟨Matrix.of state, Matrix.of fun j b => A.suffix k (v b) j, ?_⟩
  ext i j
  exact eq i (v j)

theorem Layered.rank_le_width [Fintype J] (A : Layered σ K) (k : Nat)
    (u : I → List σ) (v : J → List σ) (len : ∀ i, (u i).length = k) :
    (sliceMatrix A.coeff u v).rank ≤ A.width k := by
  obtain ⟨L, R, h⟩ := A.factor k u v len
  rw [h]
  exact (rank_mul_le_left L R).trans ((rank_le_card_width L).trans (Fintype.card_fin _).le)

end DeltaCircuit.AlgebraicComplexity.Nisan
