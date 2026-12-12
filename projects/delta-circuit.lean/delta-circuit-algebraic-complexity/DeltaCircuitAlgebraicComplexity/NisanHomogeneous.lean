import DeltaCircuitAlgebraicComplexity.NisanResidual

namespace DeltaCircuit.AlgebraicComplexity.Nisan

open Matrix

variable {σ K : Type} [Field K] {m : Nat} {P : Series σ K} {S : Pool σ K}

/-- Reading a letter applies its residual map on the shared finite span.
The same matrices work for every length, with an independent copy at each layer. -/
theorem Frame.toLayers {B : Fin m → Series σ K} (frame : Frame S B) (out : P ∈ S) :
    ∃ A : Layered σ K, (∀ j, A.width j = m) ∧ A.coeff = P := by
  obtain ⟨start, hstart⟩ := frame.cover _ out
  have transitions (x : σ) (i : Fin m) : ∃ a : Fin m → K, ∀ w,
      B i (x :: w) = a ⬝ᵥ (fun j => B j w) := frame.closed _ (frame.rows i) x
  choose mat step using transitions
  let A : Layered σ K := {
    width := fun _ => m
    start := start
    edge := fun _ x => Matrix.of (mat x)
    finish := fun _ i => B i [] }
  have eval (w : List σ) (k : Nat) : A.suffix k w = (fun i : Fin m => B i w) := by
    induction w generalizing k with
    | nil => rfl
    | cons x w ih =>
      rw [Layered.suffix, ih]
      funext i
      exact (step x i w).symm
  refine ⟨A, fun _ => rfl, ?_⟩
  funext w
  rw [Layered.coeff, eval]
  exact (hstart w).symm

/-- Counting all vertices up to and including the terminal layer. -/
def Layered.vertices (A : Layered σ K) (D : Nat) :=
  ∑ j ∈ Finset.range (D+1), A.width j

variable [DecidableEq σ] {s : Nat}

theorem HasBranch.homogenize (h : HasBranch P s) :
    ∃ A : Layered σ K, A.coeff = P ∧ (∀ j, A.width j ≤ s+1) ∧
      ∀ D, A.vertices D ≤ (D+1)*(s+1) := by
  obtain ⟨T, k, run, out, cost⟩ := h
  obtain ⟨B, frame⟩ := branch_frame run
  obtain ⟨A, width, eq⟩ := frame.toLayers out
  have bound (j : Nat) : A.width j ≤ s+1 := by rw [width]; omega
  refine ⟨A, eq, bound, fun D => ?_⟩
  unfold Layered.vertices
  simpa using Finset.sum_le_sum (s := Finset.range (D+1)) (fun j _ => bound j)

/-- The original program need not be layered, homogeneous or multilinear. -/
theorem pal_branch_lower (e : Bool → σ) (inj : Function.Injective e) (n : Nat)
    (h : HasBranch (pal e n : Series σ K) s) : 2 ^ n ≤ s + 1 := by
  obtain ⟨A, eq, width, _⟩ := h.homogenize
  exact (layered_pal_width A e inj n (fun w _ => congrFun eq w)).trans (width n)

end DeltaCircuit.AlgebraicComplexity.Nisan
