import DeltaCircuitAlgebraicComplexity.NisanCircuit

namespace DeltaCircuit.AlgebraicComplexity.Nisan

open Matrix

variable {σ K : Type} [Field K] {m : Nat} {S : Pool σ K}

def residual (x : σ) (P : Series σ K) : Series σ K := fun w => P (x :: w)

def Represents (B : Fin m → Series σ K) (P : Series σ K) : Prop :=
  ∃ a : Fin m → K, ∀ w, P w = a ⬝ᵥ (fun i => B i w)

variable {B : Fin m → Series σ K} {P Q : Series σ K}

theorem Represents.row (B : Fin m → Series σ K) (i : Fin m) : Represents B (B i) := by
  refine ⟨Pi.single i 1, fun w => ?_⟩
  rw [single_dotProduct, one_mul]

theorem Represents.zero (B : Fin m → Series σ K) : Represents B 0 := by
  exact ⟨0, fun _ => by simp⟩

theorem Represents.add (hp : Represents B P) (hq : Represents B Q) :
    Represents B (P+Q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨a+b, fun w => by rw [add_dotProduct, Pi.add_apply, ha, hb]⟩

theorem Represents.scale (hp : Represents B P) (c : K) : Represents B (c • P) := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨c • a, fun w => by rw [smul_dotProduct, Pi.smul_apply, ha]⟩

def extend (P : Series σ K) (B : Fin m → Series σ K) : Fin (m+1) → Series σ K :=
  Fin.cons P B

theorem Represents.extendBy (h : Represents B P) (Q : Series σ K) :
    Represents (extend Q B) P := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Fin.cons 0 a, fun w => ?_⟩
  rw [ha]
  simp [dotProduct, Fin.sum_univ_succ, extend]

/-- Each row is available, all available functions lie in the row span,
and the span contains their left residuals by every single letter. -/
structure Frame (S : Pool σ K) (B : Fin m → Series σ K) : Prop where
  rows : ∀ i, B i ∈ S
  cover : ∀ P ∈ S, Represents B P
  closed : ∀ P ∈ S, ∀ x, Represents B (residual x P)

theorem Frame.insert (h : Frame S B) (P : Series σ K)
    (hx : ∀ x, Represents B (residual x P)) :
    Frame (insert P S) (extend P B) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact Set.mem_insert P S
    | succ j => exact Set.mem_insert_of_mem _ (h.rows j)
  · rintro Q (rfl | old)
    · exact Represents.row (extend Q B) 0
    · exact (h.cover Q old).extendBy _
  · rintro Q (rfl | old) x
    · exact (hx x).extendBy _
    · exact (h.closed Q old x).extendBy _

theorem initial_frame : Frame (constants σ K) (fun _ : Fin 1 => scalar 1) := by
  constructor
  · exact fun _ => ⟨1, rfl⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨fun _ => a, fun w => ?_⟩
    cases w <;> simp [scalar, dotProduct]
  · rintro _ ⟨a, rfl⟩ x
    exact Represents.zero _

variable [DecidableEq σ]

/-- A step may add one new basis candidate. Constant transitions and
sums need no extra degree layers and cause no path expansion. -/
theorem branch_frame {s : Nat} (run : Budget.Run BranchStep (constants σ K) S s) :
    ∃ B : Fin (s+1) → Series σ K, Frame S B := by
  induction run with
  | initial => exact ⟨_, initial_frame⟩
  | extend _ step ih =>
    obtain ⟨B, h⟩ := ih
    cases step with
    | add hp hq =>
      exact ⟨_, h.insert _ (fun x => (h.closed _ hp x).add (h.closed _ hq x))⟩
    | scale hp a =>
      exact ⟨_, h.insert _ (fun x => (h.closed _ hp x).scale a)⟩
    | @prepend P hp y =>
      refine ⟨_, h.insert _ (fun x => ?_)⟩
      by_cases eq : y = x
      · rw [show residual x (product (letter y) P) = P by
          funext w; simp [residual, product_letter_left, eq]]
        exact h.cover _ hp
      · rw [show residual x (product (letter y) P) = 0 by
          funext w; simp [residual, product_letter_left, eq]]
        exact Represents.zero _

end DeltaCircuit.AlgebraicComplexity.Nisan
