import DeltaCircuitAlgebraicComplexity.ValiantSweepRecut

/-! Reversing just the second splice makes the other summand cheap
on every frozen slice. Its multiplier only needs to be cheap in the
original direction; no closure of its support is assumed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {X K : Type} [Field K] {r t n : ℕ} {u v : X → X → X} {F G W : X → X → K}

theorem transverse_slices (other : Separated (recutTable u (flip v) G) t)
    (one : Separated W 1) (small : Separated (F + W * G) n) (p : X × X) :
    Separated (fun x y => recutTable u v F p (x,y)) (n+t) ∧
    Separated (fun x y => recutTable u v F (x,y) p) (n+t) := by
  have row := pull_swap other (fun y => (p.1,y)) (fun x => (x,p.2))
  have col := pull_table other (fun x => (x,p.2)) (fun y => (p.1,y))
  have left := (pull_table one (u p.1) (v p.2)).mul row
  have right := (pull_table one (fun x => u x p.1) (fun y => v y p.2)).mul col
  rw [one_mul] at left right
  constructor
  · apply table_difference (G := fun x y => (W * G) (u p.1 x) (v p.2 y)) _ left
    exact pull_table small (u p.1) (v p.2)
  · apply table_difference (G := fun x y => (W * G) (u x p.1) (v y p.2)) _ right
    exact pull_table small (fun x => u x p.1) (fun y => v y p.2)

theorem transverse_bound [Fintype X] (hu : ∀ x, u x x = x) (hv : ∀ y, v y y = y)
    (second : Separated (recutTable u v F) r)
    (other : Separated (recutTable u (flip v) G) t)
    (one : Separated W 1) (small : Separated (F + W * G) n) :
    ∃ k, k ≤ r * (r * (n+t) * (n+t)) ∧ Separated F k := by
  have slices := transverse_slices other one small
  exact recut_bound hu hv second (fun p => (slices p).1) (fun q => (slices q).2)

theorem transverse_conflict [Fintype X] (hu : ∀ x, u x x = x) (hv : ∀ y, v y y = y)
    (second : Separated (recutTable u v F) 1)
    (other : Separated (recutTable u (flip v) G) t)
    (one : Separated W 1) (source : Separated (recutTable u v W) r)
    (high : BoxHigh (W * F) (r * (r * (n+t) * (n+t)))) :
    BoxHigh (W * F + W * G) n := by
  intro s small
  have cost : Separated (recutTable u v (W * F)) r := by
    have h := source.mul second
    rw [mul_one] at h
    exact h
  obtain ⟨k,le,rep⟩ := transverse_bound hu hv cost other one small
  by_contra! low
  exact (high _ rep).not_ge (le.trans (by gcongr))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
