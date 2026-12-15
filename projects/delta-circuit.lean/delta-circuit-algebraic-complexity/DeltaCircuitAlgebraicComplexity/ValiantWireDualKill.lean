import DeltaCircuitAlgebraicComplexity.ValiantWireDualCompress

/-! One projection cancels every indicated matrix, including dense matrices.
The remaining factor need only be independent of a single row endpoint. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Matrix
open scoped Classical

variable {K E T : Type} [Field K] [Fintype T] {v w : ℕ}

def FreeRow (i : E) (H : Ends E (Fin w) → K) : Prop :=
  ∀ z t, H (edit false i z t) = H z

theorem kill (i j : E) (ne : j ≠ i) (le : v ≤ w) (P : Pair K v w)
    (M : Matrix (Fin w) (Fin w) K) (H : Ends E (Fin w) → K) (free : FreeRow i H)
    (ker : ∀ a b, ∑ r, P.A a r * M r (Fin.castLE le b) = 0) :
    compress i le P (fun z => M (z.1 i) (z.2 j) * H z) = 0 := by
  funext z
  rw [formula]
  change (∑ t, P.B t (z.2 i) * ∑ r, P.A (z.1 i) r *
    (M ((put i le z r t).1 i) ((put i le z r t).2 j) * H (put i le z r t))) = 0
  apply sum_eq_zero
  intro t _
  let y := edit true i (Box.lift (pad le) z) t
  have h (r : Fin w) : H (put i le z r t) = H y := free y r
  have c (r : Fin w) : (put i le z r t).2 j = Fin.castLE le (z.2 j) := by
    simp only [put,Function.update_of_ne ne]
    rfl
  have a (r : Fin w) : (put i le z r t).1 i = r := Function.update_self ..
  have val : (∑ r, P.A (z.1 i) r *
      (M ((put i le z r t).1 i) ((put i le z r t).2 j) * H (put i le z r t))) = 0 := by
    trans (∑ r, P.A (z.1 i) r * M r (Fin.castLE le (z.2 j))) * H y
    · rw [sum_mul]
      apply sum_congr rfl
      intro r _
      rw [h r,a r,c r,mul_assoc]
    · rw [ker,zero_mul]
  rw [val,mul_zero]

theorem kill_family (i : E) (j : T → E) (ne : ∀ l, j l ≠ i) (le : v ≤ w)
    (room : (Fintype.card T + 1) * v ≤ w) (M : T → Matrix (Fin w) (Fin w) K) :
    ∃ P : Pair K v w, ∀ l, ∀ H : Ends E (Fin w) → K, FreeRow i H →
      compress i le P (fun z => M l (z.1 i) (z.2 (j l)) * H z) = 0 := by
  obtain ⟨P,h⟩ := block M le room
  exact ⟨P,fun l H free => kill i (j l) (ne l) le P (M l) H free (h l)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
