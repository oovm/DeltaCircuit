import DeltaCircuitAlgebraicComplexity.ValiantWireDualKill

/-! Cancel a subtotal of the original decomposition, then read the same
remaining tables simultaneously in every cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Matrix
open scoped Classical

variable {K E T I : Type} [Field K] [Fintype T] [Fintype I] {v w : ℕ}

theorem sum_zero (i : E) (le : v ≤ w) (P : Pair K v w)
    (G : T → Ends E (Fin w) → K) (zero : ∀ t, compress i le P (G t) = 0) :
    compress i le P (fun z => ∑ t, G t z) = 0 := by
  funext z
  have e : compress i le P (fun z => ∑ t, G t z) z = ∑ t, compress i le P (G t) z := by
    unfold compress Box.pull
    rw [show shift false i (row P) (fun z => ∑ t, G t z) =
      fun z => ∑ t, shift false i (row P) (G t) z from funext (shift_sum _ _ _ _)]
    exact shift_sum _ _ _ _ _
  rw [e]
  simp [zero]

def Wrong (i : E) (w : ℕ) (K : Type) [Field K] (T : Type) [Fintype T]
    (G : Ends E (Fin w) → K) : Prop :=
  ∃ (j : T → E) (M : T → Matrix (Fin w) (Fin w) K) (H : T → Ends E (Fin w) → K),
    (∀ l, j l ≠ i) ∧ (∀ l, FreeRow i (H l)) ∧
    ∀ z, G z = ∑ l, M l (z.1 i) (z.2 (j l)) * H l z

theorem remove {i : E} {G : Ends E (Fin w) → K} (bad : Wrong i w K T G)
    (le : v ≤ w) (room : (Fintype.card T + 1) * v ≤ w) :
    ∃ P : Pair K v w, compress i le P G = 0 := by
  obtain ⟨j,M,H,ne,free,eq⟩ := bad
  obtain ⟨P,killAll⟩ := kill_family i j ne le room M
  refine ⟨P,?_⟩
  rw [funext eq]
  exact sum_zero i le P (fun l z => M l (z.1 i) (z.2 (j l)) * H l z)
    (fun l => killAll l (H l) (free l))

theorem residual [Fintype E] {i : E} {G : Ends E (Fin w) → K} (bad : Wrong i w K T G)
    (le : v ≤ w) (room : (Fintype.card T + 1) * v ≤ w)
    (F : I → Ends E (Fin w) → K) (eq : ∀ z, agree K z = G z + ∑ l, F l z) :
    ∃ R : I → Ends E (Fin v) → K,
      (∀ z, agree K z = ∑ l, R l z) ∧ (∀ l a, cutRank a (R l) ≤ cutRank a (F l)) := by
  obtain ⟨P,zero⟩ := remove bad le room
  let tables : Option I → Ends E (Fin w) → K := fun o => Option.elim o G F
  have all (z : Ends E (Fin w)) : agree K z = ∑ l, tables l z := by
    rw [Fintype.sum_option]
    exact eq z
  refine ⟨fun l => compress i le P (F l),fun z => ?_,fun l a => monotone _ _ _ _ _⟩
  have r := total i le P tables all z
  rw [Fintype.sum_option] at r
  change agree K z = compress i le P G z + ∑ l, compress i le P (F l) z at r
  rwa [zero,Pi.zero_apply,zero_add] at r

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
