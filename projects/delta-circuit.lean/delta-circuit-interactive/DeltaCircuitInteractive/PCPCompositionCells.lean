import DeltaCircuitInteractive.PCPCompositionGap
import DeltaCircuitInteractive.PCPQuadraticLift

namespace DeltaCircuit.Interactive.PCP.Hadamard.Composition

open BLR Finset

/-- A local Boolean predicate, with specified wire occurrences read from
the global word. The remaining wires are private to this block. -/
structure Gates (A : Type) (n m k : ℕ) where
  cells : Fin m → Cell n
  wire : Fin k → Fin n
  addr : Fin k → A

namespace Gates

variable {A R : Type} {n m k : ℕ} (D : Gates A n m k)

def block : Block A (dim n) n m k :=
  ⟨encode D.cells, fun i => single (D.wire i), D.addr⟩

def Good (x : Cube n) : Prop := ∀ j, (D.cells j).Holds x

def errors (w : A → Bool) (x : Cube n) : ℕ :=
  weight fun i => x (D.wire i) != w (D.addr i)

theorem lift_valid {x : Cube n} (good : D.Good x) :
    D.block.sys.Valid (parity (liftBits x)) := by
  have prod (i j : Fin n) : parity (liftBits x) (pair i j) =
      (parity (liftBits x) (single i) && parity (liftBits x) (single j)) := by
    simp only [lift_pair, lift_single]
  refine ⟨fun j => ((D.cells j).row_iff (parity_linear _) prod).mpr ?_, prod⟩
  simpa only [lift_single] using good j

theorem decode_valid {g : Cube (dim n) → Bool} (lin : Linear g) (ok : D.block.sys.Valid g) :
    D.Good (fun i => g (single i)) :=
  fun j => ((D.cells j).row_iff lin ok.2).mp (ok.1 j)

/-- The minimum is taken over actual gate assignments, not arbitrary
linear tables. An unsatisfiable block has maximum loss. -/
theorem raw_distance (w : A → Bool) (e : ℕ) :
    e ≤ D.block.loss w ↔ e ≤ k ∧ ∀ x, D.Good x → e ≤ D.errors w x := by
  constructor
  · intro h
    refine ⟨h.trans (D.block.loss_le w), fun x good => ?_⟩
    have upper := D.block.loss_le_mistakes w (parity_linear _) (D.lift_valid good)
    simpa only [Block.mistakes, block, lift_single, errors] using h.trans upper
  · rintro ⟨cap, lower⟩
    rcases D.block.loss_spec w with full | ⟨g, lin, ok, eq⟩
    · exact cap.trans_eq full.symm
    · exact (lower _ (D.decode_valid lin ok)).trans_eq eq

variable (F : R → Gates A n m k)

theorem fits_iff :
    Fits (fun r => (F r).block) ↔
      ∃ w : A → Bool, ∀ r, ∃ x, (F r).Good x ∧ ∀ i, x ((F r).wire i) = w ((F r).addr i) := by
  constructor
  · rintro ⟨w, all⟩
    refine ⟨w, fun r => ?_⟩
    obtain ⟨g, lin, ok, agree⟩ := all r
    exact ⟨_, (F r).decode_valid lin ok, agree⟩
  · rintro ⟨w, all⟩
    refine ⟨w, fun r => ?_⟩
    obtain ⟨x, good, agree⟩ := all r
    refine ⟨_, parity_linear _, (F r).lift_valid good, fun i => ?_⟩
    exact (lift_single x _).trans (agree i)

/-- A pointwise lower bound on distance may depend on the global word
and on the block. Only its sum must be large for every global word. -/
theorem raw_reject [Fintype R] {a b : ℕ}
    (far : ∀ w : A → Bool, ∃ e : R → ℕ,
      a * (Fintype.card R * k) ≤ b * ∑ r, e r ∧
      ∀ r, e r ≤ k ∧ ∀ x, (F r).Good x → e r ≤ (F r).errors w x)
    (p : Address A R (dim n) → Bool) :
    a * Fintype.card (Tapes R (dim n) n m k) ≤
      (24*b) * (nine A R (dim n) n m k).verifier.rejected (fun r => (F r).block) p := by
  apply robust_reject
  intro w
  obtain ⟨e, size, bounds⟩ := far w
  exact size.trans (Nat.mul_le_mul_left _ (sum_le_sum fun r _ =>
    ((F r).raw_distance w (e r)).mpr (bounds r)))

end Gates

end DeltaCircuit.Interactive.PCP.Hadamard.Composition
