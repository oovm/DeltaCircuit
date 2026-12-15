import DeltaCircuitAlgebraicComplexity.ValiantGridDescentCap

/-! The grid price criterion survives every finite extension at exactly the original scale. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

variable {d : ℕ} {K E : Type} [Field K] [Field E] {c : ℝ}

theorem powers (f : K →+* E) (v : Format (Arena d) K) (n : ℕ) :
    transport f (copies v n) = copies (transport f v) n := by
  induction n with
  | zero => exact unit f
  | succ n ih => rw [copies,pair,ih,copies]

/-- The extension degree is fixed before the power is chosen. The entire
loss is absorbed by the constant allowed in the power criterion. -/
theorem finite_extension (E : Type) [Field E] [Algebra K E] [Module.Finite K E]
    (h : FlatBound d K c) : FlatBound d E c := by
  apply power_iff_flat.mp
  intro x p t
  obtain ⟨v,hv,rfl⟩ := target_down (algebraMap K E) t
  let J := Fin (Module.finrank K E)
  have pos : 0 < Module.finrank K E := Module.finrank_pos
  let : Nonempty J := ⟨⟨0,pos⟩⟩
  refine ⟨Fintype.card (Arena d → J),by exact_mod_cast Fintype.card_pos,?_⟩
  intro N B hB k hk
  rw [← powers] at hk
  have small := cap_down (Module.finBasis K E) hk
  have bound := h.uniform (hv.copies N) hB small
  rw [Nat.cast_mul,mul_assoc] at bound
  exact bound

theorem block_extension (E : Type) [Field E] [Algebra K E] [Module.Finite K E]
    (h : BlockBound d K c) : BlockBound d E c :=
  block_iff_flat.mpr (finite_extension E (block_iff_flat.mp h))

theorem tests_extension (E : Type) [Field E] [Algebra K E] [Module.Finite K E]
    (hc : 0 < c) (h : ∃ G : Gauge (Arena d) K, Tests (G.cost c hc.le)) :
    ∃ G : Gauge (Arena d) E, Tests (G.cost c hc.le) :=
  (block_iff_gauge hc).mp (block_extension E ((block_iff_gauge hc).mpr h))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
