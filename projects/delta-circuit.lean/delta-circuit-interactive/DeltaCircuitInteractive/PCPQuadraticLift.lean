import DeltaCircuitInteractive.PCPQuadraticCell

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR

variable {n m : ℕ} (F : Fin m → Cell n)

def encode : System (dim n) n m :=
  ⟨single, pair, fun i => (F i).row, fun i => (F i).rhs⟩

theorem encode_iff : (encode F).Sat ↔ ∃ w : Cube n, ∀ i, (F i).Holds w := by
  constructor
  · rintro ⟨g, hg, rows, prod⟩
    exact ⟨fun i => g (single i), fun i => ((F i).row_iff hg prod).mp (rows i)⟩
  · rintro ⟨w, hw⟩
    let g := parity (liftBits w)
    have hg : Linear g := parity_linear _
    have prod (i j : Fin n) : g (pair i j) = (g (single i) && g (single j)) := by
      simp only [g, lift_pair, lift_single]
    refine ⟨g, hg, ?_, prod⟩
    intro i
    apply ((F i).row_iff hg prod).mpr
    simpa only [g, lift_single] using hw i

end DeltaCircuit.Interactive.PCP.Hadamard
