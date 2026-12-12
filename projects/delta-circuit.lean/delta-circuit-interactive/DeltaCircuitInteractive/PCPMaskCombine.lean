import DeltaCircuitInteractive.PCPMaskDetection

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR Finset

variable {n d : ℕ}

def unitMask (i : Fin n) : Cube n := fun j => decide (j = i)

theorem parity_unit (a : Cube n) (i : Fin n) : parity a (unitMask i) = a i := by
  apply sign_injective
  rw [sign_parity, character, prod_eq_single i]
  · simp [unitMask]
  · intro j _ ne
    simp [unitMask, ne, sign]
  · exact fun h => (h (mem_univ i)).elim

theorem linear_ext {f g : Cube n → Bool} (hf : Linear f) (hg : Linear g)
    (eq : ∀ i, f (unitMask i) = g (unitMask i)) : f = g := by
  obtain ⟨a, rfl⟩ := (linear_iff_parity f).mp hf
  obtain ⟨b, rfl⟩ := (linear_iff_parity g).mp hg
  have ab : a = b := funext fun i => by simpa only [parity_unit] using eq i
  rw [ab]

/-- Sum selected rows coordinate by coordinate in the Boolean field. -/
def mix (rows : Fin n → Cube d) (r : Cube n) : Cube d :=
  fun j => parity (fun i => rows i j) r

theorem mix_unit (rows : Fin n → Cube d) (i : Fin n) :
    mix rows (unitMask i) = rows i := by
  funext j
  exact parity_unit (fun k => rows k j) i

theorem mix_shift (rows : Fin n → Cube d) (x y : Cube n) :
    mix rows (shift x y) = shift (mix rows x) (mix rows y) := by
  funext j
  exact parity_linear (fun i => rows i j) x y

theorem mix_linear {g : Cube d → Bool} (hg : Linear g) (rows : Fin n → Cube d) :
    Linear (fun r => g (mix rows r)) := by
  intro x y
  dsimp only
  rw [mix_shift, hg]

theorem mix_eval {g : Cube d → Bool} (hg : Linear g) (rows : Fin n → Cube d) (r : Cube n) :
    g (mix rows r) = parity (fun i => g (rows i)) r := by
  have eq := linear_ext (mix_linear hg rows) (parity_linear (fun i => g (rows i)))
    (fun i => by rw [mix_unit, parity_unit])
  exact congrFun eq r

end DeltaCircuit.Interactive.PCP.Hadamard
