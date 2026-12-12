import DeltaCircuitInteractive.PCPMaskCombine

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR Finset

variable {d : ℕ}

/-- Four requested linear values, recovered with five proof queries. -/
structure Trial (d : ℕ) where
  a : Cube d
  b : Cube d
  c : Cube d
  e : Cube d
  bad : Bool → Bool → Bool → Bool → Bool

namespace Trial

variable (T : Trial d) (f g : Cube d → Bool)

def fault : Bool := T.bad (g T.a) (g T.b) (g T.c) (g T.e)

def probe (z : Cube d) : Bool :=
  T.bad (delta f z T.a) (delta f z T.b) (delta f z T.c) (delta f z T.e)

theorem probe_exact (hg : Linear g) (z : Cube d) : T.probe g z = T.fault g := by
  have eq (v : Cube d) : delta g z v = g v := by
    rw [delta, hg z v]
    cases g z <;> cases g v <;> rfl
  simp only [probe, fault, eq]

def err (z : Cube d) : ℕ := if f z = g z then 0 else 1

theorem probe_bound (hg : Linear g) (z : Cube d) :
    bit (T.fault g) ≤ bit (T.probe f z) + err f g z +
      err f g (shift z T.a) + err f g (shift z T.b) +
      err f g (shift z T.c) + err f g (shift z T.e) := by
  have same (h : err f g z + err f g (shift z T.a) + err f g (shift z T.b) +
      err f g (shift z T.c) + err f g (shift z T.e) = 0) :
      T.probe f z = T.fault g := by
    simp [err] at h
    rw [← T.probe_exact g hg z]
    simp only [probe, delta, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
  by_cases h : err f g z + err f g (shift z T.a) + err f g (shift z T.b) +
      err f g (shift z T.c) + err f g (shift z T.e) = 0
  · rw [same h]
    omega
  · have small : bit (T.fault g) ≤ 1 := by unfold bit; split <;> decide
    omega

theorem masked_bound (hg : Linear g) :
    Fintype.card (Cube d) * bit (T.fault g) ≤ weight (T.probe f) + 5 * distance f g := by
  have row (v : Cube d) : ∑ z, err f g (shift z v) = distance f g :=
    Equiv.sum_comp (translate v) (err f g)
  have base : ∑ z, err f g z = distance f g := rfl
  have h := sum_le_sum (s := univ) fun z _ => T.probe_bound f g hg z
  have single (a : ℕ) : (∑ _ : Cube d, a) = Fintype.card (Cube d) * a := by simp
  simp only [sum_add_distrib, row, base, single] at h
  unfold weight
  omega

end Trial

end DeltaCircuit.Interactive.PCP.Hadamard
