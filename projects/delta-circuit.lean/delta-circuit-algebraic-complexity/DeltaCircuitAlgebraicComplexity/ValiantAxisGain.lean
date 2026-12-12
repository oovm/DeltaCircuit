import DeltaCircuitAlgebraicComplexity.ValiantClusterEdges

/-! Use just one coordinate axis per noninitial color. The projection
of the displacement on its entering edge is one and never cancels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

def axis (c : ℕ → ℕ) (i e : ℕ) : ℤ := if first c i = e+1 then 1 else 0

def gain (d : ℕ) (z : ℕ → ℕ → ℤ) : ℤ :=
  ∑ e ∈ Finset.range d, (z (e+1) e - z e e)

theorem axis_same {c : ℕ → ℕ} {i j : ℕ} (eq : c i = c j) : axis c i = axis c j := by
  funext e
  simp only [axis, first_same eq]

theorem axis_gain (c : ℕ → ℕ) (d : ℕ) :
    gain d (axis c) = ((starts c d).card : ℤ) := by
  have diag (e : ℕ) : axis c e e = 0 := by
    have le : first c e ≤ e := first_min rfl
    simp [axis, show first c e ≠ e+1 by omega]
  unfold gain starts
  simp_rw [diag, sub_zero, axis]
  rw [← Finset.sum_filter]
  simp

theorem tree_count {t : Profile ℕ} {d : ℕ} (ord : t.slots.Perm (List.range (d+1)))
    (c : ℕ → ℕ) : (starts c d).card + 1 = (t.colors c).card := by
  have eq : t.slots.toFinset = Finset.range (d+1) := by
    ext i
    simp [ord.mem_iff]
  rw [starts_count, Profile.colors, eq]

theorem scale_gain {t : Profile ℕ} {d k : ℕ} (ord : t.slots.Perm (List.range (d+1)))
    (hk : 0 < k) (small : 4*k ≤ d+1) :
    (d:ℤ)+1 ≤ 4*k*gain d (axis (t.bucket k 0)) := by
  have count := t.many_colors (ord.nodup_iff.mpr List.nodup_range) hk 0
  have len : t.leaves = d+1 := by rw [← Profile.length_slots, ord.length_eq, List.length_range]
  rw [len, ← tree_count ord, Nat.add_mul, Nat.one_mul] at count
  rw [axis_gain]
  have le : d+1 ≤ 4*k*(starts (t.bucket k 0) d).card := by
    rw [show 4*k*(starts (t.bucket k 0) d).card =
      2*((starts (t.bucket k 0) d).card*(2*k)) by ring]
    omega
  exact_mod_cast le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
