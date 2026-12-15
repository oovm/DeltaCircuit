import DeltaCircuitAlgebraicComplexity.ValiantReadDensity

/-! The same occurrence obstruction survives a change of the family index
that makes a direct formula affordable. This tests exactly where the
strict separation uses the low-multiplicity condition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

def directCost (k : ℕ) := (2*(k+1))^(k+2)

def slow (n : ℕ) := Nat.findGreatest (fun k => directCost k ≤ 4*(n+1)) n

theorem slow_le (n : ℕ) : slow n ≤ n := Nat.findGreatest_le _

theorem slow_large (a N : ℕ) : ∃ n ≥ N, a ≤ slow n := by
  exact ⟨a+N+directCost a,by omega,
    Nat.le_findGreatest (P := fun k => directCost k ≤ 4*(a+N+directCost a+1)) (by omega) (by omega)⟩

theorem slow_cost (n : ℕ) : directCost (slow n) ≤ 4*(n+1) := by
  exact Nat.findGreatest_spec (P := fun k => directCost k ≤ 4*(n+1)) (Nat.zero_le n)
    (by rw [show directCost 0 = 4 from rfl]; omega)

theorem small_after_resize (K : Type) [Field K] : resize K slow ∈ VF K := by
  obtain ⟨⟨a,d,vars⟩,⟨b,e,degree⟩⟩ := (family_in_vbp K).1
  have cmp (n m : ℕ) : (slow n+1)^m ≤ (n+1)^m :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (slow_le n) _) m
  refine ⟨⟨⟨a,d,fun n => (vars (slow n)).trans (Nat.mul_le_mul_left a (cmp n d))⟩,
    ⟨b,e,fun n => (degree (slow n)).trans (Nat.mul_le_mul_left b (cmp n e))⟩⟩,4,1,fun n => ?_⟩
  obtain ⟨s,tree,le⟩ := balanced K (slots (slow n)) (0 : Fin (slow n+1)) 0 (slow n+2)
    (by simpa only [slots,List.length_append,List.length_ofFn,List.length_singleton] using
      (Nat.lt_two_pow_self (n := slow n+2)).le)
  rw [Fintype.card_fin] at le
  rw [pow_one]
  exact ⟨s,tree,(Nat.le_succ _).trans (le.trans (slow_cost n))⟩

theorem strict_formula (K : Type) [Field K] : SparseReads K ⊂ VF K :=
  ⟨sparse_subset,fun back => resize_excluded K slow_large (back (small_after_resize K))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
