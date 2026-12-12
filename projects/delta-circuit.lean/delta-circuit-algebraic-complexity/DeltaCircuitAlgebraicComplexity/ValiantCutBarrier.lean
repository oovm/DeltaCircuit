import DeltaCircuitAlgebraicComplexity.ValiantStaggeredPairs

/-! Even requiring all cut inequalities simultaneously admits two
shallow trees on short paths. No decoder for the target is asserted. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open Mixed Profile

def CutFeasible (q d h count : ℕ) : Prop :=
  ∃ ts : List (Profile ℕ), ts.length ≤ count ∧
    (∀ s ∈ ts, AdmissibleGroup (List.range (d+1)) h s) ∧
    ∀ c : ℕ → Bool, q ^ (boundary c d).card ≤
      (ts.map (fun s => (2 : ℕ) ^ crossBits c s)).sum

theorem Representable.cutFeasible {K Q : Type} [Field K] [Fintype Q]
    {a b : Q} {d h count : ℕ}
    (rep : Representable K (List.range (d+1)) a b h count) :
    CutFeasible (Fintype.card Q) d h count := by
  obtain ⟨gs, len, ok, eq⟩ := rep
  refine ⟨gs.map Group.tree, by simpa using len, ?_, ?_⟩
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
    exact ok _ hg
  · intro c
    rw [List.map_map]
    exact all_cuts a b d gs ok eq c

namespace Matching

theorem covers {q w : ℕ} (hq : q ≤ 2^w) (d : ℕ) (c : ℕ → Bool) :
    q ^ (boundary c d).card ≤
      2 ^ crossBits c (lastPair w d) + 2 ^ crossBits c (lastFree w d) := by
  have sum := count c w d
  rw [Nat.mul_assoc] at sum
  have le := Nat.pow_le_pow_left hq (boundary c d).card
  rw [← pow_mul] at le
  by_cases h : w * (boundary c d).card ≤ crossBits c (lastPair w d)
  · exact le.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.le_add_right _ _))
  · have h' : w * (boundary c d).card ≤ crossBits c (lastFree w d) := by omega
    exact le.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) h').trans (Nat.le_add_left _ _))

theorem feasible {q w d h count : ℕ} (hq : q ≤ 2^w) (depth : d+2*w ≤ h)
    (two : 2 ≤ count) : CutFeasible q d h count := by
  have lift (s : Profile ℕ) (a : AdmissibleGroup (List.range (d+1)) (d+2*w) s) :
      AdmissibleGroup (List.range (d+1)) h s :=
    ⟨a.order, a.depth.trans depth, a.cost.trans (Nat.mul_le_mul_right _ depth)⟩
  obtain ⟨left, right⟩ := admissible w d
  refine ⟨[lastPair w d, lastFree w d], two, ?_, ?_⟩
  · simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] using And.intro (lift _ left) (lift _ right)
  · intro c
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] using covers hq d c

/-- These are exactly the depth and count budgets of the reduction
from formulas of size at most 2^t, with d+1 matrix slots. -/
theorem short_path {q t d : ℕ} (hq : q ≤ 2^t) (short : d ≤ 2*t+1) :
    CutFeasible q d (4*t+1) (groupBound (d+1) t) := by
  apply feasible hq (by omega)
  unfold groupBound
  have one : 1 ≤ (d+1)*(d+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have two := Nat.pow_le_pow_right (by decide : 0 < 2) one
  rw [pow_one] at two
  exact two.trans (Nat.le_mul_of_pos_right _ (by positivity))

end Matching
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
