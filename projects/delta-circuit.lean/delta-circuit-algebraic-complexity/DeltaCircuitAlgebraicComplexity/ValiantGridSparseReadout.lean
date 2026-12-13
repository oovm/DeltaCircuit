import DeltaCircuitAlgebraicComplexity.ValiantGridPrefixBudget
import DeltaCircuit.JointSamples

/-! Compile a common observation basis into local actions. Each requested
branch uses the same suffix addresses with its own scalar coefficients. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k r : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {p q : ℝ} {f : Fin k → Tensor (Arena d) (A × B) K} {x : Tensor (Arena d) A K}

theorem Isolates.sparse (h : Isolates f x) :
    ∃ n ≤ k * Fintype.card (Arena d → A), ∃ b : Fin n → (Arena d → B),
      Function.Injective b ∧ ∀ j : Fin k, ∃ c : Fin n → K,
        ∀ i, ∑ t, c t • columnAt (f i) (b t) = if i = j then x else 0 := by
  have all : ∀ j, JointResponse.Reads K (jointColumn f) x j := h
  obtain ⟨n,le,b,inj,test⟩ := JointResponse.common_readouts all
  rw [Fintype.card_fin,Module.finrank_pi] at le
  exact ⟨n,le,b,inj,test⟩

theorem readout_local {n : ℕ} (site : Arena d) (b : Fin n → (Arena d → B))
    (c : Fin n → K) (count : n ≤ 2^r) (z : Tensor (Arena d) (A × B) K) :
    Locally (selectTree (box z) r) (box (∑ t, c t • columnAt z (b t))) := by
  rw [← List.sum_ofFn]
  apply Locally.select_sum _ _ _ (by simpa using count)
  intro u hu
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hu
  exact local_scaled_read site (c t) (fun i a => (a,b t i)) z

theorem Isolates.decode (h : Isolates f x) (site : Arena d)
    (count : k * Fintype.card (Arena d → A) ≤ 2^r) (j : Fin k) :
    Locally (selectTree (box (f j)) r) (box x) := by
  obtain ⟨n,le,b,_,read⟩ := h.sparse
  obtain ⟨c,eq⟩ := read j
  have loc := readout_local site b c (le.trans count) (f j)
  rwa [eq j,ite_eq_left rfl] at loc

theorem Isolates.recover (h : Isolates f x) (site : Arena d)
    (count : k * Fintype.card (Arena d → A) ≤ 2^r) (bit : Single 1 (allBit d K) q)
    (j : Fin k) (within : Within 1 p (f j)) : Within 1 (q^r*p) x := by
  obtain ⟨z,u,buy,le,loc⟩ := within
  have s : Single 1 (box (f j)) u := ⟨z,buy,loc⟩
  obtain ⟨w,b,m⟩ := ((s.select_tree bit r).image (h.decode site count j))
  exact ⟨w,_,b,mul_le_mul_of_nonneg_left le (pow_pos bit.pos r).le,m⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
