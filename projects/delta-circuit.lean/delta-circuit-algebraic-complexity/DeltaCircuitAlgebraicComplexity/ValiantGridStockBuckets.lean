import DeltaCircuitAlgebraicComplexity.ValiantGridStockCover

/-! Quantize expenditure per receiver set and combine all decoders
in each cell. The number of cells depends on the ratio of cap to mesh. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k m r : ℕ} {K : Type} [Field K] {L τ q : ℝ} {u : Format (Arena d) K}

theorem bucket_close {x y : ℝ} (ht : 0 < τ) (hy : 0 ≤ y)
    (eq : ⌊x/τ⌋₊ = ⌊y/τ⌋₊) : x ≤ y + τ := by
  have up := Nat.lt_floor_add_one (x/τ)
  rw [eq] at up
  have low := Nat.floor_le (div_nonneg hy ht.le)
  refine ((div_le_iff₀ ht).mp (up.le.trans (add_le_add_left low _))).trans_eq ?_
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul]

abbrev Cells (d : ℕ) (K : Type) [Field K] (m : ℕ) := Kind d K → Fin (m+1)

theorem UnderCap.bucket (h : UnderCap 1 u (Real.exp L) k)
    (bit : Single 1 (allBit d K) q) (count : k ≤ 2^r)
    (hL : 0 ≤ L) (ht : 0 < τ) (mesh : L ≤ m*τ) :
    UnderCap 1 u (q^r * Real.exp (L + Fintype.card (Kind d K)*τ))
      (Fintype.card (Cells d K m)) := by
  classical
  obtain ⟨z,src,buy⟩ := indexed_sources h
  have lists (i : Fin k) : ∃ l : List (Kind d K), assemble l = z i ∧ mass l ≤ L := by
    obtain ⟨p,s,cap⟩ := buy i
    obtain ⟨l,eq,v⟩ := s.as_list
    exact ⟨l,eq,v.le.trans ((Real.log_le_iff_le_exp s.pos).mpr cap)⟩
  choose l eq le using lists
  have small (i : Fin k) (a : Kind d K) : ⌊spent (l i) a / τ⌋₊ < m+1 := by
    have b := ((spent_bounds (l i) a).2.trans (le i)).trans mesh
    exact Nat.lt_succ_of_le ((Nat.floor_mono ((div_le_iff₀ ht).mpr b)).trans_eq
      (Nat.floor_natCast m))
  let cell (i : Fin k) : Cells d K m := fun a => ⟨_,small i a⟩
  let group (j : Cells d K m) := Finset.univ.filter fun i => cell i = j
  refine src.grouped bit count cell (fun j => assemble (pool (group j) l)) ?_ ?_
  · intro j
    refine ⟨_,⟨_,buy_list _,.id _⟩,Real.exp_le_exp.mpr ?_⟩
    apply pool_bound _ l hL ht.le (fun i _ => le i)
    intro i hi v hv a
    have same := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hv).2.symm
    exact bucket_close ht (spent_bounds (l v) a).1 (congrArg Fin.val (congrFun same a))
  · intro i
    rw [← eq i]
    exact pool_covers _ _ (by simp [group])

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
