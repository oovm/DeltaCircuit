import DeltaCircuitAlgebraicComplexity.ValiantWeightedChain

/-! Different terms can use any nested prefix of the chain. If every
batch were small, successive responses would erase all of them and
leave a nonzero one-slot table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix

variable {Q K : Type} [Fintype Q] [Field K]

theorem weighted_lower (d : ℕ) (a : Q) (v : Q → K) (hv : ∃ b, v b ≠ 0)
    (f : Fin d → Input Q → K) (n : Fin d → ℕ)
    (cost : ∀ i, PreRank (i.val+1) (f i) (n i))
    (eq : ∀ e, weighted d a v e = ∑ i, f i e) :
    ∃ i, Fintype.card Q ≤ n i := by
  induction d generalizing v with
  | zero =>
    obtain ⟨b, hb⟩ := hv
    have h := eq (fun _ => (a,b))
    rw [weighted_last, Fintype.sum_empty] at h
    exact (hb h).elim
  | succ d ih =>
    by_cases full : Fintype.card Q ≤ n 0
    · exact ⟨0, full⟩
    obtain ⟨b, hb⟩ := hv
    obtain ⟨w, j, hj, kill⟩ := (cost 0).kill_head (Nat.lt_of_not_ge full) b
    let tail (i : Fin d) := reduce b w (f i.succ)
    have rest (e : Input Q) :
        weighted d a (fun z => v b * w z) e = ∑ i, tail i e := by
      rw [← weighted_reduce]
      unfold tail reduce
      simp_rw [eq, Fin.sum_univ_succ, add_mul, Finset.sum_mul]
      unfold reduce at kill
      rw [Finset.sum_add_distrib, kill e, zero_add, Finset.sum_comm]
    obtain ⟨i, hi⟩ := ih _ ⟨j, mul_ne_zero hb hj⟩ tail (fun i => n i.succ)
      (fun i => (cost i.succ).reduce_tail b w) rest
    exact ⟨i.succ, hi⟩

theorem lower (d : ℕ) (a b : Q) (f : Fin d → Input Q → K) (n : Fin d → ℕ)
    (cost : ∀ i, PreRank (i.val+1) (f i) (n i))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ i, f i e) :
    ∃ i, Fintype.card Q ≤ n i := by
  classical
  exact weighted_lower d a (fun i => if i = b then 1 else 0) ⟨b, by simp⟩ f n cost
    (fun e => (weighted_start K d a b e).trans (eq e))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix
