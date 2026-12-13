import DeltaCircuitAlgebraicComplexity.ValiantGridWeightedProbe

/-! A block with one wire omitted passes every exposed-subset test
that avoids it, but has rank one when only that wire is separated. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

def isolateTip (e : Fin d) (a : Arena d) : ℝ := if a = tipAt e true then 0 else 1

theorem block_exposes (K : Type) [Field K] (l : List (Fin d)) (nd : l.Nodup)
    (s : Finset (Fin d)) (σ : Fin d → Bool) {h : Arena d → ℝ} {t : ℝ}
    (ok : exposes s σ h t) :
    2^(l.toFinset ∩ s).card ≤ levelRank h t (block K l) := by
  induction l with
  | nil =>
    have one : levelRank h t (oneBox (Arena d) K) = 1 := Cut.unit_value _ K
    simp [block,one]
  | cons i l ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [block,levelRank_pair_eq,List.toFinset_cons]
    by_cases mem : i ∈ s
    · have eq : insert i l.toFinset ∩ s = insert i (l.toFinset ∩ s) := by
        ext j
        by_cases e : j = i <;> simp [e,mem]
      have cut := ok i mem
      have rank : levelRank h t (demand K i) = 2 := by
        rw [demand_crossing K h t i (σ i)]
        simp [crossing,cut.1,cut.2]
      rw [eq,Finset.card_insert_of_notMem (by simp [ne]),pow_succ',rank]
      exact Nat.mul_le_mul_left 2 (ih tail)
    · have eq : insert i l.toFinset ∩ s = l.toFinset ∩ s := by
        ext j
        by_cases e : j = i <;> simp [e,mem]
      rw [eq]
      have p := (Supply.target (K := K) (c := 1) i).binary.pos h t
      exact (ih tail).trans (Nat.le_mul_of_pos_left _ p)

theorem isolate_block (K : Type) [Field K] (e : Fin d) (l : List (Fin d))
    (ne : e ∉ l) : levelRank (isolateTip e) 1 (block K l) = 1 := by
  induction l with
  | nil => exact Cut.unit_value _ K
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at ne
    rw [block,levelRank_pair_eq,ih ne.2,mul_one,demand_crossing K _ _ _ false]
    simp [crossing,isolateTip,tipAt,Ne.symm ne.1]

theorem missing_wire (K : Type) [Field K] (hc : 0 < c) (e : Fin d) :
    ∃ z p, Stock d K c z p ∧ p < Real.exp (2/c)^d ∧ levelRank (isolateTip e) 1 z = 1 ∧
      ∀ s : Finset (Fin d), e ∉ s → ∀ σ h t, exposes s σ h t → 2^s.card ≤ levelRank h t z := by
  obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp (List.mem_finRange e)
  have perm : (List.finRange d).Perm (e :: (a ++ b)) := by
    rw [eq]
    exact List.perm_middle
  obtain ⟨ne,nd⟩ := List.nodup_cons.mp (perm.nodup_iff.mp (List.nodup_finRange d))
  obtain ⟨z,buy,rank⟩ := direct_block_stock K c (a ++ b)
  refine ⟨z,_,buy,?_,(rank _ _).trans (isolate_block K e _ ne),?_⟩
  · have len := perm.length_eq
    rw [List.length_finRange,List.length_cons] at len
    exact pow_lt_pow_right₀ (Real.one_lt_exp_iff.mpr (by positivity)) (by omega)
  · intro s missing σ h t ok
    have sub : s ⊆ (a ++ b).toFinset := by
      intro j hj
      have m := perm.mem_iff.mp (List.mem_finRange j)
      exact List.mem_toFinset.mpr ((List.mem_cons.mp m).resolve_left (fun q => missing (q ▸ hj)))
    have le := block_exposes K _ nd s σ ok
    rw [Finset.inter_eq_right.mpr sub] at le
    exact le.trans_eq (rank _ _).symm

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
