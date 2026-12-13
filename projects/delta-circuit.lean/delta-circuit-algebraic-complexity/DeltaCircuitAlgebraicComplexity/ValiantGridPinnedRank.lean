import DeltaCircuitAlgebraicComplexity.ValiantGridPinnedProbe

/-! For a common set of exposed pairs, the rank sum is bounded below
even when every other terminal is placed independently by every summand. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d n N : ℕ} {K I : Type} [Field K] [Fintype I] {y : Format (Arena d) K}
    {P : (Arena d → ℝ) → ℝ → Prop} {z : I → Format (Arena d) K}

theorem PinnedProbe.rank_sum (a : PinnedProbe y P n) (f : FromFamily y z)
    (g : I → Arena d → ℝ) (u : I → ℝ) (ok : ∀ i, P (g i) (u i)) :
    n ≤ ∑ i, levelRank (g i) (u i) (z i) := by
  obtain ⟨Q,fq,w,full,ind⟩ := a
  obtain ⟨v,total,loc⟩ := f
  have le := sample_rank_total w v Finset.univ
  rw [total,full] at le
  refine le.trans (Finset.sum_le_sum fun i _ => ?_)
  let := y.finite
  let := (z i).finite
  let e := Equiv.sumCompl fun s => g i s < u i
  let L := fun r (s : {s // g i s < u i}) => w r r s.val
  let R := fun c (s : {s // ¬g i s < u i}) => w c c s.val
  have eq : sampled w (v i) = (Cut.flat e (v i)).submatrix L R := by
    ext r c
    apply congrArg (v i)
    funext s
    obtain ⟨s | s,rfl⟩ := e.surjective s
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact (ind _ _ (ok i) r c r s.val).1 s.property
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact (ind _ _ (ok i) r c c s.val).2 s.property
  have m : Restricts (z i).data (v i) := loc i
  rw [eq]
  exact (rank_submatrix_le _ _ _).trans (Cut.monotone e m)

def exposes (s : Finset (Fin d)) (σ : Fin d → Bool) (h : Arena d → ℝ) (t : ℝ) : Prop :=
  ∀ e ∈ s, Faces h t e (σ e)

theorem pinned_block (K : Type) [Field K] (s : Finset (Fin d)) (σ : Fin d → Bool)
    (l : List (Fin d)) (nd : l.Nodup) :
    PinnedProbe (block K l) (exposes s σ) (2^(l.toFinset ∩ s).card) := by
  induction l with
  | nil => simpa [block] using (pinned_unit (d := d) (P := exposes s σ) K)
  | cons i l ih =>
    obtain ⟨ne,nodup⟩ := List.nodup_cons.mp nd
    have tail := ih nodup
    rw [block,List.toFinset_cons]
    by_cases mem : i ∈ s
    · have eq : insert i l.toFinset ∩ s = insert i (l.toFinset ∩ s) := by
        ext j
        by_cases e : j = i <;> simp [e,mem]
      rw [eq,Finset.card_insert_of_notMem (by simp [ne]),pow_succ']
      exact (pinned_line K i (σ i) (fun _ _ a => a i mem)).pair tail
    · have eq : insert i l.toFinset ∩ s = l.toFinset ∩ s := by
        ext j
        by_cases e : j = i <;> simp [e,mem]
      rw [eq]
      simpa only [one_mul] using (pin_line K i).pair tail

theorem FromFamily.exposed_sum (f : FromFamily (copies (fullBlock d K) N) z)
    (s : Finset (Fin d)) (σ : Fin d → Bool) (g : I → Arena d → ℝ) (u : I → ℝ)
    (ok : ∀ i, exposes s σ (g i) (u i)) :
    2^(s.card*N) ≤ ∑ i, levelRank (g i) (u i) (z i) := by
  have q := pinned_block K s σ (List.finRange d) (List.nodup_finRange d)
  have eq : (List.finRange d).toFinset ∩ s = s := by ext i; simp
  rw [eq] at q
  rw [pow_mul]
  exact (q.copies N).rank_sum f g u ok

theorem FromFamily.single_exposed (f : FromFamily (copies (fullBlock d K) N) z)
    (e : Fin d) (b : Bool) (g : I → Arena d → ℝ) (u : I → ℝ)
    (ok : ∀ i, Faces (g i) (u i) e b) :
    2^N ≤ ∑ i, levelRank (g i) (u i) (z i) := by
  have h := f.exposed_sum {e} (fun _ => b) g u (by
    intro i j hj
    rw [Finset.mem_singleton.mp hj]
    exact ok i)
  simpa using h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
