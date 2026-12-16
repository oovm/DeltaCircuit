import DeltaCircuitAlgebraicComplexity.ValiantWireTransferCounts

/-! A transfer from a single cut cannot exceed its lead over the
receiving cut. In particular no full group moves into an occupied cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

variable {c d : Ends E Bool} {S : Finset I}

private theorem pair_bound {D : Type} [Fintype D] (n r : D → ℕ) (c d : D)
    (ne : c ≠ d) (same : ∀ e, e ≠ c → e ≠ d → n e = r e)
    (bound : (∑ e, (n e)^2) ≤ ∑ e, (r e)^2) :
    (n c)^2 + (n d)^2 ≤ (r c)^2 + (r d)^2 := by
  let A : Finset D := {c,d}
  have rest : (∑ e ∈ univ \ A, (n e)^2) = ∑ e ∈ univ \ A, (r e)^2 := by
    apply sum_congr rfl
    intro e he
    have h := (mem_sdiff.mp he).2
    simp only [A,mem_insert,mem_singleton,not_or] at h
    rw [same e h.1 h.2]
  rw [← sum_sdiff (f := fun e => (n e)^2) (subset_univ A),
    ← sum_sdiff (f := fun e => (r e)^2) (subset_univ A),rest] at bound
  simpa [A,ne] using Nat.le_of_add_le_add_left bound

theorem Concentrated.transfer_limit (h : Concentrated m o a u v)
    (ne : c ≠ d) (wide : m ≤ crossings d) (nonempty : S.Nonempty)
    (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (small : cutRank d (agree K - G) ≤ S.card) :
    multiplicity a d + S.card ≤ multiplicity a c := by
  obtain ⟨n,peak,change⟩ := h.transfer_counts wide side mem small
  have rest (e) (away : e ≠ c) : (S.filter fun i => a i = e) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun i hi eq => away (eq.symm.trans (same i hi))
  have fixed (e) (hc : e ≠ c) (hd : e ≠ d) : n e = multiplicity a e := by
    simpa [rest e hc,Ne.symm hd] using change e
  have bound := pair_bound n (multiplicity a) c d ne fixed peak
  have src : n c + S.card = multiplicity a c := by
    have full : (S.filter fun i => a i = c) = S := filter_true_of_mem same
    simpa [full,Ne.symm ne] using change c
  have dst : n d = multiplicity a d + S.card := by
    simpa [rest d ne.symm] using change d
  rw [dst,← src] at bound
  rw [← src]
  by_contra! bad
  have lt : n c < multiplicity a d := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_right lt (card_pos.mpr nonempty)]

theorem Concentrated.full_gap (h : Concentrated m o a u v)
    (ne : c ≠ d) (wide : m ≤ crossings d)
    (src : (nativeGroup a c).Nonempty) (dst : 0 < multiplicity a d)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside (nativeGroup a c) o a u v side) :
    multiplicity a c < cutRank d (agree K - G) := by
  have count : (nativeGroup a c).card = multiplicity a c := by
    unfold nativeGroup multiplicity
    congr 1
    ext i
    simp
  by_contra! low
  have le := h.transfer_limit ne wide src (fun i hi => (mem_filter.mp hi).2)
    side mem (low.trans count.ge)
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
