import DeltaCircuitAlgebraicComplexity.ValiantWireTransferLimit

/-! An exact transfer is charged for the concentration it creates.
Terms already on the receiving cut are allowed in the selected set. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

variable {d : Ends E Bool} {S : Finset I}

def removed (a : I → Ends E Bool) (S : Finset I) (e : Ends E Bool) :=
  (S.filter fun i => a i = e).card

theorem removed_le (a : I → Ends E Bool) (S : Finset I) (e : Ends E Bool) :
    removed a S e ≤ multiplicity a e := by
  apply card_le_card
  intro i hi
  have eq := (mem_filter.mp hi).2
  simp [eq]

omit [Fintype I] in
theorem removed_sum (a : I → Ends E Bool) (S : Finset I) :
    (∑ e, removed a S e) = S.card := by
  unfold removed
  simpa using sum_card_fiberwise_eq_card_filter S univ a

def retained (a : I → Ends E Bool) (S : Finset I) (e : Ends E Bool) :=
  multiplicity a e - removed a S e

theorem Concentrated.transfer_budget (h : Concentrated m o a u v)
    (wide : m ≤ crossings d) (side : I → Bool)
    {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (small : cutRank d (agree K - G) ≤ S.card) :
    S.card * (2 * retained a S d + S.card) ≤
      ∑ e, removed a S e * (2 * retained a S e + removed a S e) := by
  obtain ⟨n,peak,change⟩ := h.transfer_counts wide side mem small
  let r := retained a S
  let z := removed a S
  have old (e) : multiplicity a e = r e + z e :=
    (Nat.sub_add_cancel (removed_le a S e)).symm
  have step (e) : (n e)^2 + z e * (2 * r e + z e) =
      (multiplicity a e)^2 + if d = e then S.card * (2 * r d + S.card) else 0 := by
    have count : n e + z e = multiplicity a e + if d = e then S.card else 0 := change e
    rw [old] at count ⊢
    by_cases same : d = e
    · subst e
      simp only [↓reduceIte] at count ⊢
      rw [show n d = r d + S.card by omega]
      ring
    · simp only [same,↓reduceIte,add_zero] at count ⊢
      rw [show n e = r e by omega]
      ring
  have balance := sum_congr (s₁ := univ) rfl (fun e _ => step e)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ d)] at balance
  unfold concentration at peak
  change S.card * (2 * r d + S.card) ≤ ∑ e, z e * (2 * r e + z e)
  omega

theorem Concentrated.large_donor (h : Concentrated m o a u v)
    (wide : m ≤ crossings d) (ne : S.Nonempty) (side : I → Bool)
    {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (small : cutRank d (agree K - G) ≤ S.card) :
    ∃ e, 0 < removed a S e ∧
      2 * retained a S d + S.card ≤ 2 * retained a S e + removed a S e := by
  let L := 2 * retained a S d + S.card
  have bound := h.transfer_budget wide side mem small
  by_contra! low
  apply bound.not_gt
  calc
    _ < ∑ e, removed a S e * L := by
      have strict (e) (pos : 0 < removed a S e) :
          removed a S e * (2 * retained a S e + removed a S e) < removed a S e * L :=
        Nat.mul_lt_mul_of_pos_left (low e pos) pos
      apply Finset.sum_lt_sum
      · intro e _
        rcases Nat.eq_zero_or_pos (removed a S e) with hz|pos
        · simp [hz]
        · exact (strict e pos).le
      · obtain ⟨i,hi⟩ := ne
        exact ⟨a i,mem_univ _,strict _ (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)⟩
    _ = S.card * L := by rw [← sum_mul,removed_sum]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
