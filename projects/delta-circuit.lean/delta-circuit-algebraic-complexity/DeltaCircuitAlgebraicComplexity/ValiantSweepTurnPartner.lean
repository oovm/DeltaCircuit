import DeltaCircuitAlgebraicComplexity.ValiantSweepTurnCompletion

/-! Partition the other atoms once. An atom is charged either for
a completion on c or for its actual table on the turned cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n : ℕ} {c e : Side} {f : J → Ports Q d → K}

theorem read_batch (S : Finset J) (low : ∀ j ∈ S, Readable c n (f j)) :
    Readable c (S.card * n) (subtotal f S) := by
  choose! r cap cost using low
  have le := sum_le_card_nsmul S r n cap
  rw [smul_eq_mul] at le
  exact ⟨_,le,separated_batch S cost⟩

theorem complete_batch (S : Finset J) (low : ∀ j ∈ S, ¬ Unfillable (f j) c n) :
    ∃ h, Readable c (S.card * n) h ∧ ∀ z, Off z → h z = subtotal f S z := by
  have pick (j) (hj : j ∈ S) : ∃ h, Readable c n h ∧ ∀ z, Off z → h z = f j z := by
    have bad := low j hj
    unfold Unfillable Expensive at bad
    push Not at bad
    obtain ⟨h,eq,r,cost,le⟩ := bad
    exact ⟨h,⟨r,le,cost⟩,eq⟩
  choose! h cost eq using pick
  exact ⟨_,read_batch S cost,fun z bad => sum_congr rfl fun j hj => eq j hj z bad⟩

theorem turn_partner [Fintype J] {j : J} (a : Q)
    (quiet : ∀ z, Off z → ∑ k, f k z = 0)
    (one : Separated (cutTable e (f j)) 1)
    (hard : Unfillable (f j) c (probeBudget ((Fintype.card J - 1)*n))) :
    ∃ k, k ≠ j ∧ Unfillable (f k) c n ∧ Expensive (f k) (turnCut c e) n := by
  let S := univ.erase j
  let T := S.filter (fun k => Unfillable (f k) c n)
  have sub : T ⊆ S := filter_subset _ _
  by_contra no
  have low (k) (hk : k ∈ T) : Readable (turnCut c e) n (f k) := by
    have miss : ¬ Expensive (f k) (turnCut c e) n :=
      fun high => no ⟨k,(mem_erase.mp (sub hk)).1,(mem_filter.mp hk).2,high⟩
    unfold Expensive at miss
    push Not at miss
    obtain ⟨r,rep,le⟩ := miss
    exact ⟨r,le,rep⟩
  obtain ⟨t,ht,other⟩ := read_batch T low
  have rest (k) (hk : k ∈ S \ T) : ¬ Unfillable (f k) c n :=
    fun high => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,high⟩)
  obtain ⟨h,read,eq⟩ := complete_batch (S \ T) rest
  obtain ⟨s,hs,cost⟩ := read_scale read (-1)
  have agree (z) (bad : Off z) : h z * (-1) = (f j + subtotal f T) z := by
    have all := sum_erase_add univ (fun k => f k z) (mem_univ j)
    rw [quiet z bad] at all
    change (∑ k ∈ S, f k z) + f j z = 0 at all
    rw [← sum_sdiff sub,add_assoc,add_comm _ (f j z)] at all
    rw [eq z bad,mul_neg_one]
    exact neg_eq_of_add_eq_zero_right all
  obtain ⟨u,⟨r,le,rep⟩,ok⟩ := turn_completion a one other agree cost
  have bound : s+t ≤ (Fintype.card J - 1)*n := by
    have cnt : (S \ T).card + T.card = Fintype.card J - 1 := by
      rw [card_sdiff_add_card_eq_card sub]
      simp [S]
    rw [← cnt,add_mul]
    exact Nat.add_le_add hs ht
  apply (hard u ok _ rep).not_ge
  apply le.trans
  unfold probeBudget
  gcongr

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
