import DeltaCircuitAlgebraicComplexity.ValiantSweepTurnFormula

/-! The two completions need not agree at a single legal input.
Every atom can be charged in its own cheaper direction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n t : ℕ} {c e : Side} {f g : Ports Q d → K}

theorem double_fill (a : Q) (one : Separated (cutTable e f) 1)
    (hard : Unfillable f c (probeBudget (n+t))) :
    Unfillable (f + g) c n ∨ Unfillable g (turnCut c e) t := by
  by_contra! bad
  obtain ⟨miss,other⟩ := bad
  unfold Unfillable Expensive at other
  push Not at other
  obtain ⟨v,hv,r,rep,le⟩ := other
  have high := (turn_unfillable (g := v) a one hard).resolve_right
    (fun high => le.not_gt (high r rep))
  apply miss
  intro h agree
  apply high h
  intro z off
  rw [agree z off,Pi.add_apply,Pi.add_apply,hv z off]

theorem double_partner [Fintype J] {A : J → Ports Q d → K} {j : J} (a : Q)
    (quiet : ∀ z, Off z → ∑ k, A k z = 0)
    (one : Separated (cutTable e (A j)) 1)
    (hard : Unfillable (A j) c (probeBudget ((Fintype.card J - 1)*n))) :
    ∃ k, k ≠ j ∧ Unfillable (A k) c n ∧ Unfillable (A k) (turnCut c e) n := by
  let S := univ.erase j
  let T := S.filter (fun k => Unfillable (A k) c n)
  have sub : T ⊆ S := filter_subset _ _
  have split : (S \ T).card * n + T.card * n = (Fintype.card J - 1)*n := by
    rw [← add_mul,card_sdiff_add_card_eq_card sub]
    simp [S]
  rw [← split] at hard
  have total := double_fill (g := subtotal A T) a one hard
  by_contra no
  have low (k) (hk : k ∈ T) : ¬ Unfillable (A k) (turnCut c e) n :=
    fun high => no ⟨k,(mem_erase.mp (sub hk)).1,(mem_filter.mp hk).2,high⟩
  obtain ⟨v,⟨r,le,rep⟩,agree⟩ := complete_batch T low
  have large := total.resolve_right (fun high => le.not_gt (high v agree r rep))
  have rest (k) (hk : k ∈ S \ T) : ¬ Unfillable (A k) c n :=
    fun high => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,high⟩)
  obtain ⟨h,small,eq⟩ := complete_batch (S \ T) rest
  obtain ⟨s,cap,cost⟩ := read_scale small (-1)
  apply cap.not_gt (large (fun z => h z * (-1)) ?_ s cost)
  intro z bad
  have sum := sum_erase_add univ (fun k => A k z) (mem_univ j)
  rw [quiet z bad] at sum
  change (∑ k ∈ S, A k z) + A j z = 0 at sum
  rw [← sum_sdiff sub,add_assoc,add_comm _ (A j z)] at sum
  rw [eq z bad,mul_neg_one]
  exact neg_eq_of_add_eq_zero_right sum

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
