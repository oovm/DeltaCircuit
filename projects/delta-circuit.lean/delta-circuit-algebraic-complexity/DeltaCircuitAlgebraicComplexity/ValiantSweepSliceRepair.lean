import DeltaCircuitAlgebraicComplexity.ValiantSweepPortCentre
import DeltaCircuitAlgebraicComplexity.ValiantSweepSlicePrice

/-! Only wrong off-diagonal entries are charged. Interpolation of a
diagonal correction is still diagonal on the surviving alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X K I : Type} [Field K] [Fintype W] {d b p r q : ℕ} {c : Side}
  {F G : Ports W d → K} {P : Pin d → Interpolator W K}
  {U : Pin d → Submodule K (W → K)} {e : Fin d → X ↪ W}

theorem selected_agree (apart : ApartPins P) (clear : ∀ z, Clear P (liftPorts e z))
    (same : ∀ z, Off z → F z = G z) (z : Ports X d) (bad : Off z) :
    selected P e F z = selected P e G z := by
  have quiet (x) (hx : Off x) : (F-G) x = 0 := sub_eq_zero.mpr (same x hx)
  have v := selected_diag apart clear quiet z
  rw [quiet _ (lift_off e bad)] at v
  have h := selected_plus P e (F-G) G
  rw [sub_add_cancel] at h
  rw [h,Pi.add_apply,v,zero_add]

variable [Fintype X]

theorem selected_live (apart : ApartPins P) (clear : ∀ z, Clear P (liftPorts e z))
    (quiet : ∀ z, Off z → F z = 0)
    (lower : Fintype.card W^d ≤ (live line F).card + b) :
    Fintype.card X^d ≤ (live line (selected P e F)).card + b := by
  let src := (univ : Finset (PathWord W d)) \ live line F
  let tgt := (univ : Finset (PathWord X d)) \ live line (selected P e F)
  have le : tgt.card ≤ src.card := by
    apply card_le_card_of_injOn (fun x i => e i (x i))
    · intro x hx
      have miss := (mem_sdiff.mp hx).2
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => miss ?_⟩
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [selected_diag apart clear quiet]
      exact (mem_filter.mp h).2
    · intro x _ y _ h
      exact funext fun i => (e i).injective (congrFun h i)
  simp only [src,tgt,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fun,
    Fintype.card_fin] at le
  omega

omit [Fintype W] in
theorem selected_unfillable {A S : Finset (Fin d)} {H : Ports X d → K}
    (hard : Incompatible A S c c b p r q H) : Unfillable H c b := by
  by_contra fill
  obtain ⟨g,cost,same⟩ := off_pick fill
  have h := hard g g (fits_self (window_cost A cost) same) (fits_self (window_cost S cost) same)
  simp [live] at h

def SliceLower (F : Ports W d → K) (c : Side) (b : ℕ)
    (U : Pin d → Submodule K (W → K)) : Prop :=
  ∀ (G : Ports W d → K) (n : ℕ), Readable c n G →
    ∀ (I : Type) (f : I → Ports W d → K) (S : Finset I), (∀ i ∈ S, InSlice U (f i)) →
      ∀ E : Finset (Ports W d), (∀ z ∉ E, Off z → F z = G z + subtotal f S z) → b < n + E.card

omit [Fintype X] in
theorem slice_repair (apart : ApartPins P) (good : Restores P U)
    (clear : ∀ z, Clear P (liftPorts e z))
    (hard : Unfillable (selected P e F) c b) : SliceLower F c b U := by
  intro G n low I f S free E agree
  by_contra! small
  obtain ⟨h,cheap,val⟩ := patch_points c E (fun z => F z - (G z + subtotal f S z))
  have eq (z) (bad : Off z) : ((G+h)+subtotal f S) z = F z := by
    simp only [Pi.add_apply,val]
    split
    · ring
    · next out => rw [add_zero]; exact (agree z out bad).symm
  have kill : selected P e (subtotal f S) = 0 := by
    rw [selected_sum]
    exact funext fun z => sum_eq_zero fun j hj => congrFun (selected_kill good clear (free j hj)) z
  have same := selected_agree apart clear eq
  rw [selected_plus,kill,add_zero] at same
  exact off_read (selected_read P e (read_raise (read_plus low cheap) small)) same hard

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
