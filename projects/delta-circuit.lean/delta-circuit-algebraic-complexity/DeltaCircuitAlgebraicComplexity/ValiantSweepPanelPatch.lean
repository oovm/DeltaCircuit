import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelCross

/-! Repair exceptional labels one at a time. Corrections are summed
against disjoint equality tests, so the cost is additive in their number. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q B K : Type} [Field K] {d s t r : ℕ} {c : Side}
  {F H M : Ports Q d → Ports Q d → K} {P D : Ports Q d → B}
  {R : Ports Q d → Ports Q d → Prop}

theorem patch_labels {g : Ports Q d → K} {n b : ℕ} (S : Finset B)
    (mask : ∀ a, Separated (cutTable c (fun z => if P z = a then (1 : K) else 0)) 1)
    (old : Readable c n g) (good : Ports Q d → Prop)
    (fix : ∀ a, ∃ u, Readable c b u ∧ ∀ z, P z = a → good z → u z = F z z) :
    ∃ u, Readable c (n+S.card*(b+n)) u ∧
      ∀ z, good z → (P z ∉ S → g z = F z z) → u z = F z z := by
  choose f low ok using fix
  let delta := fun a z => (if P z = a then (1 : K) else 0) * (f a z - g z)
  have cost (a) (_ : a ∈ S) : Readable c (b+n) (delta a) := by
    have ind : Readable c 1 (fun z => if P z = a then (1 : K) else 0) := ⟨1,le_rfl,mask a⟩
    simpa only [one_mul] using read_product ind (read_minus (low a) old)
  refine ⟨_,read_plus old (read_batch S cost),fun z hz base => ?_⟩
  by_cases hit : P z ∈ S
  · unfold subtotal
    rw [sum_eq_single_of_mem (P z) hit (fun a _ ne => by simp [delta,Ne.symm ne])]
    simp [delta,ok _ z rfl hz]
  have zero : subtotal delta S z = 0 := sum_eq_zero fun i hi => by
    have ne : P z ≠ i := fun eq => hit (eq.symm ▸ hi)
    simp [delta,ne]
  rw [zero,add_zero,base hit]

variable [Fintype Q]

theorem repair_tag (rank : Separated F r)
    (miss : ∀ x y, ¬ R x y → P x = D y)
    (glue : ∀ x y z w, ¬ R x y → ¬ R z w → D y = D w → ¬ R x w)
    (h : ∀ x y, R x y → H x y = F x y) (m : ∀ x y, R x y → M x y = F x y)
    (rows : ∀ y, Readable c s (fun x => H x y)) (cols : ∀ x, Readable c t (M x)) (a : B) :
    ∃ g, Readable c (crossCost r s t) g ∧ ∀ z, P z = a → R z z → g z = F z z := by
  let X := fun x => P x = a
  let L := fun x => X x ∧ ∀ y, R x y
  let T := fun y => ∀ x, X x → R x y
  apply panel_cross X L T rank (fun _ l => l.1) (fun _ l => l.2) (fun _ t => t) _ h m rows cols
  intro z xz zz
  by_cases all : ∀ y, R z y
  · exact .inl ⟨xz,all⟩
  obtain ⟨y,bad⟩ := not_forall.mp all
  refine .inr (fun x hx => ?_)
  by_contra other
  exact glue z y x z bad other ((miss z y bad).symm.trans
    (xz.trans (hx.symm.trans (miss x z other)))) zz

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
