import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelFill

/-! The target may be a whole class of summands. At each internal
node the completion can change independently. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] {d n r : ℕ} {c e : Side} {T : ChoiceTree}
  {f : Ports Q d → K} {g : J → Ports Q d → K} {φ : Ports Q d → Ports Q d}

def groupBudget (r x : ℕ) : ChoiceTree → ℕ
  | leaf => x
  | fork _ l u => panelCost r (groupBudget r x l) (groupBudget r x u)

theorem panel_mono {a b i j k : ℕ} (ha : a ≤ i) (hb : b ≤ j) (hr : r ≤ k) :
    panelCost r a b ≤ panelCost k i j := by
  simp only [panelCost,crossCost]
  gcongr

theorem grouped_branches {s t : ℕ} (a : Q) (keep : KeepsJoins φ) (low : Readable e r f)
    (rows : ∀ y, FillsAt c s (fun x => φ (join e x y)) f)
    (cols : ∀ x, FillsAt c t (fun y => φ (join e x y)) f) :
    FillsAt c (panelCost r s t) φ f := by
  obtain ⟨k,le,rep⟩ := low
  obtain ⟨h,read,same⟩ := fill_group_branches a keep rep rows cols
  exact ⟨h,read_raise read (panel_mono le_rfl le_rfl le),same⟩

omit [Fintype Q] in
theorem off_read {u : Ports Q d → K} (he : Readable e r u)
    (ok : ∀ z, Off z → u z = f z) : ¬ Unfillable f e r := by
  obtain ⟨i,le,rep⟩ := he
  exact fun hard => le.not_gt (hard u ok i rep)

omit [Fintype Q] in
theorem off_pick (low : ¬ Unfillable f e r) :
    ∃ u, Readable e r u ∧ ∀ z, Off z → u z = f z := by
  unfold Unfillable Expensive at low
  push Not at low
  obtain ⟨u,ok,i,rep,le⟩ := low
  exact ⟨u,⟨i,le,rep⟩,ok⟩

theorem off_branches {s t : ℕ} (a : Q) (keep : KeepsJoins φ) (low : ¬ Unfillable f e r)
    (rows : ∀ y, FillsAt c s (fun x => φ (join e x y)) f)
    (cols : ∀ x, FillsAt c t (fun y => φ (join e x y)) f) :
    FillsAt c (panelCost r s t) φ f := by
  obtain ⟨u,read,same⟩ := off_pick low
  have change {ψ : Ports Q d → Ports Q d} {b : ℕ} (fill : FillsAt c b ψ f) : FillsAt c b ψ u := by
    obtain ⟨v,cv,hv⟩ := fill
    exact ⟨v,cv,fun z hz => (hv z hz).trans (same _ hz).symm⟩
  obtain ⟨v,cv,hv⟩ := grouped_branches a keep read
    (fun y => change (rows y)) (fun x => change (cols x))
  exact ⟨v,cv,fun z hz => (hv z hz).trans (same _ hz)⟩

theorem off_rebuild (a : Q) (S : Finset J)
    (one : ChoiceTree.accepts (fun e => ¬ Unfillable f e r) T)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (keep : KeepsJoins φ) (low : ∀ k ∈ S, hasReading c T n (g k ∘ φ)) :
    FillsAt c (groupBudget r (S.card*n) T) φ f := by
  induction T generalizing φ with
  | leaf =>
    have cost (k) (hk : k ∈ S) : Readable c n (g k ∘ φ) := by
      obtain ⟨v,hv,rep⟩ := low k hk
      exact leaf_read rep hv
    exact ⟨_,read_batch (f := fun k => g k ∘ φ) S cost,fun z hz => same (φ z) hz⟩
  | fork e l r il ir =>
    rw [accepts] at one
    rw [groupBudget]
    apply off_branches a keep one.1
    · intro b
      apply il one.2.1 (keep_freeze keep e b).1
      intro k hk
      obtain ⟨v,hv,rep⟩ := low k hk
      rw [directions] at hv
      obtain ⟨u,w,hu,_,rfl⟩ := hv
      exact ⟨u,hu,(branch_read e u w b rep).1⟩
    · intro b
      apply ir one.2.2 (keep_freeze keep e b).2
      intro k hk
      obtain ⟨v,hv,rep⟩ := low k hk
      rw [directions] at hv
      obtain ⟨u,w,_,hw,rfl⟩ := hv
      exact ⟨w,hw,(branch_read e u w b rep).2⟩

theorem off_resists (a : Q) (S : Finset J)
    (one : ChoiceTree.accepts (fun e => ¬ Unfillable f e r) T)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (hard : Unfillable f c (groupBudget r (S.card*n) T)) :
    ∃ k ∈ S, ∀ v, directions c T v → Unfillable (g k) v n := by
  by_contra no
  have pick (k) (hk : k ∈ S) :
      ∃ h, hasReading c T n h ∧ ∀ z, Off z → h z = g k z := by
    have miss : ¬ ∀ v, directions c T v → Unfillable (g k) v n := fun h => no ⟨k,hk,h⟩
    unfold Unfillable Expensive at miss
    push Not at miss
    obtain ⟨v,hv,h,agree,r,rep,le⟩ := miss
    exact ⟨h,⟨v,hv,r,le,rep⟩,agree⟩
  choose! H cost agree using pick
  have eq (z) (hz : Off z) : subtotal H S z = f z :=
    (sum_congr rfl fun k hk => agree k hk z hz).trans (same z hz)
  obtain ⟨u,⟨r,le,rep⟩,ok⟩ := off_rebuild (φ := id) a S one eq (fun _ _ _ => rfl) cost
  exact le.not_gt (hard u ok r rep)

theorem off_partner [Fintype J] {j : J} (a : Q)
    (quiet : ∀ z, Off z → ∑ k, g k z = 0)
    (cost : accepts (fun e => ¬ Unfillable (g j) e r) T)
    (hard : Unfillable (g j) c (groupBudget r ((Fintype.card J - 1)*n) T)) :
    ∃ k, k ≠ j ∧ ∀ v, directions c T v → Unfillable (g k) v n := by
  let S := univ.erase j
  have eq (z) (hz : Off z) : subtotal g S z = (-g j) z := by
    have sum := sum_erase_add univ (fun k => g k z) (mem_univ j)
    rw [quiet z hz] at sum
    exact eq_neg_of_add_eq_zero_left sum
  have neg : accepts (fun e => ¬ Unfillable (-g j) e r) T := by
    apply accepts_mono cost
    intro e he
    obtain ⟨u,read,same⟩ := off_pick he
    exact off_read (read_scale read (-1)) (fun z hz => by simp [same z hz])
  have resistant : Unfillable (-g j) c (groupBudget r (S.card*n) T) := by
    have cnt : S.card = Fintype.card J - 1 := by simp [S]
    rw [cnt]
    intro u ok k rep
    obtain ⟨b,le,read⟩ := read_scale (show Readable c k u from ⟨k,le_rfl,rep⟩) (-1)
    exact (hard (fun z => u z * (-1)) (fun z bad => by simp [ok z bad]) b read).trans_le le
  obtain ⟨k,hk,all⟩ := off_resists a S neg eq resistant
  exact ⟨k,(mem_erase.mp hk).1,all⟩

theorem grouped_rebuild (a : Q) (S : Finset J)
    (one : ChoiceTree.accepts (fun e => Readable e r f) T)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (keep : KeepsJoins φ) (low : ∀ k ∈ S, hasReading c T n (g k ∘ φ)) :
    FillsAt c (groupBudget r (S.card*n) T) φ f :=
  off_rebuild a S (accepts_mono one (fun _ h => off_read h (fun _ _ => rfl))) same keep low

theorem grouped_resists (a : Q) (S : Finset J)
    (one : ChoiceTree.accepts (fun e => Readable e r f) T)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (hard : Unfillable f c (groupBudget r (S.card*n) T)) :
    ∃ k ∈ S, ∀ v, directions c T v → Unfillable (g k) v n :=
  off_resists a S (accepts_mono one (fun _ h => off_read h (fun _ _ => rfl))) same hard

theorem group_partner [Fintype J] {j : J} (a : Q)
    (quiet : ∀ z, Off z → ∑ k, g k z = 0)
    (cost : accepts (fun e => Readable e r (g j)) T)
    (hard : Unfillable (g j) c (groupBudget r ((Fintype.card J - 1)*n) T)) :
    ∃ k, k ≠ j ∧ ∀ v, directions c T v → Unfillable (g k) v n :=
  off_partner a quiet (accepts_mono cost (fun _ h => off_read h (fun _ _ => rfl))) hard

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
