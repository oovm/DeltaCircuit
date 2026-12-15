import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelPatch

/-! No legal value is required of either family of probes.
All exceptional sample labels are repaired, on both sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q B K : Type} [Field K] [Fintype Q] {d s t r : ℕ} {c e : Side}
  {F H M : Ports Q d → Ports Q d → K} {P D : Ports Q d → B}
  {R : Ports Q d → Ports Q d → Prop}

def panelCost (r s t : ℕ) :=
  let a := r*(r*t*s)
  let b := a+r*(crossCost r s t+a)
  b+r*(crossCost r t s+b)

theorem panel_fill (rank : Separated F r)
    (miss : ∀ x y, ¬ R x y → P x = D y)
    (glue : ∀ x y z w, ¬ R x y → ¬ R z w → D y = D w → ¬ R x w)
    (left : ∀ a, Separated (cutTable c (fun z => if P z = a then (1 : K) else 0)) 1)
    (right : ∀ a, Separated (cutTable c (fun z => if D z = a then (1 : K) else 0)) 1)
    (h : ∀ x y, R x y → H x y = F x y) (m : ∀ x y, R x y → M x y = F x y)
    (rows : ∀ y, Readable c s (fun x => H x y)) (cols : ∀ x, Readable c t (M x)) :
    ∃ g, Readable c (panelCost r s t) g ∧ ∀ z, R z z → g z = F z z := by
  obtain ⟨I,J,ii,jj,p,q,w,ni,nj,eq⟩ := skeleton rank
  let U := univ.image (fun j => D (q j))
  let V := univ.image (fun i => P (p i))
  have nu : U.card ≤ r := card_image_le.trans (by rw [card_univ]; exact nj)
  have nv : V.card ≤ r := card_image_le.trans (by rw [card_univ]; exact ni)
  let a := fun j z => ∑ i, M (p i) z * w j i
  have ca (j) : Readable c (r*t) (a j) :=
    read_raise (read_total (g := fun i z => M (p i) z * w j i) (fun i => read_scale (cols _) _))
      (Nat.mul_le_mul_right _ ni)
  let G := fun z => ∑ j, a j z * H z (q j)
  have cg : Readable c (r*(r*t*s)) G :=
    read_raise (read_total (g := fun j z => a j z * H z (q j))
      (fun j => read_product (ca j) (rows _))) (Nat.mul_le_mul_right _ nj)
  let good := fun z => R z z
  obtain ⟨A,ra,ea⟩ := patch_labels U left cg good (repair_tag (R := R) rank miss glue h m rows cols)
  have opp (x y) (bad : ¬ R y x) := (miss y x bad).symm
  have swap (x y z w) (bad : ¬ R y x) (k : ¬ R w z) (same : P y = P w) : ¬ R w x :=
    glue w z y x k bad ((miss w z k).symm.trans (same.symm.trans (miss y x bad)))
  have flipped : Separated (flip F) r := pull_swap rank id id
  have fix := repair_tag (R := flip R) (H := flip M) (M := flip H) flipped opp swap
    (fun x y => m y x) (fun x y => h y x) cols rows
  obtain ⟨B,rb,eb⟩ := patch_labels (F := flip F) V right ra good fix
  refine ⟨B,read_raise rb (by simp only [panelCost]; gcongr),fun z rz => ?_⟩
  apply eb z rz
  intro v
  apply ea z rz
  intro u
  have row (j) : H z (q j) = F z (q j) := h _ _ (by
    by_contra bad
    exact u (mem_image.mpr ⟨j,mem_univ _,(miss z _ bad).symm⟩))
  have col (i) : M (p i) z = F (p i) z := m _ _ (by
    by_contra bad
    exact v (mem_image.mpr ⟨i,mem_univ _,miss _ z bad⟩))
  simpa only [G,a,row,col] using (eq z z).symm

theorem fill_group_branches {φ : Ports Q d → Ports Q d} {f : Ports Q d → K}
    (a : Q) (keep : KeepsJoins φ) (rank : Separated (cutTable e f) r)
    (rows : ∀ y, FillsAt c s (fun x => φ (join e x y)) f)
    (cols : ∀ x, FillsAt c t (fun y => φ (join e x y)) f) :
    FillsAt c (panelCost r s t) φ f := by
  choose H hr ho using rows
  choose M mr mo using cols
  dsimp only at ho mo
  let R := fun x y => Off (join e (φ x) (φ y))
  have hv (x y) (xy : R x y) : H y x = f (join e (φ x) (φ y)) := by
    rw [ho y x (by rw [keep]; exact xy),keep]
  have mv (x y) (xy : R x y) : M x y = f (join e (φ x) (φ y)) := by
    rw [mo x y (by rw [keep]; exact xy),keep]
  obtain ⟨g,low,hg⟩ := panel_fill (H := flip H) (M := M) (R := R)
    (P := stamp a e false ∘ φ) (D := stamp a e true ∘ φ) (pull_table rank φ φ)
    (fun x y => stamp_match a (φ x) (φ y))
    (fun x y z w => stamp_glue a (φ x) (φ y) (φ z) (φ w))
    (stamp_after K a keep c e false) (stamp_after K a keep c e true) hv mv hr mr
  have same (x : Ports Q d) : join e x x = x := by ext i <;> simp [join]
  refine ⟨g,low,fun z hz => ?_⟩
  simpa only [cutTable,same] using hg z (by simpa only [R,same] using hz)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
