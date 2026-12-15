import DeltaCircuitAlgebraicComplexity.ValiantSweepPanel

/-! Two independently completed panels can be joined without
a mask for complete rows. Subtract the common interpolation once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] {d s t r : ℕ} {c : Side}
  {f g : Ports Q d → K}

theorem read_plus (hf : Readable c s f) (hg : Readable c t g) :
    Readable c (s+t) (fun z => f z + g z) := by
  obtain ⟨i,hi,ci⟩ := hf
  obtain ⟨j,hj,cj⟩ := hg
  exact ⟨_,Nat.add_le_add hi hj,ci.add cj⟩

theorem read_minus (hf : Readable c s f) (hg : Readable c t g) :
    Readable c (s+t) (fun z => f z - g z) := by
  simpa only [mul_neg_one,sub_eq_add_neg] using read_plus hf (read_scale hg (-1))

def crossCost (r s t : ℕ) := r*(r*s*t) + r*(r*t*s) + r*(r*(r*s*(r*t)))

variable [Fintype Q] {F H M : Ports Q d → Ports Q d → K}
  {R : Ports Q d → Ports Q d → Prop}

theorem panel_cross (X L T : Ports Q d → Prop) (rank : Separated F r)
    (sub : ∀ x, L x → X x) (fullL : ∀ x, L x → ∀ y, R x y)
    (fullT : ∀ y, T y → ∀ x, X x → R x y)
    (cover : ∀ z, X z → R z z → L z ∨ T z)
    (h : ∀ x y, R x y → H x y = F x y) (m : ∀ x y, R x y → M x y = F x y)
    (rows : ∀ y, Readable c s (fun x => H x y)) (cols : ∀ x, Readable c t (M x)) :
    ∃ g, Readable c (crossCost r s t) g ∧ ∀ z, X z → R z z → g z = F z z := by
  obtain ⟨I,ii,p,u,ni,hp,cu,eu⟩ := panel_rows L (fun _ => True) rank
    (fun x y hx _ => h _ _ (fullL x hx y)) rows
  obtain ⟨J,jj,q,v,nj,hq,cv,ev⟩ := panel_rows (H := flip M) T X (pull_swap rank id id)
    (fun y x hy hx => m _ _ (fullT y hy x hx)) cols
  change ∀ y x, T y → X x → F x y = ∑ j, v j y * F x (q j) at ev
  let A := fun z => ∑ i, u i z * M (p i) z
  let B := fun z => ∑ j, v j z * H z (q j)
  let C := fun z => ∑ i, ∑ j, u i z * (v j z * F (p i) (q j))
  have ca : Readable c (r*(r*s*t)) A :=
    read_raise (read_total (g := fun i z => u i z * M (p i) z)
      (fun i => read_product (cu i) (cols _))) (Nat.mul_le_mul_right _ ni)
  have cb : Readable c (r*(r*t*s)) B :=
    read_raise (read_total (g := fun j z => v j z * H z (q j))
      (fun j => read_product (cv j) (rows _))) (Nat.mul_le_mul_right _ nj)
  have cc : Readable c (r*(r*(r*s*(r*t)))) C := by
    apply read_raise (s := Fintype.card I * (Fintype.card J * (r*s*(r*t))))
    · apply read_total (g := fun i z => ∑ j, u i z * (v j z * F (p i) (q j)))
      intro i
      exact read_total (g := fun j z => u i z * (v j z * F (p i) (q j)))
        (fun j => read_product (cu i) (read_scale (cv j) _))
    gcongr
  refine ⟨_,read_minus (read_plus ca cb) cc,fun z hx good => ?_⟩
  have av : A z = ∑ i, u i z * F (p i) z :=
    sum_congr rfl fun i _ => congrArg _ (m _ _ (fullL _ (hp i) _))
  have bv : B z = ∑ j, v j z * F z (q j) :=
    sum_congr rfl fun j _ => congrArg _ (h _ _ (fullT _ (hq j) _ hx))
  rcases cover z hx good with l | t'
  · have eq : C z = B z := by
      rw [bv]
      unfold C
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [eu _ _ l trivial,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [eq,add_sub_cancel_right,av,← eu _ _ l trivial]
  · have eq : C z = A z := by
      rw [av]
      apply sum_congr rfl
      intro i _
      rw [ev _ _ t' (sub _ (hp i)),mul_sum]
    rw [eq,add_sub_cancel_left,bv,← ev _ _ t' hx]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
