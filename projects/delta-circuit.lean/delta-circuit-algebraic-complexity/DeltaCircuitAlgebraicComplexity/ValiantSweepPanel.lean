import DeltaCircuitAlgebraicComplexity.ValiantSweepThreeBlockFormula

/-! Recover a basis of a specified rectangle. Only the coefficients
need to be readable; the row and column sets have no cost assumption. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {I Q K : Type} [Field K] {d s r : ℕ} {c : Side}

theorem read_total [Fintype I] {g : I → Ports Q d → K}
    (low : ∀ i, Readable c s (g i)) :
    Readable c (Fintype.card I * s) (fun z => ∑ i, g i z) := by
  have h := read_batch (f := g) univ (fun i _ => low i)
  rw [card_univ] at h
  exact h

theorem read_raise {g : Ports Q d → K} (low : Readable c s g) (le : s ≤ r) :
    Readable c r g := by
  obtain ⟨n,h,b⟩ := low
  exact ⟨n,h.trans le,b⟩

variable [Fintype Q] {F H : Ports Q d → Ports Q d → K}

theorem panel_rows (L T : Ports Q d → Prop) (rank : Separated F r)
    (ok : ∀ x y, L x → T y → H x y = F x y)
    (low : ∀ y, Readable c s (fun x => H x y)) :
    ∃ (A : Type) (_ : Fintype A) (p : A → Ports Q d) (u : A → Ports Q d → K),
      Fintype.card A ≤ r ∧ (∀ i, L (p i)) ∧ (∀ i, Readable c (r*s) (u i)) ∧
      ∀ x y, L x → T y → F x y = ∑ i, u i x * F (p i) y := by
  by_cases live : (∃ x, L x) ∧ (∃ y, T y)
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := live
    let l := fun x => if L x then x else a
    let t := fun y => if T y then y else b
    have hl (x) : L (l x) := by unfold l; split <;> assumption
    have ht (y) : T (t y) := by unfold t; split <;> assumption
    obtain ⟨A,D,ia,id',p,q,w,na,nd,eq⟩ := skeleton (pull_table rank l t)
    let u := fun i x => ∑ j, H x (t (q j)) * w j i
    refine ⟨A,ia,l ∘ p,u,na,fun i => hl _,fun i => ?_,?_⟩
    · exact read_raise (read_total (g := fun j x => H x (t (q j)) * w j i)
        (fun j => read_scale (low _) _)) (Nat.mul_le_mul_right _ nd)
    intro x y hx hy
    have lx : l x = x := ite_eq_left hx
    have ty : t y = y := ite_eq_left hy
    have same (j) : H x (t (q j)) = F x (t (q j)) := ok _ _ hx (ht _)
    have h := eq x y
    simp only [lx,ty,sum_mul] at h
    simp only [u,same,Function.comp_apply,sum_mul]
    rw [h,sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  exact ⟨Fin 0,inferInstance,Fin.elim0,Fin.elim0,by simp,fun i => i.elim0,fun i => i.elim0,
    fun x y hx hy => (live ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
