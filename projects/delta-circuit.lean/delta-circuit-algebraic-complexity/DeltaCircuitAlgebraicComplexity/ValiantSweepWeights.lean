import DeltaCircuitAlgebraicComplexity.ValiantSweepCover

/-! Choose a single integer linear score separating a finite set of
vectors. The same weights will be used for every possible choice of sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {I D : Type} [Fintype D]

theorem weights_on (z : D → I → ℤ) (S : Finset I) :
    ∃ w : I → ℤ, ∀ x y, (∑ i ∈ S, w i * z x i) = (∑ i ∈ S, w i * z y i) →
      ∀ i ∈ S, z x i = z y i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨w,inj⟩ := ih
    let old := fun x => ∑ j ∈ S, w j * z x j
    let B := ∑ x, |old x|
    let M := 2*B+1
    let v := Function.update w i M
    have expand (x) : (∑ j ∈ insert i S, v j * z x j) = M * z x i + old x := by
      rw [sum_insert hi]
      have eq : ∑ j ∈ S, v j * z x j = old x := by
        apply sum_congr rfl
        intro j hj
        have ne : j ≠ i := fun h => hi (h ▸ hj)
        rw [show v j = w j from Function.update_of_ne ne _ _]
      rw [eq]
      simp [v]
    have bounds (x) : -B ≤ old x ∧ old x ≤ B :=
      abs_le.mp (single_le_sum (f := fun u => |old u|) (fun u _ => abs_nonneg _) (mem_univ x))
    have less (x y) (h : z x i < z y i) :
        M * z x i + old x < M * z y i + old y := by
      have hx := bounds x
      have hy := bounds y
      have mp : 0 < M := by unfold M; omega
      have aux := mul_le_mul_of_nonneg_left (show z x i + 1 ≤ z y i by omega) mp.le
      rw [mul_add,mul_one] at aux
      unfold M at *
      omega
    refine ⟨v,fun x y e j hj => ?_⟩
    rw [expand,expand] at e
    have same : z x i = z y i := by
      rcases lt_trichotomy (z x i) (z y i) with lt | eq | gt
      · exact ((less x y lt).ne e).elim
      · exact eq
      · exact ((less y x gt).ne e.symm).elim
    rw [same] at e
    rcases mem_insert.mp hj with rfl|mem
    · exact same
    · exact inj x y (add_left_cancel e) j mem

variable {Q : Type} [Fintype Q] {d : ℕ}

def digit (x : Q) : ℤ := ((Fintype.equivFin Q x).val : ℤ)

theorem digit_inj : Function.Injective (digit (Q := Q)) := by
  intro x y h
  apply (Fintype.equivFin Q).injective
  apply Fin.ext
  exact_mod_cast (show ((Fintype.equivFin Q x).val : ℤ) = (Fintype.equivFin Q y).val from h)

abbrev Letter (Q : Type) := Bool × Bool × Q

def signed (z : Letter Q) : ℤ :=
  (if z.1 then digit z.2.2 else 0) - (if z.2.1 then digit z.2.2 else 0)

def Separates (Q : Type) [Fintype Q] (w : Fin d → ℤ) : Prop :=
  ∀ x y : Fin d → Letter Q, (∑ i, w i * signed (x i)) = (∑ i, w i * signed (y i)) →
    ∀ i, signed (x i) = signed (y i)

theorem weights (Q : Type) [Fintype Q] (d : ℕ) :
    ∃ w : Fin d → ℤ, Separates Q w := by
  obtain ⟨w,h⟩ := weights_on (fun (x : Fin d → Letter Q) i => signed (x i)) univ
  exact ⟨w,fun x y eq i => h x y eq i (mem_univ _)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
