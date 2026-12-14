import DeltaCircuitAlgebraicComplexity.ValiantSweepBoxErase

/-! Either the anchored sum survives every small erasure, or one
fixed fourth atom meets all three on a residual rectangle even after
a fresh erasure. Neither witness can hide at a zero of the source. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n : ℕ} {f : J → Ports Q d → K}
  {c : Side} {L T : Ports Q d → Prop} {i j k l : J}

def Survives (L T : Ports Q d → Prop) (c : Side) (n : ℕ) (P : Ports Q d → Prop) :=
  ∀ S D : Finset (Ports Q d), S.card + D.card ≤ n →
    ∃ x y, L x ∧ T y ∧ x ∉ S ∧ y ∉ D ∧ P (join c x y)

theorem four_avoid (cancel : ∀ x y, boxRow f i c L T j x y + boxRow f i c L T k x y = 0)
    (high : BoxHigh (tripleBox f i j c L T l) n) :
    Survives L T c n (fun z => f i z ≠ 0 ∧ f j z ≠ 0 ∧ f k z ≠ 0 ∧ f l z ≠ 0) := by
  intro S D small
  obtain ⟨x,y,hx,hy,nz⟩ := box_avoids high small
  have inside : L x ∧ T y := by
    by_contra miss
    simp [tripleBox,boxRow,masked,miss] at nz
  have eq := cancel x y
  simp only [tripleBox,boxRow,masked,ite_eq_left inside,Pi.mul_apply] at nz eq
  have nj := left_ne_zero_of_mul nz
  have ni := left_ne_zero_of_mul (right_ne_zero_of_mul nz)
  have nl := right_ne_zero_of_mul (right_ne_zero_of_mul nz)
  refine ⟨x,y,inside.1,inside.2,hx,hy,ni,nj,?_,nl⟩
  intro z
  rw [z,mul_zero,add_zero] at eq
  exact mul_ne_zero ni nj eq

def SourceTest (f : J → Ports Q d → K) (c : Side) (L T : Ports Q d → Prop)
    (i j k : J) (n : ℕ) : Prop :=
  Survives L T c n (fun z => f i z ≠ 0 ∧ f j z + f k z ≠ 0) ∨
  ∃ (l : J) (P U : Ports Q d → Prop), l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
    (∀ x, P x → L x) ∧ (∀ y, U y → T y) ∧
    (∀ x y, boxRow f i c P U j x y + boxRow f i c P U k x y = 0) ∧
    BoxHigh (boxRow f j c P U l) n ∧ BoxHigh (boxRow f k c P U l) n ∧
    BoxHigh (tripleBox f i j c P U l) n ∧ BoxHigh (tripleBox f i k c P U l) n ∧
    Survives P U c n (fun z => f i z ≠ 0 ∧ f j z ≠ 0 ∧ f k z ≠ 0 ∧ f l z ≠ 0)

theorem source_test [Fintype J] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (one : Separated (fun x y => f i (join c x y)) 1)
    (zero : ∀ x y, ∑ s, boxRow f i c L T s x y = 0)
    (first : BoxHigh (boxRow f i c L T j) (Fintype.card J * n + n)) :
    SourceTest f c L T i j k n := by
  unfold SourceTest
  apply or_iff_not_imp_left.mpr
  intro fail
  unfold Survives at fail
  push Not at fail
  obtain ⟨S,D,small,miss⟩ := fail
  let P := fun x => L x ∧ x ∉ S
  let U := fun y => T y ∧ y ∉ D
  have restrict (s) : masked (· ∉ S) (· ∉ D) (boxRow f i c L T s) = boxRow f i c P U s := by
    funext x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ D <;> simp [boxRow,masked,P,U,hx,hy]
  have high := box_erased_high first small
  rw [restrict j] at high
  have still (x y) : ∑ s, boxRow f i c P U s x y = 0 := by
    simp only [← restrict]
    by_cases h : x ∉ S ∧ y ∉ D <;> simp [masked,h,zero]
  have cancel (x y) : boxRow f i c P U j x y + boxRow f i c P U k x y = 0 := by
    by_cases h : P x ∧ U y
    · simp only [boxRow,masked,ite_eq_left h,Pi.mul_apply,← mul_add]
      by_cases hi : f i (join c x y) = 0
      · rw [hi,zero_mul]
      rw [miss x y h.1.1 h.2.1 h.1.2 h.2.2 hi,mul_zero]
    · simp [boxRow,masked,h]
  obtain ⟨l,li,lj,lk,a,b,u,v⟩ := box_cycle ij ik jk one still high cancel
  exact ⟨l,P,U,li,lj,lk,fun _ h => h.1,fun _ h => h.1,cancel,u,v,a,b,four_avoid cancel a⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
