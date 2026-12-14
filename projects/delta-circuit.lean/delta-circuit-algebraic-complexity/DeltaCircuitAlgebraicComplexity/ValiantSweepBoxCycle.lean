import DeltaCircuitAlgebraicComplexity.ValiantSweepFourth

/-! If the two partners cancel after multiplication by the source,
test the row again after multiplication by the first partner. This
keeps the same rectangle, including cells where the source is zero. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n : ℕ} {f : J → Ports Q d → K}
  {c : Side} {L T : Ports Q d → Prop} {i j k : J}

def tripleBox (f : J → Ports Q d → K) (i j : J) (c : Side) (L T : Ports Q d → Prop)
    (l : J) (x y : Ports Q d) := f j (join c x y) * boxRow f i c L T l x y

theorem triple_box_factor (one : Separated (fun x y => f i (join c x y)) 1)
    {l : J} (high : BoxHigh (tripleBox f i j c L T l) n) :
    BoxHigh (boxRow f j c L T l) n := by
  apply box_one_factor high one
  intro x y
  by_cases h : L x ∧ T y <;> simp [tripleBox,boxRow,masked,h,mul_left_comm]

theorem triple_box_source (one : Separated (fun x y => f i (join c x y)) 1)
    (high : BoxHigh (boxRow f i c L T j) n) :
    BoxHigh (tripleBox f i j c L T i) n := by
  apply box_one_factor high (reciprocal_one one)
  intro x y
  by_cases h : L x ∧ T y
  · simp only [tripleBox,boxRow,masked,ite_eq_left h,Pi.mul_apply]
    by_cases z : f i (join c x y) = 0
    · simp [z]
    generalize f i (join c x y) = a at z ⊢
    generalize f j (join c x y) = b
    calc
      a * b = (a⁻¹ * a) * (a * b) := by rw [inv_mul_cancel₀ z,one_mul]
      _ = _ := by ring
  · simp [tripleBox,boxRow,masked,h]

theorem box_cycle [Fintype J] (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (one : Separated (fun x y => f i (join c x y)) 1)
    (zero : ∀ x y, ∑ s, boxRow f i c L T s x y = 0)
    (first : BoxHigh (boxRow f i c L T j) (Fintype.card J * n))
    (cancel : ∀ x y, boxRow f i c L T j x y + boxRow f i c L T k x y = 0) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
      BoxHigh (tripleBox f i j c L T l) n ∧ BoxHigh (tripleBox f i k c L T l) n ∧
      BoxHigh (boxRow f j c L T l) n ∧ BoxHigh (boxRow f k c L T l) n := by
  have sum (x y) : ∑ s, tripleBox f i j c L T s x y = 0 := by
    simp only [tripleBox,← mul_sum,zero,mul_zero]
  have gone (x y) : tripleBox f i j c L T j x y + tripleBox f i j c L T k x y = 0 := by
    rw [tripleBox,tripleBox,← mul_add,cancel,mul_zero]
  obtain ⟨l,li,lj,lk,high⟩ := box_fourth ij ik jk sum (triple_box_source one first) gone
  have neg (x y) : tripleBox f i j c L T l x y + tripleBox f i k c L T l x y = 0 := by
    have eq := congrArg (fun z => z * f l (join c x y)) (cancel x y)
    by_cases h : L x ∧ T y
    · simp only [tripleBox,boxRow,masked,ite_eq_left h,Pi.mul_apply,zero_mul] at eq ⊢
      rw [← eq]
      ring
    · simp [tripleBox,boxRow,masked,h]
  have other := box_high_neg high neg
  exact ⟨l,li,lj,lk,high,other,triple_box_factor one high,triple_box_factor one other⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
