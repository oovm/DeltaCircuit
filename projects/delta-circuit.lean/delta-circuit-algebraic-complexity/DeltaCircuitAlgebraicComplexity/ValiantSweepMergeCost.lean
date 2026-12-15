import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelFormula

/-! A group retains its original off-diagonal values. A change of
wide direction is charged only on paths whose diagonal value changes. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] {d m n : ℕ}
  {F G H U V : Ports Q d → K}

omit [Field K] in
theorem change_triangle (F G H : Ports Q d → K) :
    (changed F H).card ≤ (changed F G).card + (changed G H).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [changed,mem_filter,mem_univ,true_and,mem_union] at hx ⊢
  exact or_iff_not_imp_left.mpr fun same h => hx ((not_not.mp same).trans h)

theorem change_sum (F G U V : Ports Q d → K) :
    (changed (F+G) (U+V)).card ≤ (changed F U).card + (changed G V).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [changed,mem_filter,mem_univ,true_and,mem_union,Pi.add_apply] at hx ⊢
  exact or_iff_not_imp_left.mpr fun same h => hx (congrArg₂ (· + ·) (not_not.mp same) h)

def Route (d m : ℕ) (c : Side) := c 0 = true ∧ m ≤ (boundary c d).card

variable [Fintype J] {f : J → Ports Q d → K} {A B : Finset J} {c : Side}

def switchLoss (Q : Type) [Fintype Q] (d m R : ℕ) :=
  twoCost R R * Fintype.card Q ^ (d-m)

def Paid (f : J → Ports Q d → K) (m n : ℕ) (A : Finset J) :=
  ∃ (e : Side) (g : Ports Q d → K), Route d m e ∧ Readable e (A.card*n) g ∧
    (∀ z, Off z → g z = subtotal f A z) ∧
    (changed (subtotal f A) g).card ≤ (A.card-1) * (2*switchLoss Q d m (Fintype.card J*n))

theorem reroute (x : Q) (old : Paid f m n A) (new : Route d m c)
    (low : ¬ Unfillable (subtotal f A) c (A.card*n)) :
    ∃ h, Readable c (A.card*n) h ∧ (∀ z, Off z → h z = subtotal f A z) ∧
      (changed (subtotal f A) h).card ≤
        (A.card-1) * (2*switchLoss Q d m (Fintype.card J*n)) + switchLoss Q d m (Fintype.card J*n) := by
  obtain ⟨e,g,large,⟨r,lr,cr⟩,ok,err⟩ := old
  unfold Unfillable Expensive at low
  push Not at low
  obtain ⟨h,off,s,cs,ls⟩ := low
  have cap := Nat.mul_le_mul_right n (card_le_univ A)
  have same (z) (bad : Off z) : h z = g z := (off z bad).trans (ok z bad).symm
  have cnt := two_cut_disagreement x same new.1 new.2 large.2 cr cs
  exact ⟨h,⟨s,ls,cs⟩,off,(change_triangle _ g _).trans
    (Nat.add_le_add err (cnt.trans (Nat.mul_le_mul_right _
      (twoCost_mono (lr.trans cap) (ls.trans cap)))))⟩

theorem merge_paid (x : Q) (ha : Paid f m n A) (hb : Paid f m n B)
    (na : A.Nonempty) (nb : B.Nonempty) (dis : Disjoint A B)
    (new : Route d m c) (a : ¬ Unfillable (subtotal f A) c (A.card*n))
    (b : ¬ Unfillable (subtotal f B) c (B.card*n)) : Paid f m n (A ∪ B) := by
  obtain ⟨g,cg,og,eg⟩ := reroute x ha new a
  obtain ⟨h,ch,oh,eh⟩ := reroute x hb new b
  have eq : subtotal f (A ∪ B) = subtotal f A + subtotal f B :=
    funext fun z => sum_union dis
  refine ⟨c,g+h,new,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,add_mul]
    exact read_plus cg ch
  · intro z bad
    rw [eq,Pi.add_apply,Pi.add_apply,og _ bad,oh _ bad]
  · have size : A.card+B.card-1 = (A.card-1)+(B.card-1)+1 := by
      have := card_pos.mpr na
      have := card_pos.mpr nb
      omega
    rw [eq,card_union_of_disjoint dis,size,add_mul,add_mul,one_mul]
    exact (change_sum _ _ _ _).trans (by omega)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
