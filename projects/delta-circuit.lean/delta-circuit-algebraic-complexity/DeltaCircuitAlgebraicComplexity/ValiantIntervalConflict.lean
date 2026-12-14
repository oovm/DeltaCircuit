import DeltaCircuitAlgebraicComplexity.ValiantSpliceConflict
import DeltaCircuitAlgebraicComplexity.ValiantIntervalBarrier

/-! Apply the splice test to exactly the interval list from the capacity
barrier. A large number of faults must occur at shared addresses. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset Mixed Profile EdgeProbe
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m : ℕ}

abbrev IntervalTerms (Q K : Type) [Fintype Q] (d m : ℕ) :=
  Breaks d m → Fin (Fintype.card Q ^ 2) → (ℕ → Var ℕ Q) → K

def batch (u : IntervalTerms Q K d m) (S : Breaks d m) (e : Input Q) :=
  ∑ i, u S i (pick e)

theorem interval_conflict {u : IntervalTerms Q K d m}
    (ok : ∀ S i, Factored (layout S) (u S i))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ S, batch u S e)
    (hm : 3 ≤ m) (hd : m ≤ d) (wide : d.choose m * m.choose 3 < Fintype.card Q) :
    ∃ (S T : Breaks d m) (z : Input Q), S ≠ T ∧ m-2 ≤ (faults d z).card ∧
      (faults d z).image Fin.val ⊆ S.val ∧ batch u S z ≠ 0 ∧ batch u T z ≠ 0 ∧
      (∑ U ∈ univ.erase S, batch u U z) = -batch u S z := by
  have parts (S : Breaks d m) : Partitioned d m (layout S) := by
    obtain ⟨order,ne,len⟩ := valid S
    exact ⟨order,ne,len.ge⟩
  have low (S : Breaks d m) (c : ℕ → Bool) (hc : BlockCut.Respects c (layout S)) :
      Separated (view a b d c (batch u S)) (Fintype.card Q ^ 2) := by
    have hv := product_view a b d (ok S) hc
    rw [Fintype.card_fin] at hv
    exact hv
  have few : (∑ _ : Breaks d m, Fintype.card Q ^ 2) * m.choose 3 < Fintype.card Q ^ 3 := by
    have strict := Nat.mul_lt_mul_of_pos_right wide (pow_pos (Nat.zero_lt_of_lt wide) 2)
    simp only [sum_const,card_univ,smul_eq_mul,Breaks,Fintype.card_coe,card_powersetCard,
      card_range]
    calc
      _ = d.choose m * m.choose 3 * Fintype.card Q ^ 2 := by ring
      _ < Fintype.card Q * Fintype.card Q ^ 2 := strict
      _ = _ := by ring
  obtain ⟨S,c,x,y,hc,_,_,large,nz,_,T,ne,live⟩ := conflict parts low eq hm hd few
  refine ⟨S,T,splice a b c x y,ne.symm,by omega,?_,nz,live,?_⟩
  case refine_2 =>
    apply eq_neg_of_add_eq_zero_left
    rw [sum_erase_add _ _ (mem_univ S),← eq]
    exact wrong K a b (card_pos.mp (by omega))
  apply Subset.trans _ ((list_of_breaks S).choose_spec.2.2.2 c hc)
  rw [broken]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr j.isLt,(mem_filter.mp (mem_filter.mp hj).1).2⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
