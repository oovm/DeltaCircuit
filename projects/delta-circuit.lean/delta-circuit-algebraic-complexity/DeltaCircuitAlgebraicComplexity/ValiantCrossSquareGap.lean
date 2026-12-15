import DeltaCircuitAlgebraicComplexity.ValiantCrossReverseFloor

/-! A common pivot either supports exponentially many products or yields two incompatible residual lower bounds. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K Q R S : Type} [Field K] [Infinite K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] {m : ℕ}

namespace Scheme

/-- If the two compressed problems retain at least three coordinates,
their reversed bounds charge complementary parts of the same budget.
Even one large residual forces the other to be large. -/
theorem short_residuals_with_slack (X : Scheme K (Fin (m+1)) Q R S)
    (h : Sends (X.D 0) (fun j : Fin m => X.D j.succ))
    (k : Sends (X.dual.swap.D 0) (fun j : Fin m => X.dual.swap.D j.succ))
    {e : ℕ} (size : Fintype.card Q ≤ m+1) (many : 3*e + 15 ≤ m)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e) :
    Fintype.card Q ≤ (X.A 0).rank + 2 ∧ Fintype.card Q ≤ (X.D 0).rank + 2 := by
  obtain ⟨n,u,hn,hu,⟨Y⟩⟩ := X.compress h
  obtain ⟨p,v,hp,hv,⟨Z⟩⟩ := X.dual.swap.compress k
  have l (g : 3 ≤ n) : 4*m ≤ 3*(u+(X.D 0).rank) := by
    have e := Y.reverse_floor (by simpa only [Fintype.card_fin] using g)
    simpa only [Fintype.card_fin] using e
  have r (g : 3 ≤ p) : 4*m ≤ 3*(v+(X.A 0).rank) := by
    have e := Z.reverse_floor (by simpa only [Fintype.card_fin] using g)
    simpa only [Fintype.card_fin,swap,dual,rank_transpose] using e
  simp only [dual,swap,rank_transpose] at hp hv
  by_cases a : 3 ≤ n <;> by_cases b : 3 ≤ p
  · have e := l a
    have f := r b
    omega
  · have e := l a
    omega
  · have f := r b
    omega
  · omega

omit [Infinite K] in
theorem force_full_with_slack (X : Scheme K (Fin (m+1)) Q R S)
    {e : ℕ} (size : Fintype.card Q ≤ m+1) (many : 3*e + 15 ≤ m)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e)
    (a : Fintype.card Q ≤ (X.A 0).rank + 2)
    (d : Fintype.card Q ≤ (X.D 0).rank + 2) :
    Fintype.card Q ≤ (X.D 0).rank := by
  by_contra! miss
  have s := rank_le_card_height (X.D 0)
  have h := X.kernel_price 0 miss
  rw [Fintype.card_fin] at h
  rcases h with h|h <;> omega

theorem short_residuals (X : Scheme K (Fin (m+1)) Q R S)
    (h : Sends (X.D 0) (fun j : Fin m => X.D j.succ))
    (k : Sends (X.dual.swap.D 0) (fun j : Fin m => X.dual.swap.D j.succ))
    (size : Fintype.card Q ≤ m+1) (many : 15 ≤ m)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q) :
    Fintype.card Q ≤ (X.A 0).rank + 2 ∧ Fintype.card Q ≤ (X.D 0).rank + 2 := by
  exact X.short_residuals_with_slack h k (e := 0) size many cap

omit [Infinite K] in
theorem force_full (X : Scheme K (Fin (m+1)) Q R S)
    (size : Fintype.card Q ≤ m+1) (many : 15 ≤ m)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q)
    (a : Fintype.card Q ≤ (X.A 0).rank + 2)
    (d : Fintype.card Q ≤ (X.D 0).rank + 2) :
    Fintype.card Q ≤ (X.D 0).rank := by
  exact X.force_full_with_slack (e := 0) size many cap a d

/-- Near the two-width budget, normalize both target maps without
using up either complementary space. -/
theorem full_target (X : Scheme K (Fin (m+1)) Q R S)
    {e : ℕ} (size : Fintype.card Q ≤ m+1) (many : 3*e + 15 ≤ m)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e) :
    ∃ Y : Scheme K (Fin (m+1)) Q R S,
      Fintype.card Q ≤ (Y.A 0).rank ∧ Fintype.card Q ≤ (Y.D 0).rank := by
  obtain ⟨t,ha,hd⟩ := paired_pivot (X.A 0)ᵀ (X.D 0)
    (fun j : Fin m => (X.A j.succ)ᵀ) (fun j => X.D j.succ)
  let Y := X.shear t
  have h : Sends (Y.dual.swap.D 0) (fun j : Fin m => Y.dual.swap.D j.succ) := by
    change Sends (X.A 0 + ∑ i, t i • X.A i.succ)ᵀ (fun j : Fin m => (X.A j.succ)ᵀ)
    rw [transpose_add,transpose_sum]
    simpa only [transpose_smul] using ha
  obtain ⟨a,d⟩ := Y.short_residuals_with_slack hd h size many cap
  have f := Y.force_full_with_slack size many cap a d
  have g := Y.dual.swap.force_full_with_slack size many (by omega)
    (by simpa only [swap,dual,rank_transpose] using d)
    (by simpa only [swap,dual,rank_transpose] using a)
  simp only [dual,swap,rank_transpose] at g
  exact ⟨Y,g,f⟩

theorem square_gap [Nonempty Q] (X : Scheme K (Fin (m+1)) Q R S)
    (size : Fintype.card Q ≤ m+1) (many : 15 ≤ m)
    (large : 2 * Fintype.card Q ^ 3 < 2 ^ m) :
    2 * Fintype.card Q < Fintype.card R + Fintype.card S := by
  by_contra! cap
  obtain ⟨Y,g,f⟩ := X.full_target (e := 0) size many cap
  have l := rank_le_card_width (Y.A 0)
  have r := rank_le_card_height (Y.D 0)
  have e := Y.full_strips 0 (by omega) (by omega)
  rw [Fintype.card_fin,Nat.add_sub_cancel] at e
  exact (not_le_of_gt large) e

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
