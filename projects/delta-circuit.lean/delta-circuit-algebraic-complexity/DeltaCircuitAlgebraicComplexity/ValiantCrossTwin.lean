import DeltaCircuitAlgebraicComplexity.ValiantCrossAllFields

/-! Take both kernel restrictions at one and the same pivot. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K R S Q : Type} [Field K] [Infinite K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] {m : ℕ}

namespace Scheme

/-- The two smaller problems are coupled: each one's remaining input
dimension is complementary to an intermediate dimension in the other. -/
theorem paired_descent (X : Scheme K (Fin (m+1)) Q R S) :
    ∃ n u d p v a : ℕ, n + d = Fintype.card Q ∧ p + a = Fintype.card Q ∧
      u + a = Fintype.card R ∧ v + d = Fintype.card S ∧ Fintype.card Q ≤ a + d ∧
      Nonempty (Scheme K (Fin m) (Fin n) (Fin u) (Fin d)) ∧
      Nonempty (Scheme K (Fin m) (Fin p) (Fin v) (Fin a)) := by
  obtain ⟨t,ha,hd⟩ := paired_pivot (X.A 0)ᵀ (X.D 0)
    (fun j : Fin m => (X.A j.succ)ᵀ) (fun j => X.D j.succ)
  let Y := X.shear t
  have h : Sends (Y.dual.swap.D 0) (fun j : Fin m => Y.dual.swap.D j.succ) := by
    change Sends (X.A 0 + ∑ i, t i • X.A i.succ)ᵀ (fun j : Fin m => (X.A j.succ)ᵀ)
    rw [transpose_add,transpose_sum]
    simpa only [transpose_smul] using ha
  obtain ⟨n,u,hn,hu,H⟩ := Y.compress hd
  obtain ⟨p,v,hp,hv,T⟩ := Y.dual.swap.compress h
  simp only [swap,dual,rank_transpose] at hp hv
  change Nonempty (Scheme K (Fin m) (Fin p) (Fin v) (Fin (Y.A 0)ᵀ.rank)) at T
  rw [rank_transpose] at T
  exact ⟨n,u,_,p,v,_,hn,hp,hu,hv,Y.corner 0,H,T⟩

omit [Infinite K] in
theorem three_floor (X : Scheme K (Fin 3) Q R S) :
    4 * Fintype.card Q ≤ 3 * (Fintype.card R + Fintype.card S) :=
  four_thirds X.A X.B X.C X.D X.diag X.off (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)

theorem four_asymmetric (X : Scheme K (Fin 4) Q R S) :
    10 * Fintype.card Q ≤ 9 * Fintype.card R + 6 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have l := Y.swap.three
  have r := Z.swap.three
  have t := Z.three_floor
  have b := Y.three_floor
  have l' := Y.three
  have r' := Z.three
  simp only [Fintype.card_fin] at l' r'
  simp only [Fintype.card_fin] at l r t b
  omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
