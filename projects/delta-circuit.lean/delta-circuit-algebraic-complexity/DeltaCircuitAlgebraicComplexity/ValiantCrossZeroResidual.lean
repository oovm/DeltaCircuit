import DeltaCircuitAlgebraicComplexity.ValiantCrossLiftSample

/-! Charge both intersecting strips against one surviving rectangle. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

namespace Scheme

/-- At a zero pair the two restrictions act on one common problem.
Both side lengths and the first budget are reduced simultaneously. -/
theorem joint_zero_residual (X : Scheme K I Q R S) (a : I) (x : Q → K)
    (nz : x ≠ 0) (zero : X.D a *ᵥ x = 0) :
    ∃ m n u : ℕ,
      m + (X.D a).rank + 1 = Fintype.card Q ∧
      n + (sample X.D x).rank + 1 = Fintype.card I ∧
      u + (X.A a).rank + (sample X.B x).rank ≤ Fintype.card R + 1 ∧
      Nonempty (Scheme K (Fin m) (Fin n) (Fin u) S) := by
  obtain ⟨l,v,Y,y,hl,hv,hy,b,d⟩ := X.lift_sample a x nz zero
  obtain ⟨m,n,u,hm,hn,hu,Z⟩ := Y.sample_residual y hy
  rw [Fintype.card_subtype_compl (fun i : I => i = a),Fintype.card_subtype_eq] at hn
  rw [Fintype.card_fin] at hm hu
  have pos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨a⟩)
  exact ⟨m,n,u,by omega,by omega,by omega,Z⟩

/-- A zero pair leaving six dimensions in both directions pays
for its two strips in addition to the surviving rectangle. -/
theorem joint_zero_price (X : Scheme K I Q R S) (a : I) (x : Q → K)
    (nz : x ≠ 0) (zero : X.D a *ᵥ x = 0)
    (long : (X.D a).rank + 7 ≤ Fintype.card Q)
    (wide : (sample X.D x).rank + 7 ≤ Fintype.card I) :
    150 * (Fintype.card Q + Fintype.card I + (X.A a).rank + (sample X.B x).rank) +
      31 * min (Fintype.card Q - (X.D a).rank) (Fintype.card I - (sample X.D x).rank) ≤
      150 * (Fintype.card R + Fintype.card S + (X.D a).rank + (sample X.D x).rank) + 1562 := by
  obtain ⟨m,n,u,hm,hn,hu,⟨Y⟩⟩ := X.joint_zero_residual a x nz zero
  have bound := Y.joint_table.both_sides (by simp only [Fintype.card_fin]; omega)
  have f := assemble_cap Y.A Y.B
  have g := assemble_cap Y.C Y.D
  simp only [Fintype.card_fin] at bound f
  omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
