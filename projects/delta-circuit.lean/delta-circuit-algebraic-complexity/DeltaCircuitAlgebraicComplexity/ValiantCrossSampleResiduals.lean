import DeltaCircuitAlgebraicComplexity.ValiantCrossRotate

/-! Simultaneous restrictions at any fixed nonzero input. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

namespace Scheme

/-- Delete all dependencies of one sample in a single restriction.
Every dimension used by the other sample is charged exactly once. -/
theorem sample_residual (X : Scheme K I Q R S) (x : Q → K) (nz : x ≠ 0) :
    ∃ m n u : ℕ, m + 1 = Fintype.card Q ∧
      n + (sample X.D x).rank = Fintype.card I ∧
      u + (sample X.B x).rank = Fintype.card R ∧
      Nonempty (Scheme K (Fin m) (Fin n) (Fin u) S) := by
  obtain ⟨Y,a,l,r⟩ := X.sample_pair x nz
  obtain ⟨n,u,hn,hu,⟨Z⟩⟩ := Y.restrict_at a
  rw [l,rank_transpose] at hu
  rw [r] at hn
  refine ⟨_,n,u,?_,hn,hu,⟨Z.select (Fintype.equivFin _).symm.toEmbedding⟩⟩
  rw [Fintype.card_subtype_compl (fun i : Q => i = a),Fintype.card_subtype_eq]
  have pos := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨a⟩)
  omega

/-- The two orders expose complementary dimensions on the same input.
No extension field, genericity or change of input is needed. -/
theorem both_sample_residuals (X : Scheme K I Q R S) (x : Q → K) (nz : x ≠ 0) :
    ∃ m n u p v : ℕ, m + 1 = Fintype.card Q ∧
      n + (sample X.D x).rank = Fintype.card I ∧
      p + (sample X.B x).rank = Fintype.card I ∧
      u + (sample X.B x).rank = Fintype.card R ∧
      v + (sample X.D x).rank = Fintype.card S ∧ n + p ≤ Fintype.card I ∧
      Nonempty (Scheme K (Fin m) (Fin n) (Fin u) S) ∧
      Nonempty (Scheme K (Fin m) (Fin p) (Fin v) R) := by
  obtain ⟨m,n,u,hm,hn,hu,Y⟩ := X.sample_residual x nz
  obtain ⟨k,p,v,hk,hp,hv,Z⟩ := X.swap.sample_residual x nz
  have eq : k = m := by omega
  subst k
  change p + (sample X.B x).rank = Fintype.card I at hp
  have low := X.sample_floor x nz
  exact ⟨m,n,u,p,v,hm,hn,hp,hu,hv,by omega,Y,Z⟩

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
