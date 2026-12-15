import DeltaCircuitAlgebraicComplexity.ValiantCrossSixWeighted

/-! At any address a deficit of six dimensions constrains the opposite strip by a weighted residual bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

namespace Scheme

/-- No genericity condition on the chosen address. Restrict all
remaining inputs to its kernel, retaining the entire second budget. -/
theorem restrict_with_lift (X : Scheme K I Q R S) (a : I) :
    ∃ n u : ℕ, n + (X.D a).rank = Fintype.card Q ∧ u + (X.A a).rank = Fintype.card R ∧
      ∃ (Y : Scheme K {i : I // i ≠ a} (Fin n) (Fin u) S) (H : Matrix R (Fin u) K),
        ∀ x : Q → K, X.D a *ᵥ x = 0 →
          ∃ y : Fin n → K, (x ≠ 0 → y ≠ 0) ∧
            (∀ j, H *ᵥ (Y.B j *ᵥ y) = X.B j.val *ᵥ x) ∧
            (∀ j, Y.D j *ᵥ y = X.D j.val *ᵥ x) := by
  obtain ⟨n,T,L,hn,kill,back,restore⟩ := kernel_split (X.D a)
  obtain ⟨u,H,J,hu,_,_,fix⟩ := kernel_split (X.A a)
  have hb (j : {i : I // i ≠ a}) : H*J*(X.B j.val*T) = X.B j.val*T := by
    have e := congrArg (fun M => M*T) (X.off a j.val j.property.symm)
    simp only [Matrix.add_mul,Matrix.mul_assoc,kill,Matrix.mul_zero,add_zero,Matrix.zero_mul] at e
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    apply fix
    rw [mulVec_mulVec,e,zero_mulVec]
  let A (i : {i : I // i ≠ a}) := L * X.A i.val * H
  let B (j : {i : I // i ≠ a}) := J * (X.B j.val * T)
  let C (j : {i : I // i ≠ a}) := L * X.C j.val
  let D (i : {i : I // i ≠ a}) := X.D i.val * T
  have eq (i j : {i : I // i ≠ a}) : A i * B j + C j * D i =
      L * (X.A i.val * X.B j.val + X.C j.val * X.D i.val) * T := by
    unfold A B C D
    rw [Matrix.mul_assoc (L*X.A i.val),← Matrix.mul_assoc H,hb]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  refine ⟨n,u,hn,hu,⟨A,B,C,D,
    fun i => by rw [eq,X.diag,Matrix.mul_one,back],
    fun i j ne => by
      rw [eq,X.off _ _ (fun h => ne (Subtype.ext h)),Matrix.mul_zero,Matrix.zero_mul]⟩,H,?_⟩
  intro x hx
  have e := restore x hx
  rw [← mulVec_mulVec] at e
  refine ⟨L *ᵥ x,fun nz hy => nz ?_,?_,?_⟩
  · rw [hy,mulVec_zero] at e
    exact e.symm
  · intro j
    change H *ᵥ ((J * (X.B j.val * T)) *ᵥ (L *ᵥ x)) = _
    rw [mulVec_mulVec,← Matrix.mul_assoc,hb,← mulVec_mulVec,e]
  · intro j
    change (X.D j.val * T) *ᵥ (L *ᵥ x) = _
    rw [← mulVec_mulVec,e]

theorem restrict_at (X : Scheme K I Q R S) (a : I) :
    ∃ n u : ℕ, n + (X.D a).rank = Fintype.card Q ∧ u + (X.A a).rank = Fintype.card R ∧
      Nonempty (Scheme K {i : I // i ≠ a} (Fin n) (Fin u) S) := by
  obtain ⟨n,u,hn,hu,Y,_⟩ := X.restrict_with_lift a
  exact ⟨n,u,hn,hu,⟨Y⟩⟩

variable [Fintype I] [DecidableEq I]

theorem reverse_six (X : Scheme K I Q R S) (six : 6 ≤ Fintype.card Q) :
    53 * Fintype.card I ≤ 45 * Fintype.card R + 30 * Fintype.card S := by
  have low := X.swap.joint_table.flip.six_weighted six
  have a := (rank_submatrix_le (assemble X.C X.D) (Prod.swap : Q × I → I × Q)
    (Prod.swap : Q × I → I × Q)).trans (assemble_cap _ _)
  have b := rank_submatrix_le (assemble X.A X.B)ᵀ (Prod.swap : Q × I → I × Q)
    (Prod.swap : Q × I → I × Q)
  rw [rank_transpose] at b
  exact low.trans (Nat.add_le_add (Nat.mul_le_mul_left 45 (b.trans (assemble_cap _ _)))
    (Nat.mul_le_mul_left 30 a))

theorem loss_six (X : Scheme K I Q R S) (a : I)
    (loss : (X.D a).rank + 6 ≤ Fintype.card Q) :
    53 * (Fintype.card I - 1) + 45 * (X.A a).rank ≤ 45 * Fintype.card R + 30 * Fintype.card S := by
  obtain ⟨n,u,hn,hu,⟨Y⟩⟩ := X.restrict_at a
  have h := Y.reverse_six (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_subtype_compl (fun i : I => i = a),Fintype.card_subtype_eq,
    Fintype.card_fin] at h
  omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
