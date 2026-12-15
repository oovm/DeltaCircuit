import DeltaCircuitAlgebraicComplexity.ValiantCrossShear

/-! Restrict all remaining addresses simultaneously to the kernel of the chosen pivot. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K R S Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] {m : ℕ}

namespace Scheme

/-- After removing the pivot all remaining addresses still act on one
common input space. Both intermediate dimensions are reduced at once. -/
theorem compress (X : Scheme K (Fin (m+1)) Q R S)
    (h : Sends (X.D 0) (fun j : Fin m => X.D j.succ)) :
    ∃ n u : ℕ, n + (X.D 0).rank = Fintype.card Q ∧
      u + (X.A 0).rank = Fintype.card R ∧
      Nonempty (Scheme K (Fin m) (Fin n) (Fin u) (Fin (X.D 0).rank)) := by
  obtain ⟨n,T,L,hn,kill,back,_⟩ := kernel_split (X.D 0)
  obtain ⟨u,H,J,hu,_,_,fix⟩ := kernel_split (X.A 0)
  obtain ⟨U,V,keep⟩ := image_split (X.D 0)
  have hb (j : Fin m) : H*J*(X.B j.succ*T) = X.B j.succ*T := by
    have e := congrArg (fun M => M*T) (X.off 0 j.succ (Fin.succ_ne_zero j).symm)
    simp only [Matrix.add_mul,Matrix.mul_assoc,kill,Matrix.mul_zero,add_zero,Matrix.zero_mul] at e
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    apply fix
    rw [mulVec_mulVec,e,zero_mulVec]
  have hd (j : Fin m) : U*V*(X.D j.succ*T) = X.D j.succ*T := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨y,hy⟩ := h j (T.mulVec (Pi.single i 1))
      (by rw [mulVec_mulVec,kill,zero_mulVec])
    rw [mulVec_mulVec] at hy
    rw [← mulVec_mulVec,← hy,keep]
  let A (i : Fin m) := L*X.A i.succ*H
  let B (i : Fin m) := J*(X.B i.succ*T)
  let C (i : Fin m) := L*X.C i.succ*U
  let D (i : Fin m) := V*(X.D i.succ*T)
  have eq (i j : Fin m) :
      A i * B j + C j * D i =
        L * (X.A i.succ * X.B j.succ + X.C j.succ * X.D i.succ) * T := by
    unfold A B C D
    rw [Matrix.mul_assoc (L*X.A i.succ),← Matrix.mul_assoc H,hb,
      Matrix.mul_assoc (L*X.C j.succ),← Matrix.mul_assoc U,hd]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  exact ⟨n,u,hn,hu,⟨⟨A,B,C,D,
    fun i => by rw [eq,X.diag,Matrix.mul_one,back],
    fun i j ne => by
      rw [eq,X.off _ _ (mt Fin.succ_inj.mp ne),Matrix.mul_zero,Matrix.zero_mul]⟩⟩⟩

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
