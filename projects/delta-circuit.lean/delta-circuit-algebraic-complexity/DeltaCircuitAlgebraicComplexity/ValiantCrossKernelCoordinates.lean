import DeltaCircuitAlgebraicComplexity.ValiantCrossPairedPivot

/-! Split an address into its surviving inputs and its image, including zero-dimensional cases. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I R S Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

omit [Fintype S] in
/-- Coordinates on the kernel, with a retraction defined on the full space. -/
theorem kernel_split (D : Matrix S Q K) :
    ∃ (n : ℕ) (T : Matrix Q (Fin n) K) (L : Matrix (Fin n) Q K),
      n + D.rank = Fintype.card Q ∧ D*T = 0 ∧ L*T = 1 ∧
      ∀ x, D.mulVec x = 0 → (T*L).mulVec x = x := by
  let f := Matrix.toLin' D
  let n := Module.finrank K (LinearMap.ker f)
  let e : LinearMap.ker f ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin])
  let t := (LinearMap.ker f).subtype.comp e.symm.toLinearMap
  have inj : Function.Injective t :=
    (LinearMap.ker f).subtype_injective.comp e.symm.injective
  obtain ⟨l,hl⟩ := t.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have kill : f.comp t = 0 := by
    apply LinearMap.ext
    exact fun x => (e.symm x).property
  refine ⟨n,LinearMap.toMatrix' t,LinearMap.toMatrix' l,?_,?_,?_,?_⟩
  · have h := f.finrank_range_add_finrank_ker
    rw [Module.finrank_pi,add_comm] at h
    exact h
  · have h := congrArg LinearMap.toMatrix' kill
    rw [LinearMap.toMatrix'_comp,show LinearMap.toMatrix' f = D from
      LinearMap.toMatrix'_toLin' D,map_zero] at h
    exact h
  · rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id]
  · intro x hx
    let y := e ⟨x,hx⟩
    have ty : t y = x := by simp [t,y]
    rw [← LinearMap.toMatrix'_comp,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',
      ← ty,LinearMap.comp_apply,show l (t y) = y from DFunLike.congr_fun hl y]

theorem image_split (D : Matrix S Q K) :
    ∃ (U : Matrix S (Fin D.rank) K) (V : Matrix (Fin D.rank) S K),
      ∀ y, (U*V).mulVec (D.mulVec y) = D.mulVec y := by
  obtain ⟨U,W,V,_,e,inv,_⟩ := split_rank D
  refine ⟨U,V,fun y => ?_⟩
  have fix : U*V*D = D := by
    refine (congrArg (fun X => U*V*X) e.symm).trans ?_
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U V,inv,Matrix.mul_one,e]
  rw [mulVec_mulVec,fix]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
