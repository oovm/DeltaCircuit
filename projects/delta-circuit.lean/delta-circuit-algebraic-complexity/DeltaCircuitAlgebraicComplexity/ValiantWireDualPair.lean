import DeltaCircuitAlgebraicComplexity.ValiantWireStableScale

/-! A common projection for a whole family of forbidden fibers.
The complementary endpoint is chosen afterwards to retain the identity. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Matrix Module Finset
open scoped Classical

variable {K T : Type} [Field K] [Fintype T] {v w : ℕ}

structure Pair (K : Type) [Field K] (v w : ℕ) where
  A : Matrix (Fin v) (Fin w) K
  B : Matrix (Fin w) (Fin v) K
  dual : A * B = 1

/-- All requested row vectors are annihilated by the same projection.
No genericity or restriction on the field is needed. -/
theorem annihilator (u : T → Fin w → K) (room : v + Fintype.card T ≤ w) :
    ∃ P : Pair K v w, ∀ i a, ∑ t, P.A a t * u i t = 0 := by
  let M : Matrix T (Fin w) K := Matrix.of u
  let L := Matrix.toLin' M
  let S := LinearMap.ker L
  have enough : v ≤ finrank K S := by
    have h := L.finrank_range_add_finrank_ker
    have le := L.range.finrank_le
    rw [finrank_pi,Fintype.card_fin] at h
    rw [finrank_pi] at le
    change v ≤ finrank K (LinearMap.ker L)
    omega
  let b := Module.finBasis K S
  let x : Fin v → S := fun a => b (Fin.castLE enough a)
  have li : LinearIndependent K x :=
    b.linearIndependent.comp (Fin.castLEEmb enough) (Fin.castLEEmb enough).injective
  let U : Matrix (Fin w) (Fin v) K := Matrix.of fun t a => (x a).val t
  have inj : Function.Injective (Matrix.toLin' U) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have zero : ∑ a, z a • x a = 0 := by
      apply Subtype.ext
      funext t
      simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul]
      refine Eq.trans ?_ (congrFun hz t)
      rw [Matrix.toLin'_apply]
      exact sum_congr rfl fun a _ => mul_comm (z a) ((x a).val t)
    exact funext fun a => Fintype.linearIndependent_iff.mp li z zero a
  obtain ⟨R,left⟩ := (Matrix.toLin' U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  have inv : LinearMap.toMatrix' R * U = 1 := by
    simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,LinearMap.toMatrix'_toLin']
      using congrArg LinearMap.toMatrix' left
  have dual : Uᵀ * (LinearMap.toMatrix' R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,inv,Matrix.transpose_one]
  refine ⟨⟨Uᵀ,(LinearMap.toMatrix' R)ᵀ,dual⟩,fun i a => ?_⟩
  have ker : Matrix.toLin' M (x a).val = 0 := (x a).property
  rw [Matrix.toLin'_apply] at ker
  refine Eq.trans ?_ (congrFun ker i)
  exact sum_congr rfl fun t _ => mul_comm ((x a).val t) (u i t)

theorem block (M : T → Matrix (Fin w) (Fin w) K) (le : v ≤ w)
    (room : (Fintype.card T + 1) * v ≤ w) :
    ∃ P : Pair K v w, ∀ i a (b : Fin v),
      ∑ t, P.A a t * M i t (Fin.castLE le b) = 0 := by
  let u (p : T × Fin v) (t : Fin w) := M p.1 t (Fin.castLE le p.2)
  have cap : v + Fintype.card (T × Fin v) ≤ w := by
    rw [Fintype.card_prod,Fintype.card_fin]
    rwa [add_mul,one_mul,add_comm] at room
  obtain ⟨P,h⟩ := annihilator u cap
  exact ⟨P,fun i a b => h (i,b) a⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
