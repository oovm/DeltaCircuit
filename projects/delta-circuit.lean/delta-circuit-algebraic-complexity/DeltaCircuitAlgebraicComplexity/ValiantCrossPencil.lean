import DeltaCircuitAlgebraicComplexity.ValiantCrossSharp
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! A common maximal pivot forces all residual maps to preserve one kernel-image pair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K : Type} [Field K]

/-- A vector escaping the image witnesses a rank increase along a pencil.
The nonzero parameter lets us keep the chosen pivot normalized. -/
theorem pencil_escape [Infinite K] {U V : Type} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [AddCommGroup V] [Module K V]
    (F G : U →ₗ[K] V) (x : U) (zero : F x = 0) (out : G x ∉ LinearMap.range F) :
    ∃ c : K, c ≠ 0 ∧ Module.finrank K (LinearMap.range F) <
      Module.finrank K (LinearMap.range (G - c • F)) := by
  let W := LinearMap.range F
  let D := W.subtype.coprod (LinearMap.toSpanSingleton K V (G x))
  have inj : LinearMap.ker D = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨y,b⟩ eq
    change y.val + b • G x = 0 at eq
    have bz : b = 0 := by
      by_contra nb
      apply out
      apply (W.smul_mem_iff nb).mp
      rw [eq_neg_of_add_eq_zero_right eq]
      exact W.neg_mem y.property
    rw [bz,zero_smul,add_zero] at eq
    exact Prod.ext (Subtype.ext eq) bz
  obtain ⟨L,inv⟩ := D.exists_leftInverse_of_injective inj
  let P := (LinearMap.fst K W K).comp L
  have proj (y : W) (b : K) : P (y.val + b • G x) = y := by
    exact congrArg Prod.fst (DFunLike.congr_fun inv (y,b))
  have drop : P (G x) = 0 := by simpa using proj 0 1
  have keep (y : W) : P y.val = y := by simpa using proj y 0
  obtain ⟨J,sec⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have lift (y : W) : F (J y) = y.val := congrArg Subtype.val (DFunLike.congr_fun sec y)
  let A₀ : Module.End K W := P.comp (G.comp J)
  obtain ⟨c,hc⟩ := ((Module.End.finite_spectrum A₀).insert 0).exists_notMem
  simp only [Set.mem_insert_iff,not_or] at hc
  have bot : A₀.eigenspace c = ⊥ := by
    by_contra ne
    exact hc.2 (Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_iff.mpr ne))
  let Q := G - c • F
  let U₀ := Q.rangeRestrict.comp (J.coprod (LinearMap.toSpanSingleton K U x))
  have mono : Function.Injective U₀ := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨y,b⟩ eq
    have raw : G (J y + b • x) - c • F (J y + b • x) = 0 := congrArg Subtype.val eq
    rw [map_add,map_add,map_smul,map_smul,zero,smul_zero,add_zero,lift] at raw
    have test := congrArg P raw
    rw [map_sub,map_add,map_smul,map_smul,keep,drop,smul_zero,add_zero,map_zero] at test
    have mem : y ∈ A₀.eigenspace c := Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp test)
    rw [bot,Submodule.mem_bot] at mem
    have gx : G x ≠ 0 := fun h => out (by rw [h]; exact W.zero_mem)
    have bzero : b = 0 := by
      subst y
      simpa [gx] using raw
    exact Prod.ext mem bzero
  have dim := LinearMap.finrank_le_finrank_of_injective mono
  rw [Module.finrank_prod,Module.finrank_self] at dim
  exact ⟨c,hc.1,dim⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
