import DeltaCircuitAlgebraicComplexity.ValiantSpecializeCommon
import Mathlib.Algebra.CharP.Lemmas

/-! Preserve positive characteristic and avoid any prescribed finite set of primes in characteristic zero. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {K L : Type} [Field K] [Field L] {R : Subalgebra ℤ K}

theorem preserve_char (f : R →+* L) (h : ringChar K ≠ 0) : ringChar L = ringChar K := by
  have : CharP R (ringChar K) :=
    R.val.toRingHom.charP (fun _ _ e => Subtype.ext e) _
  exact CharP.eq L (ringChar.charP L) (CharP.of_ringHom_of_ne_zero f _ h)

theorem avoid [Finite L] (f : R →+* L) (h : ringChar K = 0) (B : ℕ)
    (inc : (B.factorial : K)⁻¹ ∈ R) : B < ringChar L := by
  have pos := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite L)
  have nz : (B.factorial : K) ≠ 0 := by
    rw [Ne,ringChar.spec,h,zero_dvd_iff]
    exact (Nat.factorial_pos _).ne'
  let y : R := ⟨_,inc⟩
  have inv : (B.factorial : R)*y = 1 := by
    apply Subtype.ext
    change (↑(B.factorial : R) : K)*(B.factorial : K)⁻¹ = 1
    simpa using mul_inv_cancel₀ nz
  by_contra! le
  have van : (B.factorial : L) = 0 :=
    (ringChar.spec L B.factorial).mpr (Nat.dvd_factorial pos le)
  have bad := congrArg f inv
  rw [map_mul,map_natCast,van,zero_mul,map_one] at bad
  exact zero_ne_one bad

theorem simultaneous_char {J : Type} [Fintype J] {V : J → Type}
    (p : ∀ j, MvPolynomial (V j) ℤ) (M : J → Model) (b : J → ℕ)
    (q : ∀ j, MvPolynomial (V j) K) (h : ∀ j, feasible (M j) (q j) (b j))
    (B : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (u : ∀ j, MvPolynomial (V j) L),
      (∀ j, feasible (M j) (u j) (b j) ∧ (u j - over L (p j)).support =
        (q j - over K (p j)).support) ∧
      (ringChar K ≠ 0 → ringChar L = ringChar K) ∧
      (ringChar K = 0 → B < ringChar L) := by
  obtain ⟨L,field,fin,u,ok,R,inc,⟨f⟩⟩ := simultaneous p M b q h {(B.factorial : K)⁻¹}
  exact ⟨L,field,fin,u,ok,preserve_char f,fun hz => avoid f hz B (inc (by simp))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
