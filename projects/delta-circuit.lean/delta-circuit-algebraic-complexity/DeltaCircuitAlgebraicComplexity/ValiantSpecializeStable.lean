import DeltaCircuitAlgebraicComplexity.ValiantSpecializeClosed

/-! For one fixed task and budget the algebraic closure of the rationals predicts all sufficiently large characteristics. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Filter

variable {F : ℕ → Type} [∀ i, Field (F i)] {K σ : Type} [Field K]
  {φ : (∀ i, F i) →+* K} {M : Model} {s : ℕ}

theorem Agrees.nonzero (a : Agrees φ) (x : ∀ i, F i) (h : ∀ᶠ i in large, x i ≠ 0) :
    φ x ≠ 0 := by
  have eq := a (x * fun i => (x i)⁻¹) 1 (h.mono fun _ hi => mul_inv_cancel₀ hi)
  rw [map_mul,map_one] at eq
  exact left_ne_zero_of_mul (eq ▸ one_ne_zero)

theorem Agrees.zero_char (a : Agrees φ) (big : ∀ i, i < ringChar (F i)) : CharZero K := by
  have zero : ringChar K = 0 := by
    by_contra nz
    have tail : ∀ᶠ i in large, ringChar K < i :=
      (eventually_gt_atTop _).filter_mono Nat.hyperfilter_le_atTop
    have h := a.nonzero (ringChar K : ∀ i, F i) (tail.mono fun i hi => by
      change (ringChar K : F i) ≠ 0
      rw [Ne,ringChar.spec]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) (hi.trans (big i)))
    rw [map_natCast] at h
    exact h ((ringChar.spec K _).mpr dvd_rfl)
  have : CharP K 0 := zero ▸ ringChar.charP K
  exact CharP.charP_to_charZero K

theorem rational_pass [Finite σ] (p : MvPolynomial σ ℤ) :
    feasible M (over (AlgebraicClosure ℚ) p) s ↔
      ∀ B : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime), B < l ∧ Pass p M s l := by
  constructor
  · intro h B
    obtain ⟨D,pass⟩ := cofinite_pass h
    obtain ⟨l,le,prime⟩ := Nat.exists_infinite_primes (max B D + 1)
    let : Fact l.Prime := ⟨prime⟩
    exact ⟨l,this,by omega,pass l (by omega)⟩
  · intro h
    have chooseField (i : ℕ) : ∃ (L : Type) (_ : Field L),
        i < ringChar L ∧ feasible M (over L p) s := by
      obtain ⟨l,_,big,L,field,_,char,ok⟩ := h i
      exact ⟨L,field,by rw [CharP.eq L (ringChar.charP L) char]; exact big,ok⟩
    choose fields inst big ok using chooseField
    obtain ⟨L,field,f,a⟩ := common_field fields
    let := a.zero_char big
    exact exact_closed ℚ _ (lift_exact a p (M := M) (s := s) (.of_forall ok))

/-- At a fixed task and budget the passing characteristics are either
finite or cofinite, and the rational closure decides which. -/
theorem stable [Finite σ] (p : MvPolynomial σ ℤ) (M : Model) (s : ℕ) :
    ∃ B : ℕ, ∀ (l : ℕ) [Fact l.Prime], B < l →
      (Pass p M s l ↔ feasible M (over (AlgebraicClosure ℚ) p) s) := by
  by_cases h : feasible M (over (AlgebraicClosure ℚ) p) s
  · obtain ⟨B,g⟩ := cofinite_pass h
    exact ⟨B,fun l _ big => ⟨fun _ => h,fun _ => g l big⟩⟩
  rw [rational_pass] at h
  push Not at h
  obtain ⟨B,bad⟩ := h
  refine ⟨B,fun l inst big => ?_⟩
  rw [rational_pass]
  exact ⟨fun ok => (bad l inst big ok).elim,fun good => by
    obtain ⟨q,prime,largeQ,ok⟩ := good B
    exact (bad q prime largeQ ok).elim⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
