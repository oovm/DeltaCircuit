import DeltaCircuitAlgebraicComplexity.ValiantSpecializeStable

/-! For each polynomial budget one length covers all large primes, and every exception needs only one additional length. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {V : ℕ → Type} [∀ n, Finite (V n)] {p : ∀ n, MvPolynomial (V n) ℤ} {M : Model}

/-- One length rules out all but finitely many characteristics. Each
exception may have its own length, independent of the extension degree. -/
def PrimeTest (p : ∀ n, MvPolynomial (V n) ℤ) (M : Model) : Prop :=
  ∀ a d : ℕ, ∃ n B : ℕ, ∀ (l : ℕ) [Fact l.Prime],
    (B < l → ¬ Pass (p n) M (a * (n+1)^d) l) ∧
    (l ≤ B → ∃ m, ¬ Pass (p m) M (a * (m+1)^d) l)

theorem prime_test_iff : PrimeTest p M ↔ Excludes p M := by
  rw [excludes_iff]
  constructor
  · rintro test K field ⟨a,d,small⟩
    obtain ⟨n,B,check⟩ := test a d
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hz
    · let : Fact (ringChar K).Prime := ⟨hp⟩
      let := (ZMod.castHom (dvd_refl (ringChar K)) K).toAlgebra
      have good (m : ℕ) : Pass (p m) M (a * (m+1)^d) (ringChar K) :=
        (prime_pass _ _).mpr (exact_closed (ZMod (ringChar K)) _ (small m))
      rcases lt_or_ge B (ringChar K) with big | low
      · exact (check _).1 big (good n)
      obtain ⟨m,bad⟩ := (check _).2 low
      exact bad (good m)
    · have : CharP K 0 := hz ▸ ringChar.charP K
      let := CharP.charP_to_charZero K
      obtain ⟨l,prime,big,good⟩ :=
        (rational_pass (p n)).mp (exact_closed ℚ _ (small n)) B
      exact (check l).1 big good
  · intro hard a d
    have fails (K : Type) [Field K] : ∃ n, ¬ feasible M (over K (p n)) (a * (n+1)^d) := by
      by_contra! ok
      exact hard K ⟨a,d,ok⟩
    obtain ⟨n,bad⟩ := fails (AlgebraicClosure ℚ)
    obtain ⟨B,agree⟩ := stable (p n) M (a * (n+1)^d)
    refine ⟨n,B,fun l _ => ⟨fun big h => bad ((agree l big).mp h),fun _ => ?_⟩⟩
    obtain ⟨m,no⟩ := fails (AlgebraicClosure (ZMod l))
    exact ⟨m,fun h => no ((prime_pass _ _).mp h)⟩

theorem path_prime_test :
    PrimeTest pathTask .formula ↔ ∀ (K : Type) [Field K], VF K ⊂ VBP K :=
  prime_test_iff.trans path_iff

theorem tree_prime_test :
    PrimeTest treeTask (.program .branch) ↔
      ∀ (K : Type) [Field K], Fork.family K Fork.balanced ∉ VBP K :=
  prime_test_iff.trans tree_iff

theorem grid_prime_test :
    PrimeTest grid (.program .circuit) ↔
      ∀ (K : Type) [Field K], SquareGrid.family K ∉ VP K :=
  prime_test_iff.trans grid_iff

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
