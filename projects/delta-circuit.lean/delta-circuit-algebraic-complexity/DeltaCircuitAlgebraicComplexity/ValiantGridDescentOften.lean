import DeltaCircuitAlgebraicComplexity.ValiantGridDescentCofinite

/-! The scale may depend on the characteristic and only an unbounded set of primes needs a common scale. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

variable {d : ℕ} {c : ℝ} {K : Type} [Field K]

def Often (d : ℕ) (c : ℝ) : Prop :=
  ∀ B : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime), B < p ∧ FlatBound d (ZMod p) c

theorem from_often [CharZero K] (h : Often d c) : FlatBound d K c := by
  intro x t r target cheap
  obtain ⟨U,get⟩ := finite_data ℤ target cheap
  let R := Algebra.adjoin ℤ (↑U : Set K)
  have inc : (↑U : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite U.finite_toSet
  obtain ⟨B,rep⟩ := prime_quotient R
  obtain ⟨p,prime,big,good⟩ := h B
  obtain ⟨L,field,fin,char,⟨f⟩⟩ := rep p big
  obtain ⟨y,hy,low⟩ := get R inc L f
  exact positive_char (K := L) good hy low

/-- In characteristic zero, only a cofinal set of primes is needed for
each dimension. In positive characteristic even the scale may depend on p. -/
theorem by_characteristic (K : Type) [Field K]
    (pos : ∀ (p : ℕ) [Fact p.Prime], ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
      ∃ c : ℝ, 0 < c ∧ FlatBound d (ZMod p) c)
    (zero : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧ ∃ c : ℝ, 0 < c ∧ Often d c) :
    VF K ⊂ VBP K := by
  apply separation_of_flat
  intro M
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hz
  · let : Fact (ringChar K).Prime := ⟨hp⟩
    obtain ⟨l,hl,a,ha,ok⟩ := pos (ringChar K) M
    exact ⟨l,hl,a,ha,positive_char ok⟩
  · have : CharP K 0 := hz ▸ ringChar.charP K
    let := CharP.charP_to_charZero K
    obtain ⟨l,hl,a,ha,ok⟩ := zero M
    exact ⟨l,hl,a,ha,from_often ok⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
