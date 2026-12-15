import DeltaCircuitAlgebraicComplexity.ValiantGridDescentGeneral

/-! At a fixed scale and dimension, prime fields suffice for the full grid comparison. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

variable {d : ℕ} {c : ℝ} {K : Type} [Field K]

theorem positive_char {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : FlatBound d (ZMod p) c) : FlatBound d K c := by
  let := (ZMod.castHom (dvd_refl p) K).toAlgebra
  exact extension K h

/-- A failed comparison in characteristic zero yields a failed comparison
in a prime field of arbitrarily large characteristic at exactly the same scale. -/
theorem zero_char (hz : ringChar K = 0) (B : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], B < p → FlatBound d (ZMod p) c) :
    FlatBound d K c := by
  intro x t r demand cheap
  obtain ⟨U,get⟩ := finite_data ℤ demand cheap
  let S := insert (B.factorial : K)⁻¹ U
  let R := Algebra.adjoin ℤ (↑S : Set K)
  have inc : (↑S : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  obtain ⟨L,field,fin,⟨f⟩⟩ := Specialize.residue R
  have big := Specialize.avoid f hz B (inc (mem_insert_self _ _))
  have : NeZero (ringChar L) := ⟨CharP.ringChar_ne_zero_of_finite L⟩
  let := CharP.char_is_prime_of_pos L (ringChar L)
  obtain ⟨y,hy,low⟩ := get R (fun _ hu => inc (mem_insert_of_mem hu)) L f
  exact positive_char (K := L) (h _ big) hy low

theorem primes_iff :
    (∀ (p : ℕ) [Fact p.Prime], FlatBound d (ZMod p) c) ↔
      ∀ (L : Type) [Field L], FlatBound d L c := by
  refine ⟨fun h L _ => ?_,fun h p _ => h (ZMod p)⟩
  rcases CharP.char_is_prime_or_zero L (ringChar L) with prime | zero
  · let : Fact (ringChar L).Prime := ⟨prime⟩
    exact positive_char (h (ringChar L))
  · exact zero_char zero 0 (fun p _ _ => h p)

theorem block_primes_iff :
    (∀ (p : ℕ) [Fact p.Prime], BlockBound d (ZMod p) c) ↔
      ∀ (L : Type) [Field L], BlockBound d L c :=
  ⟨fun h L _ => block_iff_flat.mpr
    (primes_iff.mp (fun p _ => block_iff_flat.mp (h p)) L),fun h p _ => h (ZMod p)⟩

theorem separation_of_primes (K : Type) [Field K]
    (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime], BlockBound d (ZMod p) c) :
    VF K ⊂ VBP K := by
  apply separation_of_block_bound
  intro M
  obtain ⟨l,hl,a,ha,ok⟩ := h M
  exact ⟨l,hl,a,ha,block_primes_iff.mp ok K⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
