import DeltaCircuitAlgebraicComplexity.ValiantGridDescentPrimes
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! A single finite type domain of characteristic zero specializes in every sufficiently large characteristic. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

open PrimeSpectrum

/-- A constructible subset of Spec ℤ containing the generic point contains
the reductions modulo all sufficiently large primes. -/
theorem eventually_prime {S : Set (PrimeSpectrum ℤ)} (hs : Topology.IsConstructible S)
    (hz : (⟨⊥,inferInstance⟩ : PrimeSpectrum ℤ) ∈ S) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
      (⟨RingHom.ker (Int.castRingHom (ZMod p)),RingHom.ker_isPrime _⟩ : PrimeSpectrum ℤ) ∈ S := by
  obtain ⟨T,rfl⟩ := exists_constructibleSetData_iff.mpr hs
  unfold ConstructibleSetData.toSet at *
  obtain ⟨C,hC,ok⟩ := Set.mem_iUnion₂.mp hz
  have zero : Set.range C.g ⊆ (↑(⊥ : Ideal ℤ) : Set ℤ) :=
    (mem_zeroLocus _ _).mp ok.1
  have nz : C.f ≠ 0 := by
    intro e
    apply ok.2
    exact (mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr (Ideal.mem_bot.mpr e))
  refine ⟨C.f.natAbs,fun p _ hp => Set.mem_iUnion₂.mpr ⟨C,hC,?_,?_⟩⟩
  · apply (mem_zeroLocus _ _).mpr
    intro x hx
    rw [show x = 0 from Ideal.mem_bot.mp (zero hx)]
    exact Ideal.zero_mem _
  · intro h
    have eq : (C.f : ZMod p) = 0 := (mem_zeroLocus _ _).mp h (Set.mem_singleton _)
    have dvd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
    rw [Int.natAbs_natCast] at dvd
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd)

theorem prime_quotient (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
      ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p), Nonempty (R →+* L) := by
  have fp : (algebraMap ℤ R).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp
      inferInstance)
  have gen : (⟨⊥,inferInstance⟩ : PrimeSpectrum ℤ) ∈ Set.range (comap (algebraMap ℤ R)) := by
    refine ⟨⟨⊥,inferInstance⟩,?_⟩
    ext z
    change algebraMap ℤ R z ∈ (⊥ : Ideal R) ↔ z ∈ (⊥ : Ideal ℤ)
    simp
  obtain ⟨B,get⟩ := eventually_prime (isConstructible_range_comap fp) gen
  refine ⟨B,fun p fact hp => ?_⟩
  obtain ⟨q,e⟩ := get p hp
  have van : (p : R) ∈ q.asIdeal := by
    have v : (p : ℤ) ∈ (comap (algebraMap ℤ R) q).asIdeal := by
      rw [e]
      change ((p : ℤ) : ZMod p) = 0
      simp
    rw [comap_asIdeal,Ideal.mem_comap,map_natCast] at v
    exact v
  obtain ⟨J,max,inc⟩ := Ideal.exists_le_maximal _ q.isPrime.ne_top
  let := Ideal.Quotient.field J
  let ft : Algebra.FiniteType ℤ (R ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J) Ideal.Quotient.mk_surjective
  have char : CharP (R ⧸ J) p := by
    apply (CharP.charP_iff_prime_eq_zero fact.out).mpr
    rw [← map_natCast (Ideal.Quotient.mk J),Ideal.Quotient.eq_zero_iff_mem]
    exact inc van
  exact ⟨R ⧸ J,inferInstance,@Specialize.finite_field (R ⧸ J) _ ft,char,⟨Ideal.Quotient.mk J⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
