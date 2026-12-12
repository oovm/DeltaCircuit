import DeltaCircuitBooleanComplexity.ModPrimeResidueFamily
import DeltaCircuitBooleanComplexity.ModAc0Separation

namespace DeltaCircuit.BooleanComplexity

open ModPrime

/-- One MOD-q gate is a witness against the entire MOD-p basis. -/
theorem ac0_mod_not_subset (p : Nat) [Fact p.Prime] (q : Nat)
    (hq : 2 ≤ q) (diff : ¬ p ∣ q) :
    ¬ {f | InAC0Mod q f} ⊆ {f | InAC0Mod p f} := by
  intro sub
  exact mod_not_in_ac0_mod p q hq diff (sub (a := modFamily q) (mod_in_ac0_mod q))

theorem ac0_mod_prime_incomparable (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (diff : p ≠ q) :
    (¬ {f | InAC0Mod p f} ⊆ {f | InAC0Mod q f}) ∧
    (¬ {f | InAC0Mod q f} ⊆ {f | InAC0Mod p f}) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  exact ⟨ac0_mod_not_subset q p hp.two_le (fun h => diff ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm),
    ac0_mod_not_subset p q hq.two_le (fun h => diff ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))⟩

/-- For a fixed prime p, the mixed basis can use modulus p+1. This single
witness works for p=2 as well as for odd p, without selecting another prime. -/
theorem ac0_mod_prime_strict_subset_acc0 (p : Nat) [Fact p.Prime] :
    {f | InAC0Mod p f} ⊂ {f | InACC0 f} := by
  have hp : p.Prime := Fact.out
  have hq : 2 ≤ p+1 := by have := hp.two_le; omega
  refine ⟨fun _ h => ac0_mod_subset_acc0 hp.two_le h, fun back => ?_⟩
  have diff : ¬ p ∣ p+1 := by
    intro h
    have one : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
    exact hp.not_dvd_one one
  exact mod_not_in_ac0_mod p (p+1) hq diff
    (back (a := modFamily (p+1)) (ac0_mod_subset_acc0 hq (mod_in_ac0_mod (p+1))))

/-- The last inclusion is only a simulation, with no claim of strictness. -/
theorem ac0_acc0_chain (p : Nat) [Fact p.Prime] :
    ({f | InAC0 f} ⊂ {f | InAC0Mod p f}) ∧
    ({f | InAC0Mod p f} ⊂ {f | InACC0 f}) ∧
    ({f | InACC0 f} ⊆ {f | InTC0 f}) :=
  ⟨ac0_strict_subset_ac0_mod p (Fact.out : p.Prime).two_le,
    ac0_mod_prime_strict_subset_acc0 p, fun _ h => acc0_subset_tc0 h⟩

end DeltaCircuit.BooleanComplexity
