import DeltaCircuitBooleanComplexity.ThresholdSimulation
import DeltaCircuitBooleanComplexity.ModPrimeNonmembership

namespace DeltaCircuit.BooleanComplexity.ModPrime

variable {p : Nat}

/-- A finite gate basis fixed for the entire nonuniform family. Moduli
may vary by gate and by length, but must stay between 2 and the same M. -/
def InACC0 (f : ∀ n, BooleanFn n) : Prop :=
  ∃ M : Nat, 2 ≤ M ∧ InConstantDepth (fun c => Nonempty (MixedBasis M c)) f

theorem ac0_mod_subset_acc0 (hp : 2 ≤ p) {f : ∀ n, BooleanFn n}
    (h : InAC0Mod p f) : InACC0 f := by
  obtain ⟨r, a, k, N, family⟩ := h
  refine ⟨p, hp, r, a, k, N, fun n hn => ?_⟩
  obtain ⟨c, inputs, ⟨g⟩, rest⟩ := family n hn
  exact ⟨c, inputs, ⟨g.mixed hp⟩, rest⟩

private theorem width_budget (n a k p : Nat) (hn : 1 ≤ n) :
    (n + a * n ^ k) * p + 2 ≤ ((1+a)*p + 2) * n ^ (k+1) := by
  have h : n ≤ n ^ (k+1) := Nat.le_self_pow (by omega) _
  have h' : n ^ k ≤ n ^ (k+1) := Nat.pow_le_pow_right hn (by omega)
  calc
    _ ≤ (n ^ (k+1) + a * n ^ (k+1)) * p + 2 * n ^ (k+1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add h (Nat.mul_le_mul_left _ h')))
        (Nat.le_mul_of_pos_right _ (hn.trans h))
    _ = _ := by ring

/-- A depth-r family with moduli bounded by M needs depth at most
3r and fan-in at most ((1+a)M+2)n^(k+1). No primality is used here. -/
theorem acc0_subset_tc0 {f : ∀ n, BooleanFn n} (h : InACC0 f) : InTC0 f := by
  obtain ⟨p, _, r, a, k, N, family⟩ := h
  refine ⟨3*r, (1+a)*p + 2, k+1, N+1, fun n hn => ?_⟩
  obtain ⟨c, inputs, ⟨g⟩, depth, size, port, computes⟩ := family n (by omega)
  subst n
  refine g.simulate port _ computes ?_ depth
  refine le_trans ?_ (width_budget c.inputs a k p (by omega))
  exact Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.add_le_add_left size c.inputs)) 2

theorem ac0_mod_subset_tc0 [Fact p.Prime] {f : ∀ n, BooleanFn n} (h : InAC0Mod p f) :
    InTC0 f :=
  acc0_subset_tc0 (ac0_mod_subset_acc0 (Fact.out : p.Prime).two_le h)

/-- Strictness uses the same strict-majority family in both models. -/
theorem ac0_mod_strict_subset_tc0 (p : Nat) [Fact p.Prime] :
    {f | InAC0Mod p f} ⊂ {f | InTC0 f} := by
  refine ⟨fun _ h => ac0_mod_subset_tc0 h, fun back => ?_⟩
  exact majority_not_in_ac0_mod p (back (a := majority) majority_in_tc0)

end DeltaCircuit.BooleanComplexity.ModPrime
