import DeltaCircuitBooleanComplexity.Ac0CircuitBound
import DeltaCircuitBooleanComplexity.Ac0FormulaBound

namespace DeltaCircuit.BooleanComplexity

/-- Arbitrarily large counterexample lengths, with the input wires included
in the polynomial budget. All estimates take place in the natural numbers. -/
theorem parity_budget_gap (r a k N : Nat) :
    ∃ n d : Nat, N ≤ n ∧ 2 ≤ d ∧ d * (16 * d + 1) ^ r ≤ n ∧
      n + a * n ^ k < 2 ^ d := by
  let c := (r + 1) * (k + 1)
  let t := N + a + 5 + 3 * c
  let d := 2 ^ (t + t)
  let b := 2 ^ (5 + (t + t))
  let n := b ^ (r + 1)
  have ht : 5 ≤ t := by unfold t; omega
  have hd : 2 ≤ d := by
    have h : t + t < d := Nat.lt_two_pow_self
    omega
  have big : 16 * d + 1 ≤ b := by
    unfold b
    rw [Nat.pow_add]
    change 16 * d + 1 ≤ 32 * d
    omega
  have bn : b ≤ n := Nat.le_self_pow (by omega : r + 1 ≠ 0) b
  have hn : 0 < n := by omega
  have lower : N ≤ n := by
    have h : t + t < d := Nat.lt_two_pow_self
    have hN : N ≤ t := by unfold t; omega
    omega
  refine ⟨n, d, lower, hd, ?_, ?_⟩
  · change _ ≤ b ^ (r + 1)
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left big r)
  have exponent : a + 1 + (5 + (t + t)) * c < d := by
    have h₁ : a + 1 ≤ t := by unfold t; omega
    have h₂ : 1 + 3 * c ≤ t := by unfold t; omega
    calc
      _ ≤ t + (t * 3) * c := Nat.add_le_add h₁ (Nat.mul_le_mul_right _ (by omega))
      _ = t * (1 + 3 * c) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      _ ≤ t * t := Nat.mul_le_mul_left _ h₂
      _ < d := by
        unfold d
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self
  have power : n ^ (k + 1) = 2 ^ ((5 + (t + t)) * c) := by
    unfold n b c
    rw [Nat.pow_mul 2, Nat.pow_mul]
  calc
    _ ≤ n ^ (k + 1) + a * n ^ (k + 1) :=
      Nat.add_le_add (Nat.le_self_pow (by omega) _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))
    _ = (a + 1) * n ^ (k + 1) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ 2 ^ (a + 1) * n ^ (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2 ^ (a + 1 + (5 + (t + t)) * c) := by rw [power, Nat.pow_add 2 (a + 1)]
    _ < 2 ^ d := Nat.pow_lt_pow_right (by decide) exponent

/-- Nonuniform bounded-depth families. The constant, degree, depth and
threshold are independent of n; the actual circuit may depend on n. -/
def InConstantDepth (allowed : BoolCircuit → Prop) (f : ∀ n, BooleanFn n) : Prop :=
  ∃ r a k N : Nat, ∀ n ≥ N, ∃ c : BoolCircuit, c.inputs = n ∧ allowed c ∧
    c.depth ≤ r ∧ c.size ≤ a * n ^ k ∧
    ∃ port : Fin c.outputs.length, ComputesAt c port (f c.inputs)

def InAC0 := InConstantDepth DeMorganCircuit

theorem parity_not_in_ac0 : ¬ InAC0 parity := by
  rintro ⟨r, a, k, N, family⟩
  obtain ⟨n, d, hn, hd, room, gap⟩ := parity_budget_gap r a k N
  obtain ⟨c, inputs, gates, depth, size, port, computes⟩ := family n hn
  have bound := parity_circuit_lower_bound c gates port computes depth hd (inputs.symm ▸ room)
  rw [inputs] at bound
  omega

theorem parity_no_polynomial_formulas (r a k N : Nat) :
    ∃ n ≥ N, ∀ F : Ac0Formula n, F.depth ≤ r → (∀ x, F.evaluate x = parity n x) →
      a * n ^ k < F.size := by
  obtain ⟨n, d, hn, hd, room, gap⟩ := parity_budget_gap r a k N
  refine ⟨n, hn, fun F depth computes => ?_⟩
  have bound := F.parity_formula_lower_bound computes depth hd room
  omega

end DeltaCircuit.BooleanComplexity
