import DeltaCircuitBooleanComplexity.ModAc0Lower
import DeltaCircuitBooleanComplexity.ModPrimeParity

namespace DeltaCircuit.BooleanComplexity

open ModPrime

/-- The response compares the two exact divisibility tests on the same ports. -/
def residueNode (q : Nat) (xs : List Nat) : Node Bool Bool booleanSpecification :=
  ⟨.mixing xs.length {
    evaluate := modGate q
    deltaEvaluate := fun x dx => modGate q x != modGate q (fun i => x i != dx i) }, xs, rfl⟩

theorem residueNode_exact (q : Nat) (xs : List Nat) :
    (residueNode q xs).gate.IsExact booleanSpecification.perturbValue := by
  intro x dx
  change (modGate q x != (modGate q x != modGate q (fun i => x i != dx i))) =
    modGate q (fun i => x i != dx i)
  cases modGate q x <;> cases modGate q (fun i => x i != dx i) <;> rfl

def residueCircuit (q n : Nat) : BoolCircuit where
  inputs := n
  nodes := [residueNode q (List.ofFn fun i : Fin n => i.val)]
  outputs := [n]
  wellFormed := by
    intro i j hj
    have lt : i.val < 1 := i.isLt
    have eq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
    subst i
    change j ∈ List.ofFn (fun i : Fin n => i.val) at hj
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hj
    exact p.isLt
  outputs_valid := by simp

theorem residueCircuit_basis (q n : Nat) : Nonempty (Basis q (residueCircuit q n)) := by
  refine ⟨⟨fun _ => .modular false, ?_⟩⟩
  intro i a
  have lt : i.val < 1 := i.isLt
  have eq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
  subst i
  rw [Rule.value, Bool.bne_false]
  rfl

theorem residueCircuit_depth (q n : Nat) : (residueCircuit q n).depth = 1 := by
  -- Both one-gate DAGs have the same source list.
  exact parityCircuit_depth n

theorem residueCircuit_computes (q n : Nat) :
    ComputesAt (residueCircuit q n) ⟨0, Nat.zero_lt_one⟩ (modFamily q n) := by
  intro x y run
  obtain ⟨a, input, output, consistent⟩ := run
  rw [← output]
  have first := consistent ⟨0, Nat.zero_lt_one⟩
  let xs := List.ofFn fun i : Fin n => i.val
  change a n = modGate q (fun i : Fin xs.length => a (xs.get i)) at first
  change a n = modGate q x
  rw [first, Bool.eq_iff_iff, modGate, modGate, decide_eq_true_eq, decide_eq_true_eq]
  have same : (∑ i : Fin xs.length, if a (xs.get i) then 1 else 0 : Nat) =
      ∑ j, if x j then 1 else 0 := by
    let e : Fin xs.length ≃ Fin n := finCongr List.length_ofFn
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    have eq : a (xs.get i) = x (e i) := by
      unfold xs
      rw [List.get_ofFn]
      exact input (e i)
    rw [eq]
  rw [same]

theorem mod_in_ac0_mod (q : Nat) : InAC0Mod q (modFamily q) := by
  refine ⟨1, 1, 0, 0, fun n _ =>
    ⟨residueCircuit q n, rfl, residueCircuit_basis q n, (residueCircuit_depth q n).le,
      ?_, _, residueCircuit_computes q n⟩⟩
  simp [Circuit.size, residueCircuit]

theorem ac0_strict_subset_ac0_mod (q : Nat) (hq : 2 ≤ q) :
    {f | InAC0 f} ⊂ {f | InAC0Mod q f} := by
  refine ⟨fun _ h => ac0_subset_ac0_mod q h, fun back => ?_⟩
  exact mod_not_in_ac0 q hq (back (a := modFamily q) (mod_in_ac0_mod q))

theorem ac0_mod_prime_tc0_chain (p : Nat) [Fact p.Prime] :
    ({f | InAC0 f} ⊂ {f | InAC0Mod p f}) ∧
    ({f | InAC0Mod p f} ⊂ {f | InTC0 f}) :=
  ⟨ac0_strict_subset_ac0_mod p (Fact.out : p.Prime).two_le, ac0_mod_strict_subset_tc0 p⟩

end DeltaCircuit.BooleanComplexity
