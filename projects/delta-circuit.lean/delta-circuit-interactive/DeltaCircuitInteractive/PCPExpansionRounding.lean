import DeltaCircuitInteractive.PCPExpansionSeed
import DeltaCircuitInteractive.PCPWalkBoundary

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

open Walk

variable {P : Type} [Fintype P]

def outgoingCount (p : Equiv.Perm P) (S : P → Bool) :=
  ∑ x, bit (S x && !S (p x))

def changed (S T : P → Bool) := weight (fun x => S x != T x)

theorem flip_exits (p : Equiv.Perm P) (S : P → Bool) :
    outgoingCount p (fun x => !S x) = outgoingCount p S := by
  unfold outgoingCount
  rw [← balance p S, ← Equiv.sum_comp p (fun x => bit (S x && !S (p.symm x)))]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply]
  dsimp only
  cases S x <;> cases S (p x) <;> rfl

/-- A changed vertex can delete an outgoing crossing or an incoming
crossing. These two possibilities require opposite bit changes. -/
theorem changed_exits (p : Equiv.Perm P) (S T : P → Bool) :
    outgoingCount p T ≤ outgoingCount p S + changed S T := by
  have h := sum_le_sum (s := univ) fun x _ =>
    show bit (T x && !T (p x)) ≤ bit (S x && !S (p x)) +
        (bit (T x && !S x) + bit (S (p x) && !T (p x))) by
      cases T x <;> cases S x <;> cases T (p x) <;> cases S (p x) <;> decide
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (fun x => bit (S x && !T x)),
    ← sum_add_distrib] at h
  refine h.trans_eq (congrArg (fun z => outgoingCount p S + z) ?_)
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  cases S x <;> cases T x <;> rfl

theorem changed_mass (S T : P → Bool) (small : weight S ≤ weight (fun x => !S x)) :
    weight S ≤ min (weight T) (weight (fun x => !T x)) + changed S T := by
  rw [← min_add_add_right]
  apply le_min
  · rw [weight, weight, changed, weight, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    cases S x <;> cases T x <;> decide
  · apply small.trans
    rw [weight, weight, changed, weight, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    cases S x <;> cases T x <;> decide

def combine (inside : Seed.Tuple P) (across : Equiv.Perm P) : Family P :=
  Fin.cons (α := fun _ : Fin 8 => Equiv.Perm P) across inside

theorem combine_cut (inside : Seed.Tuple P) (across : Equiv.Perm P)
    (round : ∀ S : P → Bool, ∃ T : P → Bool,
      changed S T ≤ 4 * (∑ x, ∑ i, bit (S x && !S (inside i x))) ∧
      min (weight T) (weight (fun x => !T x)) ≤ 3 * outgoingCount across T) :
    CutBound (combine inside across) 16 := by
  intro S small
  obtain ⟨T, cost, coarse⟩ := round S
  have mass := changed_mass S T small
  have perturb := changed_exits across S T
  have split : (∑ x, ∑ i, bit (S x && !S (combine inside across i x))) =
      outgoingCount across S + (∑ x, ∑ i, bit (S x && !S (inside i x))) := by
    unfold outgoingCount
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [combine, Fin.cons_zero, Fin.cons_succ]
  rw [split]
  omega

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
