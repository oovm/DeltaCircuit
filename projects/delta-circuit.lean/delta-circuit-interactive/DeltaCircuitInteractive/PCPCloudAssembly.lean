import DeltaCircuitInteractive.PCPCloudGap
import DeltaCircuitInteractive.PCPCloudCycle
import Mathlib.Data.Fintype.BigOperators

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud

open Finset

variable {V R : Type} {d q : ℕ} [Fintype R] {E : Instance V R q}

variable [DecidableEq V]

/-- A local check graph need only expand sets of size at most half of
its own vertices. Counts refer to directed edges leaving the set. -/
def CutBound {P : Type} [Fintype P] (p : Fin d → Equiv.Perm P) (c : ℕ) : Prop :=
  ∀ S : P → Bool, weight S ≤ weight (fun x => !S x) →
    weight S ≤ c * ∑ x, ∑ i, bit (S x && !S (p i x))

def wire (E : Instance V R q) (p : ∀ v, Fin d → Equiv.Perm (Fiber E v)) : Wiring E d where
  route i := assemble E (fun v => p v i)
  same i x := (p (owner E x) i ⟨x,rfl⟩).property

variable [Fintype V]

theorem sum_fibers (E : Instance V R q) (f : Port R → ℕ) :
    ∑ x, f x = ∑ v, ∑ x : Fiber E v, f x.val := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv (owner E)) f, Fintype.sum_sigma]
  rfl

theorem mass_eq (E : Instance V R q) (v : V) (S : Port R → Bool) :
    mass E v S = weight (fun x : Fiber E v => S x.val) := by
  rw [mass, sum_fibers E]
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · unfold weight
    exact sum_congr rfl fun x _ => ite_eq_left x.property
  · intro w _ ne
    exact sum_eq_zero fun x _ => ite_eq_right (fun he => ne (x.property.symm.trans he))

theorem wire_expands (p : ∀ v, Fin d → Equiv.Perm (Fiber E v)) {c : ℕ}
    (localBound : ∀ v, CutBound (p v) c) : Expands (wire E p) c := by
  intro S smallS
  rw [weight, boundary, sum_fibers E, sum_fibers E (fun x =>
    ∑ i, bit (S x && !S ((wire E p).route i x))), mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h := smallS v
  rw [mass_eq, mass_eq] at h
  simp only [wire, assemble_apply]
  exact localBound v (fun x => S x.val) h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud
