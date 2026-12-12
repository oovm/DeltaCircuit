import DeltaCircuitInteractive.PCPExpansionCrossing

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

open Walk

variable {X P Z : Type} [Fintype X] [Fintype P] [Fintype Z] [DecidableEq P]
variable {d t n : ℕ}

def groupOrder (a : X → P) (e : X ≃ Fin n) (v : P) :
    Group a v ≃ Fin (Fintype.card (Group a v)) := by
  let s := univ.filter (fun i => a (e.symm i) = v)
  let f : Group a v ≃ ↥s := Equiv.subtypeEquiv e (by intro x; simp [s])
  have size : s.card = Fintype.card (Group a v) := by
    rw [Fintype.card_congr f, Fintype.card_coe]
  exact f.trans (s.orderIsoOfFin size).toEquiv.symm

omit [DecidableEq P] in
theorem inject_mass (extra : Z ↪ P) (B : P → Bool) : weight (B ∘ extra) ≤ weight B := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x => bit (B x))
    (subset_univ (univ.map extra)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_map] at h
  exact h

omit [DecidableEq P] in
theorem inject_pad (extra : Z ↪ P) (many : 8 ≤ d^t) (B : P → Bool) :
    8 * weight (B ∘ extra) ≤ d^t * weight B :=
  Nat.mul_le_mul many (inject_mass extra B)

omit [Fintype P] in
theorem group_mass (a : X → P) (v : P) :
    Fintype.card (Group a v) = weight ((fun y => decide (y = v)) ∘ a) := by
  rw [Fintype.card_subtype, card_filter, weight]
  simp only [bit, Function.comp_apply, decide_eq_true_eq]

theorem seed_size (extra : Z ↪ P) (v : P) :
    Fintype.card (Group (parent (d := d) (t := t) extra) v) ≤ d^t + 1 := by
  let B := fun y => decide (y = v)
  have single : weight B = 1 := by simp [weight, bit, B]
  rw [group_mass, parent_mass]
  have low := inject_mass extra B
  change d^t * weight B + weight (B ∘ extra) ≤ _
  rw [single, Nat.mul_one]
  exact Nat.add_le_add_left (low.trans_eq single) _

def paddedIndex (m r d t : ℕ) :
    Padded (Fin m) (Fin r) d t ≃ Fin (m * d^t + r) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans
    finProdFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
