import DeltaCircuitInteractive.PCPViewMultiplicity

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

variable [Fintype P] (G : Regular P d q) (j : Equiv.Perm (Fin d))

noncomputable def loses (label : P → Fin (AlphabetSize d q t)) (p : Check P d t) :=
  !(power G j t p).passes label

noncomputable def charged (a : P → Fin q) (label : P → Fin (AlphabetSize d q t)) (p : Check P d t) :=
  bit (loses G j label p) * traceCount G j (failed G a) p (t+1)

theorem position_lower (rev : Reversible G j) {r : P → Report d q t} {a : P → Fin q}
    (win : Decodes G r a) (i : Fin (t+1)) :
    violated G.graph a * Fintype.card (Pair d t) ≤
      4*q^2 * ∑ p : Check P d t,
        bit (loses G j (fun x => Fintype.equivFin _ (r x)) p) *
          bit (failed G a ((slide G j t ^ i.val) p).1) := by
  let f (p : Check P d t) := bit (rejects G r p.1 i i.rev p.2) * bit (failed G a p.1)
  have localBound (b : P × Fin d) :
      bit (failed G a b) * Fintype.card (Pair d t) ≤ 4*q^2 * ∑ z, f (b,z) := by
    have h := pair_lower G win b i i.rev
    cases eq : failed G a b <;> simp [f, eq, bit, weight] at h ⊢
    exact h
  have total := sum_le_sum (s := univ) fun b _ => localBound b
  rw [← sum_mul, ← mul_sum, ← Fintype.sum_prod_type f, ← slide_sum G j i.val f] at total
  refine total.trans (Nat.mul_le_mul_left _ (sum_le_sum fun p _ => ?_))
  apply Nat.mul_le_mul_right
  let label := fun x => Fintype.equivFin (Report d q t) (r x)
  have eq : (!(atEdge G j p i).passes label) =
      rejects G r ((slide G j t ^ i.val) p).1 i i.rev ((slide G j t ^ i.val) p).2 :=
    probe_exact G i i.rev r _
  rw [← eq]
  cases h : (power G j t p).passes label with
  | false =>
    change _ ≤ bit (!(power G j t p).passes label)
    rw [h]
    cases (atEdge G j p i).passes label <;> decide
  | true =>
    rw [(power_passes G j rev p label).mp h i]
    exact Nat.zero_le _

theorem charged_lower (rev : Reversible G j) {r : P → Report d q t} {a : P → Fin q}
    (win : Decodes G r a) :
    (t+1) * violated G.graph a * Fintype.card (Pair d t) ≤
      4*q^2 * ∑ p, charged G j a (fun x => Fintype.equivFin _ (r x)) p := by
  have h := sum_le_sum (s := univ) fun i _ => position_lower G j rev win i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.mul_assoc,
    ← mul_sum, sum_comm] at h
  simp only [← mul_sum] at h
  exact h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
