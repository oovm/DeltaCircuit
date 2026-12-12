import DeltaCircuitInteractive.PCPExpansionBatch

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {n m r t : ℕ}

def compute (e : Fin n ≃ Fin (m * 32^t + r)) (extra : Fin r ↪ Fin m)
    (seeds : Seeds (32^t)) (T : Table m) (k : Key n) : Fin n × ℕ :=
  let a := row extra seeds T k.1.2 k.2 (e k.1.1)
  (e.symm a.1, a.2)

theorem compute_eq (e : Fin n ≃ Fin (m * 32^t + r)) (extra : Fin r ↪ Fin m)
    (seeds : Seeds (32^t)) (T : Table m) (k : Key n) :
    (compute e extra seeds T k).1 = entry (relabel e (liftFamily extra T.family seeds)) k := by
  rcases k with ⟨⟨x,i⟩,back⟩
  change e.symm (row extra seeds T i back (e x)).1 = _
  rw [(row_spec extra seeds T i back (e x)).1]
  cases back <;> rfl

def layer (e : Fin n ≃ Fin (m * 32^t + r)) (extra : Fin r ↪ Fin m)
    (seeds : Seeds (32^t)) (T : Table m) : Batch n :=
  batch (compute e extra seeds T) (relabel e (liftFamily extra T.family seeds))
    (compute_eq e extra seeds T)

theorem layer_spec (e : Fin n ≃ Fin (m * 32^t + r)) (extra : Fin r ↪ Fin m)
    (seeds : Seeds (32^t)) (T : Table m) :
    (layer e extra seeds T).table.family = relabel e (liftFamily extra T.family seeds) ∧
      (layer e extra seeds T).reads ≤ 2*t*n := by
  obtain ⟨spec, count⟩ := batch_spec _ _ (compute_eq e extra seeds T)
  refine ⟨spec, count.trans_le ?_⟩
  calc
    _ ≤ ∑ k : Key n, if k.1.2 = 0 then t else 0 :=
      sum_le_sum fun k _ => (row_spec extra seeds T k.1.2 k.2 (e k.1.1)).2
    _ = 2*t*n := by
      have per : (∑ i : Fin 8, ∑ _ : Bool, if i = 0 then t else 0) = 2*t := by
        rw [Fin.sum_univ_succ]
        simp [two_mul]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      change (∑ _ : Fin n, ∑ i : Fin 8, ∑ _ : Bool, if i = 0 then t else 0) = _
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, per, Nat.mul_comm]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
