import DeltaCircuitInteractive.PCPExpansionRoutingBuild

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {n m r t : ℕ}

theorem extend_cost (e : Fin n ≃ Fin (m * 32^t + r)) (extra : Fin r ↪ Fin m)
    (seeds : Seeds (32^t)) (child : Result m) :
    (extend e extra seeds child).written = child.written + 16*n ∧
    (extend e extra seeds child).reads ≤ child.reads + 2*t*n := by
  refine ⟨congrArg (child.written + ·) (table_size _), ?_⟩
  exact Nat.add_le_add_left (layer_spec e extra seeds child.table).2 _

/-- Count all completed address cells, including the base, and all
reads of smaller tables. Intermediate charge vectors are not tables. -/
theorem build_cost (many : 8 ≤ 32^t) (base : Bases (32^t)) (seeds : Seeds (32^t)) (n : ℕ) :
    let result := build many base seeds n
    7 * result.written ≤ 128*n ∧ 7 * result.reads ≤ 16*t*n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [build]
    split
    next h =>
      have shrink : 8 * (n / 32^t) ≤ n :=
        (Nat.mul_le_mul_right _ many).trans (Nat.mul_div_le _ _)
      have step := extend_cost (splitIndex n (32^t)) (spare many h) seeds
        (build many base seeds (n / 32^t))
      obtain ⟨w, r⟩ := ih _ (quotient_lt many h)
      constructor
      · rw [step.1]
        omega
      · exact (Nat.mul_le_mul_left 7 step.2).trans (by
          nlinarith only [r, Nat.mul_le_mul_left t shrink])
    next h =>
      change 7 * (materialize _).cells.toArray.size ≤ _ ∧ 7 * 0 ≤ _
      rw [table_size]
      exact ⟨by omega, Nat.zero_le _⟩

theorem tables_cost (n : ℕ) :
    (tables n).table.cells.toArray.size = 16*n ∧
    7 * (tables n).written ≤ 128*n ∧ 7 * (tables n).reads ≤ 16*radius*n :=
  ⟨table_size _, build_cost radius_many (fun m _ => reference m) (fun m _ => Seed.select m) n⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
