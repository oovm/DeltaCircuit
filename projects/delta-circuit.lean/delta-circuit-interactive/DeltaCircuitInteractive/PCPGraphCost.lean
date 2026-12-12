import DeltaCircuitInteractive.PCPAdjacency
import DeltaCircuitInteractive.PCPComparisonCost

namespace DeltaCircuit.Interactive.PCP.Strategy

variable {A X R : Type} {q : ℕ}

private theorem sum_map_bound {B : Type} (xs : List B) (f : B → ℕ) (n : ℕ)
    (h : ∀ b ∈ xs, f b ≤ n) : (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (as.length * n)]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

variable [DecidableEq A] (P : Strategy X A R q) (x : X)

/-- Self-consistency checks before accepting a candidate. -/
def filterChecks (rs : List R) : ℕ :=
  (rs.map fun r => ((P.plan x r).logs.map fun t => (clashCost t t).2).sum).sum

theorem filterChecks_le (rs : List R) :
    P.filterChecks x rs ≤ rs.length * 2^q * q^2 := by
  rw [Nat.mul_assoc]
  apply sum_map_bound
  intro r _
  have many : (P.plan x r).logs.length ≤ 2^q := by
    rw [Schedule.logs_length]
    exact Nat.pow_le_pow_right (by decide) (P.bound x r)
  refine le_trans ?_ (Nat.mul_le_mul_right _ many)
  apply sum_map_bound
  intro t ht
  have width := (Schedule.log_length ht).le.trans (P.bound x r)
  rw [sq]
  exact (clashCost_le t t).trans (Nat.mul_le_mul width width)

/-- Count every entry of the dense matrix, including its diagonal. -/
def matrixChecks (rs : List R) : ℕ :=
  let vs := P.nodes x rs
  (vs.map fun u => (vs.map fun v => (clashCost u.2.val v.2.val).2).sum).sum

theorem matrixChecks_le (rs : List R) :
    P.matrixChecks x rs ≤ (rs.length * 2^q)^2 * q^2 := by
  have width (v : P.Node x) : v.2.val.length ≤ q :=
    P.accepting_width x (List.mem_toFinset.mp v.2.property)
  have many := P.nodes_length x rs
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left many 2))
  rw [sq, Nat.mul_assoc]
  apply sum_map_bound
  intro u _
  apply sum_map_bound
  intro v _
  rw [sq]
  exact (clashCost_le _ _).trans (Nat.mul_le_mul (width u) (width v))

/-- The unit charged here is comparing a pair of address/answer records.
Schedule evaluation and the bit cost of address equality are separate. -/
theorem comparison_bound (rs : List R) (N : ℕ) (cap : rs.length * 2^q ≤ N) :
    P.filterChecks x rs + P.matrixChecks x rs ≤ (N + N^2) * q^2 := by
  rw [Nat.add_mul]
  exact Nat.add_le_add ((P.filterChecks_le x rs).trans (Nat.mul_le_mul_right _ cap))
    ((P.matrixChecks_le x rs).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap 2)))

end DeltaCircuit.Interactive.PCP.Strategy
