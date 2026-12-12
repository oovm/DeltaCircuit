import DeltaCircuitInteractive.PCPLogConflict

namespace DeltaCircuit.Interactive.PCP

variable {A : Type}

/-- Count only work actually visited by a short-circuiting search. -/
def searchCost (test : A → Bool × ℕ) : List A → Bool × ℕ
  | [] => (false, 0)
  | a :: as =>
    let r := test a
    if r.1 then r else
      let s := searchCost test as
      (s.1, r.2 + s.2)

theorem searchCost_exact (test : A → Bool × ℕ) (xs : List A) :
    (searchCost test xs).1 = xs.any (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : (test a).1 <;> simp [searchCost, h, ih]

theorem searchCost_le (test : A → Bool × ℕ) (xs : List A) (n : ℕ)
    (bound : ∀ a ∈ xs, (test a).2 ≤ n) :
    (searchCost test xs).2 ≤ xs.length * n := by
  induction xs with
  | nil => simp [searchCost]
  | cons a as ih =>
    have head := bound a List.mem_cons_self
    have tail := ih fun b hb => bound b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    cases h : (test a).1
    · simpa only [searchCost, h, Bool.false_eq_true, ite_false] using Nat.add_le_add head tail
    · simp only [searchCost, h, ite_true]
      exact head.trans (Nat.le_add_right _ _)

variable [DecidableEq A]

/-- One comparison is a test for a common address with opposite bits. -/
def clashCost (t u : Log A) : Bool × ℕ :=
  searchCost (fun a => searchCost
    (fun b => (decide (a.1 = b.1 ∧ a.2 ≠ b.2), 1)) u) t

theorem clashCost_exact (t u : Log A) : (clashCost t u).1 = clash t u := by
  simp only [clashCost, searchCost_exact, clash]

theorem clashCost_le (t u : Log A) : (clashCost t u).2 ≤ t.length * u.length := by
  apply searchCost_le
  intro a _
  simpa only [Nat.mul_one] using searchCost_le
    (fun b : A × Bool => (decide (a.1 = b.1 ∧ a.2 ≠ b.2), 1)) u 1 (fun _ _ => le_rfl)

end DeltaCircuit.Interactive.PCP
