import DeltaCircuitAlgebraicComplexity.ValiantBudget

/-! Cut one occurrence out of a formula. Even when the same polynomial
occurs many times, the response to changing this occurrence alone is
affine in its replacement. Both coefficients have the outside budget. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant

open MvPolynomial
variable {K σ : Type} [Field K] {p q : MvPolynomial σ K} {n k m : ℕ}

private theorem zeroTree : Tree (0 : MvPolynomial σ K) 0 :=
  .leaf (.inl ⟨0, by simp⟩)

private theorem oneTree : Tree (1 : MvPolynomial σ K) 0 :=
  .leaf (.inl ⟨1, by simp⟩)

/-- `j` counts the gates below the marked occurrence. The other gates
bound each of the constant and linear responses separately. -/
def Split (p : MvPolynomial σ K) (n m : ℕ) : Prop :=
  ∃ g a b j r, Tree g j ∧ Tree a r ∧ Tree b (n-j) ∧
    m ≤ j ∧ j < 2*m ∧ j ≤ n ∧ r ≤ n-j ∧ p = b + a*g

private theorem Split.root (h : Tree p n) (lo : m ≤ n) (hi : n < 2*m) : Split p n m := by
  refine ⟨p, 1, 0, n, 0, h, oneTree, ?_, lo, hi, le_rfl, Nat.zero_le _, by simp⟩
  rw [Nat.sub_self]
  exact zeroTree

private theorem Split.add (h : Split p n m) (t : Tree q k) : Split (p+q) (n+k+1) m := by
  obtain ⟨g,a,b,j,r,tg,ta,tb,lo,hi,jn,hr,eq⟩ := h
  refine ⟨g,a,b+q,j,r,tg,ta,?_,lo,hi,by omega,by omega,?_⟩
  · rw [show n+k+1-j = n-j+k+1 by omega]
    exact tb.add t
  · rw [eq, add_right_comm]

private theorem Split.subLeft (h : Split p n m) (t : Tree q k) : Split (p-q) (n+k+1) m := by
  obtain ⟨g,a,b,j,r,tg,ta,tb,lo,hi,jn,hr,eq⟩ := h
  refine ⟨g,a,b-q,j,r,tg,ta,?_,lo,hi,by omega,by omega,?_⟩
  · rw [show n+k+1-j = n-j+k+1 by omega]
    exact tb.sub t
  · rw [eq, add_sub_right_comm]

private theorem Split.subRight (h : Split p n m) (t : Tree q k) : Split (q-p) (k+n+1) m := by
  obtain ⟨g,a,b,j,r,tg,ta,tb,lo,hi,jn,hr,eq⟩ := h
  refine ⟨g,0-a,q-b,j,_,tg,zeroTree.sub ta,?_,lo,hi,by omega,by omega,?_⟩
  · rw [show k+n+1-j = k+(n-j)+1 by omega]
    exact t.sub tb
  · rw [eq, zero_sub, neg_mul, ← sub_eq_add_neg, sub_add_eq_sub_sub]

private theorem Split.mul (h : Split p n m) (t : Tree q k) : Split (p*q) (n+k+1) m := by
  obtain ⟨g,a,b,j,r,tg,ta,tb,lo,hi,jn,hr,eq⟩ := h
  refine ⟨g,a*q,b*q,j,_,tg,ta.mul t,?_,lo,hi,by omega,by omega,?_⟩
  · rw [show n+k+1-j = n-j+k+1 by omega]
    exact tb.mul t
  · rw [eq, add_mul, mul_right_comm a]

/-- No homogeneity, multilinearity or sign assumption on the formula. -/
theorem Tree.split (h : Tree p n) (pos : 0 < m) (le : m ≤ n) : Split p n m := by
  induction h with
  | leaf => omega
  | @add p q i j a b ih jh =>
    by_cases left : m ≤ i
    · exact (ih left).add b
    by_cases right : m ≤ j
    · rw [add_comm p q, Nat.add_comm i j]
      exact (jh right).add a
    exact Split.root (a.add b) le (by omega)
  | @sub p q i j a b ih jh =>
    by_cases left : m ≤ i
    · exact (ih left).subLeft b
    by_cases right : m ≤ j
    · exact (jh right).subRight a
    exact Split.root (a.sub b) le (by omega)
  | @mul p q i j a b ih jh =>
    by_cases left : m ≤ i
    · exact (ih left).mul b
    by_cases right : m ≤ j
    · rw [mul_comm p q, Nat.add_comm i j]
      exact (jh right).mul a
    exact Split.root (a.mul b) le (by omega)

end DeltaCircuit.AlgebraicComplexity.Valiant
