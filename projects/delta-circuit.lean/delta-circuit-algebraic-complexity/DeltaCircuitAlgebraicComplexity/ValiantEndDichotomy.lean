import DeltaCircuitAlgebraicComplexity.ValiantCommonKernel

/-! A mixed response detects two different families of end splits at
once. Left and right state spaces need not have the same cardinality. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain

variable {Q R K : Type} [Fintype Q] [Fintype R] [Field K] {m n : ℕ}

open scoped Classical in
theorem end_dichotomy {f : Q → Q × R × R → K} {g : R → R × Q × Q → K}
    (left : Separated f m) (right : Separated g n)
    (eq : ∀ (i j : Q) (k l : R), (if j = i ∧ l = k then (1 : K) else 0) =
      f i (j,k,l) + g l (k,i,j)) :
    Fintype.card Q ≤ m ∨ Fintype.card R ≤ n := by
  classical
  by_contra! small
  obtain ⟨u, j, uj, zeroL⟩ := left.annihilate small.1
  obtain ⟨v, k, vk, zeroR⟩ := right.annihilate small.2
  have row (i : Q) :
      (if j = i then v k else 0) = ∑ l, f i (j,k,l) * v l := by
    calc
      _ = ∑ l, (if j = i ∧ l = k then (1 : K) else 0) * v l := by
        by_cases e : j = i <;> simp [e]
      _ = _ := by
        simp_rw [eq, add_mul]
        rw [Finset.sum_add_distrib, zeroR, add_zero]
  apply mul_ne_zero vk uj
  calc
    v k * u j = ∑ i, (if j = i then v k else 0) * u i := by simp
    _ = ∑ i, ∑ l, f i (j,k,l) * v l * u i := by simp_rw [row, Finset.sum_mul]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro l _
      simp_rw [mul_right_comm (f _ (j,k,l)) (v l)]
      rw [← Finset.sum_mul, zeroL, zero_mul]

open scoped Classical in
def EndBudget (K Q R : Type) [Field K] (m n : ℕ) : Prop :=
  ∃ (f : Q → Q × R × R → K) (g : R → R × Q × Q → K) (a b : ℕ),
    a ≤ m ∧ b ≤ n ∧ Separated f a ∧ Separated g b ∧
    ∀ i j k l, (if j = i ∧ l = k then (1 : K) else 0) = f i (j,k,l) + g l (k,i,j)

theorem end_budget_iff (K Q R : Type) [Field K] [Fintype Q] [Fintype R] (m n : ℕ) :
    EndBudget K Q R m n ↔ Fintype.card Q ≤ m ∨ Fintype.card R ≤ n := by
  classical
  constructor
  · rintro ⟨f, g, a, b, ha, hb, hf, hg, eq⟩
    exact (end_dichotomy hf hg eq).imp (·.trans ha) (·.trans hb)
  · rintro (hm | hn)
    · let f (i : Q) (p : Q × R × R) : K := if p.1 = i ∧ p.2.2 = p.2.1 then 1 else 0
      refine ⟨f, fun _ _ => 0, _, 0, hm, Nat.zero_le _, ?_, Separated.zero, ?_⟩
      · exact ⟨Q, inferInstance, fun r i => if r = i then 1 else 0,
          f, rfl, fun i x => by simp⟩
      · intro i j k l
        simp [f]
    · let g (l : R) (p : R × Q × Q) : K := if p.2.2 = p.2.1 ∧ l = p.1 then 1 else 0
      refine ⟨fun _ _ => 0, g, 0, _, Nat.zero_le _, hn, Separated.zero, ?_, ?_⟩
      · exact ⟨R, inferInstance, fun r l => if r = l then 1 else 0,
          g, rfl, fun l x => by simp⟩
      · intro i j k l
        simp [g]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
