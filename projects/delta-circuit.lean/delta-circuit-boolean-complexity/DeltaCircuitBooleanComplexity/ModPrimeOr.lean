import DeltaCircuitBooleanComplexity.ModPrimeFingerprint

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial

variable {p t D : Nat} [Fact p.Prime] {σ ι : Type} [Fintype ι]

noncomputable def linearTest (a : ι → ZMod p) (P : ι → Poly p σ) : Poly p σ :=
  ∑ i, C (a i) * P i

theorem linearTest_degree (a : ι → ZMod p) (P : ι → Poly p σ)
    (bound : ∀ i, (P i).totalDegree ≤ D) : (linearTest a P).totalDegree ≤ D := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, Nat.zero_add]; exact bound i)

/-- The output is one iff at least one linear test detects a live input. -/
noncomputable def orPoly (A : Seed p t ι) (P : ι → Poly p σ) : Poly p σ :=
  oneMinus (∏ j, zeroTest (linearTest (A j) P))

theorem orPoly_degree (A : Seed p t ι) (P : ι → Poly p σ)
    (bound : ∀ i, (P i).totalDegree ≤ D) :
    (orPoly A P).totalDegree ≤ t * ((p - 1) * D) := by
  refine (degree_oneMinus _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc
    _ ≤ ∑ _j : Fin t, (p - 1) * D :=
      Finset.sum_le_sum fun j _ => degree_zeroTest _ (linearTest_degree (A j) P bound)
    _ = _ := by simp

theorem orPoly_eval (A : Seed p t ι) (P : ι → Poly p σ)
    (x : σ → ZMod p) (b : ι → Bool) (inputs : ∀ i, eval x (P i) = bit p (b i)) :
    eval x (orPoly A P) = if fingerprint b A = 0 then 0 else 1 := by
  have row (j : Fin t) : eval x (linearTest (A j) P) = fingerprint b A j := by
    simp only [linearTest, map_sum, map_mul, eval_C, inputs, fingerprint]
  rw [orPoly, eval_oneMinus, map_prod]
  split
  · next silent =>
    rw [Finset.prod_eq_one (by
      intro j _
      rw [eval_zeroTest, row, silent]
      simp), sub_self]
  · next detected =>
    obtain ⟨j, hj⟩ : ∃ j, fingerprint b A j ≠ 0 := by
      by_contra! h
      exact detected (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [eval_zeroTest, row, if_neg hj]), sub_zero]

theorem orPoly_zero (A : Seed p t ι) (P : ι → Poly p σ)
    (x : σ → ZMod p) (inputs : ∀ i, eval x (P i) = 0) :
    eval x (orPoly A P) = 0 := by
  have silent : fingerprint (fun _ => false) A = 0 := by
    funext j
    simp [fingerprint, bit]
  rw [orPoly_eval A P x (fun _ => false) (by simpa [bit] using inputs), if_pos silent]

/-- A fixed nonzero Boolean input has exactly a p^(-t) fraction of false negatives. -/
theorem orPoly_error_count [DecidableEq ι] (t : Nat) (P : ι → Poly p σ)
    (x : σ → ZMod p) (b : ι → Bool) (inputs : ∀ i, eval x (P i) = bit p (b i))
    (active : ∃ i, b i = true) :
    Fintype.card {A : Seed p t ι // eval x (orPoly A P) ≠ 1} * p ^ t =
      Fintype.card (Seed p t ι) := by
  have eq : (fun A : Seed p t ι => eval x (orPoly A P) ≠ 1) =
      (fun A => fingerprint b A = 0) := by
    funext A
    apply propext
    rw [orPoly_eval A P x b inputs]
    split <;> simp_all
  have congr := Fintype.card_congr (Equiv.subtypeEquivRight
    (fun A => Iff.of_eq (congrFun eq A)))
  exact (congrArg (· * p ^ t) congr).trans (silent_count p t b active)

end DeltaCircuit.BooleanComplexity.ModPrime
