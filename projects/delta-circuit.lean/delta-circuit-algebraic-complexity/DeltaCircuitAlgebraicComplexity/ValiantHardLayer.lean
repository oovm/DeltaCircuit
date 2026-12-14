import DeltaCircuitAlgebraicComplexity.ValiantLowDegree

/-!
A hard family has one degree per length on which even arbitrary errors off
that degree do not help. The choice precedes both polynomial budget parameters.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset

variable {σ K : Type} [Field K] {m : Mode} {p q : MvPolynomial σ K} {s t : ℕ}

private theorem append_run {S T : Pool σ K} {a b : ℕ}
    (first : Budget.Run (Step m) {p | Atom p} S a)
    (second : Budget.Run (Step m) {p | Atom p} T b) :
    Budget.Run (Step m) {p | Atom p} (T ∪ S) (a+b) := by
  induction second with
  | initial =>
    have inc : {p | Atom p} ⊆ S := by
      induction first with
      | initial => exact le_rfl
      | extend _ e ih => cases e <;> exact ih.trans (Set.subset_insert ..)
    rw [Set.union_eq_right.mpr inc, Nat.add_zero]
    exact first
  | extend _ e ih =>
    rw [← Nat.add_assoc]
    cases e with
    | add h k => rw [Set.insert_union]; exact ih.extend (.add (.inl h) (.inl k))
    | sub h k => rw [Set.insert_union]; exact ih.extend (.sub (.inl h) (.inl k))
    | mul h k ok => rw [Set.insert_union]; exact ih.extend (.mul (.inl h) (.inl k) ok)

theorem Computes.add (hp : Computes m p s) (hq : Computes m q t) :
    Computes m (p+q) (s+t+1) := by
  obtain ⟨_, _, a, h, ca⟩ := hp
  obtain ⟨_, _, b, k, cb⟩ := hq
  exact ⟨_, _, (append_run a b).extend (.add (.inr h) (.inl k)), Set.mem_insert .., by omega⟩

theorem Computes.sum {ι : Type} (A : Finset ι) (f : ι → MvPolynomial σ K)
    (h : ∀ i ∈ A, Computes m (f i) s) : Computes m (∑ i ∈ A, f i) (A.card * (s+1)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨_, _, .initial, Or.inl ⟨0, by simp⟩, Nat.zero_le _⟩
  | @insert i A hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    exact ((h i (mem_insert_self ..)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))).weaken (by omega)

namespace LowDegree

/-- A different candidate may be used at every degree. Within a degree
one candidate must answer all coefficient tests, including zero coefficients. -/
def Answers (m : Mode) (p : MvPolynomial σ K) (i s : ℕ) : Prop :=
  ∃ q, Computes m q s ∧ ∀ d : σ →₀ ℕ, d.degree = i → q.coeff d = p.coeff d

theorem Answers.mono {i : ℕ} (h : Answers m p i s) (le : s ≤ t) : Answers m p i t := by
  obtain ⟨q, hq, eq⟩ := h
  exact ⟨q, hq.weaken le, eq⟩

theorem Answers.extract {i D : ℕ} (h : Answers m p i s) (hi : i ≤ D) :
    Computes m (homogeneousComponent i p) (s * ((D+1) * ((D+1)*2))) := by
  obtain ⟨q, hq, eq⟩ := h
  obtain ⟨U, b, ru, hu, cost⟩ := simultaneous (D := D) hq
  have e : homogeneousComponent i p = homogeneousComponent i q := by
    ext1 d
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split
    · next hd => exact (eq d hd).symm
    · rfl
  rw [e]
  exact ⟨_, _, ru, hu i hi, cost⟩

theorem reassemble (h : ∀ i ≤ p.totalDegree, Answers m p i s) :
    Computes m p ((p.totalDegree+1) * (s * ((p.totalDegree+1) * ((p.totalDegree+1)*2)) + 1)) := by
  have a := Computes.sum (m := m) (s := s * ((p.totalDegree+1) * ((p.totalDegree+1)*2)))
    (range (p.totalDegree+1)) (fun i => homogeneousComponent i p) (by
      intro i hi
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (h i le).extract le)
  rwa [sum_homogeneousComponent, card_range] at a

/-- The hardest layer does not depend on the budget. No choice of a
minimal program, or finiteness of the set of programs, is needed. -/
theorem hardest (m : Mode) (p : MvPolynomial σ K) (D : ℕ) :
    ∃ i ≤ D, ∀ s, Answers m p i s → ∀ j ≤ D, Answers m p j s := by
  induction D with
  | zero => exact ⟨0, le_rfl, fun _ h j hj => by simpa [Nat.eq_zero_of_le_zero hj] using h⟩
  | succ D ih =>
    obtain ⟨i, hi, h⟩ := ih
    by_cases inc : ∀ s, Answers m p i s → Answers m p (D+1) s
    · refine ⟨i, by omega, fun s a j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact inc s a
      · exact h s a j (by omega)
    · push Not at inc
      obtain ⟨b, yes, no⟩ := inc
      refine ⟨D+1, le_rfl, fun s a j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact a
      · have le : b ≤ s := (lt_of_not_ge (fun e => no (a.mono e))).le
        exact h s (yes.mono le) j (by omega)

private theorem bounded_add {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun n => f n + g n) := by
  obtain ⟨a, d, h⟩ := hf
  obtain ⟨b, e, k⟩ := hg
  refine ⟨a+b, max d e, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
    ((k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))))

private theorem bounded_mul {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun n => f n * g n) := by
  obtain ⟨a, d, h⟩ := hf
  obtain ⟨b, e, k⟩ := hg
  refine ⟨a*b, d+e, fun n => ?_⟩
  rw [pow_add, mul_mul_mul_comm a b]
  exact Nat.mul_le_mul (h n) (k n)

private theorem constant (c : ℕ) : Bounded (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

/-- At each length fix the layer before quantifying over budgets. -/
def HardLayer (m : Mode) (p : Family K) : Prop :=
  ∃ i : ℕ → ℕ, (∀ n, i n ≤ (p.poly n).totalDegree) ∧
    ∀ a d : ℕ, ∃ n, ¬ Answers m (p.poly n) (i n) (a * (n+1)^d)

theorem hardLayer_iff {p : Family K} (adm : Admissible p) :
    HardLayer m p ↔ ¬ Small (Computes m) p := by
  constructor
  · rintro ⟨i, _, hard⟩ ⟨a, d, h⟩
    obtain ⟨n, fail⟩ := hard a d
    exact fail ⟨_, h n, fun _ _ => rfl⟩
  · intro hard
    choose i hi worst using fun n => hardest m (p.poly n) (p.poly n).totalDegree
    refine ⟨i, hi, fun a d => ?_⟩
    by_contra! h
    apply hard
    have D := bounded_add adm.2 (constant 1)
    have B : Bounded (fun n => a * (n+1)^d) := ⟨a, d, fun _ => le_rfl⟩
    obtain ⟨c, e, hc⟩ := bounded_mul D (bounded_add
      (bounded_mul B (bounded_mul D (bounded_mul D (constant 2)))) (constant 1))
    exact ⟨c, e, fun n => (reassemble (worst n _ (h n))).weaken (hc n)⟩

theorem vbp_strict_iff : VBP K ⊂ VP K ↔ ∃ p ∈ VP K, HardLayer .branch p := by
  rw [Set.ssubset_iff_of_subset vbp_subset_vp]
  apply exists_congr
  intro p
  refine and_congr_right fun hp => ?_
  rw [hardLayer_iff hp.1]
  exact not_congr (and_iff_right hp.1)

theorem vp_strict_iff : VP K ⊂ VNP K ↔ ∃ p ∈ VNP K, HardLayer .circuit p := by
  rw [Set.ssubset_iff_of_subset vp_subset_vnp]
  apply exists_congr
  intro p
  refine and_congr_right fun hp => ?_
  rw [hardLayer_iff hp.1]
  exact not_congr (and_iff_right hp.1)

end LowDegree
end DeltaCircuit.AlgebraicComplexity.Valiant
