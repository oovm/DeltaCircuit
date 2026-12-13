import DeltaCircuitAlgebraicComplexity.ValiantGridChargedPrefix

/-! Charge an increase of rank to the number of occurrences discarded
at this step. Both bounds use the same failed sum and the same kernel. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d q k n : ℕ} {A I K : Type} [Field K] [Fintype A] [Fintype I]
  {s b : Finset (Fin d)} {t g : Finset I} {z : I → Format (Arena d) K}
  {P : (Arena d → ℝ) → ℝ → ℕ} {σ : Fin d → Bool} {v : (b → A) → K}

theorem KernelRecord.charge (src : KernelRecord z s b σ t g P v)
    (h : Arena d → ℝ) (r : ℝ) (paid : 1 < kernelRank b σ v h r) :
    Fintype.card I * Fintype.card A < g.card * (Fintype.card A)^b.card ∧
    Fintype.card I * kernelRank b σ v h r ^ 2 < 2 * (g.card * (Fintype.card A)^b.card) := by
  have ne : g.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at src
    exact paid.not_ge (src.no_loss h r)
  obtain ⟨_,H,u,m,bad,le,budget⟩ := src
  have total := Finset.sum_lt_sum_of_nonempty ne (fun a ha => (bad a ha).2)
  rw [← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at total
  have lt := (Nat.mul_le_mul_left _ le).trans_lt total
  have big : Fintype.card A ≤ m := le_of_not_gt fun small =>
    paid.not_ge (budget.free small h r)
  have pos : 0 < m := by
    have bound := (budget.2.1 h r).trans (min_le_left _ _)
    omega
  have sq := budget.2.2.square h r
  rw [max_eq_right (by omega : 1 ≤ 2*m)] at sq
  refine ⟨(Nat.mul_le_mul_left _ big).trans_lt lt, ?_⟩
  apply (Nat.mul_le_mul_left _ sq).trans_lt
  rw [mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left lt (by decide)

def deletionPrice (q k n : ℕ) (b : Finset (Fin d)) (σ : Fin d → Bool)
    (h : Arena d → ℝ) (r : ℝ) : ℕ :=
  if k * q < n * q^b.card then
    min (q^splitLoss b σ h r) (max 1 (Nat.sqrt ((2 * (n * q^b.card) - 1) / k)))
  else 1

theorem KernelRecord.price (src : KernelRecord z s b σ t g P v)
    (h : Arena d → ℝ) (r : ℝ) :
    kernelRank b σ v h r ≤ deletionPrice (Fintype.card A) (Fintype.card I) g.card b σ h r := by
  unfold deletionPrice
  by_cases paid : 1 < kernelRank b σ v h r
  · obtain ⟨big,sq⟩ := src.charge h r paid
    rw [ite_eq_left big]
    refine le_min (kernelRank_le σ v h r) (le_trans ?_ (le_max_right _ _))
    have pos : 0 < Fintype.card I := by
      by_contra! hn
      have bad := (Finset.card_le_univ g).trans hn
      rw [Nat.eq_zero_of_le_zero bad,zero_mul] at big
      omega
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le pos, mul_comm _ (Fintype.card I)]
    simpa only [pow_two] using Nat.le_sub_one_of_lt sq
  · split
    · exact le_min (kernelRank_le σ v h r) ((le_of_not_gt paid).trans (le_max_left _ _))
    · exact le_of_not_gt paid

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
