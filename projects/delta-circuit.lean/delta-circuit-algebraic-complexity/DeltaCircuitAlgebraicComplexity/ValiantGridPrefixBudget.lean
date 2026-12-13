import DeltaCircuitAlgebraicComplexity.ValiantGridJointColumns

/-! Splitting off m copies makes every joint test on the prefix available
for a linear number of selector bits. The same suffix floor applies to
all such tests, not just one probe chosen before the decomposition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d n m k : ℕ} {K : Type} [Field K] {q γ η : ℝ}

theorem copies_split (z : Format (Arena d) K) (m n : ℕ) :
    Locally (copies z (m+n)) ((copies z m).pair (copies z n)) := by
  induction m with
  | zero =>
    rw [zero_add]
    exact .rename (Equiv.punitProd (copies z n).alphabet) (fun _ => one_mul _)
  | succ m ih =>
    rw [Nat.succ_add]
    have h : Locally (z.pair ((copies z m).pair (copies z n)))
        ((z.pair (copies z m)).pair (copies z n)) :=
      .rename (Equiv.prodAssoc z.alphabet (copies z m).alphabet
        (copies z n).alphabet) (fun _ => mul_assoc _ _ _)
    exact ((Locally.id z).product ih).comp h

def probeBits (z : Format (Arena d) K) :=
  let := z.finite
  Fintype.card (Arena d → z.alphabet)

theorem prefix_count (z : Format (Arena d) K) (m : ℕ) :
    probeBits (copies z m) ≤ 2 ^ (probeBits z * m) := by
  induction m with
  | zero =>
    change Fintype.card (Arena d → Unit) ≤ _
    simp
  | succ m ih =>
    let := z.finite
    let := (copies z m).finite
    have eq : probeBits (copies z (m+1)) = probeBits z * probeBits (copies z m) := by
      change Fintype.card (Arena d → z.alphabet × (copies z m).alphabet) =
        Fintype.card (Arena d → z.alphabet) * Fintype.card (Arena d → (copies z m).alphabet)
      rw [Fintype.card_fun,Fintype.card_prod,mul_pow,Fintype.card_fun,Fintype.card_fun]
    rw [eq,Nat.mul_succ,add_comm,pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) ih

def probeRate (z : Format (Arena d) K) (q : ℝ) : ℝ :=
  2*d + probeBits z * |Real.log q| + 1

omit [Field K] in
theorem prefix_pay (z : Format (Arena d) K) (pos : 0 < q) (hp : 0 < γ)
    (room : probeRate z q * m ≤ (γ-η)*n) :
    q^(probeBits z*m) * Real.exp ((2*d-γ)*((m+n:ℕ):ℝ)) ≤ Real.exp ((2*d-η)*n) := by
  rw [← Real.exp_log pos,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have lower := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self (Real.log q)) (Nat.cast_nonneg (probeBits z)))
    (Nat.cast_nonneg m)
  unfold probeRate at room
  linarith only [room,lower,mul_nonneg hp.le (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

def TestedPair (x y : Format (Arena d) K) (k : ℕ) (p L : ℝ) : Prop :=
  let := x.finite
  let := y.finite
  ∃ f : Fin k → Tensor (Arena d) (x.alphabet × y.alphabet) K,
    (∑ i, f i) = tensor x.data y.data ∧ (∀ i, Within 1 p (f i)) ∧
    (∀ v : Module.Dual K (Tensor (Arena d) x.alphabet K), v x.data = 1 →
      Essential L (fun i => prefixTest v (f i))) ∧
    (∀ s : Finset (Fin k), s.Nonempty →
      x.data ∈ Submodule.span K (Set.range (columnAt (∑ i ∈ s, f i)))) ∧
    Isolates f x.data

theorem discounted.tested (h : discounted d K γ (m+n) k) (hd : 0 < d) (hp : 0 < γ)
    (bit : Single 1 (allBit d K) q) (room : probeRate (fullBlock d K) q * m ≤ (γ-η)*n)
    (few : ∀ j < k, ¬ discounted d K η n j) :
    TestedPair (copies (fullBlock d K) m) (copies (fullBlock d K) n) k
      (Real.exp ((2*d-γ)*((m+n:ℕ):ℝ))) (Real.exp ((2*d-η)*n)) := by
  let z := fullBlock d K
  let x := copies z m
  let y := copies z n
  let := x.finite
  let := y.finite
  have pair := UnderCap.local_image h (copies_split z m n)
  obtain ⟨f,sum,w⟩ := Capped.indexed (A := x.alphabet × y.alphabet)
    (f := tensor x.data y.data) pair
  have test := essential_test sum w bit (.inr (⟨0,hd⟩,true)) (prefix_count z m)
    (prefix_pay z bit.pos hp room) few
  exact ⟨f,sum,w,test,prefix_in_span _ test,joint_isolation sum w bit (.inr (⟨0,hd⟩,true))
    (prefix_count z m) (prefix_pay z bit.pos hp room) few⟩

theorem tested_recurrence (a : ∃ j, recurring d K j) (hd : 0 < d) :
    ∃ k ≥ 2, ∃ γ : ℝ, 0 < γ ∧ ∀ η : ℝ, 0 < η → η < γ →
    ∃ R : ℕ, 1 ≤ R ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ n : ℕ,
      R*m ≤ n ∧ n < R*m + R + 1 ∧
      TestedPair (copies (fullBlock d K) m) (copies (fullBlock d K) n) k
        (Real.exp ((2*d-γ)*((m+n:ℕ):ℝ))) (Real.exp ((2*d-η)*n)) := by
  classical
  let k := Nat.find a
  obtain ⟨γ,pos,all⟩ := Nat.find_spec a
  obtain ⟨j,jp,hj⟩ := all 1
  refine ⟨k,hj.two_le pos jp,γ,pos,?_⟩
  intro η hp hlt
  obtain ⟨q,bit⟩ := global_tag K hd
  let z := fullBlock d K
  obtain ⟨t,ht⟩ := exists_nat_gt (probeRate z q / (γ-η))
  let R := t+1
  have gap := sub_pos.mpr hlt
  have rate : probeRate z q ≤ (γ-η)*R := by
    rw [mul_comm]
    exact (div_le_iff₀ gap).mp (ht.le.trans (by exact_mod_cast Nat.le_succ t))
  obtain ⟨M,stop⟩ := smaller_eventually (d := d) (K := K) (k := k) hp
    (fun _ hj => Nat.find_min a hj)
  refine ⟨R,Nat.succ_pos t,?_⟩
  intro N
  obtain ⟨j,high,cheap⟩ := all ((R+1)*max N M)
  let m := j/(R+1)
  let n := j-m
  have big : max N M ≤ m := (Nat.le_div_iff_mul_le (Nat.succ_pos R)).mpr
    (by rwa [mul_comm])
  have lo : R*m + m ≤ j := by
    simpa only [Nat.succ_mul] using Nat.mul_div_le j (R+1)
  have hi : j < R*m + m + (R+1) := by
    have h : j < (m+1)*(R+1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos R)).mp
      (show j/(R+1) < m+1 from Nat.lt_succ_self m)
    rwa [Nat.succ_mul,Nat.mul_succ,Nat.mul_comm m R] at h
  have mn : m ≤ R*m := Nat.le_mul_of_pos_left m (Nat.succ_pos t)
  have low : R*m ≤ n := by omega
  have room : probeRate z q * m ≤ (γ-η)*n := by
    apply (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg m)).trans
    rw [mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast low) gap.le
  refine ⟨m,by omega,n,low,by omega,?_⟩
  have eq : j = m+n := by omega
  rw [eq] at cheap
  exact cheap.tested hd pos bit room (stop n (by omega))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
