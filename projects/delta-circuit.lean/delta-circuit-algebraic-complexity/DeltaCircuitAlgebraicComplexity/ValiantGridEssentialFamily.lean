import DeltaCircuitAlgebraicComplexity.ValiantGridContextDifference

/-! Choose the powers before reading any decomposition. All their
discounted realizations have expensive subsums and separated supply lists. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n : ℕ} {K : Type} [Field K] {γ η q : ℝ}

def Rigid (d : ℕ) (K : Type) [Field K] (n k : ℕ) (γ η q : ℝ) : Prop :=
  let x := copies (fullBlock d K) n
  letI := x.finite
  ∃ (f : Fin k → Tensor (Arena d) x.alphabet K) (l : Fin k → List (Kind d K)),
    (∑ i, f i) = x.data ∧
    (∀ i, Locally (assemble (l i)) (box (f i)) ∧ mass (l i) ≤ (2*d-γ)*n) ∧
    Essential (Real.exp ((2*d-η)*n)) f ∧
    ∀ i j, i ≠ j → (γ-η)*n < Real.log q + refill (l i) (l j)

theorem discounted.rigid (a : discounted d K γ n k) (le : η ≤ γ)
    (few : ∀ j < k, ¬ discounted d K η n j)
    (bit : Single 1 (allBit d K) q) : Rigid d K n k γ η q := by
  let x := copies (fullBlock d K) n
  let := x.finite
  obtain ⟨f,sum,w⟩ := Capped.indexed (A := x.alphabet) (f := x.data) a
  have diff := mul_le_mul_of_nonneg_right (sub_le_sub_left le (2*(d:ℝ))) (Nat.cast_nonneg n)
  have e := essential_of_minimal sum w (Real.exp_le_exp.mpr diff) few
  have lists (i : Fin k) : ∃ l : List (Kind d K),
      Locally (assemble l) (box (f i)) ∧ mass l ≤ (2*d-γ)*n := by
    obtain ⟨z,p,buy,cap,dec⟩ := w i
    obtain ⟨l,rfl,eq⟩ := buy.as_list
    exact ⟨l,dec,eq.le.trans ((Real.log_le_iff_le_exp buy.pos).mpr cap)⟩
  choose l loc cost using lists
  refine ⟨f,l,sum,fun i => ⟨loc i,cost i⟩,e,?_⟩
  intro i j ne
  have high := e.refill_lower ne bit (loc i) (loc j)
  linarith only [high,cost i]

theorem rigid_recurrence (a : ∃ k, recurring d K k) (hd : 0 < d) :
    ∃ k ≥ 2, ∃ γ : ℝ, 0 < γ ∧ ∃ q : ℝ, Single 1 (allBit d K) q ∧
      ∀ η : ℝ, 0 < η → η ≤ γ → ∀ N : ℕ, ∃ n ≥ N, Rigid d K n k γ η q := by
  obtain ⟨k,hk,γ,pos,all⟩ := minimal_recurrence a
  obtain ⟨q,bit⟩ := global_tag K hd
  refine ⟨k,hk,γ,pos,q,bit,?_⟩
  intro η hp le N
  obtain ⟨n,hn,cheap,few⟩ := all η hp N
  exact ⟨n,hn,cheap.rigid le few bit⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
