import DeltaCircuitAlgebraicComplexity.ValiantCrossSevenFifths

/-! An arbitrary number of addresses imposes a family of asymmetric lower bounds. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] {m : ℕ}

/-- Price all of one orientation first. Each successive restriction costs
one fewer surviving block, giving the triangular coefficient. -/
theorem Scheme.triangular [Infinite K] (X : Scheme K (Fin m) Q R S) :
    m * Fintype.card Q ≤ Fintype.card R + (m+1).choose 2 * Fintype.card S := by
  induction m generalizing Q R S with
  | zero => simp
  | succ m ih =>
    obtain ⟨n,u,d,hn,hu,hd,⟨Y⟩⟩ := X.descend
    have low := ih Y
    simp only [Fintype.card_fin] at low
    have h₁ := Nat.mul_le_mul_left ((m+1).choose 2) hd
    have h₂ := Nat.mul_le_mul_left (m+1) hd
    rw [← hn,Nat.mul_add,Nat.succ_mul m n,Nat.choose_succ_succ (m+1) 1,
      Nat.choose_one_right,Nat.add_mul _ _ (Fintype.card S)]
    change m*n + n + (m+1)*d ≤ Fintype.card R +
      ((m+1)*Fintype.card S + (m+1).choose 2 * Fintype.card S)
    omega

variable [Fintype I] [DecidableEq I]

theorem Joint.triangular {F G : EndMat (I × Q) K} (eq : Joint F G)
    (h : m ≤ Fintype.card I) :
    m * Fintype.card Q ≤ F.rank + (m+1).choose 2 * G.rank ∧
    m * Fintype.card Q ≤ G.rank + (m+1).choose 2 * F.rank := by
  obtain ⟨X⟩ := eq.scheme
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card I by simpa)
  let Y := (X.select e).extend (algebraMap K (AlgebraicClosure K))
  simpa only [Fintype.card_fin] using And.intro Y.triangular Y.swap.triangular

theorem Joint.rectangular {F G : EndMat (I × Q) K} (eq : Joint F G)
    (h : m ≤ Fintype.card I) (t : ℕ) (size : Fintype.card Q = m * t)
    (cap : F.rank ≤ t) :
    m.choose 2 * t ≤ G.rank := by
  have low := (eq.triangular h).2
  have aux := Nat.mul_le_mul_left ((m+1).choose 2) cap
  have e : m.choose 2 + (m+1).choose 2 = m * m := by
    rw [Nat.choose_succ_succ m 1,Nat.choose_one_right]
    have a := Nat.choose_two_right m
    have b := Nat.even_mul_pred_self m
    have even := b.two_dvd
    have z := Nat.div_mul_cancel even
    rw [a]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at z ⊢
      nlinarith
  rw [size,← Nat.mul_assoc,← e,Nat.add_mul] at low
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
