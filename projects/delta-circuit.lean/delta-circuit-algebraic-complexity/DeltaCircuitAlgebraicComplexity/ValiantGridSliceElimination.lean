import DeltaCircuitAlgebraicComplexity.ValiantGridTwoIdentities

/-! Cancel any group of terms deficient at a common first endpoint.
The remaining terms must cover a second wire on independently chosen cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d N : ℕ} {K I Q : Type} [Field K] [Fintype I] [Fintype Q]
  {y : Format (Arena d) K} {z : I → Format (Arena d) K}

omit [Fintype I] in
theorem group_rank (f : I → Tensor (Arena d) y.alphabet K)
    (loc : ∀ a, Locally (z a) (rebox y (f a))) (h : Arena d → ℝ) (t : ℝ) (s : Finset I) :
    levelRank h t (rebox y (∑ a ∈ s, f a)) ≤ ∑ a ∈ s, levelRank h t (z a) := by
  classical
  let := y.finite
  let e := Equiv.sumCompl fun j => h j < t
  change (Cut.flat e (∑ a ∈ s, f a)).rank ≤ _
  induction s using Finset.induction_on with
  | empty =>
    have zero : Cut.flat e (0 : Tensor (Arena d) y.alphabet K) = 0 := rfl
    simp only [Finset.sum_empty,zero,rank_zero,le_refl]
  | @insert a s ha ih =>
    let := (z a).finite
    have m : Restricts (z a).data (f a) := loc a
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (rank_plus (Cut.flat e (f a)) (Cut.flat e (∑ b ∈ s, f b))).trans
      (Nat.add_le_add (Cut.monotone e m) ih)

theorem reduced_add {A : Type} (w : Q → Q → Q → Q → Arena d → A)
    (v : Q → K) (b : Q) (p q : Tensor (Arena d) A K) :
    reducedRead w v b (p+q) = reducedRead w v b p + reducedRead w v b q := by
  ext; simp [reducedRead,mul_add,Finset.sum_add_distrib]

omit [Fintype I] in
theorem reduced_total {A : Type} (w : Q → Q → Q → Q → Arena d → A)
    (v : Q → K) (b : Q) (f : I → Tensor (Arena d) A K) (s : Finset I) :
    (reducedRead w v b (∑ a ∈ s, f a)).rank ≤ ∑ a ∈ s, (reducedRead w v b (f a)).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have zero : reducedRead w v b (0 : Tensor (Arena d) A K) = 0 := by
      ext; simp [reducedRead]
    simp only [Finset.sum_empty,zero,rank_zero,le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,reduced_add]
    exact (rank_plus _ _).trans (Nat.add_le_add_left ih _)

theorem FromFamily.slice_elimination [DecidableEq I]
    (f : FromFamily (copies (fullBlock d K) N) z) (i j : Fin d) (ne : i ≠ j)
    (s : Finset I) (low : (∑ a ∈ s, levelRank (isolateTip i) 1 (z a)) < 2^N)
    (g : I → Arena d → ℝ) (t : I → ℝ) (good : ∀ a ∈ sᶜ, Faces (g a) (t a) j true) :
    2^N ≤ ∑ a ∈ sᶜ, levelRank (g a) (t a) (z a) := by
  let y := copies (fullBlock d K) N
  obtain ⟨Q,fq,dq,w,card,dep,ev⟩ := two_identities K i j ne N
  obtain ⟨u,sum,loc⟩ := f
  have small := (group_rank u loc (isolateTip i) 1 s).trans_lt low
  rw [← card] at small
  obtain ⟨v,b,vb,kill⟩ := dep.cancel ne (Locally.id (rebox y (∑ a ∈ s, u a))) small
  have idn : reducedRead w v b y.data = 1 := by
    ext x y'
    change (∑ a, v a * (copies (fullBlock d K) N).data (w a b x y')) = _
    rw [Finset.sum_eq_single b]
    · simp [ev,vb,Matrix.one_apply]
    · intro a _ ab; simp [ev,ab]
    · simp
  have whole : (∑ a ∈ s, u a) + ∑ a ∈ sᶜ, u a = y.data := (Finset.sum_add_sum_compl s u).trans sum
  have remain : reducedRead w v b (∑ a ∈ sᶜ, u a) = 1 := by
    rw [← idn,← whole]
    rw [reduced_add,kill,zero_add]
  have le := reduced_total w v b u sᶜ
  rw [remain,rank_one,card] at le
  exact le.trans (Finset.sum_le_sum fun a ha => dep.rank (loc a) v b (good a ha))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
