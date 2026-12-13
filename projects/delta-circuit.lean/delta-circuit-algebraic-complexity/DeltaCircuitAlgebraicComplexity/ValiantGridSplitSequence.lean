import DeltaCircuitAlgebraicComplexity.ValiantGridKernelSlices

/-! All later cuts are allowed. Each previously contracted block costs at
most the smaller of its two row-end populations in units of log-cardinality. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {A I K : Type} [Field K] [Fintype A] [Nonempty A] [Fintype I]
  {s b : Finset (Fin d)} {t : Finset I} {z : I → Format (Arena d) K}
  {L : (Arena d → ℝ) → ℝ → ℕ} {c B : ℝ}

def SplitSum (A : Type) [Fintype A] (z : I → Format (Arena d) K)
    (s : Finset (Fin d)) (t : Finset I) (L : (Arena d → ℝ) → ℝ → ℕ) : Prop :=
  ∃ f : I → Tensor (Arena d) A K, (∑ a ∈ t, f a) = wordTarget K A s ∧
    ∀ a ∈ t, ∀ h u, LiveBound s h u (f a) ((Fintype.card A)^(L h u) * levelRank h u (z a))

omit [Fintype I] in
theorem WordSum.initial_split (src : WordSum A z s t) : SplitSum A z s t (fun _ _ => 0) := by
  obtain ⟨f,sum,cap⟩ := src.joint
  exact ⟨f,sum,fun a ha h u => by simpa only [pow_zero,one_mul] using cap a ha h u trivial⟩

def paidBlock (s b : Finset (Fin d)) (σ : Fin d → Bool) (L : (Arena d → ℝ) → ℝ → ℕ)
    (q k : ℕ) (y : Format (Arena d) K) : Prop :=
  ∀ h u, isolatesBlock s b σ h u → q^b.card ≤ k * (q^(L h u) * levelRank h u y)

theorem SplitSum.next (src : SplitSum A z s t L) (sub : b ⊆ s) (σ : Fin d → Bool) :
    ∃ t' ⊆ t, SplitSum A z (s \ b) t' (fun h u => splitLoss b σ h u + L h u) ∧
      ∀ a ∈ t', paidBlock s b σ L (Fintype.card A) (Fintype.card I) (z a) := by
  classical
  obtain ⟨f,sum,cap⟩ := src
  let g := t.filter (fun a => ¬paidBlock s b σ L (Fintype.card A) (Fintype.card I) (z a))
  have bad (a) (ha : a ∈ g) : ∃ h u, isolatesBlock s b σ h u ∧
      Fintype.card I * ((Fintype.card A)^(L h u) * levelRank h u (z a)) <
        (Fintype.card A)^b.card := by
    have fail := (Finset.mem_filter.mp ha).2
    unfold paidBlock at fail
    push Not at fail
    exact fail
  choose! h u ok small using bad
  have inc : g ⊆ t := Finset.filter_subset _ _
  have low := small_total g (fun a => (Fintype.card A)^(L (h a) (u a)) *
    levelRank (h a) (u a) (z a)) (pow_pos Fintype.card_pos b.card) small
  have lt := lt_of_le_of_lt ((joint_total b σ f g).trans (Finset.sum_le_sum fun a ha =>
    (cap a (inc ha) _ _).block (ok a ha))) low
  obtain ⟨v,x,one,zero⟩ := joint_kernel lt
  refine ⟨t \ g,Finset.sdiff_subset,⟨fun a => contractBlock b σ v x (f a),?_,?_⟩,?_⟩
  · rw [← contract_target sub σ v x one,← sum,contract_sum,← Finset.sum_sdiff inc]
    rw [contract_sum] at zero
    rw [zero,add_zero]
  · intro a ha H r
    rw [pow_add,mul_assoc]
    exact (cap a (Finset.mem_sdiff.mp ha).1 H r).split v x σ
  · intro a ha
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp ha
    exact of_not_not fun ne => out (Finset.mem_filter.mpr ⟨mem,ne⟩)

def paidSteps (σ : Fin d → Bool) (q k : ℕ) (y : Format (Arena d) K) :
    Finset (Fin d) → ((Arena d → ℝ) → ℝ → ℕ) → List (Finset (Fin d)) → Prop
  | _, _, [] => True
  | s, L, b :: l => paidBlock s b σ L q k y ∧
      paidSteps σ q k y (s \ b) (fun h u => splitLoss b σ h u + L h u) l

theorem SplitSum.sequence (src : SplitSum A z s t L)
    (σ : Fin d → Bool) (l : List (Finset (Fin d))) (valid : disjointSteps s l) :
    ∃ a ∈ t, paidSteps σ (Fintype.card A) (Fintype.card I) (z a) s L l := by
  classical
  induction l generalizing s t L with
  | nil =>
    obtain ⟨f,sum,_⟩ := src
    by_cases some : t.Nonempty
    · obtain ⟨a,ha⟩ := some
      exact ⟨a,ha,trivial⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp some,Finset.sum_empty] at sum
    have eq := congrFun sum (fun _ => Classical.arbitrary A)
    simp [wordTarget] at eq
  | cons b l ih =>
    rw [disjointSteps] at valid
    obtain ⟨t',sub,next,high⟩ := src.next valid.1 σ
    obtain ⟨a,ha,ok⟩ := ih next valid.2
    exact ⟨a,sub ha,high a ha,ok⟩

theorem FromFamily.paid (src : FromFamily (copies (fullBlock d K) N) z)
    (σ : Fin d → Bool) (l : List (Finset (Fin d))) (valid : disjointSteps Finset.univ l) :
    ∃ a, paidSteps σ (2^N) (Fintype.card I) (z a) Finset.univ (fun _ _ => 0) l := by
  obtain ⟨Q,fq,card,sum⟩ := src.words
  have pos : 0 < Fintype.card Q := by rw [card]; positivity
  let := Fintype.card_pos_iff.mp pos
  obtain ⟨a,_,ok⟩ := sum.initial_split.sequence σ l valid
  rw [card] at ok
  exact ⟨a,ok⟩

theorem split_sources (src : UnderCap c (copies (fullBlock d K) N) B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z ∧
      (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ B) ∧
      ∀ (σ : Fin d → Bool) (l : List (Finset (Fin d))), disjointSteps Finset.univ l →
        ∃ a, paidSteps σ (2^N) k (z a) Finset.univ (fun _ _ => 0) l := by
  obtain ⟨z,f,buy⟩ := indexed_sources src
  exact ⟨z,f,buy,fun σ l valid => by simpa only [Fintype.card_fin] using f.paid σ l valid⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
