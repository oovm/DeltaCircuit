import DeltaCircuitAlgebraicComplexity.ValiantGridKernelRecord

/-! Follow a single surviving occurrence through all certified deletions.
At most k minus one nonempty deletions can charge any of the later cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {A I K : Type} [Field K] [Fintype A] [Nonempty A] [Fintype I]
  {s : Finset (Fin d)} {t : Finset I} {z : I → Format (Arena d) K}
  {P : (Arena d → ℝ) → ℝ → ℕ} {c B : ℝ}

def kernelSteps [DecidableEq I] (A : Type) [Fintype A] (z : I → Format (Arena d) K)
    (σ : Fin d → Bool) (a : I) :
    Finset (Fin d) → Finset I → ((Arena d → ℝ) → ℝ → ℕ) → ℕ → List (Finset (Fin d)) → Prop
  | _, t, _, n, [] => a ∈ t ∧ n = 0
  | s, t, P, n, b :: l =>
    ∃ (g : Finset I) (v : (b → A) → K) (j : ℕ), KernelRecord z s b σ t g P v ∧
      n = (if g = ∅ then 0 else 1) + j ∧
      rankPass s b σ P (Fintype.card A) (Fintype.card I) (z a) ∧
      kernelSteps A z σ a (s \ b) (t \ g)
        (fun h u => kernelRank b σ v h u * P h u) j l

theorem RankSum.sequence [DecidableEq I] (src : RankSum A z s t P)
    (σ : Fin d → Bool) (l : List (Finset (Fin d))) (valid : disjointSteps s l) :
    ∃ a ∈ t, ∃ n < t.card, kernelSteps A z σ a s t P n l := by
  induction l generalizing s t P with
  | nil =>
    obtain ⟨f,sum,_⟩ := src
    by_cases some : t.Nonempty
    · obtain ⟨a,ha⟩ := some
      exact ⟨a,ha,0,Finset.card_pos.mpr ⟨a,ha⟩,ha,rfl⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp some,Finset.sum_empty] at sum
    have eq := congrFun sum (fun _ => Classical.arbitrary A)
    simp [wordTarget] at eq
  | cons b l ih =>
    rw [disjointSteps] at valid
    obtain ⟨g,v,cert,next⟩ := src.record valid.1 σ
    obtain ⟨a,ha,n,small,tail⟩ := ih next valid.2
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp ha
    have good : rankPass s b σ P (Fintype.card A) (Fintype.card I) (z a) :=
      of_not_not fun fail => out ((cert.1 a).mpr ⟨mem,fail⟩)
    refine ⟨a,mem,(if g = ∅ then 0 else 1) + n,?_,g,v,n,cert,rfl,good,tail⟩
    have sub : g ⊆ t := fun i hi => ((cert.1 i).mp hi).1
    rw [Finset.card_sdiff_of_subset sub] at small
    split
    · omega
    · rename_i ne
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
      omega

theorem FromFamily.kernel_steps [DecidableEq I] (src : FromFamily (copies (fullBlock d K) N) z) :
    ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q = 2^N ∧
      ∀ (σ : Fin d → Bool) (l : List (Finset (Fin d))), disjointSteps Finset.univ l →
        ∃ a, ∃ n < Fintype.card I, kernelSteps Q z σ a Finset.univ Finset.univ (fun _ _ => 1) n l := by
  obtain ⟨Q,fq,card,sum⟩ := src.words
  have pos : 0 < Fintype.card Q := by rw [card]; positivity
  let := Fintype.card_pos_iff.mp pos
  refine ⟨Q,fq,card,fun σ l valid => ?_⟩
  obtain ⟨a,_,n,lt,ok⟩ := sum.initial_rank.sequence σ l valid
  exact ⟨a,n,lt,ok⟩

theorem kernel_sources (src : UnderCap c (copies (fullBlock d K) N) B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z ∧
      (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ B) ∧
      ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q = 2^N ∧
        ∀ (σ : Fin d → Bool) (l : List (Finset (Fin d))), disjointSteps Finset.univ l →
          ∃ a, ∃ n < k, kernelSteps Q z σ a Finset.univ Finset.univ (fun _ _ => 1) n l := by
  obtain ⟨z,f,buy⟩ := indexed_sources src
  obtain ⟨Q,fq,card,history⟩ := f.kernel_steps
  exact ⟨z,f,buy,Q,fq,card,fun σ l valid => by
    simpa only [Fintype.card_fin] using history σ l valid⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
