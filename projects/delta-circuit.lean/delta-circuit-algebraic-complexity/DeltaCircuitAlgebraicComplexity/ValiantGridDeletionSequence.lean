import DeltaCircuitAlgebraicComplexity.ValiantGridDeletionPrice

/-! A single list of deletion counts, fixed before all tests, prices every
prefix of a common surviving occurrence. Its sum is strictly less than k. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {A I K : Type} [Field K] [Fintype A] [Fintype I]
  {s : Finset (Fin d)} {t : Finset I} {z : I → Format (Arena d) K}
  {P : (Arena d → ℝ) → ℝ → ℕ} {σ : Fin d → Bool} {a : I} {n : ℕ} {c B : ℝ}

def deletionTests (q k : ℕ) (σ : Fin d → Bool) (y : Format (Arena d) K) :
    Finset (Fin d) → ((Arena d → ℝ) → ℝ → ℕ) → List (Finset (Fin d)) → List ℕ → Prop
  | _, _, [], [] => True
  | s, P, b :: l, n :: ns =>
    rankPass s b σ P q k y ∧ deletionTests q k σ y (s \ b)
      (fun h r => deletionPrice q k n b σ h r * P h r) l ns
  | _, _, _, _ => False

theorem kernelSteps.deletions [DecidableEq I] {l : List (Finset (Fin d))}
    (src : kernelSteps A z σ a s t P n l)
    (U : (Arena d → ℝ) → ℝ → ℕ) (dom : ∀ h r, P h r ≤ U h r) :
    ∃ ns : List ℕ, ns.sum < t.card ∧
      deletionTests (Fintype.card A) (Fintype.card I) σ (z a) s U l ns := by
  induction l generalizing s t P U n with
  | nil =>
    rw [kernelSteps] at src
    exact ⟨[],Finset.card_pos.mpr ⟨a,src.1⟩,by trivial⟩
  | cons b l ih =>
    rw [kernelSteps] at src
    obtain ⟨g,v,j,cert,_,pass,tail⟩ := src
    obtain ⟨ns,lt,ok⟩ := ih tail
      (fun h r => deletionPrice (Fintype.card A) (Fintype.card I) g.card b σ h r * U h r)
      (fun h r => Nat.mul_le_mul (cert.price h r) (dom h r))
    have sub : g ⊆ t := fun i hi => ((cert.1 i).mp hi).1
    rw [Finset.card_sdiff_of_subset sub] at lt
    refine ⟨g.card :: ns,by rw [List.sum_cons]; omega,?_⟩
    rw [deletionTests]
    exact ⟨fun h r iso => (pass h r iso).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (dom h r))),ok⟩

theorem FromFamily.deletion_tests (src : FromFamily (copies (fullBlock d K) N) z)
    (σ : Fin d → Bool) (l : List (Finset (Fin d))) (valid : disjointSteps Finset.univ l) :
    ∃ a, ∃ ns : List ℕ, ns.sum < Fintype.card I ∧
      deletionTests (2^N) (Fintype.card I) σ (z a) Finset.univ (fun _ _ => 1) l ns := by
  classical
  obtain ⟨Q,fq,card,history⟩ := src.kernel_steps
  obtain ⟨i,_,_,ok⟩ := history σ l valid
  obtain ⟨ns,lt,tests⟩ := ok.deletions (fun _ _ => 1) (fun _ _ => le_rfl)
  rw [Finset.card_univ] at lt
  rw [card] at tests
  exact ⟨i,ns,lt,tests⟩

theorem deletion_sources (src : UnderCap c (copies (fullBlock d K) N) B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z ∧
      (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ B) ∧
      ∀ (σ : Fin d → Bool) (l : List (Finset (Fin d))), disjointSteps Finset.univ l →
        ∃ a, ∃ ns : List ℕ, ns.sum < k ∧
          deletionTests (2^N) k σ (z a) Finset.univ (fun _ _ => 1) l ns := by
  obtain ⟨z,f,buy⟩ := indexed_sources src
  exact ⟨z,f,buy,fun σ l valid => by simpa only [Fintype.card_fin] using f.deletion_tests σ l valid⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
