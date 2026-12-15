import DeltaCircuitAlgebraicComplexity.ValiantBranchTreeValue

/-! A single VP family tests every crossing threshold at arbitrarily large alphabets. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Fork MvPolynomial
open scoped Classical

variable {K : Type} [Field K]

/-- Repeat every tree infinitely often, skipping just the indices too small to pay for it. -/
def schedule (n : ℕ) : Shape :=
  let t := tower (Nat.unpair n).1
  if size t ≤ n+1 then t else .tip

theorem schedule_small (n : ℕ) : size (schedule n) ≤ n+1 := by
  unfold schedule
  dsimp only
  split
  · assumption
  · simp [size]

theorem schedule_often (m W : ℕ) : ∃ n > W, schedule n = tower m := by
  let n := Nat.pair m (W + size (tower m) + 1)
  have h : W + size (tower m) + 1 ≤ n := Nat.right_le_pair _ _
  refine ⟨n,by omega,?_⟩
  have eq : (Nat.unpair n).1 = m := by simp [n]
  have fit : size (tower m) ≤ n + 1 := by omega
  simp [schedule,eq,fit]

theorem scheduled_in_vp (K : Type) [Field K] : family K schedule ∈ VP K := by
  apply family_in_vp
  exact ⟨1,1,fun n => by simpa using schedule_small n⟩

/-- The number of possible cuts depends on the tree, but not on the alphabet.
Choose the exponent first. Then every fixed tree in the schedule admits
arbitrarily large alphabets where the same exponent suffices. -/
theorem expansions_of_programs (small : family K schedule ∈ VBP K) :
    ∃ p : ℕ, 0 < p ∧ ∀ m ≥ p, ∀ W : ℕ, ∃ w > W,
      ∃ b < w^p, WireSum K (Edge (tower m)) m w b := by
  obtain ⟨_,a,k,program⟩ := small
  refine ⟨k+1,by omega,fun m hm W => ?_⟩
  let M := (wideCuts (tower m) m).card
  obtain ⟨n,hn,shape⟩ := schedule_often m (W + a*M)
  have run : Computes .branch
      (state (tower m) X (0 : Fin (n+1)) : MvPolynomial (Label (Fin (n+1)) (tower m)) K)
      (a * (n+1)^k) := by
    have r := program n
    change Computes .branch
      (state (schedule n) X (0 : Fin (n+1)) : MvPolynomial (Label (Fin (n+1)) (schedule n)) K)
      (a * (n+1)^k) at r
    rw [shape] at r
    exact r
  refine ⟨n+1,by omega,_,?_,(treeTest (towerSignal m) (by omega) (0 : Fin (n+1))).of_program run⟩
  change a * (n+1)^k * M < (n+1)^(k+1)
  rw [pow_succ,mul_comm a,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

theorem WireBound.programs (hard : WireBound K) : VBP K ⊂ VP K := by
  refine ⟨vbp_subset_vp,fun back => ?_⟩
  obtain ⟨p,_,cheap⟩ := expansions_of_programs (back (scheduled_in_vp K))
  obtain ⟨m,hm,all⟩ := hard p
  obtain ⟨W,bound⟩ := all (Edge (tower m))
  obtain ⟨w,hw,b,lt,expansion⟩ := cheap m hm W
  exact (not_lt_of_ge (bound w hw b expansion)) lt

theorem WireBound.first_two (hard : WireBound K) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := ⟨hard.formulas,hard.programs⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
