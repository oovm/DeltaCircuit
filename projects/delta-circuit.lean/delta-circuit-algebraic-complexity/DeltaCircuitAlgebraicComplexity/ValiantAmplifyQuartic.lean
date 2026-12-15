import DeltaCircuitAlgebraicComplexity.ValiantAmplifyDistance
import DeltaCircuitAlgebraicComplexity.ValiantChainSchedule

/-! A width-square chain separates sixth-power exact branching cost from seventh-power robust formula cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

open Chain
variable {K : Type} [Field K] {n s : ℕ}

def order (n : ℕ) := (n+1)^2 - 1

theorem width (n : ℕ) : order n + 1 = (n+1)^2 :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos n))

def wide (K : Type) [Field K] : Family K where
  vars n := Vars (order n)
  finite _ := inferInstance
  poly n := squareEntry K (order n)

theorem wide_admissible (K : Type) [Field K] : Admissible (wide K) := by
  constructor
  · refine ⟨2,6,fun n => ?_⟩
    change Fintype.card (Vars (order n)) ≤ _
    simp only [Vars,Var,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
    calc
      _ ≤ (2*(order n+1))*((order n+1)*(order n+1)) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [width]; ring
  · refine ⟨2,2,fun n => (squareEntry_homogeneous K (order n)).totalDegree_le.trans ?_⟩
    rw [← width]
    omega

theorem wide_branch (K : Type) [Field K] (n : ℕ) :
    Computes .branch ((wide K).poly n) (14*(n+1)^6) := by
  apply (branch K (slots (order n)) (0 : Fin (order n+1)) 0).weaken
  simp only [slots,List.length_append,List.length_ofFn,List.length_singleton,Fintype.card_fin]
  calc
    _ ≤ 2*(order n+1)*((order n+1)*((order n+1)*7)) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [width]; ring

theorem small_branch (K : Type) [Field K] (n : ℕ) :
    Computes .branch ((encoded (wide K)).poly n) (20*(n+1)^6) := by
  have h := (stable_program K .branch).encode (program_multiply K .branch)
    (wide_branch K n) (Group n) (Letter n)
  simp only [Group,Letter,Fintype.card_fin] at h
  refine h.weaken ?_
  have le : depth n ≤ n+1 := Nat.log_le_self ..
  have inc := Nat.mul_le_mul le (show n+1+1 ≤ 2*(n+1) by omega)
  have sq := Nat.pow_le_pow_right (Nat.succ_pos n) (show 2 ≤ 6 by decide)
  have pos := Nat.one_le_pow 6 (n+1) (Nat.succ_pos n)
  unfold overhead
  nlinarith

theorem gap_arithmetic {m b : ℕ} (big : 3 ≤ m)
    (low : ((m^2-1-1)/2)*(m^2)^3 ≤ 2*(b+1)) (small : b ≤ m*(s+1)) :
    m^7 ≤ 16*(s+1) := by
  have high : m^2 ≤ 4*((m^2-1-1)/2) := by
    have : 9 ≤ m^2 := by nlinarith
    omega
  have first := Nat.mul_le_mul_right ((m^2)^3) high
  have last : m*m^7 ≤ m*(16*(s+1)) := by
    have pos : 1 ≤ m*(s+1) := by nlinarith
    calc
      m*m^7 = m^2*(m^2)^3 := by ring
      _ ≤ 4*(((m^2-1-1)/2)*(m^2)^3) := by rwa [← mul_assoc]
      _ ≤ m*(16*(s+1)) := by nlinarith
  exact Nat.le_of_mul_le_mul_left last (by omega)

theorem formula_gap {q : MvPolynomial (Inputs (wide K) n) K} (big : 2 ≤ n)
    (small : Formula q s) (few : errors (wide K) n q < distance n) :
    (n+1)^7 ≤ 16*(s+1) := by
  have run := (stable_tree K).decode (p := (wide K).poly n)
    (I := Group n) (A := Letter n) small (by
      simpa only [errors,distance,Group,Letter,Fintype.card_fin] using few)
  change Formula (squareEntry K (order n)) _ at run
  have low := Quartic.quartic run
  rw [width] at low
  apply gap_arithmetic (b := 2^Fintype.card (Group n)*(s+1)) (by omega)
  · simpa [order] using low
  · rw [show Fintype.card (Group n) = depth n by simp [Group]]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero n))

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
